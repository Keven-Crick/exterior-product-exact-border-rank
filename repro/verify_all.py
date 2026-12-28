#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Fast offline check of this folder. Python 3.12 or later, standard library only; Lean is not needed.

    python3 -I -B verify_all.py

1. SHA256SUMS lists every file, and every digest is right.
2. checks.py computes with integers, fractions and residues only, and prints expected_output.json byte for byte: ten positive
   checks, the border rank 4 of wedge_3 in characteristic 2, nine changed inputs refused, and K_3 and K_4 singular over F_2.
3. The Lean package is read without running Lean: all 169 public theorems in Audit.lean, no
   dependency, no forbidden token; the statements quoted in README.md are those of the package.
4. source_edits.json: undoing the listed comment edits gives the archive of the reference runs, byte for byte.
5. lean_mutants.json and lean_verification_receipt.json agree with the package.
6. Changed copies of these files, kept in memory, are refused, each for the reason it was made for.

The folder is read once at the start and nothing is written, so it may be read-only. Exit code 0 and a last line that starts
with 'VERDICT: PASS' mean success. verify.py --with-lean also runs Lean.
"""

import ast
import hashlib
import io
import json
import re
import subprocess
import sys
import tarfile
import time
from functools import lru_cache
from pathlib import Path

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent
TOOLCHAIN = 'leanprover/lean4:v4.37.0'
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
THEOREMS = {
    'WedgeRank/Field.lean': 100,
    'WedgeRank/LinAlg.lean': 11,
    'WedgeRank/ExactRank.lean': 9,
    'WedgeRank/KoszulBorderLB.lean': 33,
    'WedgeRank/ExactBorderUB.lean': 12,
    'WedgeRank.lean': 4,
}
PRIVATE = 32
NOT_IN_AUDIT = []  # all 169 public theorems are printed in Audit.lean
ISAS = ('aarch64', 'x86_64')
FORBIDDEN = re.compile(
    r'\b(sorry|sorryAx|admit|axiom|native_decide|bv_decide|unsafe|partial|implemented_by|extern|csimp|opaque|ofReduceBool|'
    r'ofReduceNat|trustCompiler|skipKernelTC|set_option|run_cmd|run_meta|'
    r'initialize|Mathlib)\b'
)
COUNTS = {
    'positive': '10/10',
    'characteristic_2_border_rank': '1/1',
    'changed_inputs_refused': '9/9',
    'singular_in_characteristic_2': '1/1',
}
RECEIPT = 'lean_verification_receipt.json'


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def read_tree():
    return {p.relative_to(ROOT).as_posix(): p.read_bytes() for p in sorted(ROOT.rglob('*')) if p.is_file()}


def load(tree, name):
    return json.loads(tree[name].decode('utf-8'))


# Each check takes the files as {path: bytes} and returns a list of problems -----------------------------------------


def check_manifest(tree):
    listed, problems = {}, []
    for line in tree['SHA256SUMS'].decode('utf-8').splitlines():
        digest, _, name = line.partition('  ')
        if not re.fullmatch(r'[0-9a-f]{64}', digest) or not name or name in listed:
            problems.append(f'bad line: {line[:90]}')
        listed[name] = digest
    files = set(tree) - {'SHA256SUMS'}
    problems += [f'missing: {n}' for n in sorted(set(listed) - files)] + [f'not listed: {n}' for n in sorted(files - set(listed))]
    return problems + [f'changed: {n}' for n in sorted(files & set(listed)) if sha256(tree[n]) != listed[n]]


def run_checks():
    cp = subprocess.run([sys.executable, '-I', '-B', str(ROOT / 'checks.py')], capture_output=True)
    return cp.returncode, cp.stdout


def check_output(tree, code, output):
    problems = [f'exit code {code}'] if code else []
    if output != tree['expected_output.json']:
        problems.append('the output is not expected_output.json')
    try:
        result = json.loads(output)
    except ValueError:
        return problems + ['the output is not JSON']
    if result.get('verdict') != 'PASS' or result.get('counts') != COUNTS:
        problems.append(f'verdict {result.get("verdict")}, counts {result.get("counts")}')
    return problems


def check_exact(tree):
    """checks.py has no floating-point or complex constant, no true division, and imports only what exact arithmetic needs."""
    problems = []
    for node in ast.walk(ast.parse(tree['checks.py'].decode('utf-8'))):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            problems.append(f'line {node.lineno}: the floating-point number {node.value}')
        elif isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Div):
            problems.append(f'line {node.lineno}: a true division')
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            names = [a.name for a in node.names] if isinstance(node, ast.Import) else [node.module]
            problems += [f'line {node.lineno}: imports {n}' for n in names if n not in ('fractions', 'itertools', 'json', 'sys')]
        elif isinstance(node, ast.Name) and node.id in ('float', 'complex', 'round'):
            problems.append(f'line {node.lineno}: uses {node.id}')
    return problems


@lru_cache(maxsize=None)
def code_of(text):
    """Lean source without comments; block comments nest. Line breaks stay. (The package has no string literals.)"""
    out, depth, line = [], 0, False
    for part in re.split(r'(/-|-/|--(?!/)|\n)', text):
        if part == '\n':
            line = False
            out.append(part)
        elif line:
            continue
        elif part == '/-':
            depth += 1
        elif part == '-/' and depth:
            depth -= 1
        elif part == '--' and not depth:
            line = True
        elif not depth:
            out.append(part)
    return ''.join(out)


@lru_cache(maxsize=None)
def theorems_of(text):
    """The full names of the public theorems of a Lean file, and the number of private ones."""
    names, private, spaces = [], 0, []
    for line in code_of(text).splitlines():
        if m := re.match(r'namespace\s+(\S+)', line):
            spaces.append(m[1])
        elif (m := re.match(r'end\s+(\S+)\s*$', line)) and spaces and spaces[-1] == m[1]:
            spaces.pop()
        elif m := re.match(r'\s*(?:@\[[^\]]*\]\s*)*((?:\w+\s+)*?)(?:theorem|lemma)\s+([^\s(:{\[]+)', line):
            if 'private' in m[1]:
                private += 1
            else:
                names.append('.'.join(spaces + [m[2]]))
    return names, private


def lean_sources(tree):
    return {n[5:]: t.decode('utf-8') for n, t in tree.items() if n.startswith('lean/') and n.endswith('.lean')}


def all_theorems(tree):
    return [name for file, text in lean_sources(tree).items() if file != 'Audit.lean' for name in theorems_of(text)[0]]


def check_lean(tree):
    problems, sources = [], lean_sources(tree)
    modules = {n[:-5].replace('/', '.'): n for n in sources}
    if tree['lean/lean-toolchain'].decode().strip() != TOOLCHAIN:
        problems.append('lean-toolchain: not ' + TOOLCHAIN)
    if load(tree, 'lean/lake-manifest.json').get('packages') != [] or b'require' in tree['lean/lakefile.toml']:
        problems.append('the package has a dependency')
    imports = {}
    for name, text in sources.items():
        code = code_of(text)
        if '"' in code:
            problems.append(f'{name}: a string literal')
        problems += [f'{name}: forbidden token {m[0]}' for m in FORBIDDEN.finditer(code)]
        imports[name] = re.findall(r'^import\s+(\S+)', code, re.M)
        problems += [f'{name}: imports {i}' for i in imports[name] if i != 'Init' and i not in modules]
    reached, todo = set(), ['Audit']
    while todo:
        name = modules.get(todo.pop())
        if name and name not in reached:
            reached.add(name)
            todo += imports[name]
    problems += [f'{n}: not reached from Audit.lean' for n in sorted(set(sources) - reached)]
    declared, printed = all_theorems(tree), re.findall(r'^#print axioms (\S+)$', code_of(sources['Audit.lean']), re.M)
    if len(set(declared)) != len(declared) or len(set(printed)) != len(printed):
        problems.append('a theorem occurs twice')
    problems += [f'not in Audit.lean: {n}' for n in sorted(set(declared) - set(printed) - set(NOT_IN_AUDIT))]
    problems += [f'in Audit.lean but not declared: {n}' for n in sorted(set(printed) - set(declared))]
    counts = {n: len(theorems_of(t)[0]) for n, t in sources.items() if n != 'Audit.lean'}
    if counts != THEOREMS or set(printed) & set(NOT_IN_AUDIT) or not set(NOT_IN_AUDIT) <= set(declared):
        problems.append(f'numbers of theorems: {counts}, {len(printed)} in Audit.lean')
    if (private := sum(theorems_of(t)[1] for t in sources.values())) != PRIVATE:
        problems.append(f'{private} private theorems')
    return problems


def check_statements(tree):
    """Every definition and statement in a Lean block of README.md is in the package, up to line breaks."""
    code = ' '.join(' '.join(code_of(t) for t in lean_sources(tree).values()).split())
    quoted = [
        ' '.join(part.split())
        for block in re.findall(r'^```lean\n(.*?)^```', tree['README.md'].decode('utf-8'), re.M | re.S)
        for part in block.split('\n\n')
    ]
    return [f'README.md quotes something else: {q[:80]}' for q in quoted if q not in code] + (
        [] if len(quoted) >= 5 else ['README.md quotes no statements']
    )


def archive(files, order):
    """The tar archive of the reference runs: ustar, files in the given order, mode 664, owner 0, time 0."""
    out = io.BytesIO()
    with tarfile.open(fileobj=out, mode='w', format=tarfile.USTAR_FORMAT) as tar:
        for name in order:
            info = tarfile.TarInfo(name)
            info.size, info.mode = len(files[name]), 0o664
            tar.addfile(info, io.BytesIO(files[name]))
    return out.getvalue()


def check_edits(tree):
    """Undo the listed comment edits and compare with the archive that the reference runs used."""
    edits, problems = load(tree, 'source_edits.json'), []
    files = {n[5:]: t for n, t in tree.items() if n.startswith('lean/')}
    audit_adds = edits.get('audit_additions', {})
    if (
        set(edits['unchanged']) | set(edits['edited']) | set(audit_adds) != set(files)
        or (set(edits['unchanged']) & set(edits['edited']))
        or (set(edits['unchanged']) & set(audit_adds))
        or (set(edits['edited']) & set(audit_adds))
        or sorted(edits['archive']['order']) != sorted(files)
    ):
        return ['the listed files are not the files of lean/']
    problems += [f'{n}: not the file of the reference runs' for n, digest in edits['unchanged'].items() if sha256(files[n]) != digest]
    for name, e in edits['edited'].items():
        now = files[name].decode('utf-8')
        lines = now.split('\n')
        for k in e['lines']:
            if lines[k['line'] - 1] != k['now'] or k['now'] == k['before']:
                problems.append(f'{name}: line {k["line"]} is not as listed')
            lines[k['line'] - 1] = k['before']
        before = '\n'.join(lines)
        if code_of(before) != code_of(now) or sha256(code_of(now).encode()) != e['sha256_without_comments']:
            problems.append(f'{name}: the code differs from the reference runs, not only the comments')
        if (sha256(before.encode()), sha256(now.encode())) != (e['sha256_before'], e['sha256_now']):
            problems.append(f'{name}: undoing the edits does not give the file of the reference runs')
        files[name] = before.encode('utf-8')
    for name, a in audit_adds.items():
        now = files[name].decode('utf-8')
        lines = now.split('\n')
        cl = a['comment_line']
        if lines[cl['line'] - 1] != cl['now']:
            problems.append(f'{name}: comment line {cl["line"]} is not as listed')
        lines[cl['line'] - 1] = cl['before']
        for added in a['added_print_axioms']:
            if not added.startswith('#print axioms ') or added not in lines:
                problems.append(f'{name}: added audit line missing or invalid')
            else:
                lines.remove(added)
        before = '\n'.join(lines)
        if (sha256(before.encode()), sha256(now.encode())) != (a['sha256_before'], a['sha256_now']):
            problems.append(f'{name}: undoing audit additions does not give the file of the reference runs')
        files[name] = before.encode('utf-8')
    if sha256(archive(files, edits['archive']['order'])) != edits['archive']['sha256']:
        problems.append('undoing the edits does not give the archive of the reference runs')
    return problems


def check_mutants(tree):
    data, declared = load(tree, 'lean_mutants.json'), set(all_theorems(tree))
    mutants, problems = data['mutants'], []
    words = lambda text: code_of(text).split()  # without comments and spaces
    if [m['id'] for m in mutants] != [f'M{k:02d}' for k in range(1, 11)] or [m['id'] for m in mutants if 'false_because' not in m] != [
        'M07'
    ]:
        problems.append('not the ten changes, nine of them false statements')
    for m in mutants:
        if 'text' in m:
            applies = (
                '<?>' in m['text']
                and words(m['accepted_with']) != words(m['refused_with'])
                and m['uses'] in declared
                and m['uses'].removeprefix('WedgeRank.') in m['text']
                and m['message']
            )
        else:
            text = tree.get('lean/' + m['file'], b'').decode('utf-8')
            applies = (
                text.count(m['old']) == 1
                and words(m['old']) != words(m['new'])
                and re.search(rf'theorem {re.escape(m["breaks"])}\b', code_of(text))
            )
        if not applies:
            problems.append(f'{m["id"]} does not apply')
    return problems


def sums_digest(package):
    """One digest for a set of files: SHA-256 of the sorted lines 'digest  ./name' as printed by sha256sum."""
    return sha256(''.join(f'{d}  ./{n}\n' for n, d in sorted(package.items(), key=lambda kv: ('./' + kv[0]).encode())).encode())


def package_of(tree):
    return {n[5:]: sha256(t) for n, t in tree.items() if n.startswith('lean/')}


def check_receipt(tree):
    rec, problems, package = load(tree, RECEIPT), [], package_of(tree)
    for key, want in dict(
        disposition='VERIFIED',
        verdict='PASS',
        exit_code=0,
        complete=True,
        toolchain=TOOLCHAIN,
        dependencies=[],
        nonstandard_axioms=[],
        forbidden_tokens_in_code=[],
        total_theorems=169,
        audited_count=169,
        in_audit_lean=169,
        not_in_audit_lean=NOT_IN_AUDIT,
        private_theorems=PRIVATE,
        theorems_by_file=THEOREMS,
        leanchecker_fresh_pass=True,
    ).items():
        if rec.get(key) != want:
            problems.append(f'{key} is {rec.get(key)!r}')
    if sorted(rec['axioms']) != sorted(all_theorems(tree)):
        problems.append('the theorems are not those of the package')
    problems += [f'{n} uses {sorted(set(used) - AXIOMS)}' for n, used in rec['axioms'].items() if not set(used) <= AXIOMS]
    if rec['sources_sha256'] != package:
        problems.append('the digests of the sources are not those of the package')
    runs, local, replay, export = (
        rec['reference_runs'],
        rec['local_run'],
        rec['replay_of_these_files'],
        rec['comment_edits_checked_by_export'],
    )
    if (
        sorted(r['isa'] for r in runs) != list(ISAS)
        or len({r['digest'] for r in runs}) != 1
        or {r['archive_sha256'] for r in runs} != {load(tree, 'source_edits.json')['archive']['sha256']}
    ):
        problems.append('no pair of reference runs on x86_64 and aarch64 with one digest and one archive')
    for r in [*runs, local, *replay['runs']]:
        fresh = r['leanchecker_fresh']
        if (
            r['verdict'] != 'PASS'
            or r['theorems_audited'] != (168 if r in runs else 169)
            or fresh['exit_code'] != 0
            or not fresh['wall_s'] > 0
            or r['changes_refused'] != '10/10'
        ):
            problems.append(f'a run on {r["isa"]} did not pass')
    for r in replay['runs']:
        if r['sources_sha256_of_sums'] != sums_digest(package) or r['lean_mutants_sha256'] != sha256(tree['lean_mutants.json']):
            problems.append(f'the run on {r["isa"]} was made on other files')
    missing = sorted(set(ISAS) - {r['isa'] for r in replay['runs']})
    if (
        replay['missing'] != missing
        or replay['status'] != ('pending' if missing else 'complete')
        or len({r['digest'] for r in replay['runs']}) > 1
    ):
        problems.append(
            f'replay of these files: {replay["status"]}, but the runs of {missing} are missing'
            if missing
            else 'replay of these files: the runs do not agree'
        )
    if (
        export['export_sha256_before'] != export['export_sha256_after']
        or export['second_kernel']['type_errors'] != 0
    ):
        problems.append('the exports before and after the comment edits differ, or the second kernel found an error')
    return problems


# Changed copies ------------------------------------------------------------------------------------------------------


def replace(name, old, new):
    def change(tree):
        text = tree[name].decode('utf-8')
        if text.count(old) < 1:
            raise SystemExit(f'control: {old!r} is not in {name}')
        tree[name] = text.replace(old, new, 1).encode('utf-8')

    return change


def edit_json(name, change):
    def apply(tree):
        data = load(tree, name)
        change(data)
        tree[name] = json.dumps(data, indent=1, ensure_ascii=False).encode('utf-8')

    return apply


def flip_digest(tree):
    lines = tree['SHA256SUMS'].decode().splitlines()
    k = next(i for i, line in enumerate(lines) if line.endswith('  lean/Audit.lean'))
    lines[k] = ('1' if lines[k][0] == '0' else '0') + lines[k][1:]
    tree['SHA256SUMS'] = '\n'.join(lines).encode()


def both(*changes):
    def change(tree):
        for c in changes:
            c(tree)

    return change


def no_edit_in(name):
    """source_edits.json says that an edited file is unchanged."""

    def change(edits):
        edits['unchanged'][name] = edits['edited'].pop(name)['sha256_before']

    return edit_json('source_edits.json', change)


ROOT_FILE, UPPER = 'lean/WedgeRank.lean', 'lean/WedgeRank/ExactBorderUB.lean'
HEAD = 'WedgeRank.wedge_complete_rank_and_border_rank'
CONTROLS = [  # what is changed, change, check, text that has to occur in the problem
    ('SHA256SUMS with one digit changed', flip_digest, check_manifest, 'changed: lean/Audit.lean'),
    ('a file that SHA256SUMS does not list', lambda t: t.update({'extra.txt': b'x'}), check_manifest, 'not listed: extra.txt'),
    (
        'expected_output.json with 17 instead of 18 for n = 6',
        replace('expected_output.json', '"border_rank": 18', '"border_rank": 17'),
        None,
        'the output is not expected_output.json',
    ),
    ('checks.py with a floating-point number', replace('checks.py', 'Fraction(1, 2)', '0.5'), check_exact, 'the floating-point number 0.5'),
    (
        'a theorem proved by sorry and printed in Audit.lean',
        both(
            replace(ROOT_FILE, '\nend WedgeRank\n', '\ntheorem extra : False := by sorry\n\nend WedgeRank\n'),
            lambda t: t.update({'lean/Audit.lean': t['lean/Audit.lean'] + b'#print axioms WedgeRank.extra\n'}),
        ),
        check_lean,
        'forbidden token sorry',
    ),
    ('an axiom', replace(ROOT_FILE, '\nend WedgeRank\n', '\naxiom extra : False\n\nend WedgeRank\n'), check_lean, 'forbidden token axiom'),
    (
        'Audit.lean without the main theorem',
        replace('lean/Audit.lean', f'#print axioms {HEAD}\n', ''),
        check_lean,
        f'not in Audit.lean: {HEAD}',
    ),
    (
        'a public theorem that Audit.lean does not print',
        replace(UPPER, 'private theorem matched_B_alg_rpos', 'theorem matched_B_alg_rpos'),
        check_lean,
        'not in Audit.lean: WedgeRank.ExactBorderUB.matched_B_alg_rpos',
    ),
    (
        'a dependency in lake-manifest.json',
        edit_json('lean/lake-manifest.json', lambda d: d['packages'].append({'name': 'other'})),
        check_lean,
        'the package has a dependency',
    ),
    (
        'README.md with a larger lower bound',
        replace('README.md', '→ (n * n + 1) / 2 ≤ r', '→ (n * n + 3) / 2 ≤ r'),
        check_statements,
        'README.md quotes something else',
    ),
    (
        'a changed statement in a file with edited comments',
        replace(
            UPPER,
            'HasBorderRank n (wedgeTensor (F := F) n) ((n * n + 1) / 2) := by',
            'HasBorderRank n (wedgeTensor (F := F) n) (n * n / 2) := by',
        ),
        check_edits,
        'the code differs from the reference runs',
    ),
    (
        'a changed definition in an unedited file',
        replace('lean/WedgeRank/ExactRank.lean', 'coord.2 = p.i then -(1 : F)', 'coord.2 = p.i then (1 : F)'),
        check_edits,
        'WedgeRank/ExactRank.lean: not the file of the reference runs',
    ),
    (
        'source_edits.json without an edited file',
        no_edit_in('WedgeRank/KoszulBorderLB.lean'),
        check_edits,
        'WedgeRank/KoszulBorderLB.lean: not the file of the reference runs',
    ),
    (
        'source_edits.json with another earlier line',
        edit_json('source_edits.json', lambda d: d['edited']['WedgeRank.lean']['lines'][0].update(before='1. something else')),
        check_edits,
        'undoing the edits does not give the archive of the reference runs',
    ),
    (
        'lean_mutants.json with a change that changes nothing',
        edit_json('lean_mutants.json', lambda d: d['mutants'][2].update(refused_with=d['mutants'][2]['accepted_with'])),
        check_mutants,
        'M03 does not apply',
    ),
    (
        'lean_mutants.json with a change in a comment only',
        edit_json('lean_mutants.json', lambda d: d['mutants'][7].update(new=d['mutants'][7]['old'] + ' -- changed')),
        check_mutants,
        'M08 does not apply',
    ),
    ('a receipt with verdict FAIL', edit_json(RECEIPT, lambda d: d.update(verdict='FAIL')), check_receipt, "verdict is 'FAIL'"),
    (
        'a receipt in which a theorem uses sorryAx',
        edit_json(RECEIPT, lambda d: d['axioms'][HEAD].append('sorryAx')),
        check_receipt,
        f"{HEAD} uses ['sorryAx']",
    ),
    (
        'a receipt for another Audit.lean',
        edit_json(RECEIPT, lambda d: d['sources_sha256'].update({'Audit.lean': '0' * 64})),
        check_receipt,
        'the digests of the sources are not those of the package',
    ),
    (
        'a receipt without the aarch64 run',
        edit_json(RECEIPT, lambda d: d['reference_runs'].pop()),
        check_receipt,
        'no pair of reference runs',
    ),
    (
        'a receipt with a failed leanchecker run',
        edit_json(RECEIPT, lambda d: d['reference_runs'][1]['leanchecker_fresh'].update(exit_code=1)),
        check_receipt,
        'a run on aarch64 did not pass',
    ),
    (
        'a receipt that calls a missing run complete',
        edit_json(
            RECEIPT, lambda d: d['replay_of_these_files'].update(status='complete', missing=[], runs=d['replay_of_these_files']['runs'][:1])
        ),
        check_receipt,
        'replay of these files: complete, but the runs of',
    ),
]


# Driver --------------------------------------------------------------------------------------------------------------


def say(problems, good, name):
    print(f'PASS  {good}' if not problems else f'FAIL  {name}: ' + '; '.join(problems[:5]), flush=True)
    return not problems


def run_all():
    tree = read_tree()
    if not say(check_manifest(tree), f'SHA256SUMS: {len(tree) - 1} files, none missing, changed or unlisted', 'SHA256SUMS'):
        return False
    t = time.monotonic()
    code, output = run_checks()
    ok = say(
        check_exact(tree) + check_output(tree, code, output),
        f'checks.py: 10/10 positive, border rank 4 in characteristic 2, 9/9 changed inputs refused, 1/1 singular over F_2; exact '
        f'arithmetic; output SHA-256 {sha256(output)[:16]}.. as expected ({time.monotonic() - t:.1f} s)',
        'checks.py',
    )
    ok &= say(
        check_lean(tree) + check_statements(tree),
        'Lean sources: 169/169 public theorems in Audit.lean, 32 private; no dependency, '
        'no forbidden token; the statements in README.md are those of the package',
        'Lean sources',
    )
    edits = load(tree, 'source_edits.json')
    ok &= say(
        check_edits(tree),
        f'source_edits.json: {sum(len(e["lines"]) for e in edits["edited"].values())} comment lines in {len(edits["edited"])} files '
        f'plus {sum(len(a["added_print_axioms"]) for a in edits.get("audit_additions", {}).values())} Audit.lean #print axioms addition; '
        'undoing them gives the archive of the reference runs, '
        f'SHA-256 {edits["archive"]["sha256"][:16]}..',
        'source_edits.json',
    )
    ok &= say(check_mutants(tree), 'lean_mutants.json: ten changes, each applies', 'lean_mutants.json')
    replay = load(tree, RECEIPT)['replay_of_these_files']
    ok &= say(
        check_receipt(tree),
        'lean_verification_receipt.json: agrees with the sources; leanchecker --fresh passed on x86_64 and aarch64 before the '
        'comment edits, and on x86_64 on the 35-edit intermediate snapshot (81634cf8..); replay of exactly these files (9e0357db..) '
        + ('complete on both' if replay['status'] == 'complete' else 'still to come: ' + ', '.join(replay['missing'])),
        RECEIPT,
    )
    missed = []
    for what, change, check, reason in CONTROLS:
        copy = dict(tree)
        change(copy)
        problems = check(copy) if check else check_output(copy, code, output)
        if not any(reason in p for p in problems):
            missed.append(f'not refused as intended: {what}')
    return say(missed, f'controls: {len(CONTROLS)}/{len(CONTROLS)} changed copies refused, each for the intended reason', 'controls') and ok


def main():
    if len(sys.argv) > 1:
        print(__doc__)
        return 2
    t = time.monotonic()
    ok = run_all()
    print(f'VERDICT: {"PASS" if ok else "FAIL"} ({time.monotonic() - t:.1f} s)')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
