#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Full offline check of this folder. Python 3.12 or later, standard library only.

    python3 -I -B verify.py                                    the checks of verify_all.py
    python3 -I -B verify.py --with-lean                        and Lean 4.37.0, found on PATH
    python3 -I -B verify.py --with-lean --toolchain DIR        and Lean 4.37.0 from an unpacked release (DIR/bin)
    python3 -I -B verify.py --with-lean --out FILE             and writes what was found to FILE, as JSON

With Lean, in a scratch copy of lean/:

1. lake --wfail build (a warning is an error);
2. the axioms of all 169 public theorems are printed by Audit.lean and match lean_verification_receipt.json;
3. lake env leanchecker -v --fresh Audit: the kernel checks every declaration again, those of Init included;
4. leanchecker refuses two things that the build and the axioms do not show: a false theorem added with the kernel switched
   off (border rank of wedge_4 at most 7, from which Lean then proves False with the standard axioms only), and a damaged
   compiled file;
5. the ten changes of lean_mutants.json are refused, each for its reason, and the eight texts with the right constants pass.

lean and lake may come from elan if leanprover/lean4:v4.37.0 is already installed; nothing is downloaded. All steps need up to
2.5 GB of memory and 2 to 4 minutes on an idle machine. LEAN_NUM_THREADS is respected (default 2). The scratch copy goes to the
temporary directory, nothing is written here, so this folder may be read-only. Exit code 0 and a last line that starts with
'VERDICT: PASS' mean success.
"""

import argparse
import hashlib
import importlib.util
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sys.dont_write_bytecode = True
_spec = importlib.util.spec_from_file_location('verify_all', Path(__file__).resolve().with_name('verify_all.py'))
va = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(va)
LEAN = va.ROOT / 'lean'  # lean-toolchain is here, so elan picks the right version in this directory

PLANTED = '''import Lean
import WedgeRank
open Lean WedgeRank

def Claim : Prop := HasBorderRank 4 (wedgeTensor (F := QRat) 4) 7

run_cmd Elab.Command.liftCoreM <| withOptions (debug.skipKernelTC.set · true) <|
  addDecl (.thmDecl { name := `planted, levelParams := [], type := mkConst ``Claim, value := mkConst ``True.intro })

theorem contradiction : False :=
  absurd ((ExactBorderUB.wedge_exact_border_rank_all_n QRat.charNeTwo 4 (by omega)).2 7 planted) (by decide)

#print axioms contradiction
'''


def writable_copy(source, target):
    """Copies the files without their permissions: the source may be read-only, the copy is not."""
    shutil.copytree(source, target, copy_function=shutil.copyfile, ignore=shutil.ignore_patterns('.lake'))
    for p in [target, *target.rglob('*')]:
        p.chmod(0o700 if p.is_dir() else 0o600)


def axioms_in(text):
    found = {m[1]: sorted(a.strip() for a in m[2].split(',')) for m in re.finditer(r"'(\S+)' depends on axioms: \[([^\]]*)\]", text)}
    return found | {m[1]: [] for m in re.finditer(r"'(\S+)' does not depend on any axioms", text)}


def tail(text):
    return ' | '.join(text.strip().splitlines()[-4:])[-500:]


class Lean:
    """One Lean 4.37.0 and one scratch copy of the package."""

    def __init__(self, toolchain, scratch):
        self.env = dict(os.environ, NO_COLOR='1')
        self.env.pop('LEAN_PATH', None)
        self.env.setdefault('LEAN_NUM_THREADS', '2')
        self.work, self.seconds, self.found = scratch / 'lean', {}, {}
        if toolchain:
            self.env['PATH'] = str(Path(toolchain).resolve() / 'bin') + os.pathsep + self.env.get('PATH', '')

    def run(self, *command, cwd=None):
        t = time.monotonic()
        try:
            cp = subprocess.run(
                command, cwd=cwd or self.work, env=self.env, capture_output=True, text=True, encoding='utf-8', errors='replace'
            )
        except FileNotFoundError:
            return 127, f'{command[0]}: not found', 0.0
        return cp.returncode, cp.stdout + cp.stderr, time.monotonic() - t

    def compile(self, name, text, *options):
        """Compiles one more file next to the built package."""
        path = self.work / name
        path.write_text(text, encoding='utf-8')
        code, out, _ = self.run('lake', 'env', 'lean', *options, name)
        path.unlink()
        return code, out

    def find(self):
        """Asks for the version in lean/, where elan finds lean-toolchain, and then uses the programs of that toolchain directly."""
        code, version, _ = self.run('lean', '--version', cwd=LEAN)
        if code or 'version 4.37.0' not in version:
            return [
                'Lean 4.37.0 not found; use --toolchain DIR or put lean and lake on PATH: ' + (version.strip() or f'exit code {code}')[:300]
            ]
        code, prefix, _ = self.run('lean', '--print-prefix', cwd=LEAN)
        folder = Path(prefix.strip()) / 'bin'
        if code or not all((folder / p).is_file() for p in ('lean', 'lake', 'leanchecker')):
            return ['lean, lake and leanchecker are not in ' + str(folder)]
        self.env['PATH'] = str(folder) + os.pathsep + self.env['PATH']
        self.found['lean_version'] = version.strip()
        return []

    def build(self):
        writable_copy(LEAN, self.work)
        code, out, self.seconds['build'] = self.run('lake', '--wfail', 'build')
        return [] if code == 0 and 'warning' not in out else [tail(out)]

    def axioms(self, receipt):
        code, out, _ = self.run('lake', 'env', 'lean', 'Audit.lean')
        extra, more = (0, '') if not va.NOT_IN_AUDIT else self.compile('Extra.lean', 'import WedgeRank\n' + ''.join(f'#print axioms {n}\n' for n in va.NOT_IN_AUDIT))
        used = axioms_in(out + more)
        self.found['theorems_audited'], self.found['axioms_sha256'] = len(used), va.sha256(json.dumps(used, sort_keys=True).encode())
        same = (
            code == extra == 0
            and used == {n: sorted(a) for n, a in receipt['axioms'].items()}
            and all(set(a) <= va.AXIOMS for a in used.values())
        )
        return [] if same else [f'{len(used)} theorems; {tail(out + more)}']

    def replay(self):
        code, out, self.seconds['leanchecker_fresh'] = self.run('lake', 'env', 'leanchecker', '-v', '--fresh', 'Audit')
        return [] if code == 0 and 'with --fresh' in out else [f'exit code {code}: {tail(out)}']

    def planted(self):
        """A false theorem that the kernel never saw: the build and the axioms look right, leanchecker refuses it."""
        compiled = self.work / '.lake/build/lib/lean/Planted.olean'
        code, out = self.compile('Planted.lean', PLANTED, '-o', str(compiled))
        if code or not set(axioms_in(out).get('contradiction', ['?'])) <= va.AXIOMS:
            return ['the false theorem could not be planted: ' + tail(out)]
        code, out, _ = self.run('lake', 'env', 'leanchecker', 'Planted')
        compiled.unlink()
        return [] if code and 'planted' in out else [f'leanchecker accepts a false theorem: exit code {code}: {tail(out)}']

    def damaged(self):
        compiled = self.work / '.lake/build/lib/lean/WedgeRank/KoszulBorderLB.olean'
        data = compiled.read_bytes()
        compiled.unlink()
        compiled.write_bytes(bytes(16) + data[16:])
        code, out, _ = self.run('lake', 'env', 'leanchecker', '-v', '--fresh', 'Audit')
        compiled.write_bytes(data)
        return [] if code and 'KoszulBorderLB' in out else [f'leanchecker accepts a damaged file: exit code {code}: {tail(out)}']

    def mutants(self):
        t, problems, data = time.monotonic(), [], va.load({'m': (va.ROOT / 'lean_mutants.json').read_bytes()}, 'm')
        for m in data['mutants']:
            if 'text' in m:
                good, out = self.compile('Pair.lean', data['begins_with'] + m['text'].replace('<?>', m['accepted_with']))
                if good:
                    problems.append(f'{m["id"]}: the text with the right constant is refused: {tail(out)}')
                code, out = self.compile('Pair.lean', data['begins_with'] + m['text'].replace('<?>', m['refused_with']))
                right = m['message'] in out
            else:
                changed = (self.work / m['file']).read_text(encoding='utf-8').replace(m['old'], m['new'], 1)
                code, out = self.compile('Changed.lean', changed)
                line = re.search(r'^Changed\.lean:(\d+):\d+: error: ', out, re.M)
                right = (
                    line
                    and re.findall(r'^(?:private )?theorem (\S+)', '\n'.join(changed.splitlines()[: int(line[1])]), re.M)[-1] == m['breaks']
                )
            if code == 0 or 'error: ' not in out or not right:
                problems.append(f'{m["id"]} is not refused for its reason: exit code {code}: {tail(out)}')
        self.seconds['changes'] = time.monotonic() - t
        self.found['changes_refused'] = f'{len(data["mutants"]) - len(problems)}/{len(data["mutants"])}'
        return problems


def with_lean(toolchain, found):
    receipt = json.loads((va.ROOT / va.RECEIPT).read_text(encoding='utf-8'))
    scratch = Path(tempfile.mkdtemp(prefix='wedge-rank-lean-'))
    try:
        x = Lean(toolchain, scratch)
        x.found = found
        if not va.say(x.find(), found.get('lean_version', ''), 'Lean') or not va.say(
            x.build(), f'lake --wfail build ({x.seconds["build"]:.0f} s)', 'lake --wfail build'
        ):
            return False
        ok = va.say(
            x.axioms(receipt),
            f'axioms of all {found["theorems_audited"]}/169 theorems in Audit.lean match the receipt',
            'axioms',
        )
        ok &= va.say(
            x.replay(),
            f'lake env leanchecker -v --fresh Audit: exit code 0 ({x.seconds["leanchecker_fresh"]:.0f} s)',
            'leanchecker --fresh',
        )
        ok &= va.say(
            x.planted(),
            'leanchecker refuses a false theorem that was added with the kernel switched off; the build and the axioms had not shown it',
            'planted theorem',
        )
        ok &= va.say(x.damaged(), 'leanchecker refuses a damaged .olean file', 'damaged file')
        ok &= va.say(
            x.mutants(),
            f'lean_mutants.json: {found.get("changes_refused")} changes refused, each for its reason; '
            f'8/8 texts with the right constants accepted ({x.seconds["changes"]:.0f} s)',
            'lean_mutants.json',
        )
        found['seconds'] = {k: round(s, 3) for k, s in x.seconds.items()}
        return ok
    finally:
        shutil.rmtree(scratch, ignore_errors=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--with-lean', action='store_true', help='also build and check the Lean package')
    ap.add_argument('--toolchain', metavar='DIR', help='an unpacked Lean 4.37.0 release')
    ap.add_argument('--out', metavar='FILE', type=Path, help='with --with-lean: write the results to FILE')
    args = ap.parse_args()
    if (args.toolchain or args.out) and not args.with_lean:
        ap.error('--toolchain and --out need --with-lean')
    t, found = time.monotonic(), {}
    ok = va.run_all()
    if args.with_lean:
        ok = with_lean(args.toolchain, found) and ok
    else:
        print('SKIP  Lean (run with --with-lean)')
    if args.out:
        tree = va.read_tree()
        same = {
            'sources_sha256_of_sums': va.sums_digest(va.package_of(tree)),
            'lean_mutants_sha256': va.sha256(tree['lean_mutants.json']),
            'checks_output_sha256': va.sha256(tree['expected_output.json']),
            'theorems_audited': found.get('theorems_audited'),
            'axioms_sha256': found.get('axioms_sha256'),
            'changes_refused': found.get('changes_refused'),
            'verdict': 'PASS' if ok else 'FAIL',
        }
        digest = hashlib.sha256(json.dumps(same, sort_keys=True).encode()).hexdigest()
        args.out.write_text(
            json.dumps(
                {
                    'isa': platform.machine(),
                    'exit_code': 0 if ok else 1,
                    **same,
                    'digest': digest,
                    'lean_version': found.get('lean_version'),
                    'seconds': found.get('seconds'),
                    'total_s': round(time.monotonic() - t, 3),
                },
                indent=1,
            )
            + '\n',
            encoding='utf-8',
        )
    print(f'VERDICT: {"PASS" if ok else "FAIL"} ({time.monotonic() - t:.0f} s)')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
