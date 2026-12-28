#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Exact checks of the explicit objects behind the theorems, without Lean. Python 3.12 or later, standard library only.

    python3 -I -B checks.py       prints the results as JSON; exit code 0 if every result is as it has to be

wedge_n is the tensor of the product (u, v) -> u ^ v on F^n. For indices x, y < n and a pair p = (i, j) with i < j its entry
at (x, y, p) is 1 if (x, y) = (i, j), -1 if (x, y) = (j, i), and 0 otherwise. A sum of r products a(t) x b(t) x c(t), whose
factors are vectors of polynomials in t, shows that the border rank is at most r if it equals t^D wedge_n + higher powers of t.
With D = 0 and constant factors it shows that the rank is at most r.

P01 to P03   binomial(n, 2) + n - 1 constant products give wedge_n over Z, F_2 and F_3, for n = 2 to 12.
P04 to P06   The Koszul flattening K_n, built from its definition, for n = 2 to 8: C_n K_n = 2 I over Z; full rank over F_3 and
             F_5; over F_2 the rank is n binomial(n, 2) - binomial(n, 3), and the triple vectors are a basis of the kernel.
P07 to P09   ceil(n^2/2) = floor((n^2 + 1)/2) products of monomials with coefficients in Z[1/2] give t^D wedge_n + higher powers,
             over Q, F_3 and F_5, for n = 2 to 14 and D = 2 floor(n/2).
P10          The difference of the two numbers of products is floor(n/2) - 1, for n = 2 to 14.
S01          Characteristic 2: the border rank of wedge_3 is 4 there, not 5. For n = 4 to 8 only bounds are checked.
N01 to N10   The same checkers refuse nine changed inputs, N06 excepted. N06 changes nothing: it finds K_3 and K_4 singular over F_2.

These are checks of finitely many cases. That no smaller number of products is possible, and all statements for every n and every
field, are proved in Lean (lean/). All numbers are integers, fractions or residues; there is no floating-point number.
"""

import itertools
import json
import sys
from fractions import Fraction


# Fields and the tensor -----------------------------------------------------------------------------------------------


class Ring:
    """Z or Q (p = 0), or the residues modulo a prime p. Calling it brings a number to its normal form."""

    def __init__(self, name, p=0):
        self.name, self.p = name, p

    def __call__(self, x):
        if not self.p:
            return x
        return x.numerator * pow(x.denominator, -1, self.p) % self.p


Z, Q, F2, F3, F5 = Ring('Z'), Ring('Q'), Ring('F_2', 2), Ring('F_3', 3), Ring('F_5', 5)


def pairs(n):
    return list(itertools.combinations(range(n), 2))


def wedge(x, y, p):
    return 1 if (x, y) == p else -1 if (y, x) == p else 0


def binomial2(n):
    return n * (n - 1) // 2


def binomial3(n):
    return n * (n - 1) * (n - 2) // 6


# Sums of products of polynomial vectors ------------------------------------------------------------------------------
# A polynomial is {exponent: coefficient}. A product is (a, b, c): a and b are lists of n polynomials, c is {pair: polynomial}.


def first_error(n, products, degree, ring):
    """None if the sum of the products is t^degree wedge_n + higher powers of t; otherwise the first wrong coefficient, in words."""
    entries = lambda v: [(x, i, ring(u)) for x, q in enumerate(v) for i, u in q.items()]
    sparse = [(entries(a), entries(b), c) for a, b, c in products]
    for p in pairs(n):
        total = {(x, y, degree): -wedge(x, y, p) for x, y in (p, p[::-1])}  # the sum minus t^degree wedge_n
        for a, b, c in sparse:
            for k, w in c.get(p, {}).items():
                for (x, i, u), (y, j, v) in itertools.product(a, b):
                    if i + j + k <= degree:
                        total[x, y, i + j + k] = total.get((x, y, i + j + k), 0) + u * v * ring(w)
        for (x, y, d), difference in sorted(total.items()):
            if ring(difference):
                want = wedge(x, y, p) if d == degree else 0
                return (
                    f'over {ring.name}, entry ({x}, {y}) of pair {p}: '
                    f'the coefficient of t^{d} is {ring(difference + want)} instead of {ring(want)}'
                )
    return None


def vector(n, terms, weight=None):
    """The vector with the sum of the coefficients in terms, a list of (index, coefficient), times t^weight[index]."""
    out = [{} for _ in range(n)]
    for k, c in terms:
        d = weight[k] if weight else 0
        out[k][d] = out[k].get(d, 0) + c
    return [{d: c for d, c in q.items() if c} for q in out]


def rank_products(n):
    """binomial(n, 2) + n - 1 products with coefficients 0, 1, -1 and sum wedge_n in every characteristic (Y. Liu, 2026, Theorem 6.1)."""
    m = n - 1
    first = {i: ([(i, 1)], [(i, 1), (m, -1)]) for i in range(m)}
    turned = {i: (b, a) for i, (a, b) in first.items()}
    mixed = {(i, j): ([(i, 1), (j, -1)], [(i, 1), (j, 1), (m, -1)]) for i, j in pairs(m)}
    c = {('first', i): {} for i in first} | {('turned', i): {} for i in turned} | {('mixed', q): {} for q in mixed}
    for i in range(m):
        c['turned', i][i, m], c['first', i][i, m] = 1, -1
    for i, j in mixed:
        c['mixed', (i, j)][i, j], c['first', i][i, j], c['first', j][i, j] = 1, -1, 1
    factors = {'first': first, 'turned': turned, 'mixed': mixed}
    return [
        (vector(n, factors[kind][q][0]), vector(n, factors[kind][q][1]), {p: {0: v} for p, v in cs.items()}) for (kind, q), cs in c.items()
    ]


def half_split(n, degree=None, weights=None):
    """The products of Theorem 3 as {name: product}, their degree, and the largest weight of a pair.

    With a = floor((n + 1)/2) and b = floor(n/2) the basis is e_0, .., e_{a-1} with weight 0 and w_0, .., w_{b-1}, where w_k has
    weight k + 1. The factors a and b carry t^weight, the factor c of a pair carries t^(degree - weight of the pair)."""
    a, b, half = (n + 1) // 2, n // 2, Fraction(1, 2)
    weight = weights or [0] * a + list(range(1, b + 1))
    factors, c = {}, {}
    for i in range(a):
        shift = [(a + i, 1)] if 1 <= i < b else []
        factors['T', i, 0] = [(i, 1), *shift], [(i, 1), *shift]
        for k in range(b):
            s = shift if i <= k else []
            factors['T', i, 1 + k] = [(i, 1), *s, (a + k, 1)], [(i, 1), *s, (a + k, -1)]
    for r, s in pairs(b):
        q = 1 if r else 0
        factors['U+', r, s] = [(r, 1), (s, 1), (a + r, 1 + q), (a + s, half)], [(r, -1), (s, 1), (a + r, -q), (a + s, half)]
        factors['U-', r, s] = [(r, -1), (s, 1), (a + r, -q), (a + s, half)], [(r, 1), (s, 1), (a + r, q - 1), (a + s, half)]
    if a > b:
        for i in range(b):
            factors['U', i, b] = [(i, 1), (b, 1)], [(i, 1), (b, -1)]
    for i, j in pairs(n):
        if j < b:  # e_i ^ e_j
            c[i, j] = {('U+', i, j): half, ('U-', i, j): -half}
        elif j < a:  # e_i ^ e_b, only for odd n
            c[i, j] = {('T', i, 0): 1, ('T', b, 0): -1, ('U', i, b): -1}
        elif i < a:  # e_i ^ w_k
            c[i, j] = {('T', i, 0): 1, ('T', i, 1 + j - a): -1}
        else:  # w_r ^ w_s
            r, s = i - a, j - a
            c[i, j] = {('U+', r, s): 2, ('U-', r, s): 2, ('T', r, 0): 2, ('T', r, 1 + r): 2, ('T', s, 0): -2, ('T', s, 1 + r): -2}
    of_pair = {p: weight[p[0]] + weight[p[1]] for p in c}
    degree = 2 * b if degree is None else degree
    if max(of_pair.values()) > degree:
        raise ValueError('a negative power of t')
    products = {
        name: (vector(n, u, weight), vector(n, v, weight), {p: {degree - of_pair[p]: cs[name]} for p, cs in c.items() if name in cs})
        for name, (u, v) in factors.items()
    }
    return products, degree, max(of_pair.values())


# The Koszul flattening -----------------------------------------------------------------------------------------------
# Rows and columns are numbered by (w, q), an index and a pair. A matrix is {row: {column: entry}} without zeros.


def cells(n):
    return [(w, q) for w in range(n) for q in pairs(n)]


def koszul(n, tensor):
    """K(T): the entry in row (w, q) and column (j, p) is [w = p_2] T(p_1, j, q) - [w = p_1] T(p_2, j, q)."""
    out = {}
    for w, q in cells(n):
        row = {(j, p): (tensor(p[0], j, q) if w == p[1] else 0) - (tensor(p[1], j, q) if w == p[0] else 0) for j, p in cells(n) if w in p}
        out[w, q] = {k: v for k, v in row.items() if v}
    return out


BLOCK = {'K': [[0, 1, -1], [1, 0, 1], [-1, 1, 0]], 'C': [[1, 1, -1], [1, 1, 1], [-1, 1, 1]]}
REPEATED = {'K': 1, 'C': 2}


def triple(x, y, z):
    return [(x, (y, z)), (y, (x, z)), (z, (x, y))]


def block_matrix(n, kind):
    """K_n or C_n from its blocks: one entry at every (w, q) with w in q, and a 3 x 3 block for every triple x < y < z."""
    out = {(w, q): {(w, q): REPEATED[kind]} for w, q in cells(n) if w in q}
    for t in itertools.combinations(range(n), 3):
        for row, entries in zip(triple(*t), BLOCK[kind]):
            out[row] = {col: v for col, v in zip(triple(*t), entries) if v}
    return out


def inverse_error(n, c, k):
    """None if C K = 2 I over Z, otherwise the first wrong entry."""
    for row in cells(n):
        total = {}
        for mid, u in c[row].items():
            for col, v in k[mid].items():
                total[col] = total.get(col, 0) + u * v
        for col in cells(n):
            if total.get(col, 0) != (2 if col == row else 0):
                return f'row {row}, column {col}: {total.get(col, 0)} instead of {2 if col == row else 0}'
    return None


def rank_mod(matrix, p):
    """Rank over the field with p elements, by elimination."""
    pivots = {}
    for row in matrix.values():
        row = {k: v % p for k, v in row.items() if v % p}
        while row:
            lead = min(row)
            if lead not in pivots:
                inverse = pow(row[lead], -1, p)
                pivots[lead] = {k: v * inverse % p for k, v in row.items()}
                break
            factor, other = row[lead], pivots[lead]
            row = {k: v for k in row.keys() | other.keys() if (v := (row.get(k, 0) - factor * other.get(k, 0)) % p)}
    return len(pivots)


def kernel_error(matrix, support, p):
    """None if the vector with entries 1 on support is in the kernel over F_p, otherwise the first row that shows it is not."""
    for name, row in matrix.items():
        if value := sum(row.get(k, 0) for k in support) % p:
            return f'row {name}: {value} instead of 0'
    return None


# The checks ----------------------------------------------------------------------------------------------------------


def need(ok, what):
    if not ok:
        raise AssertionError(what)


def determinant3(m):
    return sum(m[0][i] * (m[1][(i + 1) % 3] * m[2][(i + 2) % 3] - m[1][(i + 2) % 3] * m[2][(i + 1) % 3]) for i in range(3))


def check_rank(tables):
    """P01, P02, P03"""
    for n in range(2, 13):
        products = rank_products(n)
        need(len(products) == binomial2(n) + n - 1, f'number of products for n = {n}')
        for ring in (Z, F2, F3):
            error = first_error(n, products, 0, ring)
            need(error is None, error)
        tables['rank'].append({'n': n, 'products': len(products), 'rings': ['Z', 'F_2', 'F_3']})
    return [
        ('P01', 'over Z: binomial(n, 2) + n - 1 products give wedge_n', [2, 12]),
        ('P02', 'over F_2: the same products give wedge_n', [2, 12]),
        ('P03', 'over F_3: the same products give wedge_n', [2, 12]),
    ]


def check_koszul(tables):
    """P04, P05, P06"""
    need(determinant3(BLOCK['K']) == -2, 'determinant of the 3 x 3 block')
    for n in range(2, 9):
        k, size, triples = koszul(n, wedge), n * binomial2(n), list(itertools.combinations(range(n), 3))
        need(k == block_matrix(n, 'K') and len(k) == size, f'K_{n} is not the matrix of its blocks')
        error = inverse_error(n, block_matrix(n, 'C'), k)
        need(error is None, error)
        ranks = {p: rank_mod(k, p) for p in (2, 3, 5)}
        need(ranks[3] == ranks[5] == size, f'K_{n} does not have full rank: {ranks}')
        need(ranks[2] == size - binomial3(n) == n * (n - 1) * (n + 1) // 3, f'rank of K_{n} over F_2: {ranks[2]}')
        supports = [triple(*t) for t in triples]
        need(
            all(kernel_error(k, s, 2) is None for s in supports)
            and len({c for s in supports for c in s}) == 3 * len(triples) == 3 * binomial3(n),
            f'kernel of K_{n} over F_2',
        )
        # A product a x b x c gives a flattening of rank at most n - 1, so r products need r (n - 1) >= rank.
        tables['koszul'].append(
            {
                'n': n,
                'size': size,
                'blocks_3x3': len(triples),
                'rank_F3': ranks[3],
                'rank_F5': ranks[5],
                'rank_F2': ranks[2],
                'kernel_F2': size - ranks[2],
                'lower_bound': -(-size // (n - 1)),
                'lower_bound_F2': -(-ranks[2] // (n - 1)),
            }
        )
        need(-(-size // (n - 1)) == (n * n + 1) // 2, 'lower bound')
    return [
        ('P04', 'over Z: K_n is the matrix of its 1 x 1 and 3 x 3 blocks, and C_n K_n = 2 I; every 3 x 3 block has determinant -2', [2, 8]),
        ('P05', 'over F_3 and F_5: K_n has full rank n binomial(n, 2)', [2, 8]),
        (
            'P06',
            'over F_2: K_n has rank n binomial(n, 2) - binomial(n, 3) = n (n - 1) (n + 1)/3, '
            'and the triple vectors are a basis of its kernel',
            [2, 8],
        ),
    ]


def check_half_split(tables):
    """P07, P08, P09, P10"""
    for n in range(2, 15):
        a, b = (n + 1) // 2, n // 2
        products, degree, largest = half_split(n)
        families = [a * (b + 1), 2 * binomial2(b), (a - b) * b]
        need([sum(name[0] in kind for name in products) for kind in (('T',), ('U+', 'U-'), ('U',))] == families, f'families for n = {n}')
        need(len(products) == sum(families) == (n * n + 1) // 2, f'number of products for n = {n}')
        need((degree, largest) == (2 * b, 2 * b - 1), f'degree for n = {n}')
        coefficients = [v for u, v_, c in products.values() for q in (*u, *v_, *c.values()) for v in q.values()]
        need({Fraction(v).denominator for v in coefficients} <= {1, 2}, 'denominators')
        need(all(len(q) <= 1 for u, v_, c in products.values() for q in (*u, *v_, *c.values())), 'a factor is not a monomial')
        for ring in (Q, F3, F5):
            error = first_error(n, list(products.values()), degree, ring)
            need(error is None, error)
        lower, lower_degree, _ = half_split(n, degree - 1)  # one power of t less in c
        error = first_error(n, list(lower.values()), lower_degree, Q)
        need(error is None, error)
        rank = binomial2(n) + n - 1
        need(rank - len(products) == b - 1, f'difference for n = {n}')
        tables['border_rank'].append(
            {
                'n': n,
                'rank': rank,
                'border_rank': len(products),
                'difference': rank - len(products),
                'vertex_products': families[0],
                'pair_products': families[1],
                'odd_products': families[2],
                'degree': degree,
                'largest_weight_of_a_pair': largest,
            }
        )
    return [
        (
            'P07',
            'over Q: ceil(n^2/2) monomial products with coefficients in Z[1/2] give t^D wedge_n + higher powers, '
            'D = 2 floor(n/2), and D - 1 suffices',
            [2, 14],
        ),
        ('P08', 'over F_3: the same products', [2, 14]),
        ('P09', 'over F_5: the same products', [2, 14]),
        ('P10', 'binomial(n, 2) + n - 1 - ceil(n^2/2) = floor(n/2) - 1', [2, 14]),
    ]


def cubes():
    """Four curves for wedge_3 in characteristic 2: v x v x v for v = e0 + t e1 + t e2, e0 + t e1, e0 + t e2, e0.

    The pair p stands for the third index."""
    out = []
    for terms in ([(0, 0), (1, 1), (2, 1)], [(0, 0), (1, 1)], [(0, 0), (2, 1)], [(0, 0)]):
        v = [{} for _ in range(3)]
        for k, d in terms:
            v[k] = {d: 1}
        out.append((v, v, {p: v[3 - sum(p)] for p in pairs(3)}))
    return out


def enlarge(products, m):
    """From wedge_m to wedge_(m+1) with m + 1 more curves, for curves of degree 2. D. Wu (2024, Theorem 5) needs the same number.

    The linear term of (e_m + t e_i) x (e_m - t e_i) is e_i ^ e_m, and one more curve removes all e_m x e_m."""
    grown = [(a + [{}], b + [{}], c) for a, b, c in products]
    for i in range(m):
        grown.append((vector(m + 1, []), vector(m + 1, []), {(i, m): {1: 1}}))
        grown[-1][0][m], grown[-1][0][i] = {0: 1}, {1: 1}
        grown[-1][1][m], grown[-1][1][i] = {0: 1}, {1: -1}
    last = vector(m + 1, [(m, 1)])
    grown.append((last, last, {(i, m): {1: -1} for i in range(m)}))
    return grown


def check_characteristic_2():
    """S01"""
    four = cubes()
    error = first_error(3, four, 2, F2)
    need(error is None, error)
    rank = rank_mod(koszul(3, wedge), 2)
    vectors = [v for v in itertools.product((0, 1), repeat=3) if any(v)]
    of_product = max(rank_mod(koszul(3, lambda x, y, p: a[x] * b[y] * c[sum(p) - 1]), 2) for a in vectors for b in vectors for c in vectors)
    lower = -(-rank // of_product)
    need((rank, of_product, lower, len(four)) == (8, 2, 4, 4), f'bounds for n = 3 over F_2: {(rank, of_product, lower)}')
    refused = {'over F_3': first_error(3, four, 2, F3), 'three curves': first_error(3, four[:3], 2, F2)}
    need(all(refused.values()), 'S01 accepts a wrong input')
    open_cases, products = [], four
    for n in range(4, 9):
        products = enlarge(products, n - 1)
        error = first_error(n, products, 2, F2)
        need(error is None, error)
        low = -(-n * (n + 1) // 3)
        need(len(products) == binomial2(n) + n - 2, 'number of curves')
        open_cases.append({'n': n, 'at_least': low, 'at_most': len(products)})
    return {
        'id': 'S01',
        'what': 'over F_2: the border rank of wedge_3 is 4; the value in every other characteristic is 5',
        'curves': len(four),
        'degree': 2,
        'rank_of_K3': rank,
        'largest_rank_for_one_product': of_product,
        'products_tried': len(vectors) ** 3,
        'at_least': lower,
        'at_most': len(four),
        'border_rank': 4,
        'value_in_other_characteristics': 5,
        'also_refused': refused,
        'bounds_for_larger_n': open_cases,
    }


def controls():
    """N01 to N10: the checkers above on changed inputs. Each entry ends with what the checker says, or None if it accepts."""

    def split(n, change=None, **more):
        products, degree, _ = half_split(n, **more)
        if change:
            change(products)
        return first_error(n, list(products.values()), degree, Q)

    def drop(products):
        products.pop(list(products)[-1])

    def no_half(products):
        products['U+', 0, 1][0][3] = {2: 1}  # w_1 instead of w_1/2, n = 4

    def no_shift(products):
        for side in (0, 1):  # e_1 + w_1 and e_1 - w_1 instead of e_1 + 2 w_1 and e_1, n = 6
            products['T', 1, 2][side][4] = {2: 1 - 2 * side}

    k5, c5, k4 = koszul(5, wedge), block_matrix(5, 'C'), koszul(4, wedge)
    c5[0, (0, 1)][0, (0, 1)] += 1
    rank4, rank4_changed = rank_products(4), rank_products(4)
    rank4_changed[0][0][0] = {}
    changed = 'changed input'
    return [
        ('N01', changed, 'n = 4: seven of the eight products', split(4, drop)),
        ('N02', changed, 'n = 6: seventeen of the eighteen products', split(6, drop)),
        ('N03', changed, 'n = 4: w_1 instead of w_1/2 in one factor', split(4, no_half)),
        ('N04', changed, 'n = 6: the product T(1, 2) without its shift by w_1', split(6, no_shift)),
        ('N05', changed, 'n = 6: weight 1 instead of 2 for w_1', split(6, weights=[0, 0, 0, 1, 1, 3])),
        (
            'N06',
            'unchanged matrices',
            'n = 3 and n = 4: K_n is singular over F_2',
            f'rank {rank_mod(koszul(3, wedge), 2)} of 9 and rank {rank_mod(k4, 2)} of 24',
        ),
        ('N07', changed, 'n = 5: one entry of C_n raised by 1', inverse_error(5, c5, k5)),
        ('N08', changed, 'n = 4: a triple vector without one of its three entries', kernel_error(k4, triple(0, 1, 2)[:2], 2)),
        ('N09', changed, 'n = 4: eight of the nine constant products', first_error(4, rank4[:-1], 0, Z)),
        ('N10', changed, 'n = 4, over F_2: a factor of a constant product replaced by 0', first_error(4, rank4_changed, 0, F2)),
    ]


def lines(value, depth=0):
    """JSON with a line for each entry of the outer two levels and of every list of records."""
    if isinstance(value, dict) and depth < 2:
        parts, ends = [f'{json.dumps(k)}: {lines(v, depth + 1)}' for k, v in value.items()], '{}'
    elif isinstance(value, list) and value and isinstance(value[0], dict):
        parts, ends = [json.dumps(v) for v in value], '[]'
    else:
        return json.dumps(value)
    gap = '\n' + ' ' * (depth + 1)
    return ends[0] + gap + (',' + gap).join(parts) + '\n' + ' ' * depth + ends[1]


def main():
    tables = {'rank': [], 'koszul': [], 'border_rank': []}
    positive = [
        {'id': k, 'what': what, 'n_from_to': n, 'holds': True}
        for check in (check_rank, check_koszul, check_half_split)
        for k, what, n in check(tables)
    ]
    sharp = check_characteristic_2()
    negative = [{'id': k, 'kind': kind, 'what': what, 'found': found} for k, kind, what, found in controls()]
    of_kind = {kind: [c for c in negative if c['kind'] == kind] for kind in ('changed input', 'unchanged matrices')}
    singular = of_kind['unchanged matrices'] == [c for c in negative if c['id'] == 'N06' and c['found'] == 'rank 8 of 9 and rank 20 of 24']
    refused = sum(c['found'] is not None for c in of_kind['changed input'])
    ok = len(positive) == 10 and refused == len(of_kind['changed input']) == 9 and singular
    print(
        lines(
            {
                'verdict': 'PASS' if ok else 'FAIL',
                'counts': {
                    'positive': f'{len(positive)}/10',
                    'characteristic_2_border_rank': '1/1',
                    'changed_inputs_refused': f'{refused}/9',
                    'singular_in_characteristic_2': f'{int(singular)}/1',
                },
                'positive': positive,
                'characteristic_2': sharp,
                'controls': negative,
                'tables': tables,
            }
        )
    )
    return 0 if ok else 1


if __name__ == '__main__':
    try:
        sys.exit(main())
    except AssertionError as error:
        print(json.dumps({'verdict': 'FAIL', 'error': str(error)}))
        sys.exit(1)
