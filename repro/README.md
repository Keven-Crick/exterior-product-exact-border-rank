# Exact border rank of the exterior product tensor in every characteristic except 2: reproduction package

Copyright 2026 Keven Crick (kevencrick@icloud.com, ORCID 0009-0005-1705-5205). Licensed under the Apache License,
Version 2.0 (see LICENSE).

This folder belongs to the paper *Exact Border Rank of the Exterior Product Tensor wedge_n Over Every Field of
Characteristic Not 2: ceil(n^2/2), Characteristic-2 Koszul Kernel, and Linear Rank Separation* (Keven Crick, version
1.0.1). It holds a Lean 4 package, exact checks in Python and two offline runners. No check needs the network, and the
mathematics uses no floating-point number.

## The results

Let F be a field and let wedge_n be the tensor of the exterior product (u, v) -> u ^ v on F^n, whose coordinates are
u_i v_j - u_j v_i for i < j. Its **rank** is the least number of products, each of a linear form in u and a linear
form in v, of which all these coordinates are linear combinations. Its **border rank** is the least number of
products if all coefficients may be power series in t and the sum only has to be t^D wedge_n + higher powers of t for
some D. The border rank is at most the rank.

| | For every n >= 2 | Fields | Lean theorem |
| --- | --- | --- | --- |
| Theorem 1 | rank = binomial(n, 2) + n - 1 | all | `wedge_exact_rank_all_fields` |
| Theorem 2a | border rank >= ceil(n^2/2) = floor((n^2 + 1)/2) | characteristic not 2 | `koszul_border_lb_all_n` |
| Theorem 2b | the Koszul flattening K_n has exactly the kernel described below | characteristic 2 | `koszul_wedge_char2_kernel_iff` |
| Theorem 3 | border rank = ceil(n^2/2) = floor((n^2 + 1)/2) | characteristic not 2 | `wedge_exact_border_rank_all_n` |
| Theorem 4 | rank - border rank = floor(n/2) - 1 | characteristic not 2 | `wedge_rank_border_separation_all_n` |

The names are in the namespace `WedgeRank`, those of Theorems 3 and 4 in `WedgeRank.ExactBorderUB`. The theorem
`wedge_complete_rank_and_border_rank` states Theorems 1, 3 and 4 together, for characteristic not 2.

| n | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| rank | 2 | 5 | 9 | 14 | 20 | 27 | 35 | 44 | 54 |
| border rank, characteristic not 2 | 2 | 5 | 8 | 13 | 18 | 25 | 32 | 41 | 50 |
| difference | 0 | 0 | 1 | 1 | 2 | 2 | 3 | 3 | 4 |
| border rank over C in Wu (2024) | | 5 | 8 | 13 | 18 to 19 | 25 to 26 | 32 to 34 | 41 to 43 | 50 to 53 |

The intervals in the last row are Wu's general bounds ceil(n^2/2) = floor((n^2 + 1)/2) and binomial(n + 1, 2) - 2.

**Lower bound.** The Koszul flattening turns wedge_n into a square matrix K_n of size n binomial(n, 2). Its rows and
columns are numbered by an index w and a pair q. It is made of blocks: a 1 x 1 block with entry 1 for every w in q,
and for every triple x < y < z a 3 x 3 block on the positions (x, yz), (y, xz), (z, xy),

            [  0  1 -1 ]                 [  1  1 -1 ]
    block = [  1  0  1 ]     inverse x 2 = [  1  1  1 ]     determinant of the block = -2.
            [ -1  1  0 ]                 [ -1  1  1 ]

So there is an explicit integer matrix C_n with C_n K_n = 2 I, and K_n is invertible unless 2 = 0 in F. One product
contributes at most n - 1 to the rank of the flattening, also over power series, hence r (n - 1) >= n binomial(n, 2)
for r products, that is, r >= n^2/2.

**Upper bound.** Let a = floor((n + 1)/2) and b = floor(n/2). The basis vectors e_0, .., e_(a-1) get weight 0 and
w_0, .., w_(b-1) get the weights 1, .., b. Four families with a (b + 1) + 2 binomial(b, 2) + (a - b) b =
ceil(n^2/2) = floor((n^2 + 1)/2) products of monomials in t, with coefficients in Z[1/2], add up to
t^D wedge_n + higher powers of t for D = 2 floor(n/2). The function `half_split` in checks.py writes them down.

**Rank.** The lower bound of Theorem 1 is an induction on n for matrices of rank one that span the alternating
matrices. It uses congruence M -> P M P^T. This changes the entries of M, but the result is alternating again
(`isAlt_conjMat`), in every characteristic: the proof uses M_ii = 0 and M_ji = -M_ij and never divides by 2.

### Characteristic 2

Here the 3 x 3 blocks are singular. A vector is in the kernel of K_n if and only if it is 0 at every (w, q) with w in
q and constant on each triple block (Theorem 2b). So the kernel has dimension binomial(n, 3), and the rank of K_n is
n binomial(n, 2) - binomial(n, 3) = n (n - 1) (n + 1)/3.

The hypothesis in Theorems 2a and 3 is needed: over every field of characteristic 2 the border rank of wedge_3 is 4,
not 5. Pullagurla (Proposition 1.4) states the geometric direct-sum result over algebraically closed fields of
characteristic 2; extracting its {0, 1}-coefficient four-cube identity and pairing it with the rank 8 of K_3
(Derksen and Makam, 2019, Lemma 1.11 / Lemma 1.13; Krishna and Makam, 2021, Section 3.1, Proposition 3.5) yields the
one-block formal-series value 4 over arbitrary characteristic-2 fields, checked over F_2 by checks.py, not in Lean.

## Open problems

* **Characteristic 2, n >= 4.** The exact border rank is open. It is at least ceil(n (n + 1)/3), by the rank of K_n, and
  at most binomial(n, 2) + n - 2, by the four curves for n = 3 and n more for each step from n - 1 to n, as many as in Wu
  (Theorem 5). For n = 4 it is 7 or 8. checks.py confirms these bounds over F_2 for n = 4 to 8; they are not in Lean.
* **Higher exterior products** wedge^k with k >= 3. Exact border ranks are open. For the products
  F^n x wedge^(k-1) F^n -> wedge^k F^n over C there are lower bounds by Gondi (Remark 6.1.2).

## What is checked, and how

1. **Lean 4.37.0, no library beyond Init** (lean/): all five theorems, for every n >= 2 and every field with the stated
   characteristic, with no axioms except propext, Classical.choice and Quot.sound. The package has 169 public theorems
   and 32 private ones; `Audit.lean` prints the axioms of all 169 public theorems (including `finSum_zero`, which uses no axioms). The example fields F_2, F_3 and Q
   (`nonvacuity_all_three_characteristics`) show that the hypotheses can be met.
2. **Exact Python** (checks.py), with integers, fractions and residues only: ten positive checks P01 to P10, among them
   C_n K_n = 2 I for n = 2 to 8, the ranks of K_n over F_2, F_3 and F_5 for n = 2 to 8, and the sum of the
   ceil(n^2/2) = floor((n^2 + 1)/2) products in Q[t], F_3[t] and F_5[t] for n = 2 to 14; and S01, the border rank 4 in
   characteristic 2. These are finitely many cases and prove nothing about other n.
3. **Changes that have to be refused.** In Python, nine changed inputs: a product left out, a factor 1/2 replaced by 1, a
   wrong weight, and so on. The tenth control, N06, changes nothing: it confirms that K_3 and K_4 are singular over F_2.
   In Lean, ten changes (lean_mutants.json): bounds made better by one, characteristic 2, a changed sign and a changed
   coefficient. Eight of them are pairs of texts that differ only in a bound, in n or in the field, and Lean has to
   accept the right one. So there are 9 + 10 = 19 refused changes and one confirmed singularity. Of the ten changes in
   Lean nine make a statement false; the exception is M07, where the statement is true and only its proof needs the
   hypothesis.

### The statements in Lean

`Pair n` is the type of pairs i < j below n, `choose2 n` is binomial(n, 2), `finSum` is a finite sum, `FPS F` is the type
of power series over F with the product `fpsMul`, and `koszulApply` applies the Koszul flattening of a tensor to a
vector. On natural numbers `/` rounds down, so `(n * n + 1) / 2` is ceil(n^2/2) = floor((n^2 + 1)/2).

```lean
def altBasis (n : Nat) (p : Pair n) (coord : Fin n × Fin n) : F :=
  if coord.1 = p.i ∧ coord.2 = p.j then 1
  else if coord.1 = p.j ∧ coord.2 = p.i then -(1 : F)
  else 0

def wedgeTensor (n : Nat) (i j : Fin n) (p : Pair n) : F :=
  altBasis n p (i, j)

def HasTensorRank (n : Nat) (T : Fin n → Fin n → Pair n → F) (r : Nat) : Prop :=
  ∃ (a b : Fin r → Fin n → F) (c : Fin r → Pair n → F),
    ∀ (i j : Fin n) (p : Pair n),
      T i j p = finSum r (fun k => a k i * b k j * c k p)

def fpsTensorEval (n r : Nat) (a b : Fin r → Fin n → FPS F) (c : Fin r → Pair n → FPS F)
    (i j : Fin n) (p : Pair n) : FPS F :=
  fun d => finSum r (fun k => fpsMul (fpsMul (a k i) (b k j)) (c k p) d)

def HasBorderRank (n : Nat) (T : Fin n → Fin n → Pair n → F) (r : Nat) : Prop :=
  ∃ (D : Nat) (a b : Fin r → Fin n → FPS F) (c : Fin r → Pair n → FPS F),
    (∀ i j p d, d < D → fpsTensorEval n r a b c i j p d = 0) ∧
    (∀ i j p, fpsTensorEval n r a b c i j p D = T i j p)

theorem wedge_exact_rank_all_fields (n : Nat) (hn : 2 ≤ n) :
    HasTensorRank n (wedgeTensor (F := F) n) (choose2 n + n - 1) ∧
    ∀ r : Nat, HasTensorRank n (wedgeTensor (F := F) n) r → choose2 n + n - 1 ≤ r

theorem wedge_complete_rank_and_border_rank {F : Type} [Field F] (h2 : Field.CharNeTwo F)
    (n : Nat) (hn : 2 ≤ n) :
    HasTensorRank n (wedgeTensor (F := F) n) (choose2 n + n - 1) ∧
    (∀ r : Nat, HasTensorRank n (wedgeTensor (F := F) n) r → choose2 n + n - 1 ≤ r) ∧
    HasBorderRank n (wedgeTensor (F := F) n) ((n * n + 1) / 2) ∧
    (∀ r : Nat, HasBorderRank n (wedgeTensor (F := F) n) r → (n * n + 1) / 2 ≤ r) ∧
    (choose2 n + n - 1) - (n * n + 1) / 2 = n / 2 - 1 ∧
    (4 ≤ n → (n * n + 1) / 2 < choose2 n + n - 1)

theorem koszul_wedge_char2_kernel_iff {F : Type} [Field F] (h2 : Field.CharEqTwo F) (n : Nat)
    (v : Fin n × Pair n → F) :
    (∀ w q, koszulApply n (wedgeTensor (F := F) n) v (w, q) = 0) ↔
    (∀ w q, (w = q.i ∨ w = q.j) → v (w, q) = 0) ∧
    (∀ (x y z : Fin n) (hxy : x.val < y.val) (hyz : y.val < z.val),
      v (x, ⟨y, z, hyz⟩) = v (y, ⟨x, z, Nat.lt_trans hxy hyz⟩) ∧
      v (y, ⟨x, z, Nat.lt_trans hxy hyz⟩) = v (z, ⟨x, y, hxy⟩))
```

### What Lean does not say

* Border rank is meant over power series in t with coefficients in F. That it agrees over C with the definition by
  limits (Zariski closure) is a standard fact and is not proved here. Cactus and smoothable rank are not treated.
* Theorem 2b describes the kernel by conditions on the coordinates. Its dimension and the rank of K_n are read off from
  them by counting; there is no Lean statement about a dimension. checks.py computes the ranks for n = 2 to 8.
* The degeneration in Lean has degree D = 2 floor(n/2). The degree 2 floor(n/2) - 1 is enough, since every exponent in
  the last factor is positive. This remark is checked for n = 2 to 14 in checks.py and is not in Lean.
* `Field` is a class of this package for commutative fields, with 1/0 = 0 as usual in Lean, on a type in `Type`.

## Running the checks

Python 3.12 or later is enough for the first two commands.

    python3 -I -B verify_all.py
    python3 -I -B checks.py
    python3 -I -B verify.py --with-lean
    python3 -I -B verify.py --with-lean --toolchain /path/to/lean-4.37.0-linux

* verify_all.py takes a few seconds. It checks all digests, runs checks.py and compares its output with
  expected_output.json, reads the Lean sources, the receipt and the lists of changes, compares the statements above
  with the sources, and requires 22 changed copies to be refused.
* verify.py --with-lean also builds the Lean package without a warning, compares the axioms of all 169 public theorems
  with the receipt, and runs `lake env leanchecker -v --fresh Audit`, which checks every declaration again, including
  Init. Then leanchecker has to refuse a false theorem that was added with the kernel switched off, and a damaged
  compiled file, and the ten changes of lean_mutants.json are tried. It needs Lean 4.37.0, up to 2.5 GB of memory and
  2 to 4 minutes on an idle machine. Lean can come from elan, if leanprover/lean4:v4.37.0 is installed, or from an unpacked
  release.
* Both runners write nothing here and work on a read-only copy. To build by hand, copy lean/ and run `lake build`.

## Lean runs

| Run | Files | Processor | build | leanchecker --fresh Audit | changes refused |
| --- | --- | --- | ---: | ---: | --- |
| reference, x86_64 | before the comment edits | AMD EPYC 7B12 | 28.2 s | 80.8 s | 10/10, see below |
| reference, aarch64 | before the comment edits | Arm Cortex-A78/A55 | 45.8 s | 92.1 s | 10/10, see below |
| local, x86_64 | 35-edit intermediate lean/ (81634cf8...) | Intel Xeon E5-1650 v4 | passed | passed | 10/10 |

Times are single runs on different machines; the local run shared its machine with other work. The two reference runs
gave the same digest of theorems, axioms and checks, 837d268817ec87db... They were made before 37 comment lines in
three files were edited (naming earlier work in the theorem labels, writing out floor, and rewriting two working notes
as plain remarks) and `#print axioms WedgeRank.finSum_zero` was added to `Audit.lean` (182 -> 183 lines); both are
recorded in source_edits.json, and verify_all.py undoes them to obtain the archive of the reference runs byte for byte.
On x86_64 only, lean4export and the Rust type checker nanoda were run on the 35-edit intermediate snapshot (81634cf8...,
differing from the final 9e0357db... lean/ tree only by 2 comment lines in KoszulBorderLB.lean and the added
`#print axioms` line in Audit.lean): the declarations written by lean4export, Init included, were byte for byte the
same before and after those comment edits, and nanoda (x86_64-only) found 0 type errors in the 63,316 declarations of
this export.

In the reference runs three of the ten changes, M04, M05 and M07, were refused for a reason that has nothing to do with
characteristic 2: Lean found no decision procedure for the hypothesis, which it would not have found over F_3 either.
lean_mutants.json has new texts for them. They pass over F_3, and over F_2 Lean proves that the hypothesis is false.

The complete check of exactly this folder, `verify.py --with-lean` (all 169/169 public theorems in `Audit.lean`), passed on x86_64 (AMD EPYC 7B12, leanchecker --fresh 84.7 s, total 129.5 s) and aarch64 (Arm Cortex-A720/X4, leanchecker --fresh 65.1 s, total 120.4 s), with the same digest, caa6dd4a27974fe6... Only this README, the wording notes in source_edits.json and lean_verification_receipt.json, the summary banner of verify_all.py, and SHA256SUMS are newer (`lean/` is unchanged at 9e0357db...).

## Contribution

* **Formalization.** Theorem 1 was proved by Liu (2026, Theorem 6.1) and Arab (2026, Theorem 2), after Ye and Lim
  (2018), Krishna and Makam (2021, for n = 3) and the algorithm in Fawzi et al. (2022). New here is the proof in Lean.
* **Rediscovery + Extension + Formalization.** Theorem 2a is due to Wu (2024, Corollary 1) over C, recovered for n >= 3
  by Gondi (2025, Remark 6.1.2), with n = 3 over every field of characteristic not 2 proved by Derksen and Makam (2019,
  Lemma 1.11); furthermore, M. Drake Stapleton (15 December 2026, doi:10.5281/zenodo.25219672, Concept 25219671, Theorem 1)
  computed the exact integral Smith normal form of the signed-Hodge Landsberg-Ottaviani Koszul flattening of det_n at all
  splits (r, s) with r + s = n - 1, which at (r, s) = (1, n - 2) (isomorphic via Hodge duality to wedge_n) already yields
  both full rank in characteristic not 2 (Theorem 2a) and characteristic-2 nullity C(n, 3) / rank n*C(n, 2) - C(n, 3)
  (Theorem 2b's counting corollary, extending Derksen and Makam Lemma 1.11 and Krishna and Makam Section 3.1 at n = 3).
  Here Theorems 2a and 2b add the explicit integer left inverse C_n K_n = 2 I_N, a formal F[[t]] DVR right-kernel proof
  over arbitrary finite fields, the explicit coordinatewise characterization and triple-indicator basis of ker K_n in
  characteristic 2, and the pure-Init Lean 4.37.0 formalization (Stapleton reports Lean 4 not run). For Theorem 3, n = 2
  is elementary; n = 3 is in Derksen and Makam (2019, Lemma 1.11 and Corollary 1.12); and n = 4, 5 are in Wu over C
  (Propositions 5 and 6, Corollary 2, with a curve of Conner for n = 4 and earlier results of Strassen and of Conner,
  Gesmundo, Landsberg and Ventura). Here all cases hold for every field of characteristic not 2 with denominators dividing 2.
* **Original Discovery.** Theorem 3 for n >= 6 (closing the open intervals in the table via a closed-form Z[1/2][t]
  half-split degeneration) and Theorem 4 (exact linear gap floor(n/2) - 1). No counterpart was found in a search updated
  29 December 2026 in arXiv, Crossref, OpenAlex, Zenodo, Hexagon and GitHub. MathSciNet, zbMATH, closed archives and
  private repositories were not searched exhaustively. No claim of priority is made.
* **Independent Verification.** Two instruction sets, two type checkers, exact checks in Python that were written from the
  definitions, and changes that have to be refused.
* **Compounding leverage.** `hasBorderRank_of_weighted` reduces a border rank bound with monomial curves to finitely many
  scalar identities, over any field, and `fps_exists_nonzero_kernel` turns an injective flattening into a lower bound
  without representation theory. Both can be used for other tensors.

## Files

| Path | Content |
| --- | --- |
| verify_all.py, verify.py | the two runners |
| checks.py, expected_output.json | the exact checks and tables, and their recorded output |
| lean/WedgeRank/Field.lean | fields, finite sums, pairs, the example fields F_2 and Q (100 public theorems) |
| lean/WedgeRank/LinAlg.lean | linear algebra over any field, congruence (11) |
| lean/WedgeRank/ExactRank.lean | Theorem 1 (9) |
| lean/WedgeRank/KoszulBorderLB.lean | power series, border rank, K_n and C_n, Theorem 2a (33) |
| lean/WedgeRank/ExactBorderUB.lean | the products of the upper bound, Theorems 3 and 4 (12) |
| lean/WedgeRank.lean | F_3, Theorem 2b, all results together (4) |
| lean/Audit.lean | `#print axioms` for all 169 public theorems |
| lean_verification_receipt.json | the Lean runs, the axioms of every theorem, the digests of the sources |
| lean_mutants.json | the ten changes, and why each change is refused |
| source_edits.json | the 37 comment lines edited and the Audit.lean addition after the reference runs |
| SHA256SUMS | SHA-256 of every other file |
| LICENSE | Apache License 2.0 |

## References

* D. Wu, Border rank bounds for GL(V)-invariant tensors arising from matrices of constant rank, 2024, arXiv:2405.05895v1.
* S. V. Gondi, Border rank lower bounds for families of GL(V)-invariant tensors, 2025, arXiv:2508.17845v2.
* Y. Liu, The tensor rank of the permanent, 2026, hexagon:2611.01113v1.
* M. Arab, Bilinear Rank of Vector Clifford Products over Rings and Fields, Zenodo, 2026, doi:10.5281/zenodo.24876544.
* K. Ye, L.-H. Lim, Fast Structured Matrix Computations: Tensor Rank and Cohn-Umans Method, Found. Comput. Math. 18
  (2018), 45-95, doi:10.1007/s10208-016-9332-x.
* S. Krishna, V. Makam, On the tensor rank of the 3 x 3 permanent and determinant, Electron. J. Linear Algebra 37 (2021),
  425-433, doi:10.13001/ela.2021.5107.
* H. Derksen, V. Makam, Explicit tensors of border rank at least 2d - 2 in K^d ⊗ K^d ⊗ K^d in arbitrary characteristic,
  Linear and Multilinear Algebra 67 (2019), 2104-2116, doi:10.1080/03081087.2018.1484419 (arXiv:1709.06131v1).
* A. Fawzi et al., Discovering faster matrix multiplication algorithms with reinforcement learning, Nature 610 (2022),
  47-53, doi:10.1038/s41586-022-05172-4.
* A. R. Pullagurla, Over every field of characteristic two, the weighted symmetric rank of an order-three symmetric tensor
  can exceed its rank by any amount, Zenodo, 2026, doi:10.5281/zenodo.25594955.
* V. Strassen, Rank and optimal computation of generic tensors, Linear Algebra Appl. 52-53 (1983), 645-685,
  doi:10.1016/0024-3795(83)80041-X.
* A. Conner, F. Gesmundo, J. M. Landsberg, E. Ventura, Rank and border rank of Kronecker powers of tensors and Strassen's
  laser method, Comput. Complexity 31 (2022), 1, doi:10.1007/s00037-021-00217-y.
* L. de Moura, S. Ullrich, The Lean 4 Theorem Prover and Programming Language, CADE-28, 2021, 625-635,
  doi:10.1007/978-3-030-79876-5_37.
* nanoda_lib, a type checker for Lean 4, https://github.com/ammkrn/nanoda_lib.
