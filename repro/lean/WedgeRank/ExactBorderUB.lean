import WedgeRank.KoszulBorderLB

/-!
# Exact All-`n` Algebraic Border Rank of the Canonical Exterior Product `wedge_n`

We construct an explicit, closed-form, linear-degree (`D = 2 * (n / 2)`) algebraic border-rank
degeneration of rank `r = ⌈n² / 2⌉ = ⌊(n² + 1) / 2⌋` for the canonical exterior product
`wedge_n : F^n × F^n → Λ²(F^n)` for **every** `n ≥ 2` and **every** field `F` with
`char F ≠ 2` (using only denominators dividing `2`, i.e., defined over `ℤ[1/2][t]`).

Combining this upper bound with Theorem 2 (`koszul_border_lb_all_n`) and Theorem 1
(`wedge_exact_rank_all_fields`) establishes, for every `n ≥ 2` and every field `F` with
`char F ≠ 2`:

1. **Exact All-`n` Border Rank (Theorem 3):**
   `R_bar_F(wedge_n) = ⌈n² / 2⌉ = ⌊(n² + 1) / 2⌋`.
2. **Exact All-`n` Rank vs. Border-Rank Separation (Corollary):**
   `R_F(wedge_n) - R_bar_F(wedge_n) = ⌊n / 2⌋ - 1` (strict separation `R > R_bar` for every
   `n ≥ 4`, growing linearly as `Θ(n)`).

The construction partitions `{0, …, n - 1}` into `A = {0, …, a - 1}` (`a = (n + 1) / 2`) of
weight `0` and `B = {a, …, n - 1}` (`b = n / 2`) of linear weights `wt(a + k) = k + 1`:
* `a * (b + 1)` vertex curves `T_{i,0}, T_{i,1+k}` (`0 ≤ i < a`, `0 ≤ k < b`) with a single
  diagonal shift `s_i = t^{i+1} w_i` for `1 ≤ i < b` (`s_0 = 0`, `s_b = 0`), where `T_{i,1+k}`
  is shifted by `s_i` iff `k ≥ i` (and unshifted for `k < i`);
* `2 * choose2 b` matched pair curves `U^+_{r,s}, U^-_{r,s}` (`0 ≤ r < s < b`), whose
  difference gives `e_r ∧ e_s` at `t^0` and whose sum cancels `e_r², e_s²`, all cross terms
  `e_r ⊗ w, w ⊗ e_r, e_s ⊗ w, w ⊗ e_s`, and the lower-order `w_r ⊗ w_r` term **identically**,
  yielding `w_r ∧ w_s - t^{s - r} (w_s ⊗ w_s)` at leading degree `wt(a+r) + wt(a+s)`;
* `(a - b) * b` unmatched `A`-pair curves `U_{i, b} = (e_i + e_b) ⊗ (e_i - e_b)` when `n` is odd.

Every factor `a_α(t)_x`, `b_α(t)_y`, `c_α(t)_p` is a single monomial in `t`, collapsing all
power-series verification to a clean weighted-tensor lemma.
-/

namespace WedgeRank

namespace ExactBorderUB

variable {F : Type} [Field F]

/-! ## Section 1: Monomial Power-Series Reduction (`WeightedTensor`) -/

/-- Single-monomial formal power series `c · t^m`. -/
def fpsMono (m : Nat) (c : F) : FPS F :=
  fun d => if d = m then c else 0

theorem fpsMul_mono_mono (m1 m2 : Nat) (c1 c2 : F) (d : Nat) :
    fpsMul (fpsMono m1 c1) (fpsMono m2 c2) d = if d = m1 + m2 then c1 * c2 else 0 := by
  unfold fpsMul fpsMono
  by_cases hd : d = m1 + m2
  · subst hd
    rw [finSum_congr (g := fun k : Fin (m1 + m2 + 1) =>
      if k = ⟨m1, by omega⟩ then c1 * c2 else 0)]
    · rw [finSum_ite_eq]; simp only [↓reduceIte]
    · intro k
      by_cases hk : k = ⟨m1, by omega⟩
      · subst hk
        have hsub : m1 + m2 - m1 = m2 := by omega
        simp only [↓reduceIte, hsub]
      · have hne : k.val ≠ m1 := fun h => hk (Fin.ext h)
        simp only [hk, hne, ↓reduceIte, Field.zero_mul]
  · rw [finSum_congr (g := fun _ : Fin (d + 1) => (0 : F))]
    · rw [finSum_const_zero]; simp only [hd, ↓reduceIte]
    · intro k
      by_cases hk : k.val = m1
      · have hne2 : d - m1 ≠ m2 := by have := k.isLt; omega
        simp only [hk, hne2, ↓reduceIte, Field.mul_zero]
      · simp only [hk, ↓reduceIte, Field.zero_mul]

/-- If every curve factor has pure monomial weight `wt(x)`, `wt(y)`, `D - sliceDeg(p)`, then
a scalar weighted decomposition directly yields `HasBorderRank n T r`. -/
theorem hasBorderRank_of_weighted
    (n r D : Nat) (wt : Fin n → Nat)
    (hD : ∀ p : Pair n, wt p.i + wt p.j ≤ D)
    (T : Fin n → Fin n → Pair n → F)
    (hT_wt : ∀ x y p, T x y p ≠ 0 → wt x + wt y = wt p.i + wt p.j)
    (A B : Fin r → Fin n → F) (C : Fin r → Pair n → F)
    (hlow : ∀ x y p, wt x + wt y < wt p.i + wt p.j →
      finSum r (fun k => A k x * B k y * C k p) = 0)
    (hlead : ∀ x y p, wt x + wt y = wt p.i + wt p.j →
      finSum r (fun k => A k x * B k y * C k p) = T x y p) :
    HasBorderRank n T r := by
  let a : Fin r → Fin n → FPS F := fun k x => fpsMono (wt x) (A k x)
  let b : Fin r → Fin n → FPS F := fun k y => fpsMono (wt y) (B k y)
  let c : Fin r → Pair n → FPS F := fun k p => fpsMono (D - (wt p.i + wt p.j)) (C k p)
  have heval : ∀ x y p d,
      fpsTensorEval n r a b c x y p d =
      if d = wt x + wt y + (D - (wt p.i + wt p.j)) then
        finSum r (fun k => A k x * B k y * C k p)
      else 0 := by
    intro x y p d
    unfold fpsTensorEval
    have hterm : ∀ k : Fin r,
        fpsMul (fpsMul (a k x) (b k y)) (c k p) d =
        if d = wt x + wt y + (D - (wt p.i + wt p.j)) then A k x * B k y * C k p else 0 := by
      intro k
      dsimp only [a, b, c]
      have h1 : fpsMul (fpsMono (wt x) (A k x)) (fpsMono (wt y) (B k y)) =
                fpsMono (wt x + wt y) (A k x * B k y) :=
        funext fun t => fpsMul_mono_mono (wt x) (wt y) (A k x) (B k y) t
      rw [h1, fpsMul_mono_mono]
    rw [finSum_congr hterm]
    by_cases hd : d = wt x + wt y + (D - (wt p.i + wt p.j))
    · simp only [hd, ↓reduceIte]
    · rw [finSum_congr (g := fun _ => (0 : F))]
      · rw [finSum_const_zero]
        split
        · next h => exact absurd h hd
        · rfl
      · intro k; split
        · next h => exact absurd h hd
        · rfl
  refine ⟨D, a, b, c, ?_, ?_⟩
  · intro x y p d hd
    rw [heval]
    split
    · next heq =>
      have hle := hD p
      exact hlow x y p (by omega)
    · rfl
  · intro x y p
    rw [heval]
    have hle := hD p
    by_cases hwt : wt x + wt y = wt p.i + wt p.j
    · split
      · exact hlead x y p hwt
      · next hne => exfalso; exact hne (by omega)
    · split
      · next heq => exfalso; exact hwt (by omega)
      · apply Classical.byContradiction
        intro hne
        exact hwt (hT_wt x y p (Ne.symm hne))

/-! ## Section 2: Half-Split Weights, Rank Count & `char F ≠ 2` Arithmetic -/

/-- `half = (1 + 1)⁻¹` in any field with `char F ≠ 2`. -/
def half (F : Type) [Field F] : F := Field.inv (Field.ofNat (F := F) 2)

private theorem two_mul_half (h2 : Field.CharNeTwo F) :
    Field.ofNat (F := F) 2 * half F = 1 :=
  Field.mul_inv_cancel (Field.ofNat 2) h2

private theorem half_mul_two (h2 : Field.CharNeTwo F) :
    half F * Field.ofNat (F := F) 2 = 1 :=
  Field.inv_mul_cancel h2

private theorem half_add_half (h2 : Field.CharNeTwo F) :
    half F + half F = 1 := by
  rw [← Field.two_mul_eq_add, two_mul_half h2]

/-- Convenience scalar `2 = 1 + 1` in `F`. -/
private def two (F : Type) [Field F] : F := (1 : F) + 1

private theorem two_eq_ofNat2 : two F = Field.ofNat (F := F) 2 :=
  Field.ofNat_two.symm

private theorem half_mul_two' (h2 : Field.CharNeTwo F) : half F * two F = 1 := by
  rw [two_eq_ofNat2]; exact half_mul_two h2

private theorem two_mul_half' (h2 : Field.CharNeTwo F) : two F * half F = 1 := by
  rw [two_eq_ofNat2]; exact two_mul_half h2

/-- Indicator `δ(x, m) = if x.val = m then 1 else 0`. -/
private def dlt {n : Nat} (x : Fin n) (m : Nat) : F :=
  if x.val = m then 1 else 0

private theorem dlt_eq_one {n : Nat} {x : Fin n} {m : Nat} (h : x.val = m) :
    dlt (F := F) x m = 1 := by
  unfold dlt; simp only [h, ↓reduceIte]

private theorem dlt_eq_zero {n : Nat} {x : Fin n} {m : Nat} (h : x.val ≠ m) :
    dlt (F := F) x m = 0 := by
  unfold dlt; simp only [h, ↓reduceIte]

private theorem dlt_mul_self {n : Nat} (x : Fin n) (m : Nat) :
    dlt (F := F) x m * dlt (F := F) x m = dlt (F := F) x m := by
  unfold dlt; by_cases h : x.val = m <;> simp only [h, ↓reduceIte, Field.one_mul, Field.zero_mul]

private theorem dlt_mul_ne {n : Nat} (x : Fin n) {m1 m2 : Nat} (hne : m1 ≠ m2) :
    dlt (F := F) x m1 * dlt (F := F) x m2 = 0 := by
  unfold dlt
  by_cases h1 : x.val = m1
  · simp only [h1, hne, ↓reduceIte, Field.mul_zero]
  · simp only [h1, ↓reduceIte, Field.zero_mul]

/-- Half-split block sizes `a = ⌈n / 2⌉` and `b = ⌊n / 2⌋`. -/
def blockA (n : Nat) : Nat := (n + 1) / 2
def blockB (n : Nat) : Nat := n / 2

theorem blockA_add_blockB (n : Nat) : blockA n + blockB n = n := by
  unfold blockA blockB; omega

/-- Exact curve count identity:
`a * (b + 1) + choose2 b + choose2 b + (a - b) * b = (n * n + 1) / 2`. -/
theorem border_curve_count (n : Nat) :
    blockA n * (blockB n + 1) + choose2 (blockB n) + choose2 (blockB n) +
      (blockA n - blockB n) * blockB n = (n * n + 1) / 2 := by
  unfold blockA blockB
  let b := n / 2
  have hb : b = n / 2 := rfl
  rw [← hb]
  have h2c : choose2 b + choose2 b = b * (b - 1) := by
    have h := two_mul_choose2 b
    omega
  have hparity : n = 2 * b ∨ n = 2 * b + 1 := by omega
  rcases hparity with hn | hn
  · have ha : (n + 1) / 2 = b := by omega
    rw [ha, Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.add_assoc, h2c]
    have hmul : b * (b + 1) + b * (b - 1) = 2 * (b * b) := by
      cases b with
      | zero => simp
      | succ k =>
        have : (k + 1) * (k + 1 + 1) + (k + 1) * k = 2 * ((k + 1) * (k + 1)) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
          omega
        simpa [Nat.add_sub_cancel] using this
    rw [hmul, hn]
    have hsq : (2 * b) * (2 * b) = 4 * (b * b) := by
      calc (2 * b) * (2 * b) = 2 * (b * (2 * b)) := Nat.mul_assoc 2 b (2 * b)
        _ = 2 * ((2 * b) * b) := by rw [Nat.mul_comm b (2 * b)]
        _ = 2 * (2 * (b * b)) := by rw [Nat.mul_assoc 2 b b]
        _ = 4 * (b * b) := by rw [← Nat.mul_assoc]
    rw [hsq]; omega
  · have ha : (n + 1) / 2 = b + 1 := by omega
    have hsub : b + 1 - b = 1 := by omega
    rw [ha, hsub, Nat.one_mul]
    rw [Nat.add_assoc ((b + 1) * (b + 1)) (choose2 b) (choose2 b), h2c]
    have hmul : (b + 1) * (b + 1) + (b * (b - 1) + b) = 2 * (b * b) + 2 * b + 1 := by
      have hbb : b * (b - 1) + b = b * b := by
        cases b with
        | zero => simp
        | succ k =>
          have : (k + 1) * k + (k + 1) = (k + 1) * (k + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
          simpa [Nat.add_sub_cancel] using this
      rw [hbb, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    have hlhs : (b + 1) * (b + 1) + b * (b - 1) + b = (b + 1) * (b + 1) + (b * (b - 1) + b) := by omega
    rw [hlhs, hmul, hn]
    have hsq : (2 * b + 1) * (2 * b + 1) = 4 * (b * b) + 4 * b + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have h4 : (2 * b) * (2 * b) = 4 * (b * b) := by
        calc (2 * b) * (2 * b) = 2 * (b * (2 * b)) := Nat.mul_assoc 2 b (2 * b)
          _ = 2 * ((2 * b) * b) := by rw [Nat.mul_comm b (2 * b)]
          _ = 2 * (2 * (b * b)) := by rw [Nat.mul_assoc 2 b b]
          _ = 4 * (b * b) := by rw [← Nat.mul_assoc]
      omega
    rw [hsq]; omega

/-- Linear weight function: `wt(x) = 0` for `x ∈ A` (`x < a`), `wt(a + k) = k + 1` for `x ∈ B`. -/
def halfWt (n : Nat) (x : Fin n) : Nat :=
  if x.val < blockA n then 0 else x.val - blockA n + 1

theorem halfWt_le_blockB (n : Nat) (x : Fin n) : halfWt n x ≤ blockB n := by
  unfold halfWt blockA blockB
  have := x.isLt
  by_cases h : x.val < (n + 1) / 2 <;> simp only [h, ↓reduceIte] <;> omega

theorem halfWt_pair_le (n : Nat) (p : Pair n) :
    halfWt n p.i + halfWt n p.j ≤ 2 * blockB n := by
  have hi := halfWt_le_blockB n p.i
  have hj := halfWt_le_blockB n p.j
  omega

theorem wedgeTensor_wt_eq (n : Nat) (x y : Fin n) (p : Pair n)
    (hne : wedgeTensor (F := F) n x y p ≠ 0) :
    halfWt n x + halfWt n y = halfWt n p.i + halfWt n p.j := by
  unfold wedgeTensor altBasis at hne
  by_cases h1 : x = p.i ∧ y = p.j
  · rw [h1.1, h1.2]
  · by_cases h2 : x = p.j ∧ y = p.i
    · rw [h2.1, h2.2, Nat.add_comm]
    · simp only [h1, h2, ↓reduceIte] at hne
      exact absurd rfl hne

/-! ## Section 3: The Four Explicit Curve Families (Scalar Factors `A, B, C`) -/

section Construction

/-! ### Family 1: `a * (b + 1)` Vertex Curves `T_{i, t}` (`0 ≤ i < a`, `0 ≤ t ≤ b`) -/

/-- Left factor of vertex curve `T_{i, t}`:
* `t = 0`: `e_i + (if 1 ≤ i < b then w_i else 0)`
* `t = 1 + k`: `e_i + (if 1 ≤ i < b ∧ i ≤ k then w_i else 0) + w_k`. -/
def vA (n : Nat) (i : Nat) (t : Nat) (x : Fin n) : F :=
  let a := blockA n
  let b := blockB n
  if t = 0 then
    dlt x i + (if 1 ≤ i ∧ i < b then dlt x (a + i) else 0)
  else
    let k := t - 1
    dlt x i + (if 1 ≤ i ∧ i < b ∧ i ≤ k then dlt x (a + i) else 0) + dlt x (a + k)

/-- Right factor of vertex curve `T_{i, t}`:
* `t = 0`: `e_i + (if 1 ≤ i < b then w_i else 0)`
* `t = 1 + k`: `e_i + (if 1 ≤ i < b ∧ i ≤ k then w_i else 0) - w_k`. -/
def vB (n : Nat) (i : Nat) (t : Nat) (y : Fin n) : F :=
  let a := blockA n
  let b := blockB n
  if t = 0 then
    dlt y i + (if 1 ≤ i ∧ i < b then dlt y (a + i) else 0)
  else
    let k := t - 1
    dlt y i + (if 1 ≤ i ∧ i < b ∧ i ≤ k then dlt y (a + i) else 0) - dlt y (a + k)

/-- Output coefficient of vertex curve `T_{i, t}` on slice `p : Pair n`. -/
def vC (n : Nat) (i : Nat) (t : Nat) (p : Pair n) : F :=
  let a := blockA n
  let b := blockB n
  if p.i.val < a ∧ p.j.val < a then
    -- Unmatched odd-`n` A-pair `(p.i, b)` where `b = a - 1`: `T_{p.i, 0} - T_{b, 0} - U_{p.i, b}`.
    if p.j.val = b ∧ t = 0 then
      (if i = p.i.val then 1 else 0) - (if i = b then 1 else 0)
    else 0
  else if p.i.val < a ∧ a ≤ p.j.val then
    -- Cross slice `(e_{p.i} ∧ w_k)` where `k = p.j - a`: `T_{p.i, 0} - T_{p.i, 1 + k}`.
    let k := p.j.val - a
    if i = p.i.val then
      (if t = 0 then 1 else 0) - (if t = k + 1 then 1 else 0)
    else 0
  else
    -- B-slice `(w_r ∧ w_s)` where `r = p.i - a < s = p.j - a`:
    -- `+2 (T_{r, 0} + T_{r, 1 + r}) - 2 (T_{s, 0} + T_{s, 1 + r})`.
    let r := p.i.val - a
    let s := p.j.val - a
    if t = 0 ∨ t = r + 1 then
      (if i = r then two F else 0) - (if i = s then two F else 0)
    else 0

/-! ### Families 2 & 3: `2 * choose2 b` Matched Pair Curves `U^+_{r,s}` and `U^-_{r,s}` (`0 ≤ r < s < b`) -/

-- For a B-pair `q = (r, s) : Pair (blockB n)` (so `0 ≤ r < s < b`):
--   L_r = -(3 if r ≥ 1 else 1) w_r,    R_r = (-1 if r ≥ 1 else +1) w_r
--   L_s = -w_s - w_r,                   R_s = -w_s + w_r
--   A^+ = e_r + e_s + (1/2)(-L_r - L_s) = e_r + e_s + (2 if r ≥ 1 else 1) w_r + (1/2) w_s
--   B^+ = -e_r + e_s + (1/2)(R_r - R_s) = -e_r + e_s + (-1 if r ≥ 1 else 0) w_r + (1/2) w_s
--   A^- = -e_r + e_s + (1/2)(L_r - L_s) = -e_r + e_s + (-1 if r ≥ 1 else 0) w_r + (1/2) w_s
--   B^- = e_r + e_s + (1/2)(-R_r - R_s) = e_r + e_s + (0 if r ≥ 1 else -1) w_r + (1/2) w_s
-- The definitions below use the simplified vectors on the right. They follow from the values of
-- L_r, R_r, L_s and R_s by direct computation in the two cases:
--   r = 0: L_r = -w_0, R_r = +w_0, L_s = -w_s - w_0, R_s = -w_s + w_0:
--     (-L_r - L_s)/2 = (w_0 + w_s + w_0)/2 = w_0 + (1/2) w_s         ✓
--     ( R_r - R_s)/2 = (w_0 + w_s - w_0)/2 = 0·w_0 + (1/2) w_s       ✓
--     ( L_r - L_s)/2 = (-w_0 + w_s + w_0)/2 = 0·w_0 + (1/2) w_s      ✓
--     (-R_r - R_s)/2 = (-w_0 + w_s - w_0)/2 = -w_0 + (1/2) w_s       ✓
--   r ≥ 1: L_r = -3 w_r, R_r = -w_r, L_s = -w_s - w_r, R_s = -w_s + w_r:
--     (-L_r - L_s)/2 = (3 w_r + w_s + w_r)/2 = 2 w_r + (1/2) w_s     ✓
--     ( R_r - R_s)/2 = (-w_r + w_s - w_r)/2 = -w_r + (1/2) w_s       ✓
--     ( L_r - L_s)/2 = (-3 w_r + w_s + w_r)/2 = -w_r + (1/2) w_s     ✓
--     (-R_r - R_s)/2 = (w_r + w_s - w_r)/2 = 0·w_r + (1/2) w_s       ✓

/-- Left factor of `U^+_{r, s}` (`0 ≤ r < s < b`). -/
def pPlusA (n : Nat) (q : Pair (blockB n)) (x : Fin n) : F :=
  let a := blockA n
  let r := q.i.val
  let s := q.j.val
  dlt x r + dlt x s + (if 1 ≤ r then two F else 1) * dlt x (a + r) + half F * dlt x (a + s)

/-- Right factor of `U^+_{r, s}` (`0 ≤ r < s < b`). -/
def pPlusB (n : Nat) (q : Pair (blockB n)) (y : Fin n) : F :=
  let a := blockA n
  let r := q.i.val
  let s := q.j.val
  (-dlt y r) + dlt y s + (if 1 ≤ r then -(1 : F) else 0) * dlt y (a + r) + half F * dlt y (a + s)

/-- Output coefficient of `U^+_{r, s}` on slice `p : Pair n`. -/
def pPlusC (n : Nat) (q : Pair (blockB n)) (p : Pair n) : F :=
  let a := blockA n
  let r := q.i.val
  let s := q.j.val
  if p.i.val = r ∧ p.j.val = s then half F
  else if p.i.val = a + r ∧ p.j.val = a + s then two F
  else 0

/-- Left factor of `U^-_{r, s}` (`0 ≤ r < s < b`). -/
def pMinusA (n : Nat) (q : Pair (blockB n)) (x : Fin n) : F :=
  let a := blockA n
  let r := q.i.val
  let s := q.j.val
  (-dlt x r) + dlt x s + (if 1 ≤ r then -(1 : F) else 0) * dlt x (a + r) + half F * dlt x (a + s)

/-- Right factor of `U^-_{r, s}` (`0 ≤ r < s < b`). -/
def pMinusB (n : Nat) (q : Pair (blockB n)) (y : Fin n) : F :=
  let a := blockA n
  let r := q.i.val
  let s := q.j.val
  dlt y r + dlt y s + (if 1 ≤ r then (0 : F) else -(1 : F)) * dlt y (a + r) + half F * dlt y (a + s)

/-- Output coefficient of `U^-_{r, s}` on slice `p : Pair n`. -/
def pMinusC (n : Nat) (q : Pair (blockB n)) (p : Pair n) : F :=
  let a := blockA n
  let r := q.i.val
  let s := q.j.val
  if p.i.val = r ∧ p.j.val = s then -(half F)
  else if p.i.val = a + r ∧ p.j.val = a + s then two F
  else 0

/-! ### Family 4: `(a - b) * b` Unmatched Odd-`n` `A`-Pair Curves `U_{i, b}` (`0 ≤ i < b`) -/

def uOddA (n : Nat) (i : Nat) (x : Fin n) : F := dlt x i + dlt x (blockB n)
def uOddB (n : Nat) (i : Nat) (y : Fin n) : F := dlt y i - dlt y (blockB n)
def uOddC (n : Nat) (i : Nat) (p : Pair n) : F :=
  if p.i.val = i ∧ p.j.val = blockB n then -(1 : F) else 0

/-! ## Section 4: Algebraic Identities for Every Slice Type -/

private theorem my_if_pos {α : Type} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by simp only [h, ↓reduceIte]

private theorem my_if_neg {α : Type} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp only [h, ↓reduceIte]

private theorem sub_prod_alg (u v wx wy : F) :
    u * v - (u + wx) * (v - wy) = u * wy - wx * v + wx * wy := by
  rw [Field.right_distrib, Field.mul_sub, Field.mul_sub]
  rw [Field.sub_eq_add_neg, Field.neg_add, Field.neg_sub, Field.neg_sub]
  rw [Field.sub_eq_add_neg (u * wy), Field.sub_eq_add_neg (wx * wy)]
  rw [← Field.add_assoc (u * v), Field.add_comm (u * v) (u * wy + -(u * v)),
      Field.add_assoc (u * wy), Field.neg_add_cancel, Field.add_zero]
  rw [Field.add_comm (wx * wy)]
  rw [← Field.add_assoc (u * wy) (-(wx * v)) (wx * wy), ← Field.sub_eq_add_neg]

/-- Exact evaluation of `T_{i,0}(x,y) - T_{i,1+k}(x,y)` at any `(x, y)` with `wt(x) + wt(y) ≤ k + 1`. -/
private theorem vertex_cross_eval (n : Nat) (i k : Nat) (hi : i < blockA n) (_hk : k < blockB n)
    (x y : Fin n) (hle : halfWt n x + halfWt n y ≤ k + 1) :
    vA (F := F) n i 0 x * vB (F := F) n i 0 y - vA (F := F) n i (k + 1) x * vB (F := F) n i (k + 1) y =
      if halfWt n x + halfWt n y = k + 1 then
        dlt (F := F) x i * dlt (F := F) y (blockA n + k) - dlt (F := F) x (blockA n + k) * dlt (F := F) y i
      else 0 := by
  unfold vA vB
  have hne0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
  have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
  simp only [↓reduceIte, hne0, hsub]
  have hwt_B : ∀ (z : Fin n) (m : Nat), z.val = blockA n + m → halfWt n z = m + 1 := by
    intro z m hz; unfold halfWt
    have hge : ¬ (z.val < blockA n) := by omega
    simp only [hge, ↓reduceIte]; omega
  have hkk : dlt (F := F) x (blockA n + k) * dlt (F := F) y (blockA n + k) = 0 := by
    by_cases hx : x.val = blockA n + k
    · by_cases hy : y.val = blockA n + k
      · have hwx := hwt_B x k hx; have hwy := hwt_B y k hy; omega
      · rw [dlt_eq_zero hy, Field.mul_zero]
    · rw [dlt_eq_zero hx, Field.zero_mul]
  have htarget_lt : halfWt n x + halfWt n y ≠ k + 1 →
      dlt (F := F) x i * dlt (F := F) y (blockA n + k) - dlt (F := F) x (blockA n + k) * dlt (F := F) y i = 0 := by
    intro hne
    have h1 : dlt (F := F) x i * dlt (F := F) y (blockA n + k) = 0 := by
      by_cases hx : x.val = i
      · by_cases hy : y.val = blockA n + k
        · have hwx : halfWt n x = 0 := by
            unfold halfWt
            have hlt : x.val < blockA n := by omega
            simp only [hlt, ↓reduceIte]
          have hwy := hwt_B y k hy; omega
        · rw [dlt_eq_zero hy, Field.mul_zero]
      · rw [dlt_eq_zero hx, Field.zero_mul]
    have h2 : dlt (F := F) x (blockA n + k) * dlt (F := F) y i = 0 := by
      by_cases hx : x.val = blockA n + k
      · by_cases hy : y.val = i
        · have hwx := hwt_B x k hx
          have hwy : halfWt n y = 0 := by
            unfold halfWt
            have hlt : y.val < blockA n := by omega
            simp only [hlt, ↓reduceIte]
          omega
        · rw [dlt_eq_zero hy, Field.mul_zero]
      · rw [dlt_eq_zero hx, Field.zero_mul]
    rw [h1, h2, Field.sub_self]
  by_cases hsi : 1 ≤ i ∧ i < blockB n
  · by_cases hik : i ≤ k
    · have hboth : 1 ≤ i ∧ i < blockB n ∧ i ≤ k := ⟨hsi.1, hsi.2, hik⟩
      simp only [my_if_pos hsi, my_if_pos hboth]
      rw [sub_prod_alg, hkk, Field.add_zero]
      have h1 : dlt (F := F) x (blockA n + i) * dlt (F := F) y (blockA n + k) = 0 := by
        by_cases hx : x.val = blockA n + i
        · by_cases hy : y.val = blockA n + k
          · have hwx := hwt_B x i hx; have hwy := hwt_B y k hy; omega
          · rw [dlt_eq_zero hy, Field.mul_zero]
        · rw [dlt_eq_zero hx, Field.zero_mul]
      have h2 : dlt (F := F) x (blockA n + k) * dlt (F := F) y (blockA n + i) = 0 := by
        by_cases hx : x.val = blockA n + k
        · by_cases hy : y.val = blockA n + i
          · have hwx := hwt_B x k hx; have hwy := hwt_B y i hy; omega
          · rw [dlt_eq_zero hy, Field.mul_zero]
        · rw [dlt_eq_zero hx, Field.zero_mul]
      rw [Field.right_distrib, Field.left_distrib, h1, h2, Field.add_zero, Field.add_zero]
      by_cases heq : halfWt n x + halfWt n y = k + 1
      · simp only [heq, ↓reduceIte]
      · simp only [heq, ↓reduceIte]; exact htarget_lt heq
    · have hnot : ¬ (1 ≤ i ∧ i < blockB n ∧ i ≤ k) := fun ⟨_, _, h⟩ => hik h
      simp only [my_if_pos hsi, my_if_neg hnot, Field.add_zero]
      have hxi0 : dlt (F := F) x (blockA n + i) = 0 := by
        apply dlt_eq_zero; intro hx; have := hwt_B x i hx; omega
      have hyi0 : dlt (F := F) y (blockA n + i) = 0 := by
        apply dlt_eq_zero; intro hy; have := hwt_B y i hy; omega
      rw [hxi0, hyi0, Field.add_zero, Field.add_zero, sub_prod_alg, hkk, Field.add_zero]
      by_cases heq : halfWt n x + halfWt n y = k + 1
      · simp only [heq, ↓reduceIte]
      · simp only [heq, ↓reduceIte]; exact htarget_lt heq
  · have hnot : ¬ (1 ≤ i ∧ i < blockB n ∧ i ≤ k) := fun ⟨h1, h2, _⟩ => hsi ⟨h1, h2⟩
    simp only [my_if_neg hsi, my_if_neg hnot, Field.add_zero]
    rw [sub_prod_alg, hkk, Field.add_zero]
    by_cases heq : halfWt n x + halfWt n y = k + 1
    · simp only [heq, ↓reduceIte]
    · simp only [heq, ↓reduceIte]; exact htarget_lt heq

/-- Core scalar polynomial identity for the 6-term matched `B`-slice cancellation when `r = 0`:
for ANY 8 field elements `ex0, ey0, exs, eys, wrx, wry, wsx, wsy : F`,
`2 * (Up + Um + T_{0,0} + T_{0,1} - T_{s,0} - T_{s,1}) = wrx * wsy - wsx * wry - wsx * wsy`! -/
private theorem matched_B_alg_r0 (h2 : Field.CharNeTwo F)
    (ex0 ey0 exs eys wrx wry wsx wsy : F) :
    two F * ((ex0 + exs + 1 * wrx + half F * wsx) * (-ey0 + eys + 0 * wry + half F * wsy)) +
    two F * ((-ex0 + exs + 0 * wrx + half F * wsx) * (ey0 + eys + -(1 : F) * wry + half F * wsy)) +
    two F * (ex0 * ey0 + (ex0 + wrx) * (ey0 - wry) -
             ((exs + wsx) * (eys + wsy) + (exs + wrx) * (eys - wry))) =
    wrx * wsy - wsx * wry - wsx * wsy := by
  let h := half F
  have h2h : two F * h = 1 := two_mul_half' h2
  have hhh : h + h = 1 := half_add_half h2
  -- Simplify `1 *`, `0 *`, `-(1) *` first, then factor `two F` out of the entire LHS!
  simp only [Field.one_mul, Field.zero_mul, Field.add_zero, Field.neg_mul]
  rw [← Field.left_distrib, ← Field.left_distrib]
  let P : F := exs + h * wsx
  let Q : F := eys + h * wsy
  have hUp : ex0 + exs + wrx + h * wsx = P + (ex0 + wrx) := by
    dsimp only [P]
    rw [Field.add_assoc exs (h * wsx), Field.add_comm (h * wsx) (ex0 + wrx),
        ← Field.add_assoc exs, ← Field.add_assoc exs, Field.add_comm exs ex0]
  have hUpR : -ey0 + eys + h * wsy = Q + (-ey0) := by
    dsimp only [Q]; rw [Field.add_comm (-ey0) eys, Field.add_assoc, Field.add_comm (-ey0), ← Field.add_assoc]
  have hUm : -ex0 + exs + h * wsx = P + (-ex0) := by
    dsimp only [P]; rw [Field.add_comm (-ex0) exs, Field.add_assoc, Field.add_comm (-ex0), ← Field.add_assoc]
  have hUmR : ey0 + eys + -wry + h * wsy = Q + (ey0 - wry) := by
    dsimp only [Q]
    rw [Field.sub_eq_add_neg ey0 wry]
    rw [Field.add_assoc eys (h * wsy), Field.add_comm (h * wsy) (ey0 + -wry),
        ← Field.add_assoc eys, ← Field.add_assoc eys, Field.add_comm eys ey0]
  rw [hUp, hUpR, hUm, hUmR]
  -- Expand `(P + (ex0 + wrx)) * (Q + -ey0) + (P + -ex0) * (Q + (ey0 - wry)) + (ex0*ey0 + (ex0+wrx)*(ey0-wry))`
  have hstep1 :
      (P + (ex0 + wrx)) * (Q + -ey0) + (P + -ex0) * (Q + (ey0 - wry)) +
        (ex0 * ey0 + (ex0 + wrx) * (ey0 - wry)) =
      two F * (P * Q) - P * wry + wrx * Q - wrx * wry := by
    -- Helper: `(A + B) * (C + D) = A*C + A*D + B*C + B*D`
    have hexp : ∀ a b c d : F, (a + b) * (c + d) = a * c + a * d + b * c + b * d := fun a b c d => by
      rw [Field.right_distrib, Field.left_distrib, Field.left_distrib]
      simp only [Field.add_assoc]
    rw [hexp P (ex0 + wrx) Q (-ey0), hexp P (-ex0) Q (ey0 - wry)]
    -- Group P*Q terms:
    have hPQ : P * Q + P * Q = two F * (P * Q) := by
      unfold two; rw [Field.right_distrib (1 : F) 1 (P * Q), Field.one_mul]
    -- Group P*(...) terms: `P * (-ey0) + P * (ey0 - wry) = -(P * wry)`
    have hP : P * (-ey0) + P * (ey0 - wry) = -(P * wry) := by
      rw [← Field.left_distrib, Field.sub_eq_add_neg, ← Field.add_assoc, Field.neg_add_cancel,
          Field.zero_add, Field.mul_neg]
    -- Group (...)*Q terms: `(ex0 + wrx) * Q + (-ex0) * Q = wrx * Q`
    have hQ : (ex0 + wrx) * Q + (-ex0) * Q = wrx * Q := by
      rw [← Field.right_distrib, Field.add_comm ex0 wrx, Field.add_assoc, Field.add_neg_cancel, Field.add_zero]
    -- Group ex0, ey0, wrx, wry terms:
    have hE : (ex0 + wrx) * (-ey0) + (-ex0) * (ey0 - wry) + (ex0 * ey0 + (ex0 + wrx) * (ey0 - wry)) =
              -(wrx * wry) := by
      have r1 : ∀ x y z : F, x + (y + z) = y + (x + z) := fun x y z => by
        rw [← Field.add_assoc, Field.add_comm x y, Field.add_assoc]
      rw [Field.mul_neg, Field.neg_mul, Field.right_distrib ex0 wrx (ey0 - wry),
          Field.right_distrib ex0 wrx ey0, Field.neg_add]
      calc -(ex0 * ey0) + -(wrx * ey0) + -(ex0 * (ey0 - wry)) +
             (ex0 * ey0 + (ex0 * (ey0 - wry) + wrx * (ey0 - wry)))
          = -(ex0 * ey0) + (-(wrx * ey0) + (-(ex0 * (ey0 - wry)) +
              (ex0 * ey0 + (ex0 * (ey0 - wry) + wrx * (ey0 - wry))))) := by simp only [Field.add_assoc]
        _ = -(ex0 * ey0) + (-(wrx * ey0) + (ex0 * ey0 +
              (-(ex0 * (ey0 - wry)) + (ex0 * (ey0 - wry) + wrx * (ey0 - wry))))) := by
            rw [r1 (-(ex0 * (ey0 - wry))) (ex0 * ey0)]
        _ = -(ex0 * ey0) + (ex0 * ey0 + (-(wrx * ey0) +
              (-(ex0 * (ey0 - wry)) + (ex0 * (ey0 - wry) + wrx * (ey0 - wry))))) := by
            rw [r1 (-(wrx * ey0)) (ex0 * ey0)]
        _ = -(wrx * ey0) + (-(ex0 * (ey0 - wry)) + (ex0 * (ey0 - wry) + wrx * (ey0 - wry))) := by
            rw [← Field.add_assoc (-(ex0 * ey0)), Field.neg_add_cancel, Field.zero_add]
        _ = -(wrx * ey0) + wrx * (ey0 - wry) := by
            rw [← Field.add_assoc (-(ex0 * (ey0 - wry))), Field.neg_add_cancel, Field.zero_add]
        _ = -(wrx * wry) := by
            rw [Field.mul_sub, Field.sub_eq_add_neg, ← Field.add_assoc, Field.neg_add_cancel, Field.zero_add]
    -- Reassociate LHS into `(P*Q + P*Q) + (P*(-ey0) + P*(ey0-wry)) + ((ex0+wrx)*Q + (-ex0)*Q) + E`!
    have hrearr : ∀ a1 a2 a3 a4 b1 b2 b3 b4 c : F,
        (a1 + a2 + a3 + a4) + (b1 + b2 + b3 + b4) + c =
        (a1 + b1) + (a2 + b2) + (a3 + b3) + (a4 + b4 + c) := by
      intro a1 a2 a3 a4 b1 b2 b3 b4 c
      have r1 : ∀ x y z : F, x + (y + z) = y + (x + z) := fun x y z => by
        rw [← Field.add_assoc, Field.add_comm x y, Field.add_assoc]
      calc (a1 + a2 + a3 + a4) + (b1 + b2 + b3 + b4) + c
          = a1 + (a2 + (a3 + (a4 + (b1 + (b2 + (b3 + (b4 + c))))))) := by simp only [Field.add_assoc]
        _ = a1 + (a2 + (a3 + (b1 + (a4 + (b2 + (b3 + (b4 + c))))))) := by rw [r1 a4 b1]
        _ = a1 + (a2 + (b1 + (a3 + (a4 + (b2 + (b3 + (b4 + c))))))) := by rw [r1 a3 b1]
        _ = a1 + (b1 + (a2 + (a3 + (a4 + (b2 + (b3 + (b4 + c))))))) := by rw [r1 a2 b1]
        _ = a1 + (b1 + (a2 + (a3 + (b2 + (a4 + (b3 + (b4 + c))))))) := by rw [r1 a4 b2]
        _ = a1 + (b1 + (a2 + (b2 + (a3 + (a4 + (b3 + (b4 + c))))))) := by rw [r1 a3 b2]
        _ = a1 + (b1 + (a2 + (b2 + (a3 + (b3 + (a4 + (b4 + c))))))) := by rw [r1 a4 b3]
        _ = (a1 + b1) + (a2 + b2) + (a3 + b3) + (a4 + b4 + c) := by simp only [Field.add_assoc]
    calc (P * Q + P * -ey0 + (ex0 + wrx) * Q + (ex0 + wrx) * -ey0) +
           (P * Q + P * (ey0 - wry) + -ex0 * Q + -ex0 * (ey0 - wry)) +
           (ex0 * ey0 + (ex0 + wrx) * (ey0 - wry))
        = (P * Q + P * Q) + (P * -ey0 + P * (ey0 - wry)) +
          ((ex0 + wrx) * Q + -ex0 * Q) +
          ((ex0 + wrx) * -ey0 + -ex0 * (ey0 - wry) + (ex0 * ey0 + (ex0 + wrx) * (ey0 - wry))) :=
          hrearr _ _ _ _ _ _ _ _ _
      _ = two F * (P * Q) + -(P * wry) + wrx * Q + -(wrx * wry) := by rw [hPQ, hP, hQ, hE]
      _ = two F * (P * Q) - P * wry + wrx * Q - wrx * wry := by
          simp only [Field.sub_eq_add_neg]
  -- Now simplify `LHS = two F * ( (step1) - ((exs+wsx)*(eys+wsy) + (exs+wrx)*(eys-wry)) )`!
  have hsub_rearr : ∀ x y z w : F, x + y + (z - w) = (x + y + z) - w := fun x y z w => by
    rw [Field.sub_eq_add_neg, Field.sub_eq_add_neg, ← Field.add_assoc]
  rw [hsub_rearr, hstep1]
  -- Expand `2 * P * Q`, `P * wry`, `wrx * Q`, and `((exs+wsx)*(eys+wsy) + (exs+wrx)*(eys-wry))`!
  have h2PQ : two F * (P * Q) =
      two F * (exs * eys) + exs * wsy + wsx * eys + h * (wsx * wsy) := by
    dsimp only [P, Q]
    rw [Field.right_distrib, Field.left_distrib, Field.left_distrib, Field.left_distrib, Field.left_distrib, Field.left_distrib]
    have t1 : two F * (exs * (h * wsy)) = exs * wsy := by
      rw [← Field.mul_assoc, Field.mul_comm (two F) exs, Field.mul_assoc exs (two F) (h * wsy),
          ← Field.mul_assoc (two F) h wsy, h2h, Field.one_mul]
    have t2 : two F * (h * wsx * eys) = wsx * eys := by
      rw [← Field.mul_assoc, ← Field.mul_assoc, h2h, Field.one_mul]
    have t3 : two F * (h * wsx * (h * wsy)) = h * (wsx * wsy) := by
      calc two F * (h * wsx * (h * wsy))
          = (two F * h) * (wsx * (h * wsy)) := by rw [Field.mul_assoc h wsx, ← Field.mul_assoc]
        _ = wsx * (h * wsy) := by rw [h2h, Field.one_mul]
        _ = h * (wsx * wsy) := by rw [← Field.mul_assoc, Field.mul_comm wsx h, Field.mul_assoc]
    rw [t1, t2, t3]
    simp only [Field.add_assoc]
  have hPw : P * wry = exs * wry + h * (wsx * wry) := by
    dsimp only [P]; rw [Field.right_distrib, Field.mul_assoc]
  have hwQ : wrx * Q = wrx * eys + h * (wrx * wsy) := by
    dsimp only [Q]; rw [Field.left_distrib, ← Field.mul_assoc, Field.mul_comm wrx h, Field.mul_assoc]
  have hS : (exs + wsx) * (eys + wsy) + (exs + wrx) * (eys - wry) =
      two F * (exs * eys) + exs * wsy + wsx * eys + wsx * wsy - exs * wry + wrx * eys - wrx * wry := by
    rw [Field.right_distrib, Field.left_distrib, Field.left_distrib, Field.right_distrib, Field.mul_sub, Field.mul_sub]
    have h2e : exs * eys + exs * eys = two F * (exs * eys) := by unfold two; rw [Field.right_distrib, Field.one_mul]
    have r1 : ∀ x y z : F, x + (y + z) = y + (x + z) := fun x y z => by
      rw [← Field.add_assoc, Field.add_comm x y, Field.add_assoc]
    simp only [Field.sub_eq_add_neg]
    calc (exs * eys + exs * wsy + (wsx * eys + wsx * wsy)) +
           (exs * eys + -(exs * wry) + (wrx * eys + -(wrx * wry)))
        = exs * eys + (exs * wsy + (wsx * eys + (wsx * wsy +
            (exs * eys + (-(exs * wry) + (wrx * eys + -(wrx * wry))))))) := by simp only [Field.add_assoc]
      _ = exs * eys + (exs * wsy + (wsx * eys + (exs * eys +
            (wsx * wsy + (-(exs * wry) + (wrx * eys + -(wrx * wry))))))) := by rw [r1 (wsx * wsy) (exs * eys)]
      _ = exs * eys + (exs * wsy + (exs * eys + (wsx * eys +
            (wsx * wsy + (-(exs * wry) + (wrx * eys + -(wrx * wry))))))) := by rw [r1 (wsx * eys) (exs * eys)]
      _ = exs * eys + (exs * eys + (exs * wsy + (wsx * eys +
            (wsx * wsy + (-(exs * wry) + (wrx * eys + -(wrx * wry))))))) := by rw [r1 (exs * wsy) (exs * eys)]
      _ = (exs * eys + exs * eys) + exs * wsy + wsx * eys + wsx * wsy + -(exs * wry) + wrx * eys + -(wrx * wry) := by
          simp only [Field.add_assoc]
      _ = two F * (exs * eys) + exs * wsy + wsx * eys + wsx * wsy + -(exs * wry) + wrx * eys + -(wrx * wry) := by
          rw [h2e]
  -- Subtract `hS` from `h2PQ - hPw + hwQ - wrx * wry`!
  have hdiff :
      two F * (P * Q) - P * wry + wrx * Q - wrx * wry -
        ((exs + wsx) * (eys + wsy) + (exs + wrx) * (eys - wry)) =
      h * (wrx * wsy - wsx * wry - wsx * wsy) := by
    rw [h2PQ, hPw, hwQ, hS]
    -- Every shared term `(two F * (exs*eys) + exs*wsy + wsx*eys)` and `-(exs*wry)`, `wrx*eys`, `-(wrx*wry)` cancels!
    let C0 : F := two F * (exs * eys) + exs * wsy + wsx * eys
    let C1 : F := -(exs * wry) + wrx * eys + -(wrx * wry)
    have hL : C0 + h * (wsx * wsy) - (exs * wry + h * (wsx * wry)) +
                (wrx * eys + h * (wrx * wsy)) - wrx * wry =
              (C0 + C1) + (h * (wrx * wsy) - h * (wsx * wry) + h * (wsx * wsy)) := by
      dsimp only [C1]
      have r1 : ∀ x y z : F, x + (y + z) = y + (x + z) := fun x y z => by
        rw [← Field.add_assoc, Field.add_comm x y, Field.add_assoc]
      simp only [Field.sub_eq_add_neg, Field.neg_add, Field.add_assoc]
      -- LHS: C0 + (h*(wsx*wsy) + (-(exs*wry) + (-(h*(wsx*wry)) + (wrx*eys + (h*(wrx*wsy) + -(wrx*wry))))))
      -- RHS: C0 + (-(exs*wry) + (wrx*eys + (-(wrx*wry) + (h*(wrx*wsy) + (-(h*(wsx*wry)) + h*(wsx*wsy))))))
      congr 1
      calc h * (wsx * wsy) + (-(exs * wry) + (-(h * (wsx * wry)) + (wrx * eys + (h * (wrx * wsy) + -(wrx * wry)))))
          = -(exs * wry) + (h * (wsx * wsy) + (-(h * (wsx * wry)) + (wrx * eys + (h * (wrx * wsy) + -(wrx * wry))))) := by
            rw [r1 (h * (wsx * wsy))]
        _ = -(exs * wry) + (h * (wsx * wsy) + (wrx * eys + (-(h * (wsx * wry)) + (h * (wrx * wsy) + -(wrx * wry))))) := by
            rw [r1 (-(h * (wsx * wry))) (wrx * eys)]
        _ = -(exs * wry) + (wrx * eys + (h * (wsx * wsy) + (-(h * (wsx * wry)) + (h * (wrx * wsy) + -(wrx * wry))))) := by
            rw [r1 (h * (wsx * wsy)) (wrx * eys)]
        _ = -(exs * wry) + (wrx * eys + (h * (wsx * wsy) + (-(h * (wsx * wry)) + (-(wrx * wry) + h * (wrx * wsy))))) := by
            rw [Field.add_comm (h * (wrx * wsy)) (-(wrx * wry))]
        _ = -(exs * wry) + (wrx * eys + (h * (wsx * wsy) + (-(wrx * wry) + (-(h * (wsx * wry)) + h * (wrx * wsy))))) := by
            rw [r1 (-(h * (wsx * wry))) (-(wrx * wry))]
        _ = -(exs * wry) + (wrx * eys + (-(wrx * wry) + (h * (wsx * wsy) + (-(h * (wsx * wry)) + h * (wrx * wsy))))) := by
            rw [r1 (h * (wsx * wsy)) (-(wrx * wry))]
        _ = -(exs * wry) + (wrx * eys + (-(wrx * wry) + (h * (wsx * wsy) + (h * (wrx * wsy) + -(h * (wsx * wry)))))) := by
            rw [Field.add_comm (-(h * (wsx * wry))) (h * (wrx * wsy))]
        _ = -(exs * wry) + (wrx * eys + (-(wrx * wry) + (h * (wrx * wsy) + (h * (wsx * wsy) + -(h * (wsx * wry)))))) := by
            rw [r1 (h * (wsx * wsy)) (h * (wrx * wsy))]
        _ = -(exs * wry) + (wrx * eys + (-(wrx * wry) + (h * (wrx * wsy) + (-(h * (wsx * wry)) + h * (wsx * wsy))))) := by
            rw [Field.add_comm (h * (wsx * wsy)) (-(h * (wsx * wry)))]
    have hR : C0 + wsx * wsy - exs * wry + wrx * eys - wrx * wry = (C0 + C1) + wsx * wsy := by
      dsimp only [C1]
      have r1 : ∀ x y z : F, x + (y + z) = y + (x + z) := fun x y z => by
        rw [← Field.add_assoc, Field.add_comm x y, Field.add_assoc]
      simp only [Field.sub_eq_add_neg, Field.add_assoc]
      congr 1
      calc wsx * wsy + (-(exs * wry) + (wrx * eys + -(wrx * wry)))
          = -(exs * wry) + (wsx * wsy + (wrx * eys + -(wrx * wry))) := by rw [r1 (wsx * wsy)]
        _ = -(exs * wry) + (wrx * eys + (wsx * wsy + -(wrx * wry))) := by rw [r1 (wsx * wsy)]
        _ = -(exs * wry) + (wrx * eys + (-(wrx * wry) + wsx * wsy)) := by rw [Field.add_comm (wsx * wsy)]
    rw [hL, hR]
    -- `(C0 + C1 + X) - (C0 + C1 + Y) = X - Y`
    have hcancel : ∀ a b c : F, (a + b) - (a + c) = b - c := fun a b c => by
      rw [Field.sub_eq_add_neg, Field.neg_add, Field.add_comm (-a) (-c),
          ← Field.add_assoc (a + b) (-c), Field.add_comm a b,
          Field.add_assoc b a (-c), Field.add_assoc b,
          Field.add_assoc a (-c) (-a), Field.add_comm (-c) (-a),
          ← Field.add_assoc a (-a), Field.add_neg_cancel, Field.zero_add, ← Field.sub_eq_add_neg]
    rw [hcancel]
    have hsub_half : ∀ z : F, h * z - z = -(h * z) := fun z => by
      have h1 : h * z + h * z = z := by rw [← Field.right_distrib, hhh, Field.one_mul]
      calc h * z - z = h * z - (h * z + h * z) := by rw [h1]
        _ = h * z + (-(h * z) + -(h * z)) := by rw [Field.sub_eq_add_neg, Field.neg_add]
        _ = -(h * z) := by rw [← Field.add_assoc, Field.add_neg_cancel, Field.zero_add]
    rw [Field.sub_eq_add_neg _ (wsx * wsy), Field.add_assoc (h * (wrx * wsy) - h * (wsx * wry)),
        ← Field.sub_eq_add_neg (h * (wsx * wsy)), hsub_half (wsx * wsy),
        ← Field.sub_eq_add_neg, Field.mul_sub, Field.mul_sub]
  rw [hdiff, ← Field.mul_assoc, h2h, Field.one_mul]

/-- Core scalar polynomial identity for the 6-term matched `B`-slice cancellation when `r ≥ 1`:
`2 * (Up + Um + T_{r,0} + T_{r,1+r} - T_{s,0} - T_{s,1+r}) = wrx * wsy - wsx * wry - wsx * wsy`!
This is the identity for `r = 0` (`matched_B_alg_r0`) with `ex0` and `ey0` replaced by
`ex0' = ex0 + wrx` and `ey0' = ey0 + wry`: every factor for `r ≥ 1` arises from the one for
`r = 0` by this substitution.
* `ex0' + exs + wrx + h wsx = ex0 + exs + 2 wrx + h wsx` is `pPlusA` for `r ≥ 1`;
* `-ey0' + eys + h wsy = -ey0 + eys - wry + h wsy` is `pPlusB` for `r ≥ 1`;
* `-ex0' + exs + h wsx = -ex0 + exs - wrx + h wsx` is `pMinusA` for `r ≥ 1`;
* `ey0' + eys - wry + h wsy = ey0 + eys + h wsy` is `pMinusB` for `r ≥ 1`;
* `ex0' * ey0' = (ex0 + wrx) * (ey0 + wry)` is `T_{r, 0}` for `r ≥ 1`;
* `(ex0' + wrx) * (ey0' - wry) = (ex0 + 2 wrx) * ey0` is `T_{r, 1+r}` for `r ≥ 1`;
* `T_{s, 0}` and `T_{s, 1+r}` do not depend on `ex0` and `ey0`.
So `matched_B_alg_rpos` is a corollary of `matched_B_alg_r0`. -/
private theorem matched_B_alg_rpos (h2 : Field.CharNeTwo F)
    (exr eyr exs eys wrx wry wsx wsy : F) :
    two F * ((exr + exs + two F * wrx + half F * wsx) * (-eyr + eys + -(1 : F) * wry + half F * wsy)) +
    two F * ((-exr + exs + -(1 : F) * wrx + half F * wsx) * (eyr + eys + 0 * wry + half F * wsy)) +
    two F * ((exr + wrx) * (eyr + wry) + (exr + wrx + wrx) * (eyr + wry - wry) -
             ((exs + wsx) * (eys + wsy) + (exs + wrx) * (eys - wry))) =
    wrx * wsy - wsx * wry - wsx * wsy := by
  have h := matched_B_alg_r0 h2 (exr + wrx) (eyr + wry) exs eys wrx wry wsx wsy
  have h2w : ∀ z : F, z + z = two F * z := fun z => by unfold two; rw [Field.right_distrib, Field.one_mul]
  have ha1 : exr + wrx + exs + 1 * wrx + half F * wsx = exr + exs + two F * wrx + half F * wsx := by
    rw [Field.one_mul, Field.add_assoc exr wrx exs, Field.add_comm wrx exs,
        ← Field.add_assoc exr exs wrx, Field.add_assoc (exr + exs) wrx wrx, h2w]
  have hb1 : -(exr + wrx) + exs + 0 * wrx + half F * wsx = -exr + exs + -(1 : F) * wrx + half F * wsx := by
    rw [Field.zero_mul, Field.add_zero, Field.neg_add, Field.neg_mul, Field.one_mul,
        Field.add_assoc (-exr) (-wrx) exs, Field.add_comm (-wrx) exs, ← Field.add_assoc (-exr)]
  have hb2 : -(eyr + wry) + eys + 0 * wry + half F * wsy = -eyr + eys + -(1 : F) * wry + half F * wsy := by
    rw [Field.zero_mul, Field.add_zero, Field.neg_add, Field.neg_mul, Field.one_mul,
        Field.add_assoc (-eyr) (-wry) eys, Field.add_comm (-wry) eys, ← Field.add_assoc (-eyr)]
  have ha2 : eyr + wry + eys + -(1 : F) * wry + half F * wsy = eyr + eys + 0 * wry + half F * wsy := by
    rw [Field.zero_mul, Field.add_zero, Field.neg_mul, Field.one_mul,
        Field.add_assoc eyr wry eys, Field.add_comm wry eys,
        ← Field.add_assoc eyr eys wry, Field.add_assoc (eyr + eys) wry (-wry),
        Field.add_neg_cancel, Field.add_zero]
  rw [ha1, hb1, hb2, ha2] at h
  exact h

/-! ## Section 5: Assemble the Total Rank `r = ⌈n² / 2⌉` Decomposition & Prove Theorem 3 -/

/-- Exact total rank `r = ⌈n² / 2⌉` broken into the 4 disjoint families. -/
private def r1 (n : Nat) : Nat := blockA n * (blockB n + 1)
private def r2 (n : Nat) : Nat := choose2 (blockB n)
private def r3 (n : Nat) : Nat := choose2 (blockB n)
private def r4 (n : Nat) : Nat := (blockA n - blockB n) * blockB n
private def rTot (n : Nat) : Nat := r1 n + r2 n + r3 n + r4 n

private theorem rTot_eq (n : Nat) : rTot n = (n * n + 1) / 2 :=
  border_curve_count n

/-- Decode `Fin (a * (b + 1))` into `(i, t)` with `i < a` and `t < b + 1`. -/
private def vIdxI (n : Nat) (k : Fin (r1 n)) : Nat := k.val / (blockB n + 1)
private def vIdxT (n : Nat) (k : Fin (r1 n)) : Nat := k.val % (blockB n + 1)

private theorem vIdx_sum (n : Nat) {m : Nat} (f : Nat → Nat → F) :
    finSum (m * (blockB n + 1)) (fun k => f (k.val / (blockB n + 1)) (k.val % (blockB n + 1))) =
    finSum m (fun i => finSum (blockB n + 1) (fun t => f i.val t.val)) := by
  induction m with
  | zero =>
    have h0 : 0 * (blockB n + 1) = 0 := Nat.zero_mul _
    have hcast : ∀ {p q : Nat} (hpq : p = q) (g : Fin p → F),
        finSum p g = finSum q (fun k => g ⟨k.val, hpq ▸ k.isLt⟩) := by
      intro p q hpq g; subst hpq; rfl
    rw [hcast h0, finSum_zero, finSum_zero]
  | succ m ih =>
    have hmul : (m + 1) * (blockB n + 1) = m * (blockB n + 1) + (blockB n + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [finSum_succ]
    have hcast : ∀ {p q : Nat} (hpq : p = q) (g : Fin p → F),
        finSum p g = finSum q (fun k => g ⟨k.val, hpq ▸ k.isLt⟩) := by
      intro p q hpq g; subst hpq; rfl
    rw [hcast hmul, finSum_add_split]
    have hright : finSum (blockB n + 1) (fun t =>
        f ((m * (blockB n + 1) + t.val) / (blockB n + 1)) ((m * (blockB n + 1) + t.val) % (blockB n + 1))) =
        finSum (blockB n + 1) (fun t => f m t.val) := by
      apply finSum_congr; intro t
      have hpos : 0 < blockB n + 1 := Nat.succ_pos _
      have hdiv : (m * (blockB n + 1) + t.val) / (blockB n + 1) = m := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt t.isLt, Nat.zero_add]
      have hmod : (m * (blockB n + 1) + t.val) % (blockB n + 1) = t.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t.isLt]
      rw [hdiv, hmod]
    rw [ih, hright]; rfl

/-- Combined scalar factors `A, B, C` over `Fin (rTot n)`. -/
private def allA (n : Nat) (k : Fin (rTot n)) (x : Fin n) : F :=
  if h1 : k.val < r1 n then
    vA n (k.val / (blockB n + 1)) (k.val % (blockB n + 1)) x
  else if h2 : k.val < r1 n + r2 n then
    pPlusA n (finToPair (blockB n) ⟨k.val - r1 n, by unfold r2 at h2; omega⟩) x
  else if h3 : k.val < r1 n + r2 n + r3 n then
    pMinusA n (finToPair (blockB n) ⟨k.val - (r1 n + r2 n), by unfold r3 at h3; omega⟩) x
  else
    uOddA n (k.val - (r1 n + r2 n + r3 n)) x

private def allB (n : Nat) (k : Fin (rTot n)) (y : Fin n) : F :=
  if h1 : k.val < r1 n then
    vB n (k.val / (blockB n + 1)) (k.val % (blockB n + 1)) y
  else if h2 : k.val < r1 n + r2 n then
    pPlusB n (finToPair (blockB n) ⟨k.val - r1 n, by unfold r2 at h2; omega⟩) y
  else if h3 : k.val < r1 n + r2 n + r3 n then
    pMinusB n (finToPair (blockB n) ⟨k.val - (r1 n + r2 n), by unfold r3 at h3; omega⟩) y
  else
    uOddB n (k.val - (r1 n + r2 n + r3 n)) y

private def allC (n : Nat) (k : Fin (rTot n)) (p : Pair n) : F :=
  if h1 : k.val < r1 n then
    vC n (k.val / (blockB n + 1)) (k.val % (blockB n + 1)) p
  else if h2 : k.val < r1 n + r2 n then
    pPlusC n (finToPair (blockB n) ⟨k.val - r1 n, by unfold r2 at h2; omega⟩) p
  else if h3 : k.val < r1 n + r2 n + r3 n then
    pMinusC n (finToPair (blockB n) ⟨k.val - (r1 n + r2 n), by unfold r3 at h3; omega⟩) p
  else
    uOddC n (k.val - (r1 n + r2 n + r3 n)) p

/-- Split the `finSum (rTot n)` cleanly into the 4 family sums. -/
private theorem finSum_rTot_split (n : Nat) (x y : Fin n) (p : Pair n) :
    finSum (rTot n) (fun k => allA (F := F) n k x * allB (F := F) n k y * allC (F := F) n k p) =
    finSum (blockA n) (fun i => finSum (blockB n + 1) (fun t => vA (F := F) n i.val t.val x * vB (F := F) n i.val t.val y * vC (F := F) n i.val t.val p)) +
    finSum (choose2 (blockB n)) (fun k => pPlusA (F := F) n (finToPair (blockB n) k) x * pPlusB (F := F) n (finToPair (blockB n) k) y * pPlusC (F := F) n (finToPair (blockB n) k) p) +
    finSum (choose2 (blockB n)) (fun k => pMinusA (F := F) n (finToPair (blockB n) k) x * pMinusB (F := F) n (finToPair (blockB n) k) y * pMinusC (F := F) n (finToPair (blockB n) k) p) +
    finSum (r4 n) (fun k => uOddA (F := F) n k.val x * uOddB (F := F) n k.val y * uOddC (F := F) n k.val p) := by
  unfold rTot
  rw [finSum_add_split, finSum_add_split, finSum_add_split]
  congr 1
  · congr 1
    · congr 1
      · -- Family 1
        refine Eq.trans ?_ (vIdx_sum n (fun i t => vA (F := F) n i t x * vB (F := F) n i t y * vC (F := F) n i t p))
        apply finSum_congr; intro k
        unfold allA allB allC; dsimp only
        have hk : k.val < r1 n := k.isLt
        simp only [hk, ↓reduceDIte]
      · -- Family 2
        apply finSum_congr; intro k
        unfold allA allB allC; dsimp only
        have hk := k.isLt
        have h1 : ¬ (r1 n + k.val < r1 n) := by omega
        have h2 : r1 n + k.val < r1 n + r2 n := by unfold r2 at *; omega
        have hsub : r1 n + k.val - r1 n = k.val := by omega
        simp only [h1, h2, ↓reduceDIte]
        have hfin : (⟨r1 n + k.val - r1 n, by unfold r2 at h2; omega⟩ : Fin (choose2 (blockB n))) = k := Fin.ext hsub
        rw [hfin]
    · -- Family 3
      apply finSum_congr; intro k
      unfold allA allB allC; dsimp only
      have hk := k.isLt
      have h1 : ¬ (r1 n + r2 n + k.val < r1 n) := by omega
      have h2 : ¬ (r1 n + r2 n + k.val < r1 n + r2 n) := by omega
      have h3 : r1 n + r2 n + k.val < r1 n + r2 n + r3 n := by unfold r3 at *; omega
      have hsub : r1 n + r2 n + k.val - (r1 n + r2 n) = k.val := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
      have hfin : (⟨r1 n + r2 n + k.val - (r1 n + r2 n), by unfold r3 at h3; omega⟩ : Fin (choose2 (blockB n))) = k := Fin.ext hsub
      rw [hfin]
  · -- Family 4
    apply finSum_congr; intro k
    unfold allA allB allC; dsimp only
    have h1 : ¬ (r1 n + r2 n + r3 n + k.val < r1 n) := by omega
    have h2 : ¬ (r1 n + r2 n + r3 n + k.val < r1 n + r2 n) := by omega
    have h3 : ¬ (r1 n + r2 n + r3 n + k.val < r1 n + r2 n + r3 n) := by omega
    have hsub : r1 n + r2 n + r3 n + k.val - (r1 n + r2 n + r3 n) = k.val := by omega
    simp only [h1, h2, h3, ↓reduceDIte, hsub]

/-- Helper: `wedgeTensor n x y p` expressed via `dlt`. -/
private theorem wedgeTensor_eq_dlt (n : Nat) (x y : Fin n) (p : Pair n) :
    wedgeTensor (F := F) n x y p = dlt x p.i.val * dlt y p.j.val - dlt x p.j.val * dlt y p.i.val := by
  unfold wedgeTensor altBasis dlt
  have hne : p.i.val ≠ p.j.val := Nat.ne_of_lt p.hij
  have hxi : x.val = p.i.val ↔ x = p.i := ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
  have hxj : x.val = p.j.val ↔ x = p.j := ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
  have hyi : y.val = p.i.val ↔ y = p.i := ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
  have hyj : y.val = p.j.val ↔ y = p.j := ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
  by_cases h1 : x = p.i ∧ y = p.j
  · rcases h1 with ⟨rfl, rfl⟩
    simp only [hxj, hyi, and_self, ↓reduceIte, Field.one_mul]
    have h1' : p.i ≠ p.j := fun h => hne (congrArg Fin.val h)
    have h2' : p.j ≠ p.i := Ne.symm h1'
    simp only [h1', h2', ↓reduceIte, Field.zero_mul, Field.sub_zero]
  · by_cases h2 : x = p.j ∧ y = p.i
    · rcases h2 with ⟨rfl, rfl⟩
      have h1' : p.i ≠ p.j := fun h => hne (congrArg Fin.val h)
      have h2' : p.j ≠ p.i := Ne.symm h1'
      simp only [and_self, ↓reduceIte, hxi, hyj, h1', h2',
                 Field.zero_mul, Field.one_mul, Field.zero_sub]
    · simp only [h1, h2, ↓reduceIte]
      have hA : (if x.val = p.i.val then (1 : F) else 0) * (if y.val = p.j.val then 1 else 0) = 0 := by
        by_cases hx : x.val = p.i.val
        · have hy : y.val ≠ p.j.val := fun hy => h1 ⟨hxi.mp hx, hyj.mp hy⟩
          simp only [hx, hy, ↓reduceIte, Field.mul_zero]
        · simp only [hx, ↓reduceIte, Field.zero_mul]
      have hB : (if x.val = p.j.val then (1 : F) else 0) * (if y.val = p.i.val then 1 else 0) = 0 := by
        by_cases hx : x.val = p.j.val
        · have hy : y.val ≠ p.i.val := fun hy => h2 ⟨hxj.mp hx, hyi.mp hy⟩
          simp only [hx, hy, ↓reduceIte, Field.mul_zero]
        · simp only [hx, ↓reduceIte, Field.zero_mul]
      rw [hA, hB, Field.sub_self]

/-- Master evaluation of the scalar weighted sum for EVERY `(x, y, p)` with `wt x + wt y ≤ wt p.i + wt p.j`. -/
private theorem all_weighted_eval (n : Nat) (h2 : Field.CharNeTwo F) (x y : Fin n) (p : Pair n)
    (hle : halfWt n x + halfWt n y ≤ halfWt n p.i + halfWt n p.j) :
    finSum (rTot n) (fun k => allA (F := F) n k x * allB (F := F) n k y * allC (F := F) n k p) =
      if halfWt n x + halfWt n y = halfWt n p.i + halfWt n p.j then
        wedgeTensor n x y p
      else 0 := by
  have hab : blockA n + blockB n = n := blockA_add_blockB n
  have hba : blockB n ≤ blockA n := by unfold blockA blockB; omega
  have hab1 : blockA n ≤ blockB n + 1 := by unfold blockA blockB; omega
  rw [finSum_rTot_split, wedgeTensor_eq_dlt]
  -- Split into the 3 slice regimes of `p`: (A,A), (A,B), (B,B).
  by_cases hpA : p.i.val < blockA n ∧ p.j.val < blockA n
  · -- Regime 1: `p.i < blockA n` and `p.j < blockA n`, so `wt p.i + wt p.j = 0`, forcing `x < blockA n, y < blockA n`!
    have hwp : halfWt n p.i + halfWt n p.j = 0 := by
      unfold halfWt; simp only [hpA.1, hpA.2, ↓reduceIte]
    have hwt0 : halfWt n x + halfWt n y = 0 := by omega
    have hxA : x.val < blockA n := by
      unfold halfWt at hwt0; by_cases h : x.val < blockA n
      · exact h
      · simp only [h, ↓reduceIte] at hwt0; omega
    have hyA : y.val < blockA n := by
      unfold halfWt at hwt0; by_cases h : y.val < blockA n
      · exact h
      · simp only [h, ↓reduceIte] at hwt0; omega
    have hdxB : ∀ m, dlt (F := F) x (blockA n + m) = 0 := fun m => dlt_eq_zero (by omega)
    have hdyB : ∀ m, dlt (F := F) y (blockA n + m) = 0 := fun m => dlt_eq_zero (by omega)
    rw [hwp, hwt0]; simp only [↓reduceIte]
    by_cases hjb : p.j.val = blockB n
    · -- Subcase 1a: Unmatched odd-`n` A-pair `(p.i, blockB n)` where `blockA n = blockB n + 1`.
      have hib : p.i.val < blockB n := by have := p.hij; omega
      have hab_eq : blockA n - blockB n = 1 := by omega
      have hF1 : finSum (blockA n) (fun i => finSum (blockB n + 1) (fun t =>
          vA (F := F) n i.val t.val x * vB (F := F) n i.val t.val y * vC (F := F) n i.val t.val p)) =
          dlt x p.i.val * dlt y p.i.val - dlt x (blockB n) * dlt y (blockB n) := by
        have hinner : ∀ i : Fin (blockA n),
            finSum (blockB n + 1) (fun t => vA (F := F) n i.val t.val x * vB (F := F) n i.val t.val y * vC (F := F) n i.val t.val p) =
            (dlt x i.val * dlt y i.val) * ((if i.val = p.i.val then (1 : F) else 0) - (if i.val = blockB n then 1 else 0)) := by
          intro i
          rw [finSum_congr (g := fun t : Fin (blockB n + 1) =>
            if t = ⟨0, Nat.succ_pos (blockB n)⟩ then
              (dlt x i.val * dlt y i.val) * ((if i.val = p.i.val then (1 : F) else 0) - (if i.val = blockB n then 1 else 0))
            else 0)]
          · rw [finSum_ite_eq]
          · intro t
            by_cases ht : t = ⟨0, Nat.succ_pos (blockB n)⟩
            · subst ht
              simp only [↓reduceIte]
              unfold vA vB vC
              rw [my_if_pos hpA, my_if_pos (⟨hjb, rfl⟩ : p.j.val = blockB n ∧ (0 : Nat) = 0)]
              simp only [↓reduceIte]
              have hax : (if 1 ≤ i.val ∧ i.val < blockB n then dlt (F := F) x (blockA n + i.val) else 0) = 0 := by
                by_cases h : 1 ≤ i.val ∧ i.val < blockB n
                · rw [my_if_pos h, hdxB]
                · rw [my_if_neg h]
              have hay : (if 1 ≤ i.val ∧ i.val < blockB n then dlt (F := F) y (blockA n + i.val) else 0) = 0 := by
                by_cases h : 1 ≤ i.val ∧ i.val < blockB n
                · rw [my_if_pos h, hdyB]
                · rw [my_if_neg h]
              rw [hax, hay, Field.add_zero, Field.add_zero]
            · have htne : t.val ≠ 0 := fun h => ht (Fin.ext h)
              simp only [ht, ↓reduceIte]
              unfold vC
              rw [my_if_pos hpA, my_if_neg (fun h => htne h.2), Field.mul_zero]
        rw [finSum_congr hinner]
        have hsplit : ∀ i : Fin (blockA n),
            dlt x i.val * dlt y i.val * ((if i.val = p.i.val then (1 : F) else 0) - (if i.val = blockB n then 1 else 0)) =
            (if i = ⟨p.i.val, hpA.1⟩ then dlt x i.val * dlt y i.val else 0) -
            (if i = ⟨blockB n, by omega⟩ then dlt x i.val * dlt y i.val else 0) := by
          intro i
          rw [Field.mul_sub]
          have h1 : i.val = p.i.val ↔ i = ⟨p.i.val, hpA.1⟩ := ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
          have h2' : i.val = blockB n ↔ i = ⟨blockB n, by omega⟩ := ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
          congr 1
          · rw [ite_congr (propext h1) (fun _ => rfl) (fun _ => rfl)]
            by_cases h : i = ⟨p.i.val, hpA.1⟩ <;> simp only [h, ↓reduceIte, Field.mul_one, Field.mul_zero]
          · rw [ite_congr (propext h2') (fun _ => rfl) (fun _ => rfl)]
            by_cases h : i = ⟨blockB n, by omega⟩ <;> simp only [h, ↓reduceIte, Field.mul_one, Field.mul_zero]
        rw [finSum_congr hsplit, finSum_sub, finSum_ite_eq, finSum_ite_eq]
      have hF2 : finSum (choose2 (blockB n)) (fun k =>
          pPlusA (F := F) n (finToPair (blockB n) k) x * pPlusB (F := F) n (finToPair (blockB n) k) y * pPlusC (F := F) n (finToPair (blockB n) k) p) = 0 := by
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_const_zero _
        · intro k
          unfold pPlusC
          have hne1 : ¬ (p.i.val = (finToPair (blockB n) k).i.val ∧ p.j.val = (finToPair (blockB n) k).j.val) := by
            intro ⟨_, hj⟩; have := (finToPair (blockB n) k).j.isLt; omega
          have hne2 : ¬ (p.i.val = blockA n + (finToPair (blockB n) k).i.val ∧ p.j.val = blockA n + (finToPair (blockB n) k).j.val) := by
            intro ⟨hi', _⟩; omega
          simp only [hne1, hne2, ↓reduceIte, Field.mul_zero]
      have hF3 : finSum (choose2 (blockB n)) (fun k =>
          pMinusA (F := F) n (finToPair (blockB n) k) x * pMinusB (F := F) n (finToPair (blockB n) k) y * pMinusC (F := F) n (finToPair (blockB n) k) p) = 0 := by
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_const_zero _
        · intro k
          unfold pMinusC
          have hne1 : ¬ (p.i.val = (finToPair (blockB n) k).i.val ∧ p.j.val = (finToPair (blockB n) k).j.val) := by
            intro ⟨_, hj⟩; have := (finToPair (blockB n) k).j.isLt; omega
          have hne2 : ¬ (p.i.val = blockA n + (finToPair (blockB n) k).i.val ∧ p.j.val = blockA n + (finToPair (blockB n) k).j.val) := by
            intro ⟨hi', _⟩; omega
          simp only [hne1, hne2, ↓reduceIte, Field.mul_zero]
      have hF4 : finSum (r4 n) (fun k => uOddA (F := F) n k.val x * uOddB (F := F) n k.val y * uOddC (F := F) n k.val p) =
          -((dlt x p.i.val + dlt x (blockB n)) * (dlt y p.i.val - dlt y (blockB n))) := by
        have hr4 : r4 n = blockB n := by unfold r4; rw [hab_eq, Nat.one_mul]
        have hidx : p.i.val < r4 n := by rw [hr4]; exact hib
        rw [finSum_congr (g := fun k : Fin (r4 n) =>
          if k = ⟨p.i.val, hidx⟩ then -((dlt x p.i.val + dlt x (blockB n)) * (dlt y p.i.val - dlt y (blockB n))) else 0)]
        · rw [finSum_ite_eq]
        · intro k
          unfold uOddA uOddB uOddC
          by_cases hk : k = ⟨p.i.val, hidx⟩
          · subst hk
            simp only [hjb, and_self, ↓reduceIte, Field.mul_neg, Field.mul_one]
          · have hne : p.i.val ≠ k.val := fun h => hk (Fin.ext h.symm)
            simp only [hk, hne, false_and, ↓reduceIte, Field.mul_zero]
      rw [hF1, hF2, hF3, hF4, Field.add_zero, Field.add_zero, hjb]
      rw [Field.right_distrib, Field.mul_sub, Field.mul_sub, Field.neg_add, Field.neg_sub, Field.neg_sub]
      let xi : F := dlt x p.i.val; let yi : F := dlt y p.i.val
      let xb : F := dlt x (blockB n); let yb : F := dlt y (blockB n)
      change (xi * yi - xb * yb) + ((xi * yb - xi * yi) + (xb * yb - xb * yi)) = xi * yb - xb * yi
      simp only [Field.sub_eq_add_neg]
      have r1 : ∀ u v w : F, u + (v + w) = v + (u + w) := fun u v w => by
        rw [← Field.add_assoc, Field.add_comm u v, Field.add_assoc]
      calc (xi * yi + -(xb * yb)) + ((xi * yb + -(xi * yi)) + (xb * yb + -(xb * yi)))
          = xi * yi + (-(xb * yb) + (xi * yb + (-(xi * yi) + (xb * yb + -(xb * yi))))) := by
            simp only [Field.add_assoc]
        _ = xi * yi + (-(xb * yb) + (-(xi * yi) + (xi * yb + (xb * yb + -(xb * yi))))) := by
            rw [r1 (xi * yb) (-(xi * yi))]
        _ = xi * yi + (-(xi * yi) + (-(xb * yb) + (xi * yb + (xb * yb + -(xb * yi))))) := by
            rw [r1 (-(xb * yb)) (-(xi * yi))]
        _ = -(xb * yb) + (xi * yb + (xb * yb + -(xb * yi))) := by
            rw [← Field.add_assoc (xi * yi), Field.add_neg_cancel, Field.zero_add]
        _ = -(xb * yb) + (xb * yb + (xi * yb + -(xb * yi))) := by
            rw [r1 (xi * yb) (xb * yb)]
        _ = xi * yb + -(xb * yi) := by
            rw [← Field.add_assoc (-(xb * yb)), Field.neg_add_cancel, Field.zero_add]
    · -- Subcase 1b: Matched A-pair `(p.i, p.j)` with `p.i < p.j < blockB n`!
      have hjb_lt : p.j.val < blockB n := by omega
      have hib_lt : p.i.val < blockB n := by have := p.hij; omega
      let q : Pair (blockB n) := ⟨⟨p.i.val, hib_lt⟩, ⟨p.j.val, hjb_lt⟩, p.hij⟩
      have hF1 : finSum (blockA n) (fun i => finSum (blockB n + 1) (fun t =>
          vA (F := F) n i.val t.val x * vB (F := F) n i.val t.val y * vC (F := F) n i.val t.val p)) = 0 := by
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_const_zero _
        · intro i
          rw [finSum_congr (g := fun _ => (0 : F))]
          · exact finSum_const_zero _
          · intro t; unfold vC
            rw [my_if_pos hpA, my_if_neg (fun h => hjb h.1), Field.mul_zero]
      have hF4 : finSum (r4 n) (fun k => uOddA (F := F) n k.val x * uOddB (F := F) n k.val y * uOddC (F := F) n k.val p) = 0 := by
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_const_zero _
        · intro k; unfold uOddC; simp only [hjb, and_false, ↓reduceIte, Field.mul_zero]
      have hF2 : finSum (choose2 (blockB n)) (fun k =>
          pPlusA (F := F) n (finToPair (blockB n) k) x * pPlusB (F := F) n (finToPair (blockB n) k) y * pPlusC (F := F) n (finToPair (blockB n) k) p) =
          (dlt x p.i.val + dlt x p.j.val) * (-(dlt y p.i.val) + dlt y p.j.val) * half F := by
        rw [finSum_congr (g := fun k =>
          if k = pairToFin q then
            (dlt x p.i.val + dlt x p.j.val) * (-(dlt y p.i.val) + dlt y p.j.val) * half F
          else 0)]
        · rw [finSum_ite_eq]
        · intro k
          by_cases hk : k = pairToFin q
          · subst hk
            simp only [↓reduceIte, finToPair_pairToFin]
            unfold pPlusA pPlusB pPlusC
            simp only [q, hdxB, hdyB, Field.mul_zero, Field.add_zero, and_self, ↓reduceIte]
          · simp only [hk, ↓reduceIte]
            unfold pPlusC
            have hne1 : ¬ (p.i.val = (finToPair (blockB n) k).i.val ∧ p.j.val = (finToPair (blockB n) k).j.val) := by
              intro ⟨hi', hj'⟩
              have hq : finToPair (blockB n) k = q := Pair.ext_val (Fin.ext hi'.symm) (Fin.ext hj'.symm)
              exact hk (by rw [← hq, pairToFin_finToPair])
            have hne2 : ¬ (p.i.val = blockA n + (finToPair (blockB n) k).i.val ∧ p.j.val = blockA n + (finToPair (blockB n) k).j.val) := by
              intro ⟨hi', _⟩; omega
            simp only [hne1, hne2, ↓reduceIte, Field.mul_zero]
      have hF3 : finSum (choose2 (blockB n)) (fun k =>
          pMinusA (F := F) n (finToPair (blockB n) k) x * pMinusB (F := F) n (finToPair (blockB n) k) y * pMinusC (F := F) n (finToPair (blockB n) k) p) =
          (-(dlt x p.i.val) + dlt x p.j.val) * (dlt y p.i.val + dlt y p.j.val) * -(half F) := by
        rw [finSum_congr (g := fun k =>
          if k = pairToFin q then
            (-(dlt x p.i.val) + dlt x p.j.val) * (dlt y p.i.val + dlt y p.j.val) * -(half F)
          else 0)]
        · rw [finSum_ite_eq]
        · intro k
          by_cases hk : k = pairToFin q
          · subst hk
            simp only [↓reduceIte, finToPair_pairToFin]
            unfold pMinusA pMinusB pMinusC
            simp only [q, hdxB, hdyB, Field.mul_zero, Field.add_zero, and_self, ↓reduceIte]
          · simp only [hk, ↓reduceIte]
            unfold pMinusC
            have hne1 : ¬ (p.i.val = (finToPair (blockB n) k).i.val ∧ p.j.val = (finToPair (blockB n) k).j.val) := by
              intro ⟨hi', hj'⟩
              have hq : finToPair (blockB n) k = q := Pair.ext_val (Fin.ext hi'.symm) (Fin.ext hj'.symm)
              exact hk (by rw [← hq, pairToFin_finToPair])
            have hne2 : ¬ (p.i.val = blockA n + (finToPair (blockB n) k).i.val ∧ p.j.val = blockA n + (finToPair (blockB n) k).j.val) := by
              intro ⟨hi', _⟩; omega
            simp only [hne1, hne2, ↓reduceIte, Field.mul_zero]
      rw [hF1, hF2, hF3, hF4, Field.zero_add, Field.add_zero]
      let xi : F := dlt x p.i.val; let yi : F := dlt y p.i.val
      let xj : F := dlt x p.j.val; let yj : F := dlt y p.j.val
      change (xi + xj) * (-yi + yj) * half F + (-xi + xj) * (yi + yj) * -(half F) = xi * yj - xj * yi
      rw [Field.mul_neg, ← Field.sub_eq_add_neg, ← Field.sub_mul]
      have hdiff : (xi + xj) * (-yi + yj) - (-xi + xj) * (yi + yj) =
                   two F * (xi * yj - xj * yi) := by
        rw [Field.right_distrib, Field.left_distrib, Field.left_distrib, Field.right_distrib, Field.left_distrib, Field.left_distrib]
        rw [Field.mul_neg, Field.mul_neg, Field.neg_mul, Field.neg_mul]
        have h2d : ∀ z : F, z + z = two F * z := fun z => by unfold two; rw [Field.right_distrib (1 : F) 1 z, Field.one_mul]
        rw [Field.sub_eq_add_neg, Field.neg_add, Field.neg_add, Field.neg_add, Field.neg_neg, Field.neg_neg]
        have r1 : ∀ u v w : F, u + (v + w) = v + (u + w) := fun u v w => by
          rw [← Field.add_assoc, Field.add_comm u v, Field.add_assoc]
        calc -(xi * yi) + xi * yj + (-(xj * yi) + xj * yj) +
               (xi * yi + xi * yj + (-(xj * yi) + -(xj * yj)))
            = -(xi * yi) + (xi * yj + (-(xj * yi) + (xj * yj +
                (xi * yi + (xi * yj + (-(xj * yi) + -(xj * yj))))))) := by simp only [Field.add_assoc]
          _ = -(xi * yi) + (xi * yj + (-(xj * yi) + (xi * yi +
                (xj * yj + (xi * yj + (-(xj * yi) + -(xj * yj))))))) := by rw [r1 (xj * yj) (xi * yi)]
          _ = -(xi * yi) + (xi * yj + (xi * yi + (-(xj * yi) +
                (xj * yj + (xi * yj + (-(xj * yi) + -(xj * yj))))))) := by rw [r1 (-(xj * yi)) (xi * yi)]
          _ = -(xi * yi) + (xi * yi + (xi * yj + (-(xj * yi) +
                (xj * yj + (xi * yj + (-(xj * yi) + -(xj * yj))))))) := by rw [r1 (xi * yj) (xi * yi)]
          _ = xi * yj + (-(xj * yi) + (xj * yj + (xi * yj + (-(xj * yi) + -(xj * yj))))) := by
              rw [← Field.add_assoc (-(xi * yi)), Field.neg_add_cancel, Field.zero_add]
          _ = xi * yj + (-(xj * yi) + (xj * yj + (xi * yj + (-(xj * yj) + -(xj * yi))))) := by
              rw [Field.add_comm (-(xj * yi)) (-(xj * yj))]
          _ = xi * yj + (-(xj * yi) + (xj * yj + (-(xj * yj) + (xi * yj + -(xj * yi))))) := by
              rw [r1 (xi * yj) (-(xj * yj))]
          _ = xi * yj + (-(xj * yi) + (xi * yj + -(xj * yi))) := by
              rw [← Field.add_assoc (xj * yj), Field.add_neg_cancel, Field.zero_add]
          _ = (xi * yj + -(xj * yi)) + (xi * yj + -(xj * yi)) := by rw [Field.add_assoc]
          _ = two F * (xi * yj - xj * yi) := by rw [← Field.sub_eq_add_neg, h2d]
      rw [hdiff, Field.mul_comm (two F), Field.mul_assoc, two_mul_half' h2, Field.mul_one]
  · by_cases hpAB : p.i.val < blockA n ∧ blockA n ≤ p.j.val
    · -- Regime 2: Cross slice `p.i < blockA n ≤ p.j`, so `k = p.j - blockA n < blockB n`!
      have hk : p.j.val - blockA n < blockB n := by have := p.j.isLt; omega
      have hpj_eq : blockA n + (p.j.val - blockA n) = p.j.val := by omega
      have hwp : halfWt n p.i + halfWt n p.j = (p.j.val - blockA n) + 1 := by
        unfold halfWt
        have hge : ¬ (p.j.val < blockA n) := by omega
        simp only [hpAB.1, hge, ↓reduceIte]; omega
      rw [hwp] at hle ⊢
      have hF2 : finSum (choose2 (blockB n)) (fun m =>
          pPlusA (F := F) n (finToPair (blockB n) m) x * pPlusB (F := F) n (finToPair (blockB n) m) y * pPlusC (F := F) n (finToPair (blockB n) m) p) = 0 := by
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_const_zero _
        · intro m; unfold pPlusC
          have h1 : ¬ (p.i.val = (finToPair (blockB n) m).i.val ∧ p.j.val = (finToPair (blockB n) m).j.val) := by
            intro ⟨_, hj⟩; have := (finToPair (blockB n) m).j.isLt; omega
          have h2' : ¬ (p.i.val = blockA n + (finToPair (blockB n) m).i.val ∧ p.j.val = blockA n + (finToPair (blockB n) m).j.val) := by
            intro ⟨hi', _⟩; omega
          simp only [h1, h2', ↓reduceIte, Field.mul_zero]
      have hF3 : finSum (choose2 (blockB n)) (fun m =>
          pMinusA (F := F) n (finToPair (blockB n) m) x * pMinusB (F := F) n (finToPair (blockB n) m) y * pMinusC (F := F) n (finToPair (blockB n) m) p) = 0 := by
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_const_zero _
        · intro m; unfold pMinusC
          have h1 : ¬ (p.i.val = (finToPair (blockB n) m).i.val ∧ p.j.val = (finToPair (blockB n) m).j.val) := by
            intro ⟨_, hj⟩; have := (finToPair (blockB n) m).j.isLt; omega
          have h2' : ¬ (p.i.val = blockA n + (finToPair (blockB n) m).i.val ∧ p.j.val = blockA n + (finToPair (blockB n) m).j.val) := by
            intro ⟨hi', _⟩; omega
          simp only [h1, h2', ↓reduceIte, Field.mul_zero]
      have hF4 : finSum (r4 n) (fun m => uOddA (F := F) n m.val x * uOddB (F := F) n m.val y * uOddC (F := F) n m.val p) = 0 := by
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_const_zero _
        · intro m; unfold uOddC
          have hm := m.isLt; unfold r4 at hm
          have hne : p.j.val ≠ blockB n := by
            by_cases heq : blockA n = blockB n
            · have h0 : (blockA n - blockB n) * blockB n = 0 := by rw [heq, Nat.sub_self, Nat.zero_mul]
              omega
            · omega
          simp only [hne, and_false, ↓reduceIte, Field.mul_zero]
      have hF1 : finSum (blockA n) (fun i => finSum (blockB n + 1) (fun t =>
          vA (F := F) n i.val t.val x * vB (F := F) n i.val t.val y * vC (F := F) n i.val t.val p)) =
          vA n p.i.val 0 x * vB n p.i.val 0 y - vA n p.i.val (p.j.val - blockA n + 1) x * vB n p.i.val (p.j.val - blockA n + 1) y := by
        rw [finSum_congr (g := fun i : Fin (blockA n) =>
          if i = ⟨p.i.val, hpAB.1⟩ then
            vA n p.i.val 0 x * vB n p.i.val 0 y - vA n p.i.val (p.j.val - blockA n + 1) x * vB n p.i.val (p.j.val - blockA n + 1) y
          else 0)]
        · rw [finSum_ite_eq]
        · intro i
          by_cases hi : i = ⟨p.i.val, hpAB.1⟩
          · subst hi; simp only [↓reduceIte]
            have hsplit : ∀ t : Fin (blockB n + 1),
                vA (F := F) n p.i.val t.val x * vB (F := F) n p.i.val t.val y * vC (F := F) n p.i.val t.val p =
                (if t = ⟨0, Nat.succ_pos (blockB n)⟩ then vA n p.i.val t.val x * vB n p.i.val t.val y else 0) -
                (if t = ⟨p.j.val - blockA n + 1, by omega⟩ then vA n p.i.val t.val x * vB n p.i.val t.val y else 0) := by
              intro t
              unfold vC
              rw [my_if_neg hpA, my_if_pos hpAB]
              simp only [↓reduceIte]
              rw [Field.mul_sub]
              have h0 : t.val = 0 ↔ t = ⟨0, Nat.succ_pos (blockB n)⟩ := ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
              have hk1 : t.val = p.j.val - blockA n + 1 ↔ t = ⟨p.j.val - blockA n + 1, by omega⟩ := ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
              congr 1
              · rw [ite_congr (propext h0) (fun _ => rfl) (fun _ => rfl)]
                by_cases ht : t = ⟨0, Nat.succ_pos (blockB n)⟩ <;> simp only [ht, ↓reduceIte, Field.mul_one, Field.mul_zero]
              · rw [ite_congr (propext hk1) (fun _ => rfl) (fun _ => rfl)]
                by_cases ht : t = ⟨p.j.val - blockA n + 1, by omega⟩ <;> simp only [ht, ↓reduceIte, Field.mul_one, Field.mul_zero]
            rw [finSum_congr hsplit, finSum_sub, finSum_ite_eq, finSum_ite_eq]
          · simp only [hi, ↓reduceIte]
            have hne : i.val ≠ p.i.val := fun h => hi (Fin.ext h)
            rw [finSum_congr (g := fun _ => (0 : F))]
            · exact finSum_const_zero _
            · intro t; unfold vC
              rw [my_if_neg hpA, my_if_pos hpAB,
                  my_if_neg hne, Field.mul_zero]
      rw [hF1, hF2, hF3, hF4, Field.add_zero, Field.add_zero, Field.add_zero]
      have hcross := vertex_cross_eval (F := F) n p.i.val (p.j.val - blockA n) hpAB.1 hk x y hle
      rw [hpj_eq] at hcross
      exact hcross
    · -- Regime 3: `B`-slice `blockA n ≤ p.i < p.j < n`!
      have hpiB : blockA n ≤ p.i.val := by have := p.hij; omega
      have hpjB : blockA n ≤ p.j.val := by have := p.hij; omega
      have hrs : p.i.val - blockA n < p.j.val - blockA n := by have := p.hij; omega
      have hsb : p.j.val - blockA n < blockB n := by have := p.j.isLt; omega
      have hrb : p.i.val - blockA n < blockB n := by omega
      have hra : p.i.val - blockA n < blockA n := by omega
      have hsa : p.j.val - blockA n < blockA n := by omega
      have hpi_eq : blockA n + (p.i.val - blockA n) = p.i.val := by omega
      have hpj_eq : blockA n + (p.j.val - blockA n) = p.j.val := by omega
      let q : Pair (blockB n) := ⟨⟨p.i.val - blockA n, hrb⟩, ⟨p.j.val - blockA n, hsb⟩, hrs⟩
      have hwp : halfWt n p.i + halfWt n p.j = (p.i.val - blockA n + 1) + (p.j.val - blockA n + 1) := by
        unfold halfWt
        have h1 : ¬ (p.i.val < blockA n) := by omega
        have h2' : ¬ (p.j.val < blockA n) := by omega
        simp only [h1, h2', ↓reduceIte]
      rw [hwp] at hle ⊢
      have hF4 : finSum (r4 n) (fun m => uOddA (F := F) n m.val x * uOddB (F := F) n m.val y * uOddC (F := F) n m.val p) = 0 := by
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_const_zero _
        · intro m; unfold uOddC
          have hne : p.j.val ≠ blockB n := by omega
          simp only [hne, and_false, ↓reduceIte, Field.mul_zero]
      have hF2 : finSum (choose2 (blockB n)) (fun m =>
          pPlusA (F := F) n (finToPair (blockB n) m) x * pPlusB (F := F) n (finToPair (blockB n) m) y * pPlusC (F := F) n (finToPair (blockB n) m) p) =
          two F * (pPlusA (F := F) n q x * pPlusB (F := F) n q y) := by
        rw [finSum_congr (g := fun m =>
          if m = pairToFin q then two F * (pPlusA (F := F) n q x * pPlusB (F := F) n q y) else 0)]
        · rw [finSum_ite_eq]
        · intro m
          by_cases hm : m = pairToFin q
          · subst hm; simp only [↓reduceIte, finToPair_pairToFin]
            unfold pPlusC
            have hne1 : ¬ (p.i.val = p.i.val - blockA n ∧ p.j.val = p.j.val - blockA n) := by intro ⟨hi', _⟩; omega
            have heq2 : p.i.val = blockA n + (p.i.val - blockA n) ∧ p.j.val = blockA n + (p.j.val - blockA n) :=
              ⟨hpi_eq.symm, hpj_eq.symm⟩
            dsimp only [q]
            rw [my_if_neg hne1, my_if_pos heq2, Field.mul_comm _ (two F)]
          · simp only [hm, ↓reduceIte]
            unfold pPlusC
            have hne1 : ¬ (p.i.val = (finToPair (blockB n) m).i.val ∧ p.j.val = (finToPair (blockB n) m).j.val) := by
              intro ⟨hi', _⟩; have := (finToPair (blockB n) m).i.isLt; omega
            have hne2 : ¬ (p.i.val = blockA n + (finToPair (blockB n) m).i.val ∧ p.j.val = blockA n + (finToPair (blockB n) m).j.val) := by
              intro ⟨hi', hj'⟩
              have hq : finToPair (blockB n) m = q := Pair.ext_val (Fin.ext (by dsimp [q]; omega)) (Fin.ext (by dsimp [q]; omega))
              exact hm (by rw [← hq, pairToFin_finToPair])
            simp only [hne1, hne2, ↓reduceIte, Field.mul_zero]
      have hF3 : finSum (choose2 (blockB n)) (fun m =>
          pMinusA (F := F) n (finToPair (blockB n) m) x * pMinusB (F := F) n (finToPair (blockB n) m) y * pMinusC (F := F) n (finToPair (blockB n) m) p) =
          two F * (pMinusA (F := F) n q x * pMinusB (F := F) n q y) := by
        rw [finSum_congr (g := fun m =>
          if m = pairToFin q then two F * (pMinusA (F := F) n q x * pMinusB (F := F) n q y) else 0)]
        · rw [finSum_ite_eq]
        · intro m
          by_cases hm : m = pairToFin q
          · subst hm; simp only [↓reduceIte, finToPair_pairToFin]
            unfold pMinusC
            have hne1 : ¬ (p.i.val = p.i.val - blockA n ∧ p.j.val = p.j.val - blockA n) := by intro ⟨hi', _⟩; omega
            have heq2 : p.i.val = blockA n + (p.i.val - blockA n) ∧ p.j.val = blockA n + (p.j.val - blockA n) :=
              ⟨hpi_eq.symm, hpj_eq.symm⟩
            dsimp only [q]
            rw [my_if_neg hne1, my_if_pos heq2, Field.mul_comm _ (two F)]
          · simp only [hm, ↓reduceIte]
            unfold pMinusC
            have hne1 : ¬ (p.i.val = (finToPair (blockB n) m).i.val ∧ p.j.val = (finToPair (blockB n) m).j.val) := by
              intro ⟨hi', _⟩; have := (finToPair (blockB n) m).i.isLt; omega
            have hne2 : ¬ (p.i.val = blockA n + (finToPair (blockB n) m).i.val ∧ p.j.val = blockA n + (finToPair (blockB n) m).j.val) := by
              intro ⟨hi', hj'⟩
              have hq : finToPair (blockB n) m = q := Pair.ext_val (Fin.ext (by dsimp [q]; omega)) (Fin.ext (by dsimp [q]; omega))
              exact hm (by rw [← hq, pairToFin_finToPair])
            simp only [hne1, hne2, ↓reduceIte, Field.mul_zero]
      have hF1 : finSum (blockA n) (fun i => finSum (blockB n + 1) (fun t =>
          vA (F := F) n i.val t.val x * vB (F := F) n i.val t.val y * vC (F := F) n i.val t.val p)) =
          two F * (vA (F := F) n (p.i.val - blockA n) 0 x * vB (F := F) n (p.i.val - blockA n) 0 y +
                   vA (F := F) n (p.i.val - blockA n) (p.i.val - blockA n + 1) x * vB (F := F) n (p.i.val - blockA n) (p.i.val - blockA n + 1) y -
                   (vA (F := F) n (p.j.val - blockA n) 0 x * vB (F := F) n (p.j.val - blockA n) 0 y +
                    vA (F := F) n (p.j.val - blockA n) (p.i.val - blockA n + 1) x * vB (F := F) n (p.j.val - blockA n) (p.i.val - blockA n + 1) y)) := by
        have hinner : ∀ i : Fin (blockA n),
            finSum (blockB n + 1) (fun t => vA (F := F) n i.val t.val x * vB (F := F) n i.val t.val y * vC (F := F) n i.val t.val p) =
            (vA (F := F) n i.val 0 x * vB (F := F) n i.val 0 y +
             vA (F := F) n i.val (p.i.val - blockA n + 1) x * vB (F := F) n i.val (p.i.val - blockA n + 1) y) *
              ((if i.val = p.i.val - blockA n then two F else 0) - (if i.val = p.j.val - blockA n then two F else 0)) := by
          intro i
          have hsplit : ∀ t : Fin (blockB n + 1),
              vA (F := F) n i.val t.val x * vB (F := F) n i.val t.val y * vC (F := F) n i.val t.val p =
              (if t = ⟨0, Nat.succ_pos (blockB n)⟩ then
                vA n i.val t.val x * vB n i.val t.val y * ((if i.val = p.i.val - blockA n then two F else 0) - (if i.val = p.j.val - blockA n then two F else 0))
               else 0) +
              (if t = ⟨p.i.val - blockA n + 1, by omega⟩ then
                vA n i.val t.val x * vB n i.val t.val y * ((if i.val = p.i.val - blockA n then two F else 0) - (if i.val = p.j.val - blockA n then two F else 0))
               else 0) := by
            intro t
            unfold vC
            simp only [hpA, hpAB, ↓reduceIte]
            by_cases ht0 : t = ⟨0, Nat.succ_pos (blockB n)⟩
            · subst ht0
              have hne : (⟨0, Nat.succ_pos (blockB n)⟩ : Fin (blockB n + 1)) ≠ ⟨p.i.val - blockA n + 1, by omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              simp only [hne, true_or, ↓reduceIte, Field.add_zero]
            · by_cases htr : t = ⟨p.i.val - blockA n + 1, by omega⟩
              · subst htr
                simp only [ht0, or_true, ↓reduceIte, Field.zero_add]
              · have hnot : ¬ (t.val = 0 ∨ t.val = p.i.val - blockA n + 1) := by
                  rintro (h0 | hr1)
                  · exact ht0 (Fin.ext h0)
                  · exact htr (Fin.ext hr1)
                simp only [ht0, htr, hnot, ↓reduceIte, Field.mul_zero, Field.add_zero]
          rw [finSum_congr hsplit, finSum_add, finSum_ite_eq, finSum_ite_eq, ← Field.right_distrib]
        rw [finSum_congr hinner]
        have hsplit2 : ∀ i : Fin (blockA n),
            (vA (F := F) n i.val 0 x * vB (F := F) n i.val 0 y +
             vA (F := F) n i.val (p.i.val - blockA n + 1) x * vB (F := F) n i.val (p.i.val - blockA n + 1) y) *
              ((if i.val = p.i.val - blockA n then two F else 0) - (if i.val = p.j.val - blockA n then two F else 0)) =
            (if i = ⟨p.i.val - blockA n, hra⟩ then
              two F * (vA n i.val 0 x * vB n i.val 0 y + vA n i.val (p.i.val - blockA n + 1) x * vB n i.val (p.i.val - blockA n + 1) y)
             else 0) -
            (if i = ⟨p.j.val - blockA n, hsa⟩ then
              two F * (vA n i.val 0 x * vB n i.val 0 y + vA n i.val (p.i.val - blockA n + 1) x * vB n i.val (p.i.val - blockA n + 1) y)
             else 0) := by
          intro i
          rw [Field.mul_sub]
          have h1 : i.val = p.i.val - blockA n ↔ i = ⟨p.i.val - blockA n, hra⟩ := ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
          have h2' : i.val = p.j.val - blockA n ↔ i = ⟨p.j.val - blockA n, hsa⟩ := ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
          congr 1
          · rw [ite_congr (propext h1) (fun _ => rfl) (fun _ => rfl)]
            by_cases h : i = ⟨p.i.val - blockA n, hra⟩ <;> simp only [h, ↓reduceIte, Field.mul_zero, Field.mul_comm _ (two F)]
          · rw [ite_congr (propext h2') (fun _ => rfl) (fun _ => rfl)]
            by_cases h : i = ⟨p.j.val - blockA n, hsa⟩ <;> simp only [h, ↓reduceIte, Field.mul_zero, Field.mul_comm _ (two F)]
        rw [finSum_congr hsplit2, finSum_sub, finSum_ite_eq, finSum_ite_eq, ← Field.mul_sub]
      rw [hF1, hF2, hF3, hF4, Field.add_zero]
      have h6term :
          two F * (vA (F := F) n (p.i.val - blockA n) 0 x * vB (F := F) n (p.i.val - blockA n) 0 y +
                   vA (F := F) n (p.i.val - blockA n) (p.i.val - blockA n + 1) x * vB (F := F) n (p.i.val - blockA n) (p.i.val - blockA n + 1) y -
                   (vA (F := F) n (p.j.val - blockA n) 0 x * vB (F := F) n (p.j.val - blockA n) 0 y +
                    vA (F := F) n (p.j.val - blockA n) (p.i.val - blockA n + 1) x * vB (F := F) n (p.j.val - blockA n) (p.i.val - blockA n + 1) y)) +
          two F * (pPlusA (F := F) n q x * pPlusB (F := F) n q y) +
          two F * (pMinusA (F := F) n q x * pMinusB (F := F) n q y) =
          dlt x (blockA n + (p.i.val - blockA n)) * dlt y (blockA n + (p.j.val - blockA n)) -
          dlt x (blockA n + (p.j.val - blockA n)) * dlt y (blockA n + (p.i.val - blockA n)) -
          dlt x (blockA n + (p.j.val - blockA n)) * dlt y (blockA n + (p.j.val - blockA n)) := by
        have hre : ∀ u v w : F, u + v + w = v + w + u := fun u v w => by
          rw [Field.add_comm (u + v) w, ← Field.add_assoc, Field.add_comm w u,
              Field.add_assoc u w v, Field.add_comm u (w + v), Field.add_comm w v]
        rw [hre]
        unfold pPlusA pPlusB pMinusA pMinusB vA vB
        dsimp only [q]
        have hs1 : 1 ≤ p.j.val - blockA n ∧ p.j.val - blockA n < blockB n := ⟨by omega, hsb⟩
        have hsr_not : ¬ (1 ≤ p.j.val - blockA n ∧ p.j.val - blockA n < blockB n ∧ p.j.val - blockA n ≤ p.i.val - blockA n) := by omega
        have hr_ne0 : p.i.val - blockA n + 1 ≠ 0 := Nat.succ_ne_zero _
        have hr_sub : p.i.val - blockA n + 1 - 1 = p.i.val - blockA n := Nat.add_sub_cancel _ 1
        by_cases hr0 : p.i.val - blockA n = 0
        · rw [hr0]
          have hr_not1 : ¬ (1 ≤ (0 : Nat)) := by omega
          have hr_not2 : ¬ (1 ≤ (0 : Nat) ∧ 0 < blockB n) := by omega
          have hr_not3 : ¬ (1 ≤ (0 : Nat) ∧ 0 < blockB n ∧ 0 ≤ 0) := by omega
          have h01 : (0 : Nat) + 1 ≠ 0 := Nat.succ_ne_zero 0
          have h0s : (0 : Nat) + 1 - 1 = 0 := rfl
          have hsr0 : ¬ (1 ≤ p.j.val - blockA n ∧ p.j.val - blockA n < blockB n ∧ p.j.val - blockA n ≤ 0) := by omega
          simp only [h0s, ↓reduceIte, my_if_neg hr_not1, my_if_neg hr_not2, my_if_neg hr_not3,
                     my_if_pos hs1, my_if_neg hsr0, my_if_neg h01, Field.add_zero]
          exact matched_B_alg_r0 h2 (dlt x 0) (dlt y 0) (dlt x (p.j.val - blockA n)) (dlt y (p.j.val - blockA n))
            (dlt x (blockA n + 0)) (dlt y (blockA n + 0))
            (dlt x (blockA n + (p.j.val - blockA n))) (dlt y (blockA n + (p.j.val - blockA n)))
        · have hr1 : 1 ≤ p.i.val - blockA n := by omega
          have hr2 : 1 ≤ p.i.val - blockA n ∧ p.i.val - blockA n < blockB n := ⟨hr1, hrb⟩
          have hr3 : 1 ≤ p.i.val - blockA n ∧ p.i.val - blockA n < blockB n ∧ p.i.val - blockA n ≤ p.i.val - blockA n :=
            ⟨hr1, hrb, Nat.le_refl _⟩
          simp only [hr_sub, ↓reduceIte, my_if_pos hr1, my_if_pos hr2, my_if_pos hr3,
                     my_if_pos hs1, my_if_neg hsr_not, my_if_neg hr_ne0, Field.add_zero]
          exact matched_B_alg_rpos h2 (dlt x (p.i.val - blockA n)) (dlt y (p.i.val - blockA n))
            (dlt x (p.j.val - blockA n)) (dlt y (p.j.val - blockA n))
            (dlt x (blockA n + (p.i.val - blockA n))) (dlt y (blockA n + (p.i.val - blockA n)))
            (dlt x (blockA n + (p.j.val - blockA n))) (dlt y (blockA n + (p.j.val - blockA n)))
      rw [h6term, hpi_eq, hpj_eq]
      have hss : dlt (F := F) x p.j.val * dlt (F := F) y p.j.val = 0 := by
        by_cases hx : x.val = p.j.val
        · by_cases hy : y.val = p.j.val
          · have hwx : halfWt n x = p.j.val - blockA n + 1 := by
              unfold halfWt; have hge : ¬ (x.val < blockA n) := by omega
              simp only [hge, ↓reduceIte]; omega
            have hwy : halfWt n y = p.j.val - blockA n + 1 := by
              unfold halfWt; have hge : ¬ (y.val < blockA n) := by omega
              simp only [hge, ↓reduceIte]; omega
            omega
          · rw [dlt_eq_zero hy, Field.mul_zero]
        · rw [dlt_eq_zero hx, Field.zero_mul]
      rw [hss, Field.sub_zero]
      by_cases heq : halfWt n x + halfWt n y = (p.i.val - blockA n + 1) + (p.j.val - blockA n + 1)
      · simp only [heq, ↓reduceIte]
      · simp only [heq, ↓reduceIte]
        have h1 : dlt (F := F) x p.i.val * dlt (F := F) y p.j.val = 0 := by
          by_cases hx : x.val = p.i.val
          · by_cases hy : y.val = p.j.val
            · have hwx : halfWt n x = p.i.val - blockA n + 1 := by
                unfold halfWt; have hge : ¬ (x.val < blockA n) := by omega
                simp only [hge, ↓reduceIte]; omega
              have hwy : halfWt n y = p.j.val - blockA n + 1 := by
                unfold halfWt; have hge : ¬ (y.val < blockA n) := by omega
                simp only [hge, ↓reduceIte]; omega
              omega
            · rw [dlt_eq_zero hy, Field.mul_zero]
          · rw [dlt_eq_zero hx, Field.zero_mul]
        have h2' : dlt (F := F) x p.j.val * dlt (F := F) y p.i.val = 0 := by
          by_cases hx : x.val = p.j.val
          · by_cases hy : y.val = p.i.val
            · have hwx : halfWt n x = p.j.val - blockA n + 1 := by
                unfold halfWt; have hge : ¬ (x.val < blockA n) := by omega
                simp only [hge, ↓reduceIte]; omega
              have hwy : halfWt n y = p.i.val - blockA n + 1 := by
                unfold halfWt; have hge : ¬ (y.val < blockA n) := by omega
                simp only [hge, ↓reduceIte]; omega
              omega
            · rw [dlt_eq_zero hy, Field.mul_zero]
          · rw [dlt_eq_zero hx, Field.zero_mul]
        rw [h1, h2', Field.sub_self]

end Construction

/-! ## Theorem 3 & Corollary: Exact All-`n` Border Rank and Linear Separation -/

/-- **THEOREM 3 (Upper Bound, `wedge_border_ub_all_n`):**
For EVERY field `F` with `char F ≠ 2` and EVERY `n ≥ 2`, the algebraic border rank of
`wedge_n` satisfies `R_bar_F(wedge_n) ≤ ⌈n² / 2⌉ = ⌊(n² + 1) / 2⌋` (witnessed by an
explicit `ℤ[1/2][t]` curve of linear degree `D = 2 * (n / 2)`). -/
theorem wedge_border_ub_all_n (h2 : Field.CharNeTwo F) (n : Nat) :
    HasBorderRank n (wedgeTensor (F := F) n) ((n * n + 1) / 2) := by
  rw [← rTot_eq n]
  refine hasBorderRank_of_weighted n (rTot n) (2 * blockB n) (halfWt n)
    (halfWt_pair_le n) (wedgeTensor n) (wedgeTensor_wt_eq n) (allA n) (allB n) (allC n) ?_ ?_
  · intro x y p hlt
    have hev := all_weighted_eval n h2 x y p (Nat.le_of_lt hlt)
    have hne : halfWt n x + halfWt n y ≠ halfWt n p.i + halfWt n p.j := Nat.ne_of_lt hlt
    rw [hev]; simp only [hne, ↓reduceIte]
  · intro x y p heq
    have hev := all_weighted_eval n h2 x y p (Nat.le_of_eq heq)
    rw [hev]; simp only [heq, ↓reduceIte]

/-- **MAIN THEOREM (Exact All-`n` Border Rank, `wedge_exact_border_rank_all_n`):**
For EVERY field `F` with `char F ≠ 2` and EVERY `n ≥ 2`, the exact algebraic border rank of
the canonical exterior product `wedge_n : F^n × F^n → Λ²(F^n)` is `⌈n² / 2⌉ = ⌊(n² + 1) / 2⌋`. -/
theorem wedge_exact_border_rank_all_n (h2 : Field.CharNeTwo F) (n : Nat) (hn : 2 ≤ n) :
    HasBorderRank n (wedgeTensor (F := F) n) ((n * n + 1) / 2) ∧
    ∀ r : Nat, HasBorderRank n (wedgeTensor (F := F) n) r → (n * n + 1) / 2 ≤ r :=
  ⟨wedge_border_ub_all_n h2 n, fun r hr => koszul_border_lb_all_n h2 n r hn hr⟩

/-- Exact arithmetic identity for the rank-minus-border-rank gap:
`(C(n, 2) + n - 1) - ⌈n² / 2⌉ = ⌊n / 2⌋ - 1` for all `n ≥ 2`. -/
theorem rank_minus_border_gap_nat (n : Nat) (hn : 2 ≤ n) :
    (choose2 n + n - 1) - (n * n + 1) / 2 = n / 2 - 1 := by
  have h2c := two_mul_choose2 n
  have h1 : 2 * choose2 n = n * n - n := by
    rw [h2c, Nat.mul_sub, Nat.mul_one]
  have hnn : n ≤ n * n := by
    calc n = n * 1 := (Nat.mul_one n).symm
      _ ≤ n * n := Nat.mul_le_mul_left n (by omega)
  omega

/-- **COROLLARY (Exact Linear All-`n` Separation, `wedge_rank_border_separation_all_n`):**
For EVERY field `F` with `char F ≠ 2` and EVERY `n ≥ 2`:
* `R_F(wedge_n) = C(n, 2) + n - 1` (exact tensor rank),
* `R_bar_F(wedge_n) = ⌈n² / 2⌉` (exact border rank),
* `R_F(wedge_n) - R_bar_F(wedge_n) = ⌊n / 2⌋ - 1`,
and for EVERY `n ≥ 4`, strict separation `R_bar_F(wedge_n) < R_F(wedge_n)` holds with exact gap
`⌊n / 2⌋ - 1 ≥ 1`. -/
theorem wedge_rank_border_separation_all_n (h2 : Field.CharNeTwo F) (n : Nat) (hn : 2 ≤ n) :
    HasTensorRank n (wedgeTensor (F := F) n) (choose2 n + n - 1) ∧
    (∀ r : Nat, HasTensorRank n (wedgeTensor (F := F) n) r → choose2 n + n - 1 ≤ r) ∧
    HasBorderRank n (wedgeTensor (F := F) n) ((n * n + 1) / 2) ∧
    (∀ r : Nat, HasBorderRank n (wedgeTensor (F := F) n) r → (n * n + 1) / 2 ≤ r) ∧
    (choose2 n + n - 1) - (n * n + 1) / 2 = n / 2 - 1 ∧
    (4 ≤ n → (n * n + 1) / 2 < choose2 n + n - 1) := by
  have hR := wedge_exact_rank_all_fields (F := F) n hn
  have hB := wedge_exact_border_rank_all_n (F := F) h2 n hn
  have hgap := rank_minus_border_gap_nat n hn
  refine ⟨hR.1, hR.2, hB.1, hB.2, hgap, fun h4 => ?_⟩
  omega

/-- Concrete non-vacuity specialization over `ℚ` (`QRat`):
at `n = 4, 5, 6, 7, 8`, exact border ranks are `8 < 9`, `13 < 14`, `18 < 20`, `25 < 27`, `32 < 35`. -/
theorem qrat_concrete_separations :
    (HasBorderRank 4 (wedgeTensor (F := QRat) 4) 8 ∧
      ∀ r, HasBorderRank 4 (wedgeTensor (F := QRat) 4) r → 8 ≤ r) ∧
    (HasBorderRank 5 (wedgeTensor (F := QRat) 5) 13 ∧
      ∀ r, HasBorderRank 5 (wedgeTensor (F := QRat) 5) r → 13 ≤ r) ∧
    (HasBorderRank 6 (wedgeTensor (F := QRat) 6) 18 ∧
      ∀ r, HasBorderRank 6 (wedgeTensor (F := QRat) 6) r → 18 ≤ r) ∧
    (HasBorderRank 7 (wedgeTensor (F := QRat) 7) 25 ∧
      ∀ r, HasBorderRank 7 (wedgeTensor (F := QRat) 7) r → 25 ≤ r) ∧
    (HasBorderRank 8 (wedgeTensor (F := QRat) 8) 32 ∧
      ∀ r, HasBorderRank 8 (wedgeTensor (F := QRat) 8) r → 32 ≤ r) :=
  ⟨wedge_exact_border_rank_all_n QRat.charNeTwo 4 (by omega),
   wedge_exact_border_rank_all_n QRat.charNeTwo 5 (by omega),
   wedge_exact_border_rank_all_n QRat.charNeTwo 6 (by omega),
   wedge_exact_border_rank_all_n QRat.charNeTwo 7 (by omega),
   wedge_exact_border_rank_all_n QRat.charNeTwo 8 (by omega)⟩

end ExactBorderUB

end WedgeRank
