/-
Copyright (c) 2026 Keven Crick · SPDX-License-Identifier: Apache-2.0
THEOREM 1 (All-n Exact Tensor Rank over Every Field F):
  For every field F (of arbitrary characteristic, including char F = 2)
  and every n ≥ 2, the canonical exterior product wedge_n : F^n × F^n → Λ²(F^n)
  has exact tensor rank R_F(wedge_n) = C(n, 2) + n - 1.
-/
import WedgeRank.LinAlg

namespace WedgeRank

section ExactRank
variable {F : Type} [Field F]

/-! ## Canonical exterior product tensor `wedgeTensor` and tensor rank -/

/-- Canonical alternating basis matrix `S_{p} = E_{p.i, p.j} - E_{p.j, p.i}` for `p : Pair n`. -/
def altBasis (n : Nat) (p : Pair n) (coord : Fin n × Fin n) : F :=
  if coord.1 = p.i ∧ coord.2 = p.j then 1
  else if coord.1 = p.j ∧ coord.2 = p.i then -(1 : F)
  else 0

/-- Canonical exterior product 3-tensor `T_{wedge_n} ∈ F^n ⊗ F^n ⊗ F^{Pair n}`. -/
def wedgeTensor (n : Nat) (i j : Fin n) (p : Pair n) : F :=
  altBasis n p (i, j)

/-- Exact ordinary tensor rank upper bound `R_F(T) ≤ r`: `T` is a sum of `r` rank-1 tensors. -/
def HasTensorRank (n : Nat) (T : Fin n → Fin n → Pair n → F) (r : Nat) : Prop :=
  ∃ (a b : Fin r → Fin n → F) (c : Fin r → Pair n → F),
    ∀ (i j : Fin n) (p : Pair n),
      T i j p = finSum r (fun k => a k i * b k j * c k p)

theorem altBasis_isAlt (n : Nat) (p : Pair n) : IsAlt n (altBasis (F := F) n p) := by
  have hne : p.i ≠ p.j := fun h => Nat.ne_of_lt p.hij (congrArg Fin.val h)
  constructor
  · intro i
    unfold altBasis
    have h1 : ¬ (i = p.i ∧ i = p.j) := fun ⟨h1, h2⟩ => hne (h1.symm.trans h2)
    have h2 : ¬ (i = p.j ∧ i = p.i) := fun ⟨h1, h2⟩ => hne (h2.symm.trans h1)
    simp only [h1, h2, ↓reduceIte]
  · intro i j
    unfold altBasis
    by_cases h1 : i = p.i ∧ j = p.j
    · rcases h1 with ⟨rfl, rfl⟩
      have hne' : p.j ≠ p.i := Ne.symm hne
      simp only [hne', false_and, and_self, ↓reduceIte]
    · by_cases h2 : i = p.j ∧ j = p.i
      · rcases h2 with ⟨rfl, rfl⟩
        simp only [hne, and_false, and_self, ↓reduceIte, Field.neg_neg]
      · have h1' : ¬ (j = p.i ∧ i = p.j) := fun ⟨ha, hb⟩ => h2 ⟨hb, ha⟩
        have h2' : ¬ (j = p.j ∧ i = p.i) := fun ⟨ha, hb⟩ => h1 ⟨hb, ha⟩
        simp only [h1, h2, h1', h2', ↓reduceIte, Field.neg_zero]

/-- Every alternating `n × n` matrix is a `pairSum` of `altBasis n p` (characteristic-free). -/
theorem isAlt_eq_pairSum (n : Nat) (M : Fin n × Fin n → F) (hM : IsAlt n M)
    (coord : Fin n × Fin n) :
    M coord = pairSum n (fun p => M (p.i, p.j) * altBasis n p coord) := by
  rcases coord with ⟨i, j⟩
  rcases Nat.lt_trichotomy i.val j.val with hij | heq | hji
  · let q : Pair n := ⟨i, j, hij⟩
    have hcongr : pairSum n (fun p => M (p.i, p.j) * altBasis n p (i, j)) =
                  pairSum n (fun p => if p = q then M (p.i, p.j) else 0) := by
      unfold pairSum; apply finSum_congr; intro k
      dsimp only
      generalize finToPair n k = p
      by_cases hpq : p = q
      · rw [hpq]; simp only [↓reduceIte, altBasis, q, and_self, Field.mul_one]
      · simp only [hpq, ↓reduceIte]
        unfold altBasis
        have h1 : ¬ (i = p.i ∧ j = p.j) := fun ⟨ha, hb⟩ => hpq (Pair.ext_val ha.symm hb.symm)
        have h2 : ¬ (i = p.j ∧ j = p.i) := fun ⟨ha, hb⟩ => by
          have := p.hij; have hia := congrArg Fin.val ha; have hjb := congrArg Fin.val hb; omega
        simp only [h1, h2, ↓reduceIte, Field.mul_zero]
    rw [hcongr, pairSum_ite_eq]
  · have hij : i = j := Fin.ext heq
    subst hij
    rw [hM.1 i]
    symm
    unfold pairSum
    rw [finSum_congr (g := fun _ => (0 : F))]
    · exact finSum_const_zero (choose2 n)
    · intro k; dsimp only
      rw [(altBasis_isAlt n (finToPair n k)).1 i, Field.mul_zero]
  · let q : Pair n := ⟨j, i, hji⟩
    have hcongr : pairSum n (fun p => M (p.i, p.j) * altBasis n p (i, j)) =
                  pairSum n (fun p => if p = q then -M (p.i, p.j) else 0) := by
      unfold pairSum; apply finSum_congr; intro k
      dsimp only
      generalize finToPair n k = p
      by_cases hpq : p = q
      · rw [hpq]
        have hne : i ≠ j := fun h => Nat.ne_of_lt hji (congrArg Fin.val h).symm
        have h1 : ¬ (i = j ∧ j = i) := fun ⟨ha, _⟩ => hne ha
        simp only [↓reduceIte, altBasis, q, h1, and_self, Field.mul_neg, Field.mul_one]
      · simp only [hpq, ↓reduceIte]
        unfold altBasis
        have h1 : ¬ (i = p.i ∧ j = p.j) := fun ⟨ha, hb⟩ => by
          have := p.hij; have hia := congrArg Fin.val ha; have hjb := congrArg Fin.val hb; omega
        have h2 : ¬ (i = p.j ∧ j = p.i) := fun ⟨ha, hb⟩ => hpq (Pair.ext_val hb.symm ha.symm)
        simp only [h1, h2, ↓reduceIte, Field.mul_zero]
    rw [hcongr, pairSum_ite_eq]
    change M (i, j) = -M (j, i)
    rw [hM.2 i j, Field.neg_neg]

/-- Transitivity of `InSpan` for `finSum` combinations. -/
theorem inSpan_finSum {I : Type} {r m : Nat} (gens : Fin r → (I → F))
    (f : Fin m → (I → F)) (c : Fin m → F)
    (hf : ∀ k : Fin m, InSpan gens (f k)) :
    InSpan gens (fun idx => finSum m (fun k => c k * f k idx)) := by
  let d : Fin m → Fin r → F := fun k => Classical.choose (hf k)
  have hd : ∀ k idx, f k idx = linComb r (d k) gens idx := fun k => Classical.choose_spec (hf k)
  refine ⟨fun j => finSum m (fun k => c k * d k j), fun idx => ?_⟩
  unfold linComb
  calc finSum m (fun k => c k * f k idx)
      = finSum m (fun k => c k * finSum r (fun j => d k j * gens j idx)) := by
        apply finSum_congr; intro k; rw [hd k idx]; rfl
    _ = finSum m (fun k => finSum r (fun j => (c k * d k j) * gens j idx)) := by
        apply finSum_congr; intro k
        rw [← finSum_mul_left]
        apply finSum_congr; intro j; exact (Field.mul_assoc _ _ _).symm
    _ = finSum r (fun j => finSum m (fun k => (c k * d k j) * gens j idx)) :=
        finSum_swap m r _
    _ = finSum r (fun j => finSum m (fun k => c k * d k j) * gens j idx) := by
        apply finSum_congr; intro j; exact finSum_mul_right m _ _

theorem inSpan_of_isAlt {n r : Nat} (gens : Fin r → (Fin n × Fin n → F))
    (hbasis : ∀ p : Pair n, InSpan gens (altBasis n p))
    (M : Fin n × Fin n → F) (hM : IsAlt n M) : InSpan gens M := by
  have h1 := inSpan_finSum gens (fun k => altBasis n (finToPair n k))
    (fun k => M ((finToPair n k).i, (finToPair n k).j)) (fun k => hbasis (finToPair n k))
  rcases h1 with ⟨c, hc⟩
  refine ⟨c, fun coord => ?_⟩
  rw [isAlt_eq_pairSum n M hM coord]
  exact hc coord

/-! ## Theorem 1a: All-`n` Lower Bound `R_F(wedge_n) ≥ C(n, 2) + n - 1` (Every Field `F`) -/

/-- Core induction: any `r` rank-1 `m × m` matrices spanning `Alt_m(F)` satisfy
`choose2 m + m - 1 ≤ r` (for all `m ≥ 1`, over EVERY field `F`). -/
theorem alt_span_rank_lb :
    ∀ (m : Nat), 1 ≤ m →
      ∀ (r : Nat) (a b : Fin r → Fin m → F),
        (∀ p : Pair m, InSpan (fun k => outer (a k) (b k)) (altBasis m p)) →
        choose2 m + m - 1 ≤ r
  | 0, hm, _, _, _, _ => absurd hm (by omega)
  | 1, _, _, _, _, _ => by simp only [choose2_one]; omega
  | n + 2, _, r, a, b, hspan => by
    have hm1 : 1 ≤ n + 1 := by omega
    let last : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    let p0 : Pair (n + 2) := ⟨⟨0, by omega⟩, last, by dsimp [last]; omega⟩
    rcases hspan p0 with ⟨c0, hc0⟩
    have hex0 : ∃ k0 : Fin r, ∃ i0 j0 : Fin (n + 2), a k0 i0 ≠ 0 ∧ b k0 j0 ≠ 0 := by
      apply Classical.byContradiction
      intro hall
      have hzero : ∀ k : Fin r, outer (a k) (b k) (⟨0, by omega⟩, last) = 0 := by
        intro k; unfold outer
        by_cases ha : a k ⟨0, by omega⟩ = 0
        · rw [ha, Field.zero_mul]
        · by_cases hb : b k last = 0
          · rw [hb, Field.mul_zero]
          · exact absurd ⟨k, ⟨0, by omega⟩, last, ha, hb⟩ hall
      have h1 := hc0 (⟨0, by omega⟩, last)
      have hne : (⟨0, by omega⟩ : Fin (n + 2)) = p0.i ∧ last = p0.j := ⟨rfl, rfl⟩
      simp only [altBasis, hne, linComb] at h1
      rw [finSum_congr (g := fun _ => (0 : F))] at h1
      · rw [finSum_const_zero] at h1; exact Field.one_ne_zero h1
      · intro k; rw [hzero k, Field.mul_zero]
    rcases hex0 with ⟨k0, i0, j0, ha0, hb0⟩
    obtain ⟨P, Pinv, hPPinv, hPinvP, hPa0⟩ := exists_sendToLast (a k0) ⟨i0, ha0⟩
    let a' : Fin r → Fin (n + 2) → F := fun k => matVec P (a k)
    let b' : Fin r → Fin (n + 2) → F := fun k => matVec P (b k)
    let M' : Fin r → (Fin (n + 2) × Fin (n + 2) → F) := fun k => outer (a' k) (b' k)
    have hb'0 : ∃ j1 : Fin (n + 2), b' k0 j1 ≠ 0 := by
      apply Classical.byContradiction
      intro hall
      have hbz : ∀ j, b' k0 j = 0 := fun j =>
        Classical.byContradiction (fun h => hall ⟨j, h⟩)
      have hrec : matVec Pinv (b' k0) j0 = b k0 j0 := by
        unfold matVec
        calc finSum (n + 2) (fun s => Pinv j0 s * finSum (n + 2) (fun t => P s t * b k0 t))
            = finSum (n + 2) (fun s => finSum (n + 2) (fun t => (Pinv j0 s * P s t) * b k0 t)) := by
              apply finSum_congr; intro s; rw [← finSum_mul_left]
              apply finSum_congr; intro t; exact (Field.mul_assoc _ _ _).symm
          _ = finSum (n + 2) (fun t => finSum (n + 2) (fun s => (Pinv j0 s * P s t) * b k0 t)) :=
              finSum_swap _ _ _
          _ = finSum (n + 2) (fun t => matMul Pinv P j0 t * b k0 t) := by
              apply finSum_congr; intro t; exact finSum_mul_right _ _ _
          _ = finSum (n + 2) (fun t => if j0 = t then b k0 t else 0) := by
              apply finSum_congr; intro t
              rw [hPinvP j0 t]; unfold idMat
              by_cases h : j0 = t
              · simp only [h, ↓reduceIte, Field.one_mul]
              · simp only [h, ↓reduceIte, Field.zero_mul]
          _ = b k0 j0 := finSum_ite_eq' _ j0 _
      have h0 : matVec Pinv (b' k0) j0 = 0 := by
        unfold matVec
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_const_zero _
        · intro s; rw [hbz s, Field.mul_zero]
      rw [h0] at hrec; exact hb0 hrec.symm
    rcases hb'0 with ⟨j1, hj1⟩
    have hspan' : ∀ p : Pair (n + 2), InSpan M' (altBasis (n + 2) p) := by
      intro p
      let Q : Fin (n + 2) × Fin (n + 2) → F := conjMat Pinv (altBasis (n + 2) p)
      have hQalt : IsAlt (n + 2) Q := isAlt_conjMat Pinv _ (altBasis_isAlt (n + 2) p)
      rcases inSpan_of_isAlt (fun k => outer (a k) (b k)) hspan Q hQalt with ⟨c, hc⟩
      refine ⟨c, fun coord => ?_⟩
      have hQeq : Q = linComb r c (fun k => outer (a k) (b k)) := funext hc
      have hback : altBasis (n + 2) p coord = conjMat P Q coord := by
        rw [conjMat_assoc]
        have hI : matMul P Pinv = idMat := funext fun i => funext fun j => hPPinv i j
        rw [hI, conjMat_id]
      rw [hback, hQeq, conjMat_linComb]
      unfold linComb
      apply finSum_congr; intro k
      dsimp only
      rw [conjMat_outer]
    let piTop : (Fin (n + 2) × Fin (n + 2) → F) → (Fin (n + 1) × Fin (n + 1) → F) :=
      fun M coord => M (coord.1.castSucc, coord.2.castSucc)
    have hpi_comb : ∀ (k : Nat) (c : Fin k → F) (g : Fin k → (Fin (n + 2) × Fin (n + 2) → F))
        (coord : Fin (n + 1) × Fin (n + 1)),
        piTop (linComb k c g) coord = linComb k c (fun t => piTop (g t)) coord :=
      fun _ _ _ _ => rfl
    let u : Fin (n + 2) → (Fin (n + 2) × Fin (n + 2) → F) := fun i =>
      if h : i.val < n + 1 then altBasis (n + 2) ⟨i, last, h⟩
      else M' k0
    have hu_span : ∀ i : Fin (n + 2), InSpan M' (u i) := by
      intro i; unfold u
      by_cases hi : i.val < n + 1
      · simp only [hi, ↓reduceDIte]; exact hspan' ⟨i, last, hi⟩
      · simp only [hi, ↓reduceDIte]
        refine ⟨fun k => if k = k0 then 1 else 0, fun coord => ?_⟩
        unfold linComb
        rw [finSum_congr (g := fun k => if k = k0 then M' k coord else 0)]
        · exact (finSum_ite_eq r k0 (fun k => M' k coord)).symm
        · intro k; by_cases hk : k = k0
          · simp only [hk, ↓reduceIte, Field.one_mul]
          · simp only [hk, ↓reduceIte, Field.zero_mul]
    have hu_ker : ∀ i : Fin (n + 2), ∀ coord : Fin (n + 1) × Fin (n + 1), piTop (u i) coord = 0 := by
      intro i coord; unfold piTop u
      by_cases hi : i.val < n + 1
      · simp only [hi, ↓reduceDIte, altBasis]
        have h1 : coord.2.castSucc ≠ last := fun h => Nat.ne_of_lt coord.2.isLt (congrArg Fin.val h)
        have h2 : coord.1.castSucc ≠ last := fun h => Nat.ne_of_lt coord.1.isLt (congrArg Fin.val h)
        simp only [h1, h2, and_false, false_and, ↓reduceIte]
      · simp only [hi, ↓reduceDIte, M', outer, a']
        rw [hPa0 coord.1.castSucc]
        have hne : coord.1.castSucc.val ≠ n + 1 := Nat.ne_of_lt coord.1.isLt
        simp only [hne, ↓reduceIte, Field.zero_mul]
    have hu_li : LinIndep u := by
      intro c hc
      have hlt0 : ∀ i : Fin (n + 2), i.val < n + 1 → c i = 0 := by
        intro i hi
        have h0 := hc (i, last)
        unfold linComb at h0
        have hterm : ∀ t : Fin (n + 2), c t * u t (i, last) = if t = i then c t else 0 := by
          intro t; unfold u
          by_cases ht : t.val < n + 1
          · simp only [ht, ↓reduceDIte, altBasis]
            have hne_i : i ≠ last := fun h => Nat.ne_of_lt hi (congrArg Fin.val h)
            by_cases hti : t = i
            · subst hti; simp only [↓reduceIte, and_self, Field.mul_one]
            · have hit : i ≠ t := Ne.symm hti
              simp only [hti, hit, hne_i, false_and, ↓reduceIte, Field.mul_zero]
          · simp only [ht, ↓reduceDIte, M', outer, a']
            rw [hPa0 i]
            have hne : i.val ≠ n + 1 := Nat.ne_of_lt hi
            have hti : t ≠ i := fun h => ht (h ▸ hi)
            simp only [hne, hti, ↓reduceIte, Field.zero_mul, Field.mul_zero]
        rw [finSum_congr hterm, finSum_ite_eq] at h0
        exact h0
      have hlast0 : c last = 0 := by
        have h0 := hc (last, j1)
        unfold linComb at h0
        have hterm : ∀ t : Fin (n + 2), c t * u t (last, j1) = if t = last then c t * b' k0 j1 else 0 := by
          intro t
          by_cases ht : t.val < n + 1
          · have hne : t ≠ last := fun h => Nat.ne_of_lt ht (congrArg Fin.val h)
            rw [hlt0 t ht, Field.zero_mul]; simp only [hne, ↓reduceIte]
          · have hteq : t = last := Fin.ext (by have := t.isLt; dsimp [last]; omega)
            rw [hteq]
            have hge : ¬ (last.val < n + 1) := by dsimp [last]; omega
            simp only [↓reduceIte, u, hge, ↓reduceDIte, M', outer, a']
            rw [hPa0 last]
            simp only [last, ↓reduceIte, Field.one_mul]
        rw [finSum_congr hterm, finSum_ite_eq] at h0
        rcases Field.mul_eq_zero h0 with h | h
        · exact h
        · exact absurd h hj1
      intro i
      by_cases hi : i.val < n + 1
      · exact hlt0 i hi
      · have hieq : i = last := Fin.ext (by have := i.isLt; dsimp [last]; omega)
        rw [hieq]; exact hlast0
    obtain ⟨hle, idx, hred⟩ := steinitz_kernel_reduce u M' piTop hpi_comb hu_li hu_span hu_ker
    let a'' : Fin (r - (n + 2)) → Fin (n + 1) → F := fun j x => a' (idx j) x.castSucc
    let b'' : Fin (r - (n + 2)) → Fin (n + 1) → F := fun j y => b' (idx j) y.castSucc
    have hspan_m : ∀ p : Pair (n + 1), InSpan (fun j => outer (a'' j) (b'' j)) (altBasis (n + 1) p) := by
      intro p
      let p' : Pair (n + 2) := ⟨p.i.castSucc, p.j.castSucc, p.hij⟩
      have hpi_p : piTop (altBasis (n + 2) p') = altBasis (n + 1) p := by
        funext coord
        rcases coord with ⟨x, y⟩
        unfold piTop altBasis
        have hx1 : x.castSucc = p'.i ↔ x = p.i :=
          ⟨fun h => Fin.ext (congrArg (Fin.val (n := n + 2)) h), fun h => by rw [h]⟩
        have hy1 : y.castSucc = p'.j ↔ y = p.j :=
          ⟨fun h => Fin.ext (congrArg (Fin.val (n := n + 2)) h), fun h => by rw [h]⟩
        have hx2 : x.castSucc = p'.j ↔ x = p.j :=
          ⟨fun h => Fin.ext (congrArg (Fin.val (n := n + 2)) h), fun h => by rw [h]⟩
        have hy2 : y.castSucc = p'.i ↔ y = p.i :=
          ⟨fun h => Fin.ext (congrArg (Fin.val (n := n + 2)) h), fun h => by rw [h]⟩
        have hA : (x.castSucc = p'.i ∧ y.castSucc = p'.j) ↔ (x = p.i ∧ y = p.j) := and_congr hx1 hy1
        have hB : (x.castSucc = p'.j ∧ y.castSucc = p'.i) ↔ (x = p.j ∧ y = p.i) := and_congr hx2 hy2
        exact ite_congr (propext hA) (fun _ => rfl)
          (fun _ => ite_congr (propext hB) (fun _ => rfl) (fun _ => rfl))
      rw [← hpi_p]
      exact hred (altBasis (n + 2) p') (hspan' p')
    have hih := alt_span_rank_lb (n + 1) hm1 (r - (n + 2)) a'' b'' hspan_m
    have hc2 : choose2 (n + 2) = choose2 (n + 1) + (n + 1) := choose2_succ (n + 1)
    omega

/-- **Theorem 1a:** Lower bound `R_F(wedge_n) ≥ C(n, 2) + n - 1` for ALL `n ≥ 1` and EVERY field `F`. -/
theorem wedge_rank_lower_bound (n r : Nat) (hn : 1 ≤ n)
    (h : HasTensorRank n (wedgeTensor (F := F) n) r) :
    choose2 n + n - 1 ≤ r := by
  rcases h with ⟨a, b, c, hT⟩
  apply alt_span_rank_lb n hn r a b
  intro p
  refine ⟨fun k => c k p, fun coord => ?_⟩
  rcases coord with ⟨i, j⟩
  rw [show altBasis n p (i, j) = wedgeTensor n i j p from rfl, hT i j p]
  unfold linComb outer
  apply finSum_congr; intro k
  rw [Field.mul_comm (c k p)]

/-! ## Theorem 1b: All-`n` Upper Bound over Every Field with `char F ≠ 2` -/

/-- Pure field identity: `(x + y)(u - v) * (-h) + (x - y)(u + v) * h = (x v - y u) * (h + h)`. -/
private theorem pq_diff_id (x y u v h : F) (hh : h + h = 1) :
    (x - y) * (u + v) * h + (x + y) * (u - v) * (-h) = x * v - y * u := by
  have hL : (x - y) * (u + v) - (x + y) * (u - v) = (x * v - y * u) + (x * v - y * u) := by
    rw [Field.sub_mul, Field.right_distrib, Field.left_distrib, Field.left_distrib,
        Field.mul_sub, Field.mul_sub]
    simp only [Field.sub_eq_add_neg, Field.neg_add, Field.neg_neg]
    have hc1 : ∀ a b c d : F, (a + b + (-c + -d)) + (-a + b + (-c + d)) = (b + -c) + (b + -c) := by
      intro a b c d
      have r1 : a + b + (-c + -d) = a + -d + (b + -c) := by
        rw [Field.add_assoc a b (-c + -d), Field.add_comm (-c) (-d),
            ← Field.add_assoc b (-d) (-c), Field.add_comm b (-d),
            Field.add_assoc (-d) b (-c), ← Field.add_assoc a (-d)]
      have r2 : -a + b + (-c + d) = -a + d + (b + -c) := by
        rw [Field.add_assoc (-a) b (-c + d), Field.add_comm (-c) d,
            ← Field.add_assoc b d (-c), Field.add_comm b d,
            Field.add_assoc d b (-c), ← Field.add_assoc (-a) d]
      have r3 : ∀ p q r s : F, (p + r) + (q + s) = (p + q) + (r + s) := fun p q r s => by
        rw [Field.add_assoc p r (q + s), ← Field.add_assoc r q s, Field.add_comm r q,
            Field.add_assoc q r s, ← Field.add_assoc p q (r + s)]
      rw [r1, r2, r3 (a + -d) (-a + d) (b + -c) (b + -c), r3 a (-a) (-d) d,
          Field.add_neg_cancel, Field.neg_add_cancel, Field.zero_add, Field.zero_add]
    exact hc1 (x * u) (x * v) (y * u) (y * v)
  calc (x - y) * (u + v) * h + (x + y) * (u - v) * (-h)
      = (x - y) * (u + v) * h - (x + y) * (u - v) * h := by
        rw [Field.mul_neg, ← Field.sub_eq_add_neg]
    _ = ((x - y) * (u + v) - (x + y) * (u - v)) * h := (Field.sub_mul _ _ h).symm
    _ = ((x * v - y * u) + (x * v - y * u)) * h := by rw [hL]
    _ = (x * v - y * u) * (h + h) := by rw [Field.right_distrib, ← Field.left_distrib]
    _ = x * v - y * u := by rw [hh, Field.mul_one]

/-- Pure field identity: `(x + y)(u - v) * h + (x - y)(u + v) * h = x * u - y * v`. -/
private theorem pq_sum_id (x y u v h : F) (hh : h + h = 1) :
    (x + y) * (u - v) * h + (x - y) * (u + v) * h = x * u - y * v := by
  have hL : (x + y) * (u - v) + (x - y) * (u + v) = (x * u - y * v) + (x * u - y * v) := by
    rw [Field.right_distrib, Field.sub_mul, Field.mul_sub, Field.mul_sub,
        Field.left_distrib, Field.left_distrib]
    simp only [Field.sub_eq_add_neg, Field.neg_add]
    have hc1 : ∀ a b c d : F, (a + -b + (c + -d)) + (a + b + (-c + -d)) = (a + -d) + (a + -d) := by
      intro a b c d
      have r1 : a + -b + (c + -d) = (-b + c) + (a + -d) := by
        rw [Field.add_assoc a (-b) (c + -d), ← Field.add_assoc (-b) c (-d),
            Field.add_comm (-b + c) (-d), ← Field.add_assoc a (-d) (-b + c), Field.add_comm]
      have r2 : a + b + (-c + -d) = (b + -c) + (a + -d) := by
        rw [Field.add_assoc a b (-c + -d), ← Field.add_assoc b (-c) (-d),
            Field.add_comm (b + -c) (-d), ← Field.add_assoc a (-d) (b + -c), Field.add_comm]
      have r3 : ∀ p q r s : F, (p + r) + (q + s) = (p + q) + (r + s) := fun p q r s => by
        rw [Field.add_assoc p r (q + s), ← Field.add_assoc r q s, Field.add_comm r q,
            Field.add_assoc q r s, ← Field.add_assoc p q (r + s)]
      rw [r1, r2, r3 (-b + c) (b + -c) (a + -d) (a + -d), r3 (-b) b c (-c),
          Field.neg_add_cancel, Field.add_neg_cancel, Field.zero_add, Field.zero_add]
    exact hc1 (x * u) (x * v) (y * u) (y * v)
  calc (x + y) * (u - v) * h + (x - y) * (u + v) * h
      = ((x + y) * (u - v) + (x - y) * (u + v)) * h := (Field.right_distrib _ _ h).symm
    _ = ((x * u - y * v) + (x * u - y * v)) * h := by rw [hL]
    _ = (x * u - y * v) * (h + h) := by rw [Field.right_distrib, ← Field.left_distrib]
    _ = x * u - y * v := by rw [hh, Field.mul_one]

/-- Pure field identity: `(z - yv) - (z - xu) - (x + y)(u - v) = x v - y u`. -/
private theorem pq_cross_id (z x y u v : F) :
    (z - y * v) - (z - x * u) - (x + y) * (u - v) = x * v - y * u := by
  rw [Field.right_distrib, Field.mul_sub, Field.mul_sub]
  simp only [Field.sub_eq_add_neg, Field.neg_add, Field.neg_neg]
  have h1 : (z + -(y * v)) + (-z + x * u) = x * u + -(y * v) := by
    rw [Field.add_comm z (-(y * v)), Field.add_assoc (-(y * v)) z (-z + x * u),
        ← Field.add_assoc z (-z) (x * u), Field.add_neg_cancel, Field.zero_add, Field.add_comm]
  rw [h1]
  have hc : ∀ a b c d : F, (a + -d) + ((-a + b) + (-c + d)) = b + -c := by
    intro a b c d
    have r3 : ∀ p q r s : F, (p + r) + (q + s) = (p + q) + (r + s) := fun p q r s => by
      rw [Field.add_assoc p r (q + s), ← Field.add_assoc r q s, Field.add_comm r q,
          Field.add_assoc q r s, ← Field.add_assoc p q (r + s)]
    have r2 : (-a + b) + (-c + d) = (-a + d) + (b + -c) := by
      rw [Field.add_comm (-c) d, r3 (-a) d b (-c)]
    rw [r2, ← Field.add_assoc (a + -d) (-a + d) (b + -c), r3 a (-a) (-d) d,
        Field.add_neg_cancel, Field.neg_add_cancel, Field.zero_add, Field.zero_add]
  exact hc (x * u) (x * v) (y * u) (y * v)

/-- Evaluate `(if x = i then 1 else 0) * (if y = j then 1 else 0) - (if x = j then 1 else 0) * (if y = i then 1 else 0)`. -/
private theorem altBasis_eq_delta_diff (n : Nat) (p : Pair n) (x y : Fin n) :
    (if x = p.i then (1 : F) else 0) * (if y = p.j then 1 else 0) -
    (if x = p.j then 1 else 0) * (if y = p.i then 1 else 0) =
    altBasis n p (x, y) := by
  unfold altBasis
  have hne : p.i ≠ p.j := fun h => Nat.ne_of_lt p.hij (congrArg Fin.val h)
  by_cases hxi : x = p.i
  · subst hxi
    by_cases hyj : y = p.j
    · subst hyj
      simp only [hne, Ne.symm hne, ↓reduceIte, Field.one_mul, Field.zero_mul, Field.sub_zero, and_self]
    · simp only [hne, hyj, ↓reduceIte, Field.mul_zero, Field.zero_mul, Field.sub_self, and_false, false_and]
  · by_cases hxj : x = p.j
    · subst hxj
      by_cases hyi : y = p.i
      · subst hyi
        simp only [hxi, Ne.symm hxi, ↓reduceIte, Field.zero_mul, Field.one_mul, Field.zero_sub, and_self]
      · simp only [hxi, hyi, ↓reduceIte, Field.zero_mul, Field.mul_zero, Field.sub_self, false_and, and_false]
    · simp only [hxi, hxj, ↓reduceIte, Field.zero_mul, Field.sub_self, false_and]

/-- **Theorem 1b:** Explicit `C(n, 2) + n - 1` rank-1 decomposition of `wedge_n` over any field
with `char F ≠ 2`. -/
theorem wedge_rank_upper_bound_char_ne_two (h2 : Field.CharNeTwo F) (n : Nat) (hn : 2 ≤ n) :
    HasTensorRank n (wedgeTensor (F := F) n) (choose2 n + (n - 1)) := by
  let half : F := Field.inv (Field.ofNat 2)
  have h2half : half + half = 1 := by
    rw [← Field.two_mul_eq_add, Field.mul_inv_cancel _ h2]
  let m1 := choose2 n
  let m2 := n - 1
  let zeroFin : Fin n := ⟨0, by omega⟩
  let aP : Fin m1 → Fin n → F := fun k x =>
    let q := finToPair n k
    (if x = q.i then 1 else 0) + (if x = q.j then 1 else 0)
  let bP : Fin m1 → Fin n → F := fun k y =>
    let q := finToPair n k
    (if y = q.i then 1 else 0) - (if y = q.j then 1 else 0)
  let aQ : Fin m2 → Fin n → F := fun t x =>
    (if x = zeroFin then 1 else 0) - (if x.val = t.val + 1 then 1 else 0)
  let bQ : Fin m2 → Fin n → F := fun t y =>
    (if y = zeroFin then 1 else 0) + (if y.val = t.val + 1 then 1 else 0)
  let cP : Fin m1 → Pair n → F := fun k p =>
    let q := finToPair n k
    if p.i.val = 0 then
      if q = p then -half else 0
    else
      (if q.i.val = 0 ∧ q.j = p.j then half else 0)
      - (if q.i.val = 0 ∧ q.j = p.i then half else 0)
      - (if q = p then 1 else 0)
  let cQ : Fin m2 → Pair n → F := fun t p =>
    if p.i.val = 0 then
      if t.val + 1 = p.j.val then half else 0
    else
      (if t.val + 1 = p.j.val then half else 0)
      - (if t.val + 1 = p.i.val then half else 0)
  refine ⟨appendFam aP aQ, appendFam bP bQ, appendFam cP cQ, fun x y p => ?_⟩
  rw [finSum_add_split]
  have hP_sum : finSum m1 (fun k =>
      appendFam aP aQ ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right m1 m2)⟩ x *
      appendFam bP bQ ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right m1 m2)⟩ y *
      appendFam cP cQ ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right m1 m2)⟩ p) =
      finSum m1 (fun k => aP k x * bP k y * cP k p) := by
    apply finSum_congr; intro k; unfold appendFam; simp only [k.isLt, ↓reduceDIte]
  have hQ_sum : finSum m2 (fun t =>
      appendFam aP aQ ⟨m1 + t.val, Nat.add_lt_add_left t.isLt m1⟩ x *
      appendFam bP bQ ⟨m1 + t.val, Nat.add_lt_add_left t.isLt m1⟩ y *
      appendFam cP cQ ⟨m1 + t.val, Nat.add_lt_add_left t.isLt m1⟩ p) =
      finSum m2 (fun t => aQ t x * bQ t y * cQ t p) := by
    apply finSum_congr; intro t; unfold appendFam
    have hge : ¬ (m1 + t.val < m1) := by omega
    simp only [hge, ↓reduceDIte]
    have hsub : (⟨m1 + t.val - m1, by omega⟩ : Fin m2) = t := Fin.ext (by dsimp; omega)
    rw [hsub]
  rw [hP_sum, hQ_sum]
  by_cases hpi : p.i.val = 0
  · have hpi_eq : p.i = zeroFin := Fin.ext hpi
    have hpj : 0 < p.j.val := by have := p.hij; omega
    let tj : Fin m2 := ⟨p.j.val - 1, by have := p.j.isLt; omega⟩
    have hP1 : finSum m1 (fun k => aP k x * bP k y * cP k p) =
               aP (pairToFin p) x * bP (pairToFin p) y * (-half) := by
      rw [finSum_congr (g := fun k => if k = pairToFin p then aP k x * bP k y * (-half) else 0)]
      · exact finSum_ite_eq m1 (pairToFin p) _
      · intro k; dsimp only [cP]; simp only [hpi, ↓reduceIte]
        have hiff : finToPair n k = p ↔ k = pairToFin p :=
          ⟨fun h => by rw [← h, pairToFin_finToPair], fun h => by rw [h, finToPair_pairToFin]⟩
        rw [ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)]
        by_cases hk : k = pairToFin p <;> simp only [hk, ↓reduceIte, Field.mul_zero]
    have hQ1 : finSum m2 (fun t => aQ t x * bQ t y * cQ t p) =
               aQ tj x * bQ tj y * half := by
      rw [finSum_congr (g := fun t => if t = tj then aQ t x * bQ t y * half else 0)]
      · exact finSum_ite_eq m2 tj _
      · intro t; dsimp only [cQ]; simp only [hpi, ↓reduceIte]
        have hiff : t.val + 1 = p.j.val ↔ t = tj :=
          ⟨fun h => Fin.ext (by dsimp [tj]; omega), fun h => by rw [h]; dsimp [tj]; omega⟩
        rw [ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)]
        by_cases ht : t = tj <;> simp only [ht, ↓reduceIte, Field.mul_zero]
    rw [hP1, hQ1, Field.add_comm]
    dsimp only [aQ, bQ, aP, bP]
    rw [finToPair_pairToFin, hpi_eq]
    have hxj : x.val = tj.val + 1 ↔ x = p.j := ⟨fun h => Fin.ext (by dsimp [tj] at h; omega), fun h => by rw [h]; dsimp [tj]; omega⟩
    have hyj : y.val = tj.val + 1 ↔ y = p.j := ⟨fun h => Fin.ext (by dsimp [tj] at h; omega), fun h => by rw [h]; dsimp [tj]; omega⟩
    rw [ite_congr (propext hxj) (fun _ => rfl) (fun _ => rfl),
        ite_congr (propext hyj) (fun _ => rfl) (fun _ => rfl)]
    rw [pq_diff_id _ _ _ _ half h2half, ← hpi_eq]
    exact (altBasis_eq_delta_diff n p x y).symm
  · have hpi_pos : 0 < p.i.val := by omega
    have hpj_pos : 0 < p.j.val := by have := p.hij; omega
    let p0j : Pair n := ⟨zeroFin, p.j, hpj_pos⟩
    let p0i : Pair n := ⟨zeroFin, p.i, hpi_pos⟩
    let tj : Fin m2 := ⟨p.j.val - 1, by have := p.j.isLt; omega⟩
    let ti : Fin m2 := ⟨p.i.val - 1, by have := p.i.isLt; omega⟩
    have hP2 : finSum m1 (fun k => aP k x * bP k y * cP k p) =
               aP (pairToFin p0j) x * bP (pairToFin p0j) y * half
               - aP (pairToFin p0i) x * bP (pairToFin p0i) y * half
               - aP (pairToFin p) x * bP (pairToFin p) y := by
      have hsplit : ∀ k : Fin m1, aP k x * bP k y * cP k p =
          (if k = pairToFin p0j then aP k x * bP k y * half else 0)
          - (if k = pairToFin p0i then aP k x * bP k y * half else 0)
          - (if k = pairToFin p then aP k x * bP k y else 0) := by
        intro k; dsimp only [cP]; simp only [hpi, ↓reduceIte, Field.mul_sub]
        have hiff_j : ((finToPair n k).i.val = 0 ∧ (finToPair n k).j = p.j) ↔ k = pairToFin p0j := by
          constructor
          · rintro ⟨ha, hb⟩
            have heq : finToPair n k = p0j := Pair.ext_val (Fin.ext ha) hb
            rw [← heq, pairToFin_finToPair]
          · intro h; rw [h, finToPair_pairToFin]; exact ⟨rfl, rfl⟩
        have hiff_i : ((finToPair n k).i.val = 0 ∧ (finToPair n k).j = p.i) ↔ k = pairToFin p0i := by
          constructor
          · rintro ⟨ha, hb⟩
            have heq : finToPair n k = p0i := Pair.ext_val (Fin.ext ha) hb
            rw [← heq, pairToFin_finToPair]
          · intro h; rw [h, finToPair_pairToFin]; exact ⟨rfl, rfl⟩
        have hiff_p : finToPair n k = p ↔ k = pairToFin p :=
          ⟨fun h => by rw [← h, pairToFin_finToPair], fun h => by rw [h, finToPair_pairToFin]⟩
        rw [ite_congr (propext hiff_j) (fun _ => rfl) (fun _ => rfl),
            ite_congr (propext hiff_i) (fun _ => rfl) (fun _ => rfl),
            ite_congr (propext hiff_p) (fun _ => rfl) (fun _ => rfl)]
        congr 1
        · congr 1
          · by_cases h : k = pairToFin p0j <;> simp only [h, ↓reduceIte, Field.mul_zero]
          · by_cases h : k = pairToFin p0i <;> simp only [h, ↓reduceIte, Field.mul_zero]
        · by_cases h : k = pairToFin p <;> simp only [h, ↓reduceIte, Field.mul_one, Field.mul_zero]
      rw [finSum_congr hsplit, finSum_sub, finSum_sub, finSum_ite_eq, finSum_ite_eq, finSum_ite_eq]
    have hQ2 : finSum m2 (fun t => aQ t x * bQ t y * cQ t p) =
               aQ tj x * bQ tj y * half - aQ ti x * bQ ti y * half := by
      have hsplit : ∀ t : Fin m2, aQ t x * bQ t y * cQ t p =
          (if t = tj then aQ t x * bQ t y * half else 0)
          - (if t = ti then aQ t x * bQ t y * half else 0) := by
        intro t; dsimp only [cQ]; simp only [hpi, ↓reduceIte, Field.mul_sub]
        have hiff_j : t.val + 1 = p.j.val ↔ t = tj :=
          ⟨fun h => Fin.ext (by dsimp [tj]; omega), fun h => by rw [h]; dsimp [tj]; omega⟩
        have hiff_i : t.val + 1 = p.i.val ↔ t = ti :=
          ⟨fun h => Fin.ext (by dsimp [ti]; omega), fun h => by rw [h]; dsimp [ti]; omega⟩
        rw [ite_congr (propext hiff_j) (fun _ => rfl) (fun _ => rfl),
            ite_congr (propext hiff_i) (fun _ => rfl) (fun _ => rfl)]
        congr 1
        · by_cases h : t = tj <;> simp only [h, ↓reduceIte, Field.mul_zero]
        · by_cases h : t = ti <;> simp only [h, ↓reduceIte, Field.mul_zero]
      rw [finSum_congr hsplit, finSum_sub, finSum_ite_eq, finSum_ite_eq]
    rw [hP2, hQ2]
    have hreg : ∀ A B C D E : F, (A - B - C) + (D - E) = (A + D) - (B + E) - C := by
      intro A B C D E
      simp only [Field.sub_eq_add_neg, Field.neg_add]
      rw [Field.add_assoc (A + -B) (-C), Field.add_comm (-C) (D + -E),
          ← Field.add_assoc (A + -B), Field.add_assoc A (-B) (D + -E),
          ← Field.add_assoc (-B) D (-E), Field.add_comm (-B) D,
          Field.add_assoc D (-B) (-E), ← Field.add_assoc A D (-B + -E)]
    rw [hreg]
    dsimp only [aP, bP, aQ, bQ]
    rw [finToPair_pairToFin, finToPair_pairToFin, finToPair_pairToFin]
    dsimp only [p0j, p0i]
    have hxj : x.val = tj.val + 1 ↔ x = p.j := ⟨fun h => Fin.ext (by dsimp [tj] at h; omega), fun h => by rw [h]; dsimp [tj]; omega⟩
    have hyj : y.val = tj.val + 1 ↔ y = p.j := ⟨fun h => Fin.ext (by dsimp [tj] at h; omega), fun h => by rw [h]; dsimp [tj]; omega⟩
    have hxi : x.val = ti.val + 1 ↔ x = p.i := ⟨fun h => Fin.ext (by dsimp [ti] at h; omega), fun h => by rw [h]; dsimp [ti]; omega⟩
    have hyi : y.val = ti.val + 1 ↔ y = p.i := ⟨fun h => Fin.ext (by dsimp [ti] at h; omega), fun h => by rw [h]; dsimp [ti]; omega⟩
    rw [ite_congr (propext hxj) (fun _ => rfl) (fun _ => rfl),
        ite_congr (propext hyj) (fun _ => rfl) (fun _ => rfl),
        ite_congr (propext hxi) (fun _ => rfl) (fun _ => rfl),
        ite_congr (propext hyi) (fun _ => rfl) (fun _ => rfl)]
    rw [pq_sum_id _ _ _ _ half h2half, pq_sum_id _ _ _ _ half h2half, pq_cross_id]
    exact (altBasis_eq_delta_diff n p x y).symm

/-! ## Theorem 1c: All-`n` Upper Bound over Every Field with `char F = 2` -/

/-- Pure char-2 identity: `xj * (y0 + yj) + (x0 + xj) * yj = x0 * yj + xj * y0`. -/
private theorem char2_ab_id (h2 : Field.CharEqTwo F) (x0 xj y0 yj : F) :
    xj * (y0 + yj) + (x0 + xj) * yj = x0 * yj + xj * y0 := by
  rw [Field.left_distrib, Field.right_distrib, Field.add_comm (x0 * yj) (xj * yj),
      Field.add_assoc (xj * y0) (xj * yj), ← Field.add_assoc (xj * yj) (xj * yj),
      Field.add_self_eq_zero_of_charEqTwo h2, Field.zero_add, Field.add_comm]

/-- Pure char-2 identity: `xi*(y0+yi) + xj*(y0+yj) + (xi+xj)*(y0+yi+yj) = xi*yj + xj*yi`. -/
private theorem char2_abc_id (h2 : Field.CharEqTwo F) (xi xj y0 yi yj : F) :
    xi * (y0 + yi) + xj * (y0 + yj) + (xi + xj) * (y0 + yi + yj) = xi * yj + xj * yi := by
  rw [Field.right_distrib, Field.left_distrib, Field.left_distrib,
      Field.left_distrib, Field.left_distrib, Field.left_distrib, Field.left_distrib]
  have h4 : ∀ A B C D : F, (A + B) + (C + D) = (A + C) + (B + D) := fun A B C D => by
    rw [Field.add_assoc, ← Field.add_assoc B C D, Field.add_comm B C,
        Field.add_assoc C B D, ← Field.add_assoc]
  have hsw : xj * y0 + xj * yi + xj * yj = xj * y0 + xj * yj + xj * yi := by
    rw [Field.add_assoc, Field.add_comm (xj * yi), ← Field.add_assoc]
  rw [hsw, h4]
  congr 1
  · rw [← Field.add_assoc (xi * y0 + xi * yi) (xi * y0 + xi * yi) (xi * yj),
        Field.add_self_eq_zero_of_charEqTwo h2, Field.zero_add]
  · rw [← Field.add_assoc (xj * y0 + xj * yj) (xj * y0 + xj * yj) (xj * yi),
        Field.add_self_eq_zero_of_charEqTwo h2, Field.zero_add]

/-- **Theorem 1c:** Explicit `C(n, 2) + n - 1` rank-1 decomposition of `wedge_n` over any field
with `char F = 2`. -/
theorem wedge_rank_upper_bound_char_eq_two (h2 : Field.CharEqTwo F) (n : Nat) (hn : 2 ≤ n) :
    HasTensorRank n (wedgeTensor (F := F) n) ((n - 1) + (n - 1) + choose2 (n - 1)) := by
  let m := n - 1
  let aA : Fin m → Fin n → F := fun t x => if x.val = t.val + 1 then 1 else 0
  let bA : Fin m → Fin n → F := fun t y => (if y.val = 0 then 1 else 0) + (if y.val = t.val + 1 then 1 else 0)
  let aB : Fin m → Fin n → F := fun t x => (if x.val = 0 then 1 else 0) + (if x.val = t.val + 1 then 1 else 0)
  let bB : Fin m → Fin n → F := fun t y => if y.val = t.val + 1 then 1 else 0
  let aC : Fin (choose2 m) → Fin n → F := fun k x =>
    let q := finToPair m k
    (if x.val = q.i.val + 1 then 1 else 0) + (if x.val = q.j.val + 1 then 1 else 0)
  let bC : Fin (choose2 m) → Fin n → F := fun k y =>
    let q := finToPair m k
    (if y.val = 0 then 1 else 0) + (if y.val = q.i.val + 1 then 1 else 0) + (if y.val = q.j.val + 1 then 1 else 0)
  let cA : Fin m → Pair n → F := fun t p =>
    if p.i.val = 0 then (if t.val + 1 = p.j.val then 1 else 0)
    else (if t.val + 1 = p.i.val then 1 else 0) + (if t.val + 1 = p.j.val then 1 else 0)
  let cB : Fin m → Pair n → F := fun t p =>
    if p.i.val = 0 then (if t.val + 1 = p.j.val then 1 else 0) else 0
  let cC : Fin (choose2 m) → Pair n → F := fun k p =>
    let q := finToPair m k
    if p.i.val = 0 then 0
    else if q.i.val + 1 = p.i.val ∧ q.j.val + 1 = p.j.val then 1 else 0
  refine ⟨appendFam (appendFam aA aB) aC, appendFam (appendFam bA bB) bC,
          appendFam (appendFam cA cB) cC, fun x y p => ?_⟩
  rw [finSum_add_split, finSum_add_split]
  have hA_sum : finSum m (fun t =>
      appendFam (appendFam aA aB) aC ⟨t.val, by have := t.isLt; omega⟩ x *
      appendFam (appendFam bA bB) bC ⟨t.val, by have := t.isLt; omega⟩ y *
      appendFam (appendFam cA cB) cC ⟨t.val, by have := t.isLt; omega⟩ p) =
      finSum m (fun t => aA t x * bA t y * cA t p) := by
    apply finSum_congr; intro t; unfold appendFam
    have h1 : t.val < m + m := by have := t.isLt; omega
    simp only [h1, t.isLt, ↓reduceDIte]
  have hB_sum : finSum m (fun t =>
      appendFam (appendFam aA aB) aC ⟨m + t.val, by have := t.isLt; omega⟩ x *
      appendFam (appendFam bA bB) bC ⟨m + t.val, by have := t.isLt; omega⟩ y *
      appendFam (appendFam cA cB) cC ⟨m + t.val, by have := t.isLt; omega⟩ p) =
      finSum m (fun t => aB t x * bB t y * cB t p) := by
    apply finSum_congr; intro t; unfold appendFam
    have h1 : m + t.val < m + m := by have := t.isLt; omega
    have h2' : ¬ (m + t.val < m) := by omega
    simp only [h1, h2', ↓reduceDIte]
    have hsub : (⟨m + t.val - m, by omega⟩ : Fin m) = t := Fin.ext (by dsimp; omega)
    rw [hsub]
  have hC_sum : finSum (choose2 m) (fun k =>
      appendFam (appendFam aA aB) aC ⟨m + m + k.val, by have := k.isLt; omega⟩ x *
      appendFam (appendFam bA bB) bC ⟨m + m + k.val, by have := k.isLt; omega⟩ y *
      appendFam (appendFam cA cB) cC ⟨m + m + k.val, by have := k.isLt; omega⟩ p) =
      finSum (choose2 m) (fun k => aC k x * bC k y * cC k p) := by
    apply finSum_congr; intro k; unfold appendFam
    have h1 : ¬ (m + m + k.val < m + m) := by omega
    simp only [h1, ↓reduceDIte]
    have hsub : (⟨m + m + k.val - (m + m), by omega⟩ : Fin (choose2 m)) = k := Fin.ext (by dsimp; omega)
    rw [hsub]
  rw [hA_sum, hB_sum, hC_sum]
  by_cases hpi : p.i.val = 0
  · let tj : Fin m := ⟨p.j.val - 1, by have := p.j.isLt; have := p.hij; omega⟩
    have hA1 : finSum m (fun t => aA t x * bA t y * cA t p) = aA tj x * bA tj y := by
      rw [finSum_congr (g := fun t => if t = tj then aA t x * bA t y else 0)]
      · exact finSum_ite_eq m tj _
      · intro t; dsimp only [cA]; simp only [hpi, ↓reduceIte]
        have hiff : t.val + 1 = p.j.val ↔ t = tj :=
          ⟨fun h => Fin.ext (by dsimp [tj]; omega), fun h => by rw [h]; dsimp [tj]; have := p.hij; omega⟩
        rw [ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)]
        by_cases ht : t = tj <;> simp only [ht, ↓reduceIte, Field.mul_one, Field.mul_zero]
    have hB1 : finSum m (fun t => aB t x * bB t y * cB t p) = aB tj x * bB tj y := by
      rw [finSum_congr (g := fun t => if t = tj then aB t x * bB t y else 0)]
      · exact finSum_ite_eq m tj _
      · intro t; dsimp only [cB]; simp only [hpi, ↓reduceIte]
        have hiff : t.val + 1 = p.j.val ↔ t = tj :=
          ⟨fun h => Fin.ext (by dsimp [tj]; omega), fun h => by rw [h]; dsimp [tj]; have := p.hij; omega⟩
        rw [ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)]
        by_cases ht : t = tj <;> simp only [ht, ↓reduceIte, Field.mul_one, Field.mul_zero]
    have hC1 : finSum (choose2 m) (fun k => aC k x * bC k y * cC k p) = 0 := by
      rw [finSum_congr (g := fun _ => (0 : F))]
      · exact finSum_const_zero _
      · intro k; dsimp only [cC]; simp only [hpi, ↓reduceIte, Field.mul_zero]
    rw [hA1, hB1, hC1, Field.add_zero]
    dsimp only [aA, bA, aB, bB]
    have htj : tj.val + 1 = p.j.val := by dsimp [tj]; have := p.hij; omega
    simp only [htj]
    have hx0 : x.val = 0 ↔ x = p.i := ⟨fun h => Fin.ext (by omega), fun h => by rw [h]; exact hpi⟩
    have hy0 : y.val = 0 ↔ y = p.i := ⟨fun h => Fin.ext (by omega), fun h => by rw [h]; exact hpi⟩
    have hxj : x.val = p.j.val ↔ x = p.j := ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
    have hyj : y.val = p.j.val ↔ y = p.j := ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
    rw [ite_congr (propext hx0) (fun _ => rfl) (fun _ => rfl),
        ite_congr (propext hy0) (fun _ => rfl) (fun _ => rfl),
        ite_congr (propext hxj) (fun _ => rfl) (fun _ => rfl),
        ite_congr (propext hyj) (fun _ => rfl) (fun _ => rfl)]
    rw [char2_ab_id h2, ← Field.sub_eq_add_of_charEqTwo h2]
    exact (altBasis_eq_delta_diff n p x y).symm
  · let ti : Fin m := ⟨p.i.val - 1, by have := p.i.isLt; omega⟩
    let tj : Fin m := ⟨p.j.val - 1, by have := p.j.isLt; have := p.hij; omega⟩
    let qp : Pair m := ⟨ti, tj, by dsimp [ti, tj]; have := p.hij; omega⟩
    have hA2 : finSum m (fun t => aA t x * bA t y * cA t p) =
               aA ti x * bA ti y + aA tj x * bA tj y := by
      have hsplit : ∀ t : Fin m, aA t x * bA t y * cA t p =
          (if t = ti then aA t x * bA t y else 0) + (if t = tj then aA t x * bA t y else 0) := by
        intro t; dsimp only [cA]; simp only [hpi, ↓reduceIte, Field.left_distrib]
        have hiff_i : t.val + 1 = p.i.val ↔ t = ti :=
          ⟨fun h => Fin.ext (by dsimp [ti]; omega), fun h => by rw [h]; dsimp [ti]; omega⟩
        have hiff_j : t.val + 1 = p.j.val ↔ t = tj :=
          ⟨fun h => Fin.ext (by dsimp [tj]; omega), fun h => by rw [h]; dsimp [tj]; have := p.hij; omega⟩
        rw [ite_congr (propext hiff_i) (fun _ => rfl) (fun _ => rfl),
            ite_congr (propext hiff_j) (fun _ => rfl) (fun _ => rfl)]
        congr 1
        · by_cases h : t = ti <;> simp only [h, ↓reduceIte, Field.mul_one, Field.mul_zero]
        · by_cases h : t = tj <;> simp only [h, ↓reduceIte, Field.mul_one, Field.mul_zero]
      rw [finSum_congr hsplit, finSum_add, finSum_ite_eq, finSum_ite_eq]
    have hB2 : finSum m (fun t => aB t x * bB t y * cB t p) = 0 := by
      rw [finSum_congr (g := fun _ => (0 : F))]
      · exact finSum_const_zero _
      · intro t; dsimp only [cB]; simp only [hpi, ↓reduceIte, Field.mul_zero]
    have hC2 : finSum (choose2 m) (fun k => aC k x * bC k y * cC k p) =
               aC (pairToFin qp) x * bC (pairToFin qp) y := by
      rw [finSum_congr (g := fun k => if k = pairToFin qp then aC k x * bC k y else 0)]
      · exact finSum_ite_eq (choose2 m) (pairToFin qp) _
      · intro k; dsimp only [cC]; simp only [hpi, ↓reduceIte]
        have hiff : ((finToPair m k).i.val + 1 = p.i.val ∧ (finToPair m k).j.val + 1 = p.j.val) ↔
                    k = pairToFin qp := by
          constructor
          · rintro ⟨ha, hb⟩
            have heq : finToPair m k = qp :=
              Pair.ext_val (Fin.ext (by dsimp [qp, ti]; omega)) (Fin.ext (by dsimp [qp, tj]; omega))
            rw [← heq, pairToFin_finToPair]
          · intro h; rw [h, finToPair_pairToFin]; dsimp [qp, ti, tj]; have := p.hij; omega
        rw [ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)]
        by_cases hk : k = pairToFin qp <;> simp only [hk, ↓reduceIte, Field.mul_one, Field.mul_zero]
    rw [hA2, hB2, Field.add_zero, hC2]
    dsimp only [aA, bA, aC, bC]
    rw [finToPair_pairToFin]
    have hti : ti.val + 1 = p.i.val := by dsimp [ti]; omega
    have htj : tj.val + 1 = p.j.val := by dsimp [tj]; have := p.hij; omega
    simp only [qp, hti, htj]
    have hxi : x.val = p.i.val ↔ x = p.i := ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
    have hxj : x.val = p.j.val ↔ x = p.j := ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
    have hyi : y.val = p.i.val ↔ y = p.i := ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
    have hyj : y.val = p.j.val ↔ y = p.j := ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
    rw [ite_congr (propext hxi) (fun _ => rfl) (fun _ => rfl),
        ite_congr (propext hxj) (fun _ => rfl) (fun _ => rfl),
        ite_congr (propext hyi) (fun _ => rfl) (fun _ => rfl),
        ite_congr (propext hyj) (fun _ => rfl) (fun _ => rfl)]
    rw [char2_abc_id h2, ← Field.sub_eq_add_of_charEqTwo h2]
    exact (altBasis_eq_delta_diff n p x y).symm

/-! ## Theorem 1 (Unified): Exact Tensor Rank Over EVERY Field `F` -/

/-- **THEOREM 1 (`wedge_exact_rank_all_fields`):**
For EVERY field `F` (of ANY characteristic, finite or infinite) and EVERY `n ≥ 2`,
the exact tensor rank of the canonical exterior product `wedge_n : F^n × F^n → Λ²(F^n)` is
`C(n, 2) + n - 1`. -/
theorem wedge_exact_rank_all_fields (n : Nat) (hn : 2 ≤ n) :
    HasTensorRank n (wedgeTensor (F := F) n) (choose2 n + n - 1) ∧
    ∀ r : Nat, HasTensorRank n (wedgeTensor (F := F) n) r → choose2 n + n - 1 ≤ r := by
  constructor
  · by_cases h2 : Field.CharEqTwo F
    · have hup := wedge_rank_upper_bound_char_eq_two h2 n hn
      have heq : (n - 1) + (n - 1) + choose2 (n - 1) = choose2 n + n - 1 := by
        have hc : choose2 n = choose2 (n - 1) + (n - 1) := by
          have h1 : n = (n - 1) + 1 := by omega
          conv => lhs; rw [h1]
          exact choose2_succ (n - 1)
        omega
      rw [← heq]; exact hup
    · have hne2 : Field.CharNeTwo F := h2
      have hup := wedge_rank_upper_bound_char_ne_two hne2 n hn
      have heq : choose2 n + (n - 1) = choose2 n + n - 1 := by omega
      rw [← heq]; exact hup
  · intro r hr
    exact wedge_rank_lower_bound n r (by omega) hr

end ExactRank

end WedgeRank
