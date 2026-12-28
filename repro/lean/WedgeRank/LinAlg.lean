/-
Copyright (c) 2026 Keven Crick · SPDX-License-Identifier: Apache-2.0
Pure-Init Lean 4.37.0 finite-dimensional linear algebra over any `[Field F]`:
  - `InSpan`, `LinIndep`, and full Steinitz replacement (`steinitz_replace`)
  - Kernel-quotient generator reduction (`steinitz_kernel_reduce`)
  - Explicit invertible `sendToLast` basis change (`P * u = e_n`)
  - Characteristic-free congruence invariance of alternating matrices `Alt_m(F)`
-/
import WedgeRank.Field

namespace WedgeRank

section LinAlg
variable {F : Type} [Field F]

/-! ## Vector spaces `I → F`, linear combinations, span, and independence -/

/-- Linear combination `∑_{k : Fin r} c k * v k` evaluated at coordinate `idx`. -/
def linComb {I : Type} (r : Nat) (c : Fin r → F) (v : Fin r → (I → F)) (idx : I) : F :=
  finSum r (fun k => c k * v k idx)

/-- Membership in the `F`-linear span of `v : Fin r → (I → F)`. -/
def InSpan {I : Type} {r : Nat} (v : Fin r → (I → F)) (x : I → F) : Prop :=
  ∃ c : Fin r → F, ∀ idx, x idx = linComb r c v idx

/-- Linear independence of `u : Fin d → (I → F)`. -/
def LinIndep {I : Type} {d : Nat} (u : Fin d → (I → F)) : Prop :=
  ∀ c : Fin d → F, (∀ idx, linComb d c u idx = 0) → ∀ i, c i = 0

/-- Append two finite families `w : Fin a → V` and `v : Fin b → V`. -/
def appendFam {V : Type} {a b : Nat} (w : Fin a → V) (v : Fin b → V) : Fin (a + b) → V :=
  fun k =>
    if h : k.val < a then w ⟨k.val, h⟩
    else v ⟨k.val - a, by have := k.isLt; omega⟩

theorem linComb_append {I : Type} {a b : Nat} (c : Fin (a + b) → F)
    (w : Fin a → (I → F)) (v : Fin b → (I → F)) (idx : I) :
    linComb (a + b) c (appendFam w v) idx =
      linComb a (fun i => c ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) w idx +
      linComb b (fun j => c ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) v idx := by
  unfold linComb
  rw [finSum_add_split]
  congr 1
  · apply finSum_congr; intro i
    unfold appendFam
    simp only [i.isLt, ↓reduceDIte]
  · apply finSum_congr; intro j
    unfold appendFam
    have hge : ¬ (a + j.val < a) := by omega
    simp only [hge, ↓reduceDIte]
    have hsub : a + j.val - a = j.val := by omega
    congr 2; exact Fin.ext hsub

theorem inSpan_append_iff {I : Type} {a b : Nat} (w : Fin a → (I → F)) (v : Fin b → (I → F))
    (x : I → F) :
    InSpan (appendFam w v) x ↔
      ∃ (cw : Fin a → F) (cv : Fin b → F), ∀ idx, x idx = linComb a cw w idx + linComb b cv v idx := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun i => c ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩,
            fun j => c ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩, fun idx => ?_⟩
    rw [hc idx, linComb_append]
  · rintro ⟨cw, cv, h⟩
    refine ⟨appendFam cw cv, fun idx => ?_⟩
    rw [h idx, linComb_append]
    congr 1
    · apply finSum_congr; intro i
      unfold appendFam; simp only [i.isLt, ↓reduceDIte]
    · apply finSum_congr; intro j
      unfold appendFam
      have hge : ¬ (a + j.val < a) := by omega
      simp only [hge, ↓reduceDIte]
      have hsub : j.val = a + j.val - a := by omega
      congr 2; exact Fin.ext hsub

/-- Append a single vector `x` at the end of `w : Fin a → V`. -/
def snocFam {V : Type} {a : Nat} (w : Fin a → V) (x : V) : Fin (a + 1) → V :=
  fun k => if h : k.val < a then w ⟨k.val, h⟩ else x

theorem linComb_snoc {I : Type} {a : Nat} (c : Fin (a + 1) → F)
    (w : Fin a → (I → F)) (x : I → F) (idx : I) :
    linComb (a + 1) c (snocFam w x) idx =
      linComb a (fun i => c i.castSucc) w idx + c ⟨a, Nat.lt_succ_self a⟩ * x idx := by
  unfold linComb
  rw [finSum_succ]
  congr 1
  · apply finSum_congr; intro i
    unfold snocFam; simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]
  · unfold snocFam
    have hge : ¬ (a < a) := Nat.lt_irrefl a
    simp only [hge, ↓reduceDIte]

/-- Core Steinitz replacement invariant: replace `d` vectors of `v` by `u`. -/
private theorem steinitz_replace_aux {I : Type} :
    ∀ (d a b : Nat) (w : Fin a → (I → F)) (u : Fin d → (I → F)) (v : Fin b → (I → F)),
      LinIndep (appendFam w u) →
      (∀ i : Fin d, InSpan (appendFam w v) (u i)) →
      ∃ (_ : d ≤ b) (idx : Fin (b - d) → Fin b),
        ∀ x : I → F, InSpan (appendFam w v) x →
          InSpan (appendFam (appendFam w u) (fun j => v (idx j))) x
  | 0, a, b, w, u, v, _, _ => by
    refine ⟨Nat.zero_le b, fun j => ⟨j.val, by have := j.isLt; omega⟩, fun x hx => ?_⟩
    rw [inSpan_append_iff] at hx ⊢
    rcases hx with ⟨cw, cv, hxc⟩
    refine ⟨fun k => cw ⟨k.val, by have := k.isLt; omega⟩,
            fun j => cv ⟨j.val, by have := j.isLt; omega⟩, fun idx => ?_⟩
    rw [hxc idx]
    congr 1
    unfold linComb
    apply finSum_congr; intro k
    unfold appendFam
    have hk : k.val < a := by have := k.isLt; omega
    simp only [hk, ↓reduceDIte]
  | d + 1, a, b, w, u, v, hli, hspan => by
    let u0 : I → F := u ⟨0, Nat.zero_lt_succ d⟩
    let uTail : Fin d → (I → F) := fun i => u i.succ
    -- Express `u0` in `InSpan (appendFam w v)`
    have hu0 := (inSpan_append_iff w v u0).mp (hspan ⟨0, Nat.zero_lt_succ d⟩)
    rcases hu0 with ⟨cw0, cv0, hcu0⟩
    -- At least one coefficient `cv0 j0` must be nonzero, else `u0 ∈ span w`, contradicting `hli`.
    have hex : ∃ j0 : Fin b, cv0 j0 ≠ 0 := by
      apply Classical.byContradiction
      intro hall
      have hzero : ∀ j : Fin b, cv0 j = 0 := fun j =>
        Classical.byContradiction (fun hne => hall ⟨j, hne⟩)
      -- Build nontrivial relation `∑ cw0_i w_i + (-1) * u0 = 0`
      let rel : Fin (a + (d + 1)) → F := fun k =>
        if h : k.val < a then cw0 ⟨k.val, h⟩
        else if k.val = a then -(1 : F) else 0
      have hrel0 : ∀ idx, linComb (a + (d + 1)) rel (appendFam w u) idx = 0 := by
        intro idx
        rw [linComb_append]
        have h1 : linComb a (fun i => rel ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a (d + 1))⟩) w idx =
                  linComb a cw0 w idx := by
          unfold linComb; apply finSum_congr; intro i
          simp only [rel, i.isLt, ↓reduceDIte]
        have h2 : linComb (d + 1) (fun j => rel ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) u idx =
                  -(u0 idx) := by
          unfold linComb
          rw [finSum_succ_first]
          have hfirst : rel ⟨a + 0, Nat.add_lt_add_left (Nat.zero_lt_succ d) a⟩ * u ⟨0, Nat.zero_lt_succ d⟩ idx =
                        -(u0 idx) := by
            have hge : ¬ (a < a) := Nat.lt_irrefl a
            change (if h : a + 0 < a then cw0 ⟨a + 0, h⟩ else if a + 0 = a then -(1 : F) else 0) * u0 idx = -(u0 idx)
            simp only [Nat.add_zero, hge, ↓reduceDIte, ↓reduceIte, Field.neg_mul, Field.one_mul]
          have hrest : finSum d (fun i => rel ⟨a + i.succ.val, Nat.add_lt_add_left i.succ.isLt a⟩ * u i.succ idx) = 0 := by
            rw [finSum_congr (g := fun _ => (0 : F))]
            · exact finSum_const_zero d
            · intro i
              have hge : ¬ (a + i.succ.val < a) := by omega
              have hne : a + i.succ.val ≠ a := by simp only [Fin.val_succ]; omega
              simp only [rel, hge, ↓reduceDIte, hne, ↓reduceIte, Field.zero_mul]
          rw [hfirst, hrest, Field.add_zero]
        rw [h1, h2]
        have hv0 : linComb b cv0 v idx = 0 := by
          unfold linComb
          rw [finSum_congr (g := fun _ => (0 : F))]
          · exact finSum_const_zero b
          · intro j; rw [hzero j, Field.zero_mul]
        have hu0' : u0 idx = linComb a cw0 w idx := by
          rw [hcu0 idx, hv0, Field.add_zero]
        rw [hu0', Field.add_neg_cancel]
      have hc := hli rel hrel0 ⟨a, by omega⟩
      have hge : ¬ (a < a) := Nat.lt_irrefl a
      simp only [rel, hge, ↓reduceDIte, ↓reduceIte] at hc
      exact Field.one_ne_zero (Field.neg_eq_zero_iff.mp hc)
    rcases hex with ⟨j0, hj0⟩
    -- Since `j0 : Fin b`, `b = b' + 1`
    cases b with
    | zero => exact Fin.elim0 j0
    | succ b' =>
      let w' : Fin (a + 1) → (I → F) := snocFam w u0
      let v' : Fin b' → (I → F) := fun j => v (removeIdx j0 j)
      -- Express `v j0` as a linear combination of `w'` and `v'`
      have hvj0 : ∀ idx, v j0 idx =
          Field.inv (cv0 j0) * (u0 idx - linComb a cw0 w idx -
            finSum b' (fun j => cv0 (removeIdx j0 j) * v' j idx)) := by
        intro idx
        have hsplit : linComb (b' + 1) cv0 v idx =
            cv0 j0 * v j0 idx + finSum b' (fun j => cv0 (removeIdx j0 j) * v' j idx) :=
          finSum_split_idx j0 (fun j => cv0 j * v j idx)
        have heq := hcu0 idx
        rw [hsplit] at heq
        have h1 : cv0 j0 * v j0 idx =
            u0 idx - linComb a cw0 w idx - finSum b' (fun j => cv0 (removeIdx j0 j) * v' j idx) := by
          apply Field.eq_of_sub_eq_zero
          rw [heq]
          have hsub : ∀ p q r : F, (p + (q + r)) - p - r = q := by
            intro p q r
            rw [Field.add_comm p, Field.add_sub_cancel, Field.add_sub_cancel]
          rw [hsub, Field.sub_self]
        rw [← h1, ← Field.mul_assoc, Field.inv_mul_cancel hj0, Field.one_mul]
      -- Step transfer: every `x ∈ InSpan (appendFam w v)` lies in `InSpan (appendFam w' v')`!
      have htransfer : ∀ x : I → F, InSpan (appendFam w v) x → InSpan (appendFam w' v') x := by
        intro x hx
        rw [inSpan_append_iff] at hx ⊢
        rcases hx with ⟨cw, cv, hxc⟩
        let alpha : F := cv j0 * Field.inv (cv0 j0)
        refine ⟨snocFam (fun i => cw i - alpha * cw0 i) alpha,
                fun j => cv (removeIdx j0 j) - alpha * cv0 (removeIdx j0 j), fun idx => ?_⟩
        rw [hxc idx, linComb_snoc]
        have hsplit : linComb (b' + 1) cv v idx =
            cv j0 * v j0 idx + finSum b' (fun j => cv (removeIdx j0 j) * v' j idx) :=
          finSum_split_idx j0 (fun j => cv j * v j idx)
        rw [hsplit, hvj0 idx]
        -- Expand `linComb a (cw - alpha*cw0) w + alpha*u0 + linComb b' (cv' - alpha*cv0') v'`
        have hA : linComb a (fun i => cw i - alpha * cw0 i) w idx =
                  linComb a cw w idx - alpha * linComb a cw0 w idx := by
          unfold linComb
          rw [← finSum_mul_left, ← finSum_sub]
          apply finSum_congr; intro i
          rw [Field.sub_mul, Field.mul_assoc]
        have hB : linComb b' (fun j => cv (removeIdx j0 j) - alpha * cv0 (removeIdx j0 j)) v' idx =
                  finSum b' (fun j => cv (removeIdx j0 j) * v' j idx) -
                  alpha * finSum b' (fun j => cv0 (removeIdx j0 j) * v' j idx) := by
          unfold linComb
          rw [← finSum_mul_left, ← finSum_sub]
          apply finSum_congr; intro j
          rw [Field.sub_mul, Field.mul_assoc]
        have hC : cv j0 * (Field.inv (cv0 j0) * (u0 idx - linComb a cw0 w idx -
                    finSum b' (fun j => cv0 (removeIdx j0 j) * v' j idx))) =
                  alpha * u0 idx - alpha * linComb a cw0 w idx -
                    alpha * finSum b' (fun j => cv0 (removeIdx j0 j) * v' j idx) := by
          rw [← Field.mul_assoc, Field.mul_sub, Field.mul_sub]
        have hsnoc_last : snocFam (fun i => cw i - alpha * cw0 i) alpha ⟨a, Nat.lt_succ_self a⟩ = alpha := by
          unfold snocFam; simp only [Nat.lt_irrefl a, ↓reduceDIte]
        have hsnoc_init : (fun i : Fin a => snocFam (fun i => cw i - alpha * cw0 i) alpha i.castSucc) =
                          (fun i => cw i - alpha * cw0 i) := by
          funext i; unfold snocFam; simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]
        rw [hsnoc_last, hsnoc_init, hA, hB, hC]
        -- Pure additive cancellation: `A + (U - B - C + D) = (A - B) + U + (D - C)`
        have hlin : ∀ A B C D U : F, A + ((U - B - C) + D) = ((A - B) + U) + (D - C) := by
          intro A B C D U
          simp only [Field.sub_eq_add_neg]
          calc A + ((U + -B + -C) + D)
              = A + ((U + -B) + (-C + D)) := by rw [Field.add_assoc (U + -B) (-C) D]
            _ = A + ((-B + U) + (D + -C)) := by rw [Field.add_comm U (-B), Field.add_comm (-C) D]
            _ = (A + (-B + U)) + (D + -C) := by rw [← Field.add_assoc]
            _ = ((A + -B) + U) + (D + -C) := by rw [← Field.add_assoc A (-B) U]
        exact hlin _ _ _ _ _
      -- Show `appendFam w' uTail` is linearly independent (same family as `appendFam w u`!)
      have hli' : LinIndep (appendFam w' uTail) := by
        intro c hc
        let cOrig : Fin (a + (d + 1)) → F := fun k => c ⟨k.val, by have := k.isLt; omega⟩
        have hsame : ∀ idx, linComb (a + (d + 1)) cOrig (appendFam w u) idx =
                            linComb (a + 1 + d) c (appendFam w' uTail) idx := by
          intro idx
          rw [linComb_append, linComb_append, linComb_snoc]
          have h1 : linComb a (fun i => cOrig ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a (d + 1))⟩) w idx =
                    linComb a (fun i => c ⟨i.castSucc.val, Nat.lt_of_lt_of_le i.castSucc.isLt (Nat.le_add_right (a + 1) d)⟩) w idx := by
            unfold linComb; apply finSum_congr; intro i; rfl
          have h2 : linComb (d + 1) (fun j => cOrig ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) u idx =
                    c ⟨a, by omega⟩ * u0 idx +
                    linComb d (fun j => c ⟨a + 1 + j.val, Nat.add_lt_add_left j.isLt (a + 1)⟩) uTail idx := by
            unfold linComb
            rw [finSum_succ_first]
            congr 1
            apply finSum_congr; intro j
            have hval : a + j.succ.val = a + 1 + j.val := by simp only [Fin.val_succ]; omega
            simp only [cOrig, uTail]
            congr 2; exact Fin.ext hval
          rw [h1, h2, ← Field.add_assoc]
        have hc0 : ∀ k : Fin (a + (d + 1)), cOrig k = 0 :=
          hli cOrig (fun idx => by rw [hsame idx]; exact hc idx)
        intro k
        exact hc0 ⟨k.val, by have := k.isLt; omega⟩
      -- Apply IH to `(d, a + 1, b', w', uTail, v')`
      have hspan' : ∀ i : Fin d, InSpan (appendFam w' v') (uTail i) :=
        fun i => htransfer (uTail i) (hspan i.succ)
      obtain ⟨hle, idx', hcov⟩ := steinitz_replace_aux d (a + 1) b' w' uTail v' hli' hspan'
      refine ⟨Nat.succ_le_succ hle, fun j => removeIdx j0 (idx' ⟨j.val, by have := j.isLt; omega⟩), fun x hx => ?_⟩
      have hx' := hcov x (htransfer x hx)
      rw [inSpan_append_iff] at hx' ⊢
      rcases hx' with ⟨cwu, cv', hxc'⟩
      refine ⟨fun k => cwu ⟨k.val, by have := k.isLt; omega⟩,
              fun j => cv' ⟨j.val, by have := j.isLt; omega⟩, fun idx => ?_⟩
      rw [hxc' idx]
      congr 1
      · -- `linComb (a + 1 + d) cwu (appendFam w' uTail) = linComb (a + (d + 1)) cwu' (appendFam w u)`
        rw [linComb_append, linComb_append, linComb_snoc]
        have h2 : linComb (d + 1) (fun j => cwu ⟨a + j.val, by have := j.isLt; omega⟩) u idx =
                  cwu ⟨a, by omega⟩ * u0 idx +
                  linComb d (fun j => cwu ⟨a + 1 + j.val, Nat.add_lt_add_left j.isLt (a + 1)⟩) uTail idx := by
          unfold linComb; rw [finSum_succ_first]
          congr 1
          apply finSum_congr; intro j
          have hval : a + j.succ.val = a + 1 + j.val := by simp only [Fin.val_succ]; omega
          simp only [uTail]; congr 2; exact Fin.ext hval
        rw [h2, Field.add_assoc]
        rfl
      · unfold linComb
        have hcast : ∀ {m n : Nat} (hm : m = n) (f : Fin m → F) (g : Fin n → F),
            (∀ i : Fin m, f i = g ⟨i.val, hm ▸ i.isLt⟩) → finSum m f = finSum n g := by
          intro m n hm f g hfg; subst hm; exact finSum_congr hfg
        exact hcast (by omega) _ _ (fun _ => rfl)

/-- Steinitz cardinality bound: `d` linearly independent vectors in the span of `r` vectors imply `d ≤ r`. -/
theorem steinitz_card_le {I : Type} {d r : Nat}
    (u : Fin d → (I → F)) (v : Fin r → (I → F))
    (hli : LinIndep u) (hspan : ∀ i : Fin d, InSpan v (u i)) : d ≤ r := by
  let w0 : Fin 0 → (I → F) := Fin.elim0
  have hli0 : LinIndep (appendFam w0 u) := by
    intro c hc i
    have hc' : ∀ idx, linComb d (fun j => c ⟨0 + j.val, Nat.add_lt_add_left j.isLt 0⟩) u idx = 0 := by
      intro idx
      have h := hc idx
      rw [linComb_append] at h
      have h0 : linComb 0 (fun k => c ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right 0 d)⟩) w0 idx = 0 := rfl
      rw [h0, Field.zero_add] at h
      exact h
    have hi := hli _ hc' ⟨i.val, by have := i.isLt; omega⟩
    have heq : (⟨0 + i.val, Nat.add_lt_add_left (by have := i.isLt; omega) 0⟩ : Fin (0 + d)) = i :=
      Fin.ext (Nat.zero_add i.val)
    rw [heq] at hi; exact hi
  have hspan0 : ∀ i : Fin d, InSpan (appendFam w0 v) (u i) := by
    intro i
    rcases hspan i with ⟨c, hc⟩
    rw [inSpan_append_iff]
    exact ⟨Fin.elim0, c, fun idx => by rw [hc idx]; exact (Field.zero_add _).symm⟩
  obtain ⟨hle, _, _⟩ := steinitz_replace_aux d 0 r w0 u v hli0 hspan0
  exact hle

/-- Kernel-quotient generator reduction: if `u_0..u_{d-1}` are linearly independent in `span v`
and lie in `ker L` for a linear map `L`, then `L(span v)` is spanned by `r - d` images `L(v_{idx j})`. -/
theorem steinitz_kernel_reduce {I J : Type} {d r : Nat}
    (u : Fin d → (I → F)) (v : Fin r → (I → F))
    (L : (I → F) → (J → F))
    (hL_comb : ∀ (m : Nat) (c : Fin m → F) (g : Fin m → (I → F)) (j : J),
      L (linComb m c g) j = linComb m c (fun k => L (g k)) j)
    (hli : LinIndep u)
    (hspan : ∀ i : Fin d, InSpan v (u i))
    (hker : ∀ i : Fin d, ∀ j : J, L (u i) j = 0) :
    ∃ (_ : d ≤ r) (idx : Fin (r - d) → Fin r),
      ∀ x : I → F, InSpan v x → InSpan (fun k => L (v (idx k))) (L x) := by
  let w0 : Fin 0 → (I → F) := Fin.elim0
  have hli0 : LinIndep (appendFam w0 u) := by
    intro c hc i
    have hc' : ∀ idx, linComb d (fun j => c ⟨0 + j.val, Nat.add_lt_add_left j.isLt 0⟩) u idx = 0 := by
      intro idx
      have h := hc idx; rw [linComb_append] at h
      have h0 : linComb 0 (fun k => c ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right 0 d)⟩) w0 idx = 0 := rfl
      rw [h0, Field.zero_add] at h; exact h
    have hi := hli _ hc' ⟨i.val, by have := i.isLt; omega⟩
    have heq : (⟨0 + i.val, Nat.add_lt_add_left (by have := i.isLt; omega) 0⟩ : Fin (0 + d)) = i :=
      Fin.ext (Nat.zero_add i.val)
    rw [heq] at hi; exact hi
  have hspan0 : ∀ i : Fin d, InSpan (appendFam w0 v) (u i) := by
    intro i
    rcases hspan i with ⟨c, hc⟩
    rw [inSpan_append_iff]
    exact ⟨Fin.elim0, c, fun idx => by rw [hc idx]; exact (Field.zero_add _).symm⟩
  obtain ⟨hle, idx, hcov⟩ := steinitz_replace_aux d 0 r w0 u v hli0 hspan0
  refine ⟨hle, idx, fun x hx => ?_⟩
  have hx0 : InSpan (appendFam w0 v) x := by
    rcases hx with ⟨c, hc⟩
    rw [inSpan_append_iff]
    exact ⟨Fin.elim0, c, fun i => by rw [hc i]; exact (Field.zero_add _).symm⟩
  rcases hcov x hx0 with ⟨c, hc⟩
  have hx_eq : x = linComb ((0 + d) + (r - d)) c (appendFam (appendFam w0 u) (fun k => v (idx k))) :=
    funext hc
  refine ⟨fun k => c ⟨(0 + d) + k.val, Nat.add_lt_add_left k.isLt (0 + d)⟩, fun j => ?_⟩
  rw [hx_eq, hL_comb]
  -- Split `linComb ((0 + d) + (r - d))` into `u`-part (= 0!) + `v`-part
  unfold linComb
  rw [finSum_add_split]
  have hker_part : finSum (0 + d) (fun i =>
      c ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right (0 + d) (r - d))⟩ *
      L (appendFam (appendFam w0 u) (fun k => v (idx k))
        ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right (0 + d) (r - d))⟩) j) = 0 := by
    rw [finSum_congr (g := fun _ => (0 : F))]
    · exact finSum_const_zero (0 + d)
    · intro i
      unfold appendFam
      simp only [i.isLt, ↓reduceDIte]
      have hge : ¬ (i.val < 0) := Nat.not_lt_zero i.val
      simp only [hge, ↓reduceDIte]
      rw [hker ⟨i.val - 0, by have := i.isLt; omega⟩ j, Field.mul_zero]
  rw [hker_part, Field.zero_add]
  apply finSum_congr; intro k
  unfold appendFam
  have hge : ¬ (0 + d + k.val < 0 + d) := by omega
  simp only [hge, ↓reduceDIte]
  have hsub : (⟨0 + d + k.val - (0 + d), by omega⟩ : Fin (r - d)) = k := Fin.ext (by dsimp; omega)
  rw [hsub]

/-! ## Matrices, `sendToLast` basis change, and characteristic-free `Alt_m(F)` congruence -/

/-- `m × m` matrix multiplication. -/
def matMul {m : Nat} (A B : Fin m → Fin m → F) (i j : Fin m) : F :=
  finSum m (fun k => A i k * B k j)

/-- `m × m` matrix transpose. -/
def matTrans {m : Nat} (A : Fin m → Fin m → F) (i j : Fin m) : F := A j i

/-- `m × m` matrix-vector product. -/
def matVec {m : Nat} (A : Fin m → Fin m → F) (v : Fin m → F) (i : Fin m) : F :=
  finSum m (fun k => A i k * v k)

/-- `m × m` identity matrix. -/
def idMat {m : Nat} (i j : Fin m) : F := if i = j then 1 else 0

/-- Rank-1 outer product `(u ⊗ v)_{ij} = u_i v_j`. -/
def outer {m : Nat} (u v : Fin m → F) (p : Fin m × Fin m) : F := u p.1 * v p.2

/-- Congruence action `P M P^T` on `M : Fin m × Fin m → F`. -/
def conjMat {m : Nat} (P : Fin m → Fin m → F) (M : Fin m × Fin m → F) (p : Fin m × Fin m) : F :=
  finSum m (fun a => finSum m (fun b => P p.1 a * M (a, b) * P p.2 b))

theorem conjMat_outer {m : Nat} (P : Fin m → Fin m → F) (u v : Fin m → F) (p : Fin m × Fin m) :
    conjMat P (outer u v) p = outer (matVec P u) (matVec P v) p := by
  unfold conjMat outer matVec
  calc finSum m (fun a => finSum m (fun b => P p.1 a * (u a * v b) * P p.2 b))
      = finSum m (fun a => finSum m (fun b => (P p.1 a * u a) * (P p.2 b * v b))) := by
        apply finSum_congr; intro a; apply finSum_congr; intro b
        rw [← Field.mul_assoc, Field.mul_assoc (P p.1 a * u a), Field.mul_comm (v b)]
    _ = finSum m (fun a => (P p.1 a * u a) * finSum m (fun b => P p.2 b * v b)) := by
        apply finSum_congr; intro a; exact finSum_mul_left m _ _
    _ = finSum m (fun a => P p.1 a * u a) * finSum m (fun b => P p.2 b * v b) :=
        finSum_mul_right m _ _

theorem conjMat_linComb {m r : Nat} (P : Fin m → Fin m → F) (c : Fin r → F)
    (g : Fin r → (Fin m × Fin m → F)) (p : Fin m × Fin m) :
    conjMat P (linComb r c g) p = linComb r c (fun k => conjMat P (g k)) p := by
  unfold conjMat linComb
  calc finSum m (fun a => finSum m (fun b => P p.1 a * finSum r (fun k => c k * g k (a, b)) * P p.2 b))
      = finSum m (fun a => finSum m (fun b => finSum r (fun k => c k * (P p.1 a * g k (a, b) * P p.2 b)))) := by
        apply finSum_congr; intro a; apply finSum_congr; intro b
        rw [← finSum_mul_left, ← finSum_mul_right]
        apply finSum_congr; intro k
        rw [← Field.mul_assoc, ← Field.mul_assoc, Field.mul_comm (P p.1 a) (c k), Field.mul_assoc (c k)]
    _ = finSum m (fun a => finSum r (fun k => finSum m (fun b => c k * (P p.1 a * g k (a, b) * P p.2 b)))) := by
        apply finSum_congr; intro a; exact finSum_swap m r _
    _ = finSum r (fun k => finSum m (fun a => finSum m (fun b => c k * (P p.1 a * g k (a, b) * P p.2 b)))) :=
        finSum_swap m r _
    _ = finSum r (fun k => c k * finSum m (fun a => finSum m (fun b => P p.1 a * g k (a, b) * P p.2 b))) := by
        apply finSum_congr; intro k
        rw [← finSum_mul_left]
        apply finSum_congr; intro a
        exact finSum_mul_left m _ _

theorem conjMat_assoc {m : Nat} (P Q : Fin m → Fin m → F) (M : Fin m × Fin m → F) (p : Fin m × Fin m) :
    conjMat P (conjMat Q M) p = conjMat (matMul P Q) M p := by
  unfold conjMat matMul
  -- Expand LHS: ∑_a ∑_b P(p.1,a) * (∑_c ∑_d Q(a,c) M(c,d) Q(b,d)) * P(p.2,b)
  calc finSum m (fun a => finSum m (fun b =>
          P p.1 a * finSum m (fun c => finSum m (fun d => Q a c * M (c, d) * Q b d)) * P p.2 b))
      = finSum m (fun a => finSum m (fun b =>
          finSum m (fun c => finSum m (fun d => (P p.1 a * Q a c) * M (c, d) * (P p.2 b * Q b d))))) := by
        apply finSum_congr; intro a; apply finSum_congr; intro b
        rw [← finSum_mul_left, ← finSum_mul_right]
        apply finSum_congr; intro c
        rw [← finSum_mul_left, ← finSum_mul_right]
        apply finSum_congr; intro d
        rw [← Field.mul_assoc, ← Field.mul_assoc, ← Field.mul_assoc, Field.mul_assoc (P p.1 a * Q a c * M (c, d)),
            Field.mul_comm (Q b d) (P p.2 b), ← Field.mul_assoc (P p.1 a * Q a c * M (c, d))]
    _ = finSum m (fun a => finSum m (fun c => finSum m (fun b => finSum m (fun d =>
          (P p.1 a * Q a c) * M (c, d) * (P p.2 b * Q b d))))) := by
        apply finSum_congr; intro a; exact finSum_swap m m _
    _ = finSum m (fun c => finSum m (fun a => finSum m (fun d => finSum m (fun b =>
          (P p.1 a * Q a c) * M (c, d) * (P p.2 b * Q b d))))) := by
        rw [finSum_swap m m]
        apply finSum_congr; intro c; apply finSum_congr; intro a; exact finSum_swap m m _
    _ = finSum m (fun c => finSum m (fun d => finSum m (fun a => finSum m (fun b =>
          (P p.1 a * Q a c) * M (c, d) * (P p.2 b * Q b d))))) := by
        apply finSum_congr; intro c; exact finSum_swap m m _
    _ = finSum m (fun c => finSum m (fun d =>
          finSum m (fun a => P p.1 a * Q a c) * M (c, d) * finSum m (fun b => P p.2 b * Q b d))) := by
        apply finSum_congr; intro c; apply finSum_congr; intro d
        calc finSum m (fun a => finSum m (fun b => (P p.1 a * Q a c) * M (c, d) * (P p.2 b * Q b d)))
            = finSum m (fun a => ((P p.1 a * Q a c) * M (c, d)) * finSum m (fun b => P p.2 b * Q b d)) := by
              apply finSum_congr; intro a; exact finSum_mul_left m _ _
          _ = finSum m (fun a => (P p.1 a * Q a c) * M (c, d)) * finSum m (fun b => P p.2 b * Q b d) :=
              finSum_mul_right m _ _
          _ = finSum m (fun a => P p.1 a * Q a c) * M (c, d) * finSum m (fun b => P p.2 b * Q b d) := by
              rw [finSum_mul_right]

theorem conjMat_id {m : Nat} (M : Fin m × Fin m → F) (p : Fin m × Fin m) :
    conjMat idMat M p = M p := by
  unfold conjMat idMat
  have hinner : ∀ a, finSum m (fun b => (if p.1 = a then (1 : F) else 0) * M (a, b) * (if p.2 = b then 1 else 0)) =
                     (if p.1 = a then (1 : F) else 0) * M (a, p.2) := by
    intro a
    rw [finSum_congr (g := fun b => if p.2 = b then (if p.1 = a then (1 : F) else 0) * M (a, b) else 0)]
    · exact finSum_ite_eq' m p.2 _
    · intro b; by_cases h : p.2 = b
      · simp only [h, ↓reduceIte, Field.mul_one]
      · simp only [h, ↓reduceIte, Field.mul_zero]
  rw [finSum_congr hinner]
  rw [finSum_congr (g := fun a => if p.1 = a then M (a, p.2) else 0)]
  · exact finSum_ite_eq' m p.1 (fun a => M (a, p.2))
  · intro a; by_cases h : p.1 = a
    · simp only [h, ↓reduceIte, Field.one_mul]
    · simp only [h, ↓reduceIte, Field.zero_mul]

/-- Alternating `m × m` matrices over ANY field `F` (including `char F = 2`). -/
def IsAlt (m : Nat) (M : Fin m × Fin m → F) : Prop :=
  (∀ i, M (i, i) = 0) ∧ (∀ i j, M (j, i) = -M (i, j))

/-- Characteristic-free double-sum cancellation for alternating forms:
`∑_a ∑_b f a b = 0` whenever `f a a = 0` and `f b a = - f a b` (no division by 2!). -/
private theorem finSum_double_alt :
    ∀ (m : Nat) (f : Fin m → Fin m → F),
      (∀ a, f a a = 0) → (∀ a b, f b a = -f a b) →
      finSum m (fun a => finSum m (fun b => f a b)) = 0
  | 0, _, _, _ => rfl
  | m + 1, f, hdiag, hskew => by
    rw [finSum_succ]
    have hsplit : finSum m (fun a => finSum (m + 1) (fun b => f a.castSucc b)) =
                  finSum m (fun a => finSum m (fun b => f a.castSucc b.castSucc)) +
                  finSum m (fun a => f a.castSucc ⟨m, Nat.lt_succ_self m⟩) := by
      rw [← finSum_add]
      apply finSum_congr; intro a; rfl
    rw [hsplit, finSum_succ]
    have hih := finSum_double_alt m (fun a b => f a.castSucc b.castSucc)
      (fun a => hdiag a.castSucc) (fun a b => hskew a.castSucc b.castSucc)
    have hpair : finSum m (fun a => f a.castSucc ⟨m, Nat.lt_succ_self m⟩) +
                 finSum m (fun b => f ⟨m, Nat.lt_succ_self m⟩ b.castSucc) = 0 := by
      rw [← finSum_add, finSum_congr (g := fun _ => (0 : F))]
      · exact finSum_const_zero m
      · intro a; rw [hskew a.castSucc ⟨m, Nat.lt_succ_self m⟩, Field.add_neg_cancel]
    rw [hih, Field.zero_add, hdiag ⟨m, Nat.lt_succ_self m⟩, Field.add_zero, hpair]

theorem isAlt_conjMat {m : Nat} (P : Fin m → Fin m → F) (M : Fin m × Fin m → F) (hM : IsAlt m M) :
    IsAlt m (conjMat P M) := by
  constructor
  · intro i
    unfold conjMat
    apply finSum_double_alt m (fun a b => P i a * M (a, b) * P i b)
    · intro a; rw [hM.1 a, Field.mul_zero, Field.zero_mul]
    · intro a b
      rw [hM.2 a b, Field.mul_neg, Field.neg_mul]
      congr 1
      rw [Field.mul_comm (P i b), Field.mul_assoc (M (a, b)), Field.mul_comm (P i b) (P i a),
          ← Field.mul_assoc, Field.mul_comm (M (a, b))]
  · intro i j
    unfold conjMat
    rw [← finSum_neg, finSum_swap]
    apply finSum_congr; intro a
    rw [← finSum_neg]
    apply finSum_congr; intro b
    rw [hM.2 a b, Field.mul_neg, Field.neg_mul]
    congr 1
    rw [Field.mul_comm (P j b), Field.mul_assoc (M (a, b)), Field.mul_comm (P j b) (P i a),
        ← Field.mul_assoc, Field.mul_comm (M (a, b))]

/-- Construct explicit invertible matrices `P, Pinv` sending any nonzero `u : Fin (n+1) → F`
to the last standard basis vector `e_n` (`P * u = e_n`, `P * Pinv = I`, `Pinv * P = I`). -/
theorem exists_sendToLast {n : Nat} (u : Fin (n + 1) → F) (hu : ∃ p : Fin (n + 1), u p ≠ 0) :
    ∃ (P Pinv : Fin (n + 1) → Fin (n + 1) → F),
      (∀ i j, matMul P Pinv i j = idMat i j) ∧
      (∀ i j, matMul Pinv P i j = idMat i j) ∧
      (∀ i : Fin (n + 1), matVec P u i = if i.val = n then 1 else 0) := by
  rcases hu with ⟨p, hp⟩
  let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  -- Step 1: permutation `S` swapping `p` and `last`
  let v : Fin (n + 1) → F := fun i => u (swapIdx p last i)
  have hvn : v last ≠ 0 := by
    change u (swapIdx p last last) ≠ 0
    unfold swapIdx
    by_cases h : last = p
    · simp only [h, ↓reduceIte]; exact hp
    · simp only [h, ↓reduceIte]; exact hp
  -- Step 2: elementary shear `E` sending `v` (with `v last ≠ 0`) to `e_last`, composed with `S`!
  -- E(i, j): if i = last then (if j = last then inv(v last) else 0)
  --          else (if j = i then 1 else if j = last then -(v i * inv(v last)) else 0)
  -- P(i, j) = E(i, swapIdx p last j)
  let E : Fin (n + 1) → Fin (n + 1) → F := fun i j =>
    if i = last then (if j = last then Field.inv (v last) else 0)
    else (if j = i then 1 else if j = last then -(v i * Field.inv (v last)) else 0)
  let Einv : Fin (n + 1) → Fin (n + 1) → F := fun i j =>
    if i = last then (if j = last then v last else 0)
    else (if j = i then 1 else if j = last then v i else 0)
  let P : Fin (n + 1) → Fin (n + 1) → F := fun i j => E i (swapIdx p last j)
  let Pinv : Fin (n + 1) → Fin (n + 1) → F := fun i j => Einv (swapIdx p last i) j
  refine ⟨P, Pinv, ?_, ?_, ?_⟩
  · -- `P * Pinv = I`
    intro i j
    unfold matMul idMat
    change finSum (n + 1) (fun k => E i (swapIdx p last k) * Einv (swapIdx p last k) j) = if i = j then 1 else 0
    rw [finSum_swapIdx p last (fun k => E i k * Einv k j)]
    by_cases hi : i = last
    · subst hi
      have hsum : finSum (n + 1) (fun k => E last k * Einv k j) =
                  finSum (n + 1) (fun k => if k = last then Field.inv (v last) * Einv k j else 0) := by
        apply finSum_congr; intro k
        simp only [E, ↓reduceIte]
        by_cases hk : k = last
        · simp only [hk, ↓reduceIte]
        · simp only [hk, ↓reduceIte, Field.zero_mul]
      rw [hsum, finSum_ite_eq]
      simp only [Einv, ↓reduceIte]
      by_cases hj : last = j
      · subst hj; simp only [↓reduceIte, Field.inv_mul_cancel hvn]
      · have hj' : j ≠ last := Ne.symm hj
        simp only [hj, hj', ↓reduceIte, Field.mul_zero]
    · -- `i ≠ last`: split `k = i` and `k = last`
      have hsum : finSum (n + 1) (fun k => E i k * Einv k j) =
                  E i i * Einv i j + E i last * Einv last j := by
        have hzero : ∀ k, k ≠ i → k ≠ last → E i k * Einv k j = 0 := by
          intro k hki hkl
          simp only [E, hi, hki, hkl, ↓reduceIte, Field.zero_mul]
        -- sum using `finSum_split_idx i` then `finSum_ite_eq`? Even simpler: decompose `E i k`!
        have hdecomp : ∀ k, E i k * Einv k j =
            (if k = i then Einv k j else 0) +
            (if k = last then -(v i * Field.inv (v last)) * Einv k j else 0) := by
          intro k
          by_cases hki : k = i
          · subst hki; simp only [E, hi, ↓reduceIte, Field.one_mul, Field.add_zero]
          · by_cases hkl : k = last
            · subst hkl; simp only [E, hi, hki, ↓reduceIte, Field.zero_add]
            · simp only [E, hi, hki, hkl, ↓reduceIte, Field.zero_mul, Field.add_zero]
        rw [finSum_congr hdecomp, finSum_add, finSum_ite_eq, finSum_ite_eq]
        simp only [E, hi, Ne.symm hi, ↓reduceIte, Field.one_mul]
      rw [hsum]
      simp only [E, Einv, hi, Ne.symm hi, ↓reduceIte, Field.one_mul]
      by_cases hji : j = i
      · subst hji
        have hjl : j ≠ last := hi
        simp only [hjl, ↓reduceIte, Field.mul_zero, Field.add_zero]
      · have hij : i ≠ j := Ne.symm hji
        by_cases hjl : j = last
        · subst hjl
          simp only [hij, hji, ↓reduceIte, Field.neg_mul, Field.mul_assoc,
                     Field.inv_mul_cancel hvn, Field.mul_one, Field.add_neg_cancel]
        · simp only [hij, hji, hjl, ↓reduceIte, Field.mul_zero, Field.add_zero]
  · -- `Pinv * P = I`
    intro i j
    unfold matMul idMat
    have hij_iff : i = j ↔ swapIdx p last i = swapIdx p last j := by
      constructor
      · intro h; rw [h]
      · intro h
        have h1 := congrArg (swapIdx p last) h
        rw [swapIdx_invol, swapIdx_invol] at h1; exact h1
    change finSum (n + 1) (fun k => Einv (swapIdx p last i) k * E k (swapIdx p last j)) = if i = j then 1 else 0
    rw [ite_congr (propext hij_iff) (fun _ => rfl) (fun _ => rfl)]
    generalize swapIdx p last i = i'
    generalize swapIdx p last j = j'
    by_cases hi : i' = last
    · subst hi
      have hsum : finSum (n + 1) (fun k => Einv last k * E k j') =
                  finSum (n + 1) (fun k => if k = last then v last * E k j' else 0) := by
        apply finSum_congr; intro k
        simp only [Einv, ↓reduceIte]
        by_cases hk : k = last
        · simp only [hk, ↓reduceIte]
        · simp only [hk, ↓reduceIte, Field.zero_mul]
      rw [hsum, finSum_ite_eq]
      simp only [E, ↓reduceIte]
      by_cases hj : last = j'
      · subst hj; simp only [↓reduceIte, Field.mul_inv_cancel (v last) hvn]
      · have hj' : j' ≠ last := Ne.symm hj
        simp only [hj, hj', ↓reduceIte, Field.mul_zero]
    · have hdecomp : ∀ k, Einv i' k * E k j' =
          (if k = i' then E k j' else 0) + (if k = last then v i' * E k j' else 0) := by
        intro k
        by_cases hki : k = i'
        · subst hki; simp only [Einv, hi, ↓reduceIte, Field.one_mul, Field.add_zero]
        · by_cases hkl : k = last
          · subst hkl; simp only [Einv, hi, hki, ↓reduceIte, Field.zero_add]
          · simp only [Einv, hi, hki, hkl, ↓reduceIte, Field.zero_mul, Field.add_zero]
      rw [finSum_congr hdecomp, finSum_add, finSum_ite_eq, finSum_ite_eq]
      simp only [E, hi, ↓reduceIte]
      by_cases hji : j' = i'
      · subst hji
        simp only [hi, ↓reduceIte, Field.mul_zero, Field.add_zero]
      · have hij : i' ≠ j' := Ne.symm hji
        by_cases hjl : j' = last
        · subst hjl
          simp only [hij, hji, ↓reduceIte, Field.neg_add_cancel]
        · simp only [hij, hji, hjl, ↓reduceIte, Field.mul_zero, Field.add_zero]
  · -- `matVec P u = e_last`
    intro i
    unfold matVec
    change finSum (n + 1) (fun k => E i (swapIdx p last k) * u k) = if i.val = n then 1 else 0
    have hrew : finSum (n + 1) (fun k => E i (swapIdx p last k) * u k) =
                finSum (n + 1) (fun k => E i k * v k) := by
      rw [← finSum_swapIdx p last (fun k => E i k * v k)]
      apply finSum_congr; intro k
      dsimp only [v]
      rw [swapIdx_invol]
    rw [hrew]
    by_cases hi : i = last
    · subst hi
      have hsum : finSum (n + 1) (fun k => E last k * v k) =
                  finSum (n + 1) (fun k => if k = last then Field.inv (v last) * v k else 0) := by
        apply finSum_congr; intro k
        simp only [E, ↓reduceIte]
        by_cases hk : k = last
        · simp only [hk, ↓reduceIte]
        · simp only [hk, ↓reduceIte, Field.zero_mul]
      rw [hsum, finSum_ite_eq, Field.inv_mul_cancel hvn]
      simp [last]
    · have hdecomp : ∀ k, E i k * v k =
          (if k = i then v k else 0) + (if k = last then -(v i * Field.inv (v last)) * v k else 0) := by
        intro k
        by_cases hki : k = i
        · subst hki; simp only [E, hi, ↓reduceIte, Field.one_mul, Field.add_zero]
        · by_cases hkl : k = last
          · subst hkl; simp only [E, hi, hki, ↓reduceIte, Field.zero_add]
          · simp only [E, hi, hki, hkl, ↓reduceIte, Field.zero_mul, Field.add_zero]
      rw [finSum_congr hdecomp, finSum_add, finSum_ite_eq, finSum_ite_eq,
          Field.neg_mul, Field.mul_assoc, Field.inv_mul_cancel hvn, Field.mul_one, Field.add_neg_cancel]
      have hne : i.val ≠ n := fun h => hi (Fin.ext h)
      simp only [hne, ↓reduceIte]

end LinAlg

end WedgeRank
