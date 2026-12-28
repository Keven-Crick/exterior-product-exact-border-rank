/-
Copyright (c) 2026 Keven Crick · SPDX-License-Identifier: Apache-2.0
THEOREM 2 (All-n Koszul Flattening Border-Rank Lower Bound):
  For every field F with char F ≠ 2 and every n ≥ 2, the algebraic border rank
  of the canonical exterior product wedge_n satisfies
      R_bar_F(wedge_n) ≥ ⌈n² / 2⌉ = ⌊(n² + 1) / 2⌋.
  Proved via the explicit block-diagonal (1×1 + 3×3) inverse C_n * K_n = 2 I_N
  of the signed-Hodge p = n - 2 Mode-A Koszul flattening K_n and the DVR
  right-kernel theorem over F[[t]]. Also proves the exact coordinatewise
  char-2 kernel characterization of K_n (dim ker = C(n, 3) follows on paper).
-/
import WedgeRank.ExactRank

namespace WedgeRank

section KoszulBorderLB
variable {F : Type} [Field F]

/-! ## Formal Power Series Ring `FPS F := Nat → F` -/

/-- Formal power series `∑_{d=0}^∞ f(d) t^d` over `F`. -/
abbrev FPS (F : Type) := Nat → F

def fpsZero : FPS F := fun _ => 0
def fpsOne : FPS F := fun d => if d = 0 then 1 else 0
def fpsConst (c : F) : FPS F := fun d => if d = 0 then c else 0
def fpsAdd (f g : FPS F) : FPS F := fun d => f d + g d
def fpsNeg (f : FPS F) : FPS F := fun d => -f d
def fpsSub (f g : FPS F) : FPS F := fun d => f d - g d
def fpsMul (f g : FPS F) : FPS F := fun d => finSum (d + 1) (fun k => f k.val * g (d - k.val))
def fpsShift (m : Nat) (f : FPS F) : FPS F := fun d => f (d + m)

theorem fpsMul_zero (f : FPS F) (d : Nat) : fpsMul f fpsZero d = 0 := by
  unfold fpsMul fpsZero
  rw [finSum_congr (g := fun _ => (0 : F))]
  · exact finSum_const_zero (d + 1)
  · intro k; exact Field.mul_zero _

theorem fpsZero_mul (f : FPS F) (d : Nat) : fpsMul fpsZero f d = 0 := by
  unfold fpsMul fpsZero
  rw [finSum_congr (g := fun _ => (0 : F))]
  · exact finSum_const_zero (d + 1)
  · intro k; exact Field.zero_mul _

/-- Well-ordering of `Nat` (pure `Init` replacement for `Nat.find`). -/
theorem nat_exists_min (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k < m, ¬ P k := by
  rcases h with ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ k < n, P k
    · rcases hlt with ⟨k, hkn, hk⟩; exact ih k hkn hk
    · exact ⟨n, hn, fun k hkn hk => hlt ⟨k, hkn, hk⟩⟩

theorem fpsMul_one (f : FPS F) (d : Nat) : fpsMul f fpsOne d = f d := by
  unfold fpsMul fpsOne
  rw [finSum_congr (g := fun k : Fin (d + 1) => if k = ⟨d, Nat.lt_succ_self d⟩ then f k.val else 0)]
  · rw [finSum_ite_eq]
  · intro k
    have hiff : d - k.val = 0 ↔ k = ⟨d, Nat.lt_succ_self d⟩ := by
      constructor
      · intro h; exact Fin.ext (by have := k.isLt; dsimp; omega)
      · intro h; rw [h]; simp
    rw [ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)]
    by_cases hk : k = ⟨d, Nat.lt_succ_self d⟩ <;> simp only [hk, ↓reduceIte, Field.mul_one, Field.mul_zero]

theorem fpsOne_mul (f : FPS F) (d : Nat) : fpsMul fpsOne f d = f d := by
  unfold fpsMul fpsOne
  rw [finSum_congr (g := fun k : Fin (d + 1) => if k = ⟨0, Nat.zero_lt_succ d⟩ then f (d - k.val) else 0)]
  · rw [finSum_ite_eq]; simp
  · intro k
    have hiff : k.val = 0 ↔ k = ⟨0, Nat.zero_lt_succ d⟩ :=
      ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
    rw [ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)]
    by_cases hk : k = ⟨0, Nat.zero_lt_succ d⟩ <;> simp only [hk, ↓reduceIte, Field.one_mul, Field.zero_mul]

theorem fpsMul_comm (f g : FPS F) (d : Nat) : fpsMul f g d = fpsMul g f d := by
  unfold fpsMul
  let rev : Fin (d + 1) → Fin (d + 1) := fun k => ⟨d - k.val, by have := k.isLt; omega⟩
  have hrev : ∀ k : Fin (d + 1), rev (rev k) = k := fun k => Fin.ext (by dsimp [rev]; have := k.isLt; omega)
  rw [← finSum_bij rev rev hrev hrev (fun k => f k.val * g (d - k.val))]
  apply finSum_congr; intro k
  dsimp only [rev]
  have hsub : d - (d - k.val) = k.val := by have := k.isLt; omega
  rw [hsub, Field.mul_comm]

theorem fpsMul_add (f g h : FPS F) (d : Nat) :
    fpsMul f (fpsAdd g h) d = fpsMul f g d + fpsMul f h d := by
  unfold fpsMul fpsAdd
  rw [← finSum_add]
  apply finSum_congr; intro k; exact Field.left_distrib _ _ _

theorem fpsAdd_mul (f g h : FPS F) (d : Nat) :
    fpsMul (fpsAdd f g) h d = fpsMul f h d + fpsMul g h d := by
  rw [fpsMul_comm, fpsMul_add, fpsMul_comm h f, fpsMul_comm h g]

theorem fpsMul_neg (f g : FPS F) (d : Nat) :
    fpsMul f (fpsNeg g) d = -fpsMul f g d := by
  unfold fpsMul fpsNeg
  rw [← finSum_neg]
  apply finSum_congr; intro k; exact Field.mul_neg _ _

theorem fpsNeg_mul (f g : FPS F) (d : Nat) :
    fpsMul (fpsNeg f) g d = -fpsMul f g d := by
  rw [fpsMul_comm, fpsMul_neg, fpsMul_comm]

theorem fpsMul_sub (f g h : FPS F) (d : Nat) :
    fpsMul f (fpsSub g h) d = fpsMul f g d - fpsMul f h d := by
  have h1 : fpsSub g h = fpsAdd g (fpsNeg h) := funext fun n => Field.sub_eq_add_neg (g n) (h n)
  rw [h1, fpsMul_add, fpsMul_neg, ← Field.sub_eq_add_neg]

theorem fpsSub_mul (f g h : FPS F) (d : Nat) :
    fpsMul (fpsSub f g) h d = fpsMul f h d - fpsMul g h d := by
  rw [fpsMul_comm, fpsMul_sub, fpsMul_comm h f, fpsMul_comm h g]

theorem fpsMul_finSum_right (m : Nat) (f : FPS F) (g : Fin m → FPS F) (d : Nat) :
    fpsMul f (fun n => finSum m (fun i => g i n)) d = finSum m (fun i => fpsMul f (g i) d) := by
  induction m with
  | zero => exact fpsMul_zero f d
  | succ m ih =>
    have h1 : (fun n => finSum (m + 1) (fun i => g i n)) =
              fpsAdd (fun n => finSum m (fun i => g i.castSucc n)) (g ⟨m, Nat.lt_succ_self m⟩) := rfl
    rw [h1, fpsMul_add, ih (fun i => g i.castSucc), finSum_succ]

theorem fpsMul_finSum_left (m : Nat) (f : Fin m → FPS F) (g : FPS F) (d : Nat) :
    fpsMul (fun n => finSum m (fun i => f i n)) g d = finSum m (fun i => fpsMul (f i) g d) := by
  rw [fpsMul_comm, fpsMul_finSum_right]
  apply finSum_congr; intro i; exact fpsMul_comm _ _ d

/-- Auxiliary double-sum triangle swap for `fpsMul_assoc`. -/
private theorem finSum_tri_swap (d : Nat) (h : Nat → Nat → F) :
    finSum (d + 1) (fun a => finSum (a.val + 1) (fun b => h b.val (a.val - b.val))) =
    finSum (d + 1) (fun b => finSum (d - b.val + 1) (fun c => h b.val c.val)) := by
  induction d with
  | zero => simp [finSum]
  | succ d ih =>
    rw [finSum_succ]
    simp only [Fin.val_castSucc]
    rw [ih]
    rw [finSum_succ (d + 1) (fun b => finSum (d + 1 - b.val + 1) (fun c => h b.val c.val))]
    have hlast_rhs : finSum (d + 1 - (d + 1) + 1) (fun c => h (d + 1) c.val) = h (d + 1) 0 := by
      have h1 : d + 1 - (d + 1) + 1 = 1 := by omega
      have hcast : ∀ {m : Nat} (hm : m = 1) (f : Fin m → F), finSum m f = f ⟨0, by omega⟩ := by
        intro m hm f; subst hm; rw [finSum_succ, finSum_zero, Field.zero_add]
      exact hcast h1 _
    rw [hlast_rhs]
    rw [finSum_succ (d + 1) (fun b => h b.val (d + 1 - b.val))]
    have hsub0 : d + 1 - (d + 1) = 0 := Nat.sub_self (d + 1)
    rw [hsub0, ← Field.add_assoc]
    congr 1
    rw [← finSum_add]
    apply finSum_congr; intro b
    simp only [Fin.val_castSucc]
    have hstep : d + 1 - b.val + 1 = (d - b.val + 1) + 1 := by have := b.isLt; omega
    have hcast : ∀ {m n : Nat} (hm : m = n + 1) (f : Fin m → F),
        finSum m f = finSum n (fun c => f ⟨c.val, by omega⟩) + f ⟨n, by omega⟩ := by
      intro m n hm f; subst hm; rfl
    rw [hcast hstep (fun c => h b.val c.val)]
    congr 1
    have hval : d - b.val + 1 = d + 1 - b.val := by have := b.isLt; omega
    exact congrArg (h b.val) hval.symm

theorem fpsMul_assoc (f g h : FPS F) (d : Nat) :
    fpsMul (fpsMul f g) h d = fpsMul f (fpsMul g h) d := by
  unfold fpsMul
  calc finSum (d + 1) (fun a => finSum (a.val + 1) (fun b => f b.val * g (a.val - b.val)) * h (d - a.val))
      = finSum (d + 1) (fun a => finSum (a.val + 1) (fun b => f b.val * (g (a.val - b.val) * h (d - a.val)))) := by
        apply finSum_congr; intro a; rw [← finSum_mul_right]
        apply finSum_congr; intro b; exact Field.mul_assoc _ _ _
    _ = finSum (d + 1) (fun b => finSum (d - b.val + 1) (fun c => f b.val * (g c.val * h (d - (b.val + c.val))))) := by
        have htri := finSum_tri_swap d (fun b c => f b * (g c * h (d - (b + c))))
        rw [← htri]
        apply finSum_congr; intro a; apply finSum_congr; intro b
        have hba : b.val + (a.val - b.val) = a.val := by have := b.isLt; omega
        rw [hba]
    _ = finSum (d + 1) (fun b => f b.val * finSum (d - b.val + 1) (fun c => g c.val * h (d - b.val - c.val))) := by
        apply finSum_congr; intro b
        rw [← finSum_mul_left]
        apply finSum_congr; intro c
        have hsub : d - (b.val + c.val) = d - b.val - c.val := by omega
        rw [hsub]

theorem fpsMul_assoc_fun (f g h : FPS F) : fpsMul (fpsMul f g) h = fpsMul f (fpsMul g h) :=
  funext (fpsMul_assoc f g h)

theorem fpsMul_comm_fun (f g : FPS F) : fpsMul f g = fpsMul g f :=
  funext (fpsMul_comm f g)

theorem fpsZero_mul_fun (f : FPS F) : fpsMul fpsZero f = fpsZero :=
  funext (fpsZero_mul f)

theorem fpsMul_zero_fun (f : FPS F) : fpsMul f fpsZero = fpsZero :=
  funext (fpsMul_zero f)

theorem fpsSub_mul_fun (f g h : FPS F) : fpsMul (fpsSub f g) h = fpsSub (fpsMul f h) (fpsMul g h) :=
  funext (fpsSub_mul f g h)

/-- Explicit multiplicative inverse in `F[[t]]` for any unit `u` (`u 0 ≠ 0`). -/
def fpsInv (u : FPS F) : Nat → F
  | 0 => Field.inv (u 0)
  | d + 1 => -(Field.inv (u 0) * finSum (d + 1) (fun k => u (k.val + 1) * fpsInv u (d - k.val)))

theorem fpsMul_inv_cancel (u : FPS F) (hu : u 0 ≠ 0) (d : Nat) :
    fpsMul u (fpsInv u) d = fpsOne d := by
  cases d with
  | zero =>
    unfold fpsMul fpsOne fpsInv
    rw [finSum_succ, finSum_zero, Field.zero_add]
    simp only [Nat.sub_zero, ↓reduceIte, Field.mul_inv_cancel _ hu]
  | succ d =>
    unfold fpsMul fpsOne
    rw [finSum_succ_first]
    have hfirst : u 0 * fpsInv u (d + 1 - 0) =
                  -(finSum (d + 1) (fun k => u (k.val + 1) * fpsInv u (d - k.val))) := by
      simp only [Nat.sub_zero, fpsInv]
      rw [Field.mul_neg, ← Field.mul_assoc, Field.mul_inv_cancel _ hu, Field.one_mul]
    have hrest : finSum (d + 1) (fun k => u k.succ.val * fpsInv u (d + 1 - k.succ.val)) =
                 finSum (d + 1) (fun k => u (k.val + 1) * fpsInv u (d - k.val)) := by
      apply finSum_congr; intro k
      simp only [Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    rw [hfirst, hrest, Field.neg_add_cancel]
    simp

/-- Shifting a power series vanishing below degree `m` commutes with multiplication. -/
theorem fpsMul_shift_zero (m : Nat) (f g : FPS F) (hf : ∀ d < m, f d = 0) :
    (∀ d < m, fpsMul f g d = 0) ∧
    (∀ d, fpsMul f g (d + m) = fpsMul (fpsShift m f) g d) := by
  constructor
  · intro d hd
    unfold fpsMul
    rw [finSum_congr (g := fun _ => (0 : F))]
    · exact finSum_const_zero (d + 1)
    · intro k; rw [hf k.val (by have := k.isLt; omega), Field.zero_mul]
  · intro d
    unfold fpsMul fpsShift
    have heq : d + m + 1 = m + (d + 1) := by omega
    have hcast : ∀ {a b : Nat} (hab : a = b) (p : Fin a → F) (q : Fin b → F),
        (∀ i : Fin a, p i = q ⟨i.val, hab ▸ i.isLt⟩) → finSum a p = finSum b q := by
      intro a b hab p q hpq; subst hab; exact finSum_congr hpq
    rw [hcast heq _ (fun k : Fin (m + (d + 1)) => f k.val * g (d + m - k.val)) (fun _ => rfl)]
    rw [finSum_add_split]
    have h0 : finSum m (fun i => f i.val * g (d + m - i.val)) = 0 := by
      rw [finSum_congr (g := fun _ => (0 : F))]
      · exact finSum_const_zero m
      · intro i; rw [hf i.val i.isLt, Field.zero_mul]
    rw [h0, Field.zero_add]
    apply finSum_congr; intro k
    have h1 : m + k.val = k.val + m := Nat.add_comm m k.val
    have h2 : d + m - (k.val + m) = d - k.val := by omega
    change f (m + k.val) * g (d + m - (m + k.val)) = f (k.val + m) * g (d - k.val)
    rw [h1, h2]

/-- DVR Right-Kernel Theorem over `F[[t]]`: every `m × N` matrix over `F[[t]]` with `m < N`
admits a right-kernel vector `x : Fin N → F[[t]]` with `x(0) ≠ 0`. -/
theorem fps_exists_nonzero_kernel :
    ∀ (m N : Nat), m < N → ∀ (V : Fin m → Fin N → FPS F),
      ∃ x : Fin N → FPS F,
        (∃ j : Fin N, x j 0 ≠ 0) ∧
        (∀ i : Fin m, ∀ d : Nat, finSum N (fun j => fpsMul (V i j) (x j) d) = 0)
  | 0, N, hN, _ => by
    refine ⟨fun j => if j = ⟨0, hN⟩ then fpsOne else fpsZero,
            ⟨⟨0, hN⟩, by simp [fpsOne, Field.one_ne_zero]⟩,
            fun i => Fin.elim0 i⟩
  | m + 1, 0, hN, _ => absurd hN (Nat.not_lt_zero _)
  | m + 1, N + 1, hN, V => by
    let row0 : Fin (N + 1) → FPS F := V ⟨0, Nat.zero_lt_succ m⟩
    by_cases hrow0 : ∃ d : Nat, ∃ j : Fin (N + 1), row0 j d ≠ 0
    · obtain ⟨v0, ⟨j0, hj0⟩, hv0_min_raw⟩ := nat_exists_min (fun d => ∃ j : Fin (N + 1), row0 j d ≠ 0) hrow0
      have hv0_min : ∀ d < v0, ∀ j : Fin (N + 1), row0 j d = 0 := fun d hd j =>
        Classical.byContradiction (fun hne => hv0_min_raw d hd ⟨j, hne⟩)
      let u : FPS F := fpsShift v0 (row0 j0)
      have hu0 : u 0 ≠ 0 := by
        change row0 j0 (0 + v0) ≠ 0; rw [Nat.zero_add]; exact hj0
      let uInv : FPS F := fpsInv u
      let q : Fin (N + 1) → FPS F := fun j => fpsShift v0 (row0 j)
      let V' : Fin m → Fin N → FPS F := fun i j =>
        fpsSub (V i.succ (removeIdx j0 j))
          (fpsMul (V i.succ j0) (fpsMul uInv (q (removeIdx j0 j))))
      obtain ⟨y, ⟨jy, hjy⟩, hVy⟩ := fps_exists_nonzero_kernel m N (by omega) V'
      let xj0 : FPS F := fpsNeg (fpsMul uInv (fun d => finSum N (fun j => fpsMul (q (removeIdx j0 j)) (y j) d)))
      let x : Fin (N + 1) → FPS F := fun j =>
        if h1 : j.val < j0.val then y ⟨j.val, by have := j0.isLt; omega⟩
        else if h2 : j = j0 then xj0
        else y ⟨j.val - 1, by
          have := j.isLt
          have hne : j.val ≠ j0.val := fun heq => h2 (Fin.ext heq)
          omega⟩
      have hx_rem : ∀ k : Fin N, x (removeIdx j0 k) = y k := by
        intro k
        unfold x removeIdx
        by_cases hk : k.val < j0.val
        · simp only [hk, ↓reduceIte, ↓reduceDIte]
        · have hge : ¬ (k.val + 1 < j0.val) := by omega
          have hne : (⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ : Fin (N + 1)) ≠ j0 := by
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
          simp only [hk, ↓reduceIte, hge, ↓reduceDIte, hne, Nat.add_sub_cancel]
      have hx_j0 : x j0 = xj0 := by
        unfold x
        have hlt : ¬ (j0.val < j0.val) := Nat.lt_irrefl _
        simp only [hlt, ↓reduceDIte]
      refine ⟨x, ⟨removeIdx j0 jy, by rw [hx_rem jy]; exact hjy⟩, fun i d => ?_⟩
      by_cases hi : i.val = 0
      · have hieq : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hi
        rw [hieq]
        change finSum (N + 1) (fun j => fpsMul (row0 j) (x j) d) = 0
        by_cases hd : d < v0
        · rw [finSum_congr (g := fun _ => (0 : F))]
          · exact finSum_const_zero (N + 1)
          · intro j; exact (fpsMul_shift_zero v0 (row0 j) (x j) (fun t ht => hv0_min t ht j)).1 d hd
        · have hd_eq : d = (d - v0) + v0 := by omega
          rw [hd_eq]
          have hshift : ∀ j : Fin (N + 1), fpsMul (row0 j) (x j) ((d - v0) + v0) = fpsMul (q j) (x j) (d - v0) :=
            fun j => (fpsMul_shift_zero v0 (row0 j) (x j) (fun t ht => hv0_min t ht j)).2 (d - v0)
          rw [finSum_congr hshift, finSum_split_idx j0, hx_j0]
          have hrem : finSum N (fun k => fpsMul (q (removeIdx j0 k)) (x (removeIdx j0 k)) (d - v0)) =
                      finSum N (fun k => fpsMul (q (removeIdx j0 k)) (y k) (d - v0)) := by
            apply finSum_congr; intro k; rw [hx_rem k]
          rw [hrem]
          -- `q j0 * xj0 = u * (- (uInv * S)) = - S`!
          have hqj0 : fpsMul (q j0) xj0 (d - v0) =
                      -(finSum N (fun k => fpsMul (q (removeIdx j0 k)) (y k) (d - v0))) := by
            change fpsMul u (fpsNeg (fpsMul uInv (fun t => finSum N (fun k => fpsMul (q (removeIdx j0 k)) (y k) t)))) (d - v0) = _
            rw [fpsMul_neg, ← fpsMul_assoc]
            have h1 : fpsMul u uInv = fpsOne := funext (fpsMul_inv_cancel u hu0)
            rw [h1, fpsOne_mul]
          rw [hqj0, Field.neg_add_cancel]
      · -- `i = i'.succ`
        have hlt : i.val - 1 < m := by have := i.isLt; omega
        let i' : Fin m := ⟨i.val - 1, hlt⟩
        have hieq : i = i'.succ := Fin.ext (by dsimp [i']; omega)
        rw [hieq, finSum_split_idx j0, hx_j0]
        have hrem : finSum N (fun k => fpsMul (V i'.succ (removeIdx j0 k)) (x (removeIdx j0 k)) d) =
                    finSum N (fun k => fpsMul (V i'.succ (removeIdx j0 k)) (y k) d) := by
          apply finSum_congr; intro k; rw [hx_rem k]
        rw [hrem]
        -- Expand `V i'.succ j0 * xj0 = - ∑_k (V i'.succ j0 * uInv * q(rem k)) * y k`
        have hxj0_exp : fpsMul (V i'.succ j0) xj0 d =
            -(finSum N (fun k => fpsMul (fpsMul (V i'.succ j0) (fpsMul uInv (q (removeIdx j0 k)))) (y k) d)) := by
          dsimp only [xj0]
          rw [fpsMul_neg, ← fpsMul_assoc, fpsMul_finSum_right]
          congr 1; apply finSum_congr; intro k
          rw [← fpsMul_assoc, fpsMul_assoc_fun (V i'.succ j0) uInv (q (removeIdx j0 k))]
        rw [hxj0_exp, Field.add_comm, ← Field.sub_eq_add_neg, ← finSum_sub]
        have hmatch : finSum N (fun k => fpsMul (V i'.succ (removeIdx j0 k)) (y k) d -
                                         fpsMul (fpsMul (V i'.succ j0) (fpsMul uInv (q (removeIdx j0 k)))) (y k) d) =
                      finSum N (fun k => fpsMul (V' i' k) (y k) d) := by
          apply finSum_congr; intro k; exact (fpsSub_mul _ _ _ d).symm
        rw [hmatch]
        exact hVy i' d
    · -- Row 0 is identically zero!
      have h0 : ∀ j d, row0 j d = 0 := fun j d =>
        Classical.byContradiction (fun hne => hrow0 ⟨d, j, hne⟩)
      obtain ⟨x, hx0, hVx⟩ := fps_exists_nonzero_kernel m (N + 1) (by omega) (fun i => V i.succ)
      refine ⟨x, hx0, fun i d => ?_⟩
      by_cases hi : i.val = 0
      · have hieq : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hi
        rw [hieq]
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_const_zero (N + 1)
        · intro j
          have hz : row0 j = fpsZero := funext (h0 j)
          change fpsMul (row0 j) (x j) d = 0
          rw [hz, fpsZero_mul]
      · let i' : Fin m := ⟨i.val - 1, by have := i.isLt; omega⟩
        have hieq : i = i'.succ := Fin.ext (by dsimp [i']; omega)
        rw [hieq]; exact hVx i' d

/-! ## Algebraic Border Rank Definition (`HasBorderRank`) -/

/-- Evaluation of a formal curve `∑_{k=0}^{r-1} a_k(t) ⊗ b_k(t) ⊗ c_k(t)` in `F[[t]]`. -/
def fpsTensorEval (n r : Nat) (a b : Fin r → Fin n → FPS F) (c : Fin r → Pair n → FPS F)
    (i j : Fin n) (p : Pair n) : FPS F :=
  fun d => finSum r (fun k => fpsMul (fpsMul (a k i) (b k j)) (c k p) d)

/-- Exact algebraic border rank `R_bar_F(T) ≤ r`: `T` is the leading term `t^D T + O(t^{D+1})`
of a formal rank-`r` curve over `F[[t]]` (in particular any `F[t]` degeneration). -/
def HasBorderRank (n : Nat) (T : Fin n → Fin n → Pair n → F) (r : Nat) : Prop :=
  ∃ (D : Nat) (a b : Fin r → Fin n → FPS F) (c : Fin r → Pair n → FPS F),
    (∀ i j p d, d < D → fpsTensorEval n r a b c i j p d = 0) ∧
    (∀ i j p, fpsTensorEval n r a b c i j p D = T i j p)

/-- Ordinary tensor rank upper bounds algebraic border rank (`D = 0` constant curve). -/
theorem hasBorderRank_of_hasTensorRank (n r : Nat) (T : Fin n → Fin n → Pair n → F)
    (h : HasTensorRank n T r) : HasBorderRank n T r := by
  rcases h with ⟨a, b, c, hT⟩
  refine ⟨0, fun k i => fpsConst (a k i), fun k j => fpsConst (b k j),
          fun k p => fpsConst (c k p), fun _ _ _ _ hd => absurd hd (Nat.not_lt_zero _),
          fun i j p => ?_⟩
  unfold fpsTensorEval fpsMul fpsConst
  rw [hT i j p]
  apply finSum_congr; intro k
  simp [finSum, Field.zero_add]

/-! ## Signed-Hodge Mode-A Koszul Flattening `K_n` & Explicit Block-Diagonal Inverse `C_n` -/

/-- Product bijection `(Fin n × Pair n) ≃ Fin (n * choose2 n)`. -/
def idxToFin {n : Nat} (x : Fin n × Pair n) : Fin (n * choose2 n) :=
  ⟨x.1.val * choose2 n + (pairToFin x.2).val, by
    have h1 := x.1.isLt
    have h2 := (pairToFin x.2).isLt
    have h3 : x.1.val * choose2 n + choose2 n = (x.1.val + 1) * choose2 n := by
      rw [Nat.add_mul, Nat.one_mul]
    have h4 : (x.1.val + 1) * choose2 n ≤ n * choose2 n := Nat.mul_le_mul_right _ h1
    omega⟩

def finToIdx (n : Nat) (k : Fin (n * choose2 n)) : Fin n × Pair n :=
  have hc : 0 < choose2 n := by
    apply Classical.byContradiction; intro h
    have hz : choose2 n = 0 := by omega
    have h1 : k.val < n * choose2 n := k.isLt
    have h2 : n * choose2 n = 0 := by rw [hz, Nat.mul_zero]
    omega
  (⟨k.val / choose2 n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm n (choose2 n)))⟩,
   finToPair n ⟨k.val % choose2 n, Nat.mod_lt k.val hc⟩)

theorem finToIdx_idxToFin (n : Nat) (x : Fin n × Pair n) : finToIdx n (idxToFin x) = x := by
  rcases x with ⟨j, p⟩
  unfold finToIdx idxToFin
  have hc : 0 < choose2 n := by
    have := (pairToFin p).isLt; omega
  have hdiv : (j.val * choose2 n + (pairToFin p).val) / choose2 n = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hc, Nat.div_eq_of_lt (pairToFin p).isLt, Nat.add_zero]
  have hmod : (j.val * choose2 n + (pairToFin p).val) % choose2 n = (pairToFin p).val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (pairToFin p).isLt]
  apply Prod.ext
  · exact Fin.ext hdiv
  · dsimp only
    have harg : (⟨(j.val * choose2 n + (pairToFin p).val) % choose2 n, Nat.mod_lt _ hc⟩ : Fin (choose2 n)) =
                pairToFin p := Fin.ext hmod
    rw [harg, finToPair_pairToFin]

theorem idxToFin_finToIdx (n : Nat) (k : Fin (n * choose2 n)) : idxToFin (finToIdx n k) = k := by
  unfold idxToFin finToIdx
  apply Fin.ext; dsimp only
  rw [pairToFin_finToPair]
  dsimp only
  rw [Nat.mul_comm (k.val / choose2 n), Nat.div_add_mod]

/-- Helper: double sum `finSum n (pairSum n f)` equals `finSum (n * choose2 n) (f ∘ finToIdx n)`. -/
theorem idxSum_eq_finSum (n : Nat) (f : Fin n × Pair n → F) :
    finSum n (fun j => pairSum n (fun p => f (j, p))) =
    finSum (n * choose2 n) (fun k => f (finToIdx n k)) := by
  have h1 : finSum (n * choose2 n) (fun k => f (finToIdx n k)) =
            finSum (n * choose2 n) (fun k => finSum n (fun j => pairSum n (fun p =>
              if k = idxToFin (j, p) then f (j, p) else 0))) := by
    apply finSum_congr; intro k
    have hsplit : ∀ j : Fin n, pairSum n (fun p => if k = idxToFin (j, p) then f (j, p) else 0) =
                  if j = (finToIdx n k).1 then f (finToIdx n k) else 0 := by
      intro j
      by_cases hj : j = (finToIdx n k).1
      · subst hj
        simp only [↓reduceIte]
        have hcongr : pairSum n (fun p => if k = idxToFin ((finToIdx n k).1, p) then f ((finToIdx n k).1, p) else 0) =
                      pairSum n (fun p => if p = (finToIdx n k).2 then f ((finToIdx n k).1, p) else 0) := by
          unfold pairSum; apply finSum_congr; intro t
          have hiff : k = idxToFin ((finToIdx n k).1, finToPair n t) ↔ finToPair n t = (finToIdx n k).2 := by
            constructor
            · intro h
              have h2 := congrArg (finToIdx n) h
              rw [finToIdx_idxToFin] at h2
              exact congrArg Prod.snd h2.symm
            · intro h; rw [h]
              have heta : ((finToIdx n k).1, (finToIdx n k).2) = finToIdx n k := rfl
              rw [heta, idxToFin_finToIdx]
          exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
        rw [hcongr, pairSum_ite_eq]
      · simp only [hj, ↓reduceIte]
        unfold pairSum
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_const_zero _
        · intro t
          have hne : k ≠ idxToFin (j, finToPair n t) := by
            intro h; have h2 := congrArg (finToIdx n) h
            rw [finToIdx_idxToFin] at h2
            exact hj (congrArg Prod.fst h2.symm)
          simp only [hne, ↓reduceIte]
    rw [finSum_congr hsplit, finSum_ite_eq]
  rw [h1, finSum_swap]
  apply finSum_congr; intro j
  unfold pairSum
  rw [finSum_swap]
  apply finSum_congr; intro t
  exact (finSum_ite_eq (n * choose2 n) (idxToFin (j, finToPair n t)) (fun _ => f (j, finToPair n t))).symm

/-- Signed-Hodge `p = n - 2` Mode-A Koszul flattening `K(T)` acting on `v : Fin n × Pair n → F`. -/
def koszulApply (n : Nat) (T : Fin n → Fin n → Pair n → F) (v : Fin n × Pair n → F)
    (out : Fin n × Pair n) : F :=
  finSum n (fun j => pairSum n (fun p =>
    ((if out.1 = p.j then T p.i j out.2 else 0) -
     (if out.1 = p.i then T p.j j out.2 else 0)) * v (j, p)))

/-- Explicit block-diagonal `2 * K_n^{-1}` operator `C_n` on `Fin n × Pair n → F`:
  - `1 × 1` block (`w ∈ {q.i, q.j}`): `2 * v(w, q)`
  - `3 × 3` triple block (`x < y < z`): `[[1, 1, -1], [1, 1, 1], [-1, 1, 1]]`! -/
def koszulInvApply (n : Nat) (v : Fin n × Pair n → F) (out : Fin n × Pair n) : F :=
  let w := out.1
  let q := out.2
  if h1 : w.val < q.i.val then
    v (w, q) + v (q.i, ⟨w, q.j, Nat.lt_trans h1 q.hij⟩) - v (q.j, ⟨w, q.i, h1⟩)
  else if h2 : q.i.val < w.val ∧ w.val < q.j.val then
    v (q.i, ⟨w, q.j, h2.2⟩) + v (w, q) + v (q.j, ⟨q.i, w, h2.1⟩)
  else if h3 : q.j.val < w.val then
    -v (q.i, ⟨q.j, w, h3⟩) + v (q.j, ⟨q.i, w, Nat.lt_trans q.hij h3⟩) + v (w, q)
  else
    v (w, q) + v (w, q)

/-- Exact evaluation of `K_n = koszulApply n (wedgeTensor n)` on every basis coordinate `(w, q)`. -/
theorem koszul_wedge_eval (n : Nat) (v : Fin n × Pair n → F) (w : Fin n) (q : Pair n) :
    koszulApply n (wedgeTensor (F := F) n) v (w, q) =
      if h1 : w.val < q.i.val then
        v (q.i, ⟨w, q.j, Nat.lt_trans h1 q.hij⟩) - v (q.j, ⟨w, q.i, h1⟩)
      else if h2 : q.i.val < w.val ∧ w.val < q.j.val then
        v (q.i, ⟨w, q.j, h2.2⟩) + v (q.j, ⟨q.i, w, h2.1⟩)
      else if h3 : q.j.val < w.val then
        -v (q.i, ⟨q.j, w, h3⟩) + v (q.j, ⟨q.i, w, Nat.lt_trans q.hij h3⟩)
      else
        v (w, q) := by
  unfold koszulApply
  -- Split into `T1 = ∑_{j, p} (if w = p.j then T(p.i, j, q) else 0) * v(j, p)`
  --        minus `T2 = ∑_{j, p} (if w = p.i then T(p.j, j, q) else 0) * v(j, p)`
  have hsplit : finSum n (fun j => pairSum n (fun p =>
      ((if w = p.j then wedgeTensor n p.i j q else 0) -
       (if w = p.i then wedgeTensor n p.j j q else 0)) * v (j, p))) =
      finSum n (fun j => pairSum n (fun p => (if w = p.j then wedgeTensor n p.i j q else 0) * v (j, p))) -
      finSum n (fun j => pairSum n (fun p => (if w = p.i then wedgeTensor n p.j j q else 0) * v (j, p))) := by
    rw [← finSum_sub]
    apply finSum_congr; intro j
    unfold pairSum; rw [← finSum_sub]
    apply finSum_congr; intro k; exact Field.sub_mul _ _ _
  rw [hsplit]
  -- Evaluate Term 1 (`p.j = w`): nonzero only when `(p.i, j) = (q.i, q.j)` (if `q.i < w`, giving `+v(q.j, (q.i, w))`)
  --                                            or `(p.i, j) = (q.j, q.i)` (if `q.j < w`, giving `-v(q.i, (q.j, w))`)
  have hT1 : finSum n (fun j => pairSum n (fun p => (if w = p.j then wedgeTensor n p.i j q else 0) * v (j, p))) =
      (if h : q.i.val < w.val then v (q.j, ⟨q.i, w, h⟩) else 0) -
      (if h : q.j.val < w.val then v (q.i, ⟨q.j, w, h⟩) else 0) := by
    -- Split `wedgeTensor n p.i j q` into `(p.i = q.i ∧ j = q.j)` minus `(p.i = q.j ∧ j = q.i)`!
    have hdec : ∀ j p, (if w = p.j then wedgeTensor n p.i j q else 0) * v (j, p) =
        (if j = q.j ∧ p.i = q.i ∧ p.j = w then v (j, p) else 0) -
        (if j = q.i ∧ p.i = q.j ∧ p.j = w then v (j, p) else 0) := by
      intro j p
      unfold wedgeTensor altBasis
      have hne : q.i ≠ q.j := fun h => Nat.ne_of_lt q.hij (congrArg Fin.val h)
      by_cases hw : w = p.j
      · subst hw
        by_cases h1 : p.i = q.i ∧ j = q.j
        · rcases h1 with ⟨h1a, h1b⟩
          dsimp only
          simp only [h1a, h1b, hne, Ne.symm hne, and_self, false_and, ↓reduceIte, Field.one_mul, Field.sub_zero]
        · by_cases h2 : p.i = q.j ∧ j = q.i
          · rcases h2 with ⟨h2a, h2b⟩
            dsimp only
            simp only [h2a, h2b, hne, Ne.symm hne, and_self, false_and, ↓reduceIte, Field.neg_mul, Field.one_mul, Field.zero_sub]
          · have h1' : ¬ (j = q.j ∧ p.i = q.i) := fun ⟨hb, ha⟩ => h1 ⟨ha, hb⟩
            have h2' : ¬ (j = q.i ∧ p.i = q.j) := fun ⟨hb, ha⟩ => h2 ⟨ha, hb⟩
            dsimp only
            simp only [h1, h2, h1', h2', and_true, ↓reduceIte, Field.zero_mul, Field.sub_self]
      · have hw' : p.j ≠ w := Ne.symm hw
        simp only [hw, hw', and_false, ↓reduceIte, Field.zero_mul, Field.sub_self]
    have hsub : finSum n (fun j => pairSum n (fun p => (if w = p.j then wedgeTensor n p.i j q else 0) * v (j, p))) =
        finSum n (fun j => pairSum n (fun p => if j = q.j ∧ p.i = q.i ∧ p.j = w then v (j, p) else 0)) -
        finSum n (fun j => pairSum n (fun p => if j = q.i ∧ p.i = q.j ∧ p.j = w then v (j, p) else 0)) := by
      rw [← finSum_sub]
      apply finSum_congr; intro j; unfold pairSum; rw [← finSum_sub]
      apply finSum_congr; intro k; exact hdec j (finToPair n k)
    rw [hsub]
    congr 1
    · -- First part: `j = q.j`, `p = (q.i, w)`
      by_cases h : q.i.val < w.val
      · simp only [h, ↓reduceDIte]
        let pw : Pair n := ⟨q.i, w, h⟩
        have hstep : ∀ j : Fin n, pairSum n (fun p => if j = q.j ∧ p.i = q.i ∧ p.j = w then v (j, p) else 0) =
                     if j = q.j then v (j, pw) else 0 := by
          intro j
          by_cases hj : j = q.j
          · subst hj; simp only [↓reduceIte, true_and]
            have hc : pairSum n (fun p => if p.i = q.i ∧ p.j = w then v (q.j, p) else 0) =
                      pairSum n (fun p => if p = pw then v (q.j, p) else 0) := by
              unfold pairSum; apply finSum_congr; intro k
              have hiff : ((finToPair n k).i = q.i ∧ (finToPair n k).j = w) ↔ finToPair n k = pw :=
                ⟨fun ⟨ha, hb⟩ => Pair.ext_val ha hb, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
              exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
            rw [hc, pairSum_ite_eq]
          · simp only [hj, false_and, ↓reduceIte]
            unfold pairSum; exact finSum_const_zero _
        rw [finSum_congr hstep, finSum_ite_eq]
      · simp only [h, ↓reduceDIte]
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_const_zero n
        · intro j; unfold pairSum
          rw [finSum_congr (g := fun _ => (0 : F))]
          · exact finSum_const_zero _
          · intro k
            have himp : ¬ (j = q.j ∧ (finToPair n k).i = q.i ∧ (finToPair n k).j = w) := by
              rintro ⟨_, ha, hb⟩; have := (finToPair n k).hij; rw [ha, hb] at this; exact h this
            simp only [himp, ↓reduceIte]
    · -- Second part: `j = q.i`, `p = (q.j, w)`
      by_cases h : q.j.val < w.val
      · simp only [h, ↓reduceDIte]
        let pw : Pair n := ⟨q.j, w, h⟩
        have hstep : ∀ j : Fin n, pairSum n (fun p => if j = q.i ∧ p.i = q.j ∧ p.j = w then v (j, p) else 0) =
                     if j = q.i then v (j, pw) else 0 := by
          intro j
          by_cases hj : j = q.i
          · subst hj; simp only [↓reduceIte, true_and]
            have hc : pairSum n (fun p => if p.i = q.j ∧ p.j = w then v (q.i, p) else 0) =
                      pairSum n (fun p => if p = pw then v (q.i, p) else 0) := by
              unfold pairSum; apply finSum_congr; intro k
              have hiff : ((finToPair n k).i = q.j ∧ (finToPair n k).j = w) ↔ finToPair n k = pw :=
                ⟨fun ⟨ha, hb⟩ => Pair.ext_val ha hb, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
              exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
            rw [hc, pairSum_ite_eq]
          · simp only [hj, false_and, ↓reduceIte]
            unfold pairSum; exact finSum_const_zero _
        rw [finSum_congr hstep, finSum_ite_eq]
      · simp only [h, ↓reduceDIte]
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_const_zero n
        · intro j; unfold pairSum
          rw [finSum_congr (g := fun _ => (0 : F))]
          · exact finSum_const_zero _
          · intro k
            have himp : ¬ (j = q.i ∧ (finToPair n k).i = q.j ∧ (finToPair n k).j = w) := by
              rintro ⟨_, ha, hb⟩; have := (finToPair n k).hij; rw [ha, hb] at this; exact h this
            simp only [himp, ↓reduceIte]
  -- Evaluate Term 2 (`p.i = w`): nonzero only when `(p.j, j) = (q.i, q.j)` (if `w < q.i`, giving `+v(q.j, (w, q.i))`)
  --                                            or `(p.j, j) = (q.j, q.i)` (if `w < q.j`, giving `-v(q.i, (w, q.j))`)
  have hT2 : finSum n (fun j => pairSum n (fun p => (if w = p.i then wedgeTensor n p.j j q else 0) * v (j, p))) =
      (if h : w.val < q.i.val then v (q.j, ⟨w, q.i, h⟩) else 0) -
      (if h : w.val < q.j.val then v (q.i, ⟨w, q.j, h⟩) else 0) := by
    have hdec : ∀ j p, (if w = p.i then wedgeTensor n p.j j q else 0) * v (j, p) =
        (if j = q.j ∧ p.i = w ∧ p.j = q.i then v (j, p) else 0) -
        (if j = q.i ∧ p.i = w ∧ p.j = q.j then v (j, p) else 0) := by
      intro j p
      unfold wedgeTensor altBasis
      have hne : q.i ≠ q.j := fun h => Nat.ne_of_lt q.hij (congrArg Fin.val h)
      by_cases hw : w = p.i
      · subst hw
        by_cases h1 : p.j = q.i ∧ j = q.j
        · rcases h1 with ⟨h1a, h1b⟩
          dsimp only
          simp only [h1a, h1b, hne, Ne.symm hne, and_self, false_and, ↓reduceIte, Field.one_mul, Field.sub_zero]
        · by_cases h2 : p.j = q.j ∧ j = q.i
          · rcases h2 with ⟨h2a, h2b⟩
            dsimp only
            simp only [h2a, h2b, hne, Ne.symm hne, and_self, false_and, ↓reduceIte, Field.neg_mul, Field.one_mul, Field.zero_sub]
          · have h1' : ¬ (j = q.j ∧ p.j = q.i) := fun ⟨hb, ha⟩ => h1 ⟨ha, hb⟩
            have h2' : ¬ (j = q.i ∧ p.j = q.j) := fun ⟨hb, ha⟩ => h2 ⟨ha, hb⟩
            dsimp only
            simp only [h1, h2, h1', h2', true_and, ↓reduceIte, Field.zero_mul, Field.sub_self]
      · have hw' : p.i ≠ w := Ne.symm hw
        simp only [hw, hw', false_and, and_false, ↓reduceIte, Field.zero_mul, Field.sub_self]
    have hsub : finSum n (fun j => pairSum n (fun p => (if w = p.i then wedgeTensor n p.j j q else 0) * v (j, p))) =
        finSum n (fun j => pairSum n (fun p => if j = q.j ∧ p.i = w ∧ p.j = q.i then v (j, p) else 0)) -
        finSum n (fun j => pairSum n (fun p => if j = q.i ∧ p.i = w ∧ p.j = q.j then v (j, p) else 0)) := by
      rw [← finSum_sub]
      apply finSum_congr; intro j; unfold pairSum; rw [← finSum_sub]
      apply finSum_congr; intro k; exact hdec j (finToPair n k)
    rw [hsub]
    congr 1
    · by_cases h : w.val < q.i.val
      · simp only [h, ↓reduceDIte]
        let pw : Pair n := ⟨w, q.i, h⟩
        have hstep : ∀ j : Fin n, pairSum n (fun p => if j = q.j ∧ p.i = w ∧ p.j = q.i then v (j, p) else 0) =
                     if j = q.j then v (j, pw) else 0 := by
          intro j
          by_cases hj : j = q.j
          · subst hj; simp only [↓reduceIte, true_and]
            have hc : pairSum n (fun p => if p.i = w ∧ p.j = q.i then v (q.j, p) else 0) =
                      pairSum n (fun p => if p = pw then v (q.j, p) else 0) := by
              unfold pairSum; apply finSum_congr; intro k
              have hiff : ((finToPair n k).i = w ∧ (finToPair n k).j = q.i) ↔ finToPair n k = pw :=
                ⟨fun ⟨ha, hb⟩ => Pair.ext_val ha hb, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
              exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
            rw [hc, pairSum_ite_eq]
          · simp only [hj, false_and, ↓reduceIte]
            unfold pairSum; exact finSum_const_zero _
        rw [finSum_congr hstep, finSum_ite_eq]
      · simp only [h, ↓reduceDIte]
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_const_zero n
        · intro j; unfold pairSum
          rw [finSum_congr (g := fun _ => (0 : F))]
          · exact finSum_const_zero _
          · intro k
            have himp : ¬ (j = q.j ∧ (finToPair n k).i = w ∧ (finToPair n k).j = q.i) := by
              rintro ⟨_, ha, hb⟩; have := (finToPair n k).hij; rw [ha, hb] at this; exact h this
            simp only [himp, ↓reduceIte]
    · by_cases h : w.val < q.j.val
      · simp only [h, ↓reduceDIte]
        let pw : Pair n := ⟨w, q.j, h⟩
        have hstep : ∀ j : Fin n, pairSum n (fun p => if j = q.i ∧ p.i = w ∧ p.j = q.j then v (j, p) else 0) =
                     if j = q.i then v (j, pw) else 0 := by
          intro j
          by_cases hj : j = q.i
          · subst hj; simp only [↓reduceIte, true_and]
            have hc : pairSum n (fun p => if p.i = w ∧ p.j = q.j then v (q.i, p) else 0) =
                      pairSum n (fun p => if p = pw then v (q.i, p) else 0) := by
              unfold pairSum; apply finSum_congr; intro k
              have hiff : ((finToPair n k).i = w ∧ (finToPair n k).j = q.j) ↔ finToPair n k = pw :=
                ⟨fun ⟨ha, hb⟩ => Pair.ext_val ha hb, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
              exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
            rw [hc, pairSum_ite_eq]
          · simp only [hj, false_and, ↓reduceIte]
            unfold pairSum; exact finSum_const_zero _
        rw [finSum_congr hstep, finSum_ite_eq]
      · simp only [h, ↓reduceDIte]
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_const_zero n
        · intro j; unfold pairSum
          rw [finSum_congr (g := fun _ => (0 : F))]
          · exact finSum_const_zero _
          · intro k
            have himp : ¬ (j = q.i ∧ (finToPair n k).i = w ∧ (finToPair n k).j = q.j) := by
              rintro ⟨_, ha, hb⟩; have := (finToPair n k).hij; rw [ha, hb] at this; exact h this
            simp only [himp, ↓reduceIte]
  rw [hT1, hT2]
  have hq := q.hij
  -- Case split on the 5 relative positions of `w` vs `q.i < q.j`!
  by_cases h1 : w.val < q.i.val
  · have h1a : ¬ (q.i.val < w.val) := by omega
    have h1b : ¬ (q.j.val < w.val) := by omega
    have h1c : w.val < q.j.val := Nat.lt_trans h1 hq
    simp only [h1, h1a, h1b, h1c, ↓reduceDIte, Field.sub_self, Field.zero_sub, Field.neg_sub]
  · by_cases h2 : q.i.val < w.val ∧ w.val < q.j.val
    · have h2a : ¬ (q.j.val < w.val) := by omega
      simp only [h1, h2, h2a, and_self, ↓reduceDIte, Field.sub_zero, Field.zero_sub]
      rw [Field.sub_eq_add_neg, Field.neg_neg, Field.add_comm]
    · by_cases h3 : q.j.val < w.val
      · have h3a : q.i.val < w.val := Nat.lt_trans hq h3
        have h3b : ¬ (w.val < q.j.val) := by omega
        simp only [h1, h3, h3a, h3b, and_false, ↓reduceDIte, Field.sub_self, Field.sub_zero]
        rw [Field.sub_eq_add_neg, Field.add_comm]
      · simp only [h1, h2, h3, ↓reduceDIte]
        by_cases hwi : w = q.i
        · rw [hwi]
          have ha : ¬ (q.i.val < q.i.val) := Nat.lt_irrefl _
          simp only [ha, hq, ↓reduceDIte, Field.sub_self, Field.zero_sub, Field.neg_neg]
        · have hwj : w = q.j := Fin.ext (by have : w.val ≠ q.i.val := fun h => hwi (Fin.ext h); omega)
          rw [hwj]
          have hb : ¬ (q.j.val < q.j.val) := Nat.lt_irrefl _
          simp only [hq, hb, ↓reduceDIte, Field.sub_zero, Field.sub_self]

/-- **Explicit Block-Diagonal Inverse Identity:** `C_n (K_n v) = 2 * v` over EVERY field `F`
(for ALL `n`, characteristic-free; in char ≠ 2 this proves `K_n` is invertible with `K_n⁻¹ = ½ C_n`!). -/
theorem koszulInv_comp_koszul (n : Nat) (v : Fin n × Pair n → F) (w : Fin n) (q : Pair n) :
    koszulInvApply n (koszulApply n (wedgeTensor (F := F) n) v) (w, q) =
      Field.ofNat 2 * v (w, q) := by
  rw [Field.two_mul_eq_add]
  unfold koszulInvApply
  have hq := q.hij
  by_cases h1 : w.val < q.i.val
  · simp only [h1, ↓reduceDIte]
    rw [koszul_wedge_eval, koszul_wedge_eval, koszul_wedge_eval]
    have h1_lt : w.val < q.j.val := Nat.lt_trans h1 hq
    have h2_neg : ¬ (q.i.val < w.val) := by omega
    have h2_mid : w.val < q.i.val ∧ q.i.val < q.j.val := ⟨h1, hq⟩
    have h3_neg1 : ¬ (q.j.val < w.val) := by omega
    have h3_neg2 : ¬ (w.val < q.j.val ∧ q.j.val < q.i.val) := by omega
    simp only [h1, h2_neg, h2_mid, h3_neg1, h3_neg2, and_self, ↓reduceDIte]
    have hpa : (⟨q.i, q.j, hq⟩ : Pair n) = q := Pair.ext_val rfl rfl
    rw [hpa]
    generalize v (w, q) = a
    generalize v (q.i, ⟨w, q.j, h1_lt⟩) = b
    generalize v (q.j, ⟨w, q.i, h1⟩) = c
    have hid : (b - c) + (a + c) - (-a + b) = a + a := by
      simp only [Field.sub_eq_add_neg, Field.neg_add, Field.neg_neg]
      have r1 : (b + -c) + (a + c) = b + (-c + c) + a := by
        rw [Field.add_assoc b (-c) (a + c), Field.add_comm a c,
            ← Field.add_assoc (-c) c a, ← Field.add_assoc b (-c + c) a]
      rw [r1, Field.neg_add_cancel, Field.add_zero,
          Field.add_assoc b a (a + -b), ← Field.add_assoc a a (-b),
          Field.add_comm (a + a) (-b), ← Field.add_assoc b (-b) (a + a),
          Field.add_neg_cancel, Field.zero_add]
    exact hid
  · by_cases h2 : q.i.val < w.val ∧ w.val < q.j.val
    · simp only [h1, h2, and_self, ↓reduceDIte]
      rw [koszul_wedge_eval, koszul_wedge_eval, koszul_wedge_eval]
      have h1a : q.i.val < w.val := h2.1
      have h2b : w.val < q.j.val := h2.2
      have h3_neg1 : ¬ (q.j.val < q.i.val) := by omega
      have h3_neg2 : ¬ (q.i.val < q.j.val ∧ q.j.val < w.val) := by omega
      simp only [h1, h2, h3_neg1, h3_neg2, and_self, ↓reduceDIte]
      have hpa : (⟨q.i, q.j, hq⟩ : Pair n) = q := Pair.ext_val rfl rfl
      rw [hpa]
      generalize v (q.i, ⟨w, q.j, h2b⟩) = a
      generalize v (w, q) = b
      generalize v (q.j, ⟨q.i, w, h1a⟩) = c
      have hid : (b - c) + (a + c) + (-a + b) = b + b := by
        simp only [Field.sub_eq_add_neg]
        have r1 : (b + -c) + (a + c) = b + (-c + c) + a := by
          rw [Field.add_assoc b (-c) (a + c), Field.add_comm a c,
              ← Field.add_assoc (-c) c a, ← Field.add_assoc b (-c + c) a]
        rw [r1, Field.neg_add_cancel, Field.add_zero,
            Field.add_assoc b a (-a + b), ← Field.add_assoc a (-a) b,
            Field.add_neg_cancel, Field.zero_add]
      exact hid
    · by_cases h3 : q.j.val < w.val
      · simp only [h1, h2, h3, ↓reduceDIte]
        rw [koszul_wedge_eval, koszul_wedge_eval, koszul_wedge_eval]
        have h1_lt : q.i.val < q.j.val := hq
        have h2_neg : ¬ (q.j.val < q.i.val) := by omega
        simp only [h1, h2, h3, h1_lt, h2_neg, and_self, ↓reduceDIte]
        have hpa : (⟨q.i, q.j, hq⟩ : Pair n) = q := Pair.ext_val rfl rfl
        rw [hpa]
        generalize v (q.i, ⟨q.j, w, h3⟩) = a
        generalize v (q.j, ⟨q.i, w, Nat.lt_trans hq h3⟩) = b
        generalize v (w, q) = c
        have hid : -(b - c) + (a + c) + (-a + b) = c + c := by
          simp only [Field.sub_eq_add_neg, Field.neg_add, Field.neg_neg]
          have r1 : (-b + c) + (a + c) = -b + (c + c) + a := by
            rw [Field.add_assoc (-b) c (a + c), Field.add_comm a c,
                ← Field.add_assoc c c a, ← Field.add_assoc (-b) (c + c) a]
          rw [r1, Field.add_assoc (-b + (c + c)) a (-a + b), ← Field.add_assoc a (-a) b,
              Field.add_neg_cancel, Field.zero_add, Field.add_assoc (-b) (c + c) b,
              Field.add_comm (c + c) b, ← Field.add_assoc (-b) b (c + c),
              Field.neg_add_cancel, Field.zero_add]
        exact hid
      · simp only [h1, h2, h3, ↓reduceDIte]
        rw [koszul_wedge_eval]
        simp only [h1, h2, h3, ↓reduceDIte]

/-- Injectivity of `K_n = koszulApply n (wedgeTensor n)` over every field with `char F ≠ 2`. -/
theorem koszul_wedge_injective (h2 : Field.CharNeTwo F) (n : Nat) (v : Fin n × Pair n → F)
    (hv : ∀ w q, koszulApply n (wedgeTensor (F := F) n) v (w, q) = 0) :
    ∀ w q, v (w, q) = 0 := by
  intro w q
  have hinv := koszulInv_comp_koszul n v w q
  have hz : koszulInvApply n (koszulApply n (wedgeTensor (F := F) n) v) (w, q) = 0 := by
    unfold koszulInvApply
    by_cases h1 : w.val < q.i.val
    · simp only [h1, ↓reduceDIte, hv, Field.add_zero, Field.sub_self]
    · by_cases h2' : q.i.val < w.val ∧ w.val < q.j.val
      · simp only [h1, h2', and_self, ↓reduceDIte, hv, Field.add_zero]
      · by_cases h3 : q.j.val < w.val
        · simp only [h1, h2', h3, ↓reduceDIte, hv, Field.neg_zero, Field.add_zero]
        · simp only [h1, h2', h3, ↓reduceDIte, hv, Field.add_zero]
  rw [hz] at hinv
  rcases Field.mul_eq_zero hinv.symm with h | h
  · exact absurd h h2
  · exact h

/-- Exact characteristic-2 kernel witness: on every triple `x < y < z`, the 3-support indicator
`v = e_{(x,(y,z))} + e_{(y,(x,z))} + e_{(z,(x,y))}` lies in `ker K_n` (giving `C(n, 3)` independent
kernel vectors and exact rank `n(n-1)(n+1)/3` in `char F = 2`). -/
theorem koszul_wedge_char2_kernel_triple (h2 : Field.CharEqTwo F) (n : Nat)
    (x y z : Fin n) (hxy : x.val < y.val) (hyz : y.val < z.val) :
    let hxz : x.val < z.val := Nat.lt_trans hxy hyz
    let v : Fin n × Pair n → F := fun wp =>
      if wp = (x, ⟨y, z, hyz⟩) ∨ wp = (y, ⟨x, z, hxz⟩) ∨ wp = (z, ⟨x, y, hxy⟩) then 1 else 0
    ∀ w q, koszulApply n (wedgeTensor (F := F) n) v (w, q) = 0 := by
  intro hxz v w q
  rw [koszul_wedge_eval]
  have h11 : (1 : F) + 1 = 0 := Field.add_self_eq_zero_of_charEqTwo h2 1
  have hneg1 : -(1 : F) = 1 := Field.neg_eq_self_of_charEqTwo h2 1
  have hsub : ∀ a b : F, a - b = a + b := Field.sub_eq_add_of_charEqTwo h2
  -- Either `{w, q.i, q.j} = {x, y, z}` (yielding `1 + 1 = 0`), or all terms are `0`!
  by_cases h1 : w.val < q.i.val
  · simp only [h1, ↓reduceDIte, hsub]
    dsimp only [v]
    have hiff : (q.i = x ∧ (⟨w, q.j, Nat.lt_trans h1 q.hij⟩ : Pair n) = ⟨y, z, hyz⟩ ∨
                 q.i = y ∧ (⟨w, q.j, Nat.lt_trans h1 q.hij⟩ : Pair n) = ⟨x, z, hxz⟩ ∨
                 q.i = z ∧ (⟨w, q.j, Nat.lt_trans h1 q.hij⟩ : Pair n) = ⟨x, y, hxy⟩) ↔
                (q.j = x ∧ (⟨w, q.i, h1⟩ : Pair n) = ⟨y, z, hyz⟩ ∨
                 q.j = y ∧ (⟨w, q.i, h1⟩ : Pair n) = ⟨x, z, hxz⟩ ∨
                 q.j = z ∧ (⟨w, q.i, h1⟩ : Pair n) = ⟨x, y, hxy⟩) := by
      have hp : ∀ (a b c d : Fin n) (hA : a.val < b.val) (hB : c.val < d.val),
          (⟨a, b, hA⟩ : Pair n) = ⟨c, d, hB⟩ ↔ a = c ∧ b = d :=
        fun _ _ _ _ _ _ => ⟨fun h => ⟨congrArg Pair.i h, congrArg Pair.j h⟩, fun ⟨ha, hb⟩ => Pair.ext_val ha hb⟩
      simp only [hp]
      constructor
      · rintro (⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩)
        · exfalso; rw [hA, hB] at h1; omega
        · right; right; exact ⟨hC, hB, hA⟩
        · exfalso; have := q.hij; rw [hA, hC] at this; omega
      · rintro (⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩)
        · exfalso; have := q.hij; rw [hA, hC] at this; omega
        · exfalso; have := q.hij; rw [hA, hC] at this; omega
        · right; left; exact ⟨hC, hB, hA⟩
    have hiff2 : ((q.i, (⟨w, q.j, Nat.lt_trans h1 q.hij⟩ : Pair n)) = (x, ⟨y, z, hyz⟩) ∨
                  (q.i, (⟨w, q.j, Nat.lt_trans h1 q.hij⟩ : Pair n)) = (y, ⟨x, z, hxz⟩) ∨
                  (q.i, (⟨w, q.j, Nat.lt_trans h1 q.hij⟩ : Pair n)) = (z, ⟨x, y, hxy⟩)) ↔
                 ((q.j, (⟨w, q.i, h1⟩ : Pair n)) = (x, ⟨y, z, hyz⟩) ∨
                  (q.j, (⟨w, q.i, h1⟩ : Pair n)) = (y, ⟨x, z, hxz⟩) ∨
                  (q.j, (⟨w, q.i, h1⟩ : Pair n)) = (z, ⟨x, y, hxy⟩)) := by
      simp only [Prod.mk.injEq]; exact hiff
    rw [ite_congr (propext hiff2) (fun _ => rfl) (fun _ => rfl)]
    exact Field.add_self_eq_zero_of_charEqTwo h2 _
  · by_cases h2' : q.i.val < w.val ∧ w.val < q.j.val
    · simp only [h1, h2', and_self, ↓reduceDIte]
      dsimp only [v]
      have hiff2 : ((q.i, (⟨w, q.j, h2'.2⟩ : Pair n)) = (x, ⟨y, z, hyz⟩) ∨
                    (q.i, (⟨w, q.j, h2'.2⟩ : Pair n)) = (y, ⟨x, z, hxz⟩) ∨
                    (q.i, (⟨w, q.j, h2'.2⟩ : Pair n)) = (z, ⟨x, y, hxy⟩)) ↔
                   ((q.j, (⟨q.i, w, h2'.1⟩ : Pair n)) = (x, ⟨y, z, hyz⟩) ∨
                    (q.j, (⟨q.i, w, h2'.1⟩ : Pair n)) = (y, ⟨x, z, hxz⟩) ∨
                    (q.j, (⟨q.i, w, h2'.1⟩ : Pair n)) = (z, ⟨x, y, hxy⟩)) := by
        simp only [Prod.mk.injEq]
        have hp : ∀ (a b c d : Fin n) (hA : a.val < b.val) (hB : c.val < d.val),
            (⟨a, b, hA⟩ : Pair n) = ⟨c, d, hB⟩ ↔ a = c ∧ b = d :=
          fun _ _ _ _ _ _ => ⟨fun h => ⟨congrArg Pair.i h, congrArg Pair.j h⟩, fun ⟨ha, hb⟩ => Pair.ext_val ha hb⟩
        simp only [hp]
        constructor
        · rintro (⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩)
          · right; right; exact ⟨hC, hA, hB⟩
          · exfalso; have := h2'.1; rw [hA, hB] at this; omega
          · exfalso; have := h2'.1; rw [hA, hB] at this; omega
        · rintro (⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩)
          · exfalso; have := h2'.2; rw [hA, hC] at this; omega
          · exfalso; have := h2'.2; rw [hA, hC] at this; omega
          · left; exact ⟨hB, hC, hA⟩
      rw [ite_congr (propext hiff2) (fun _ => rfl) (fun _ => rfl)]
      exact Field.add_self_eq_zero_of_charEqTwo h2 _
    · by_cases h3 : q.j.val < w.val
      · simp only [h1, h2', h3, ↓reduceDIte]
        dsimp only [v]
        have hneg : ∀ a : F, -a = a := Field.neg_eq_self_of_charEqTwo h2
        rw [hneg]
        have hiff2 : ((q.i, (⟨q.j, w, h3⟩ : Pair n)) = (x, ⟨y, z, hyz⟩) ∨
                      (q.i, (⟨q.j, w, h3⟩ : Pair n)) = (y, ⟨x, z, hxz⟩) ∨
                      (q.i, (⟨q.j, w, h3⟩ : Pair n)) = (z, ⟨x, y, hxy⟩)) ↔
                     ((q.j, (⟨q.i, w, Nat.lt_trans q.hij h3⟩ : Pair n)) = (x, ⟨y, z, hyz⟩) ∨
                      (q.j, (⟨q.i, w, Nat.lt_trans q.hij h3⟩ : Pair n)) = (y, ⟨x, z, hxz⟩) ∨
                      (q.j, (⟨q.i, w, Nat.lt_trans q.hij h3⟩ : Pair n)) = (z, ⟨x, y, hxy⟩)) := by
          simp only [Prod.mk.injEq]
          have hp : ∀ (a b c d : Fin n) (hA : a.val < b.val) (hB : c.val < d.val),
              (⟨a, b, hA⟩ : Pair n) = ⟨c, d, hB⟩ ↔ a = c ∧ b = d :=
            fun _ _ _ _ _ _ => ⟨fun h => ⟨congrArg Pair.i h, congrArg Pair.j h⟩, fun ⟨ha, hb⟩ => Pair.ext_val ha hb⟩
          simp only [hp]
          constructor
          · rintro (⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩)
            · right; left; exact ⟨hB, hA, hC⟩
            · exfalso; have := q.hij; rw [hA, hB] at this; omega
            · exfalso; have := q.hij; rw [hA, hB] at this; omega
          · rintro (⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩)
            · exfalso; have := q.hij; rw [hA, hB] at this; omega
            · left; exact ⟨hB, hA, hC⟩
            · exfalso; have := h3; rw [hA, hC] at this; omega
        rw [ite_congr (propext hiff2) (fun _ => rfl) (fun _ => rfl)]
        exact Field.add_self_eq_zero_of_charEqTwo h2 _
      · -- Diagonal case (`w = q.i` or `w = q.j`): `v(w, q) = 0` since `x, y, z` are distinct!
        simp only [h1, h2', h3, ↓reduceDIte]
        dsimp only [v]
        have hnot : ¬ ((w, q) = (x, ⟨y, z, hyz⟩) ∨ (w, q) = (y, ⟨x, z, hxz⟩) ∨ (w, q) = (z, ⟨x, y, hxy⟩)) := by
          have hweq : w.val = q.i.val ∨ w.val = q.j.val := by have := q.hij; omega
          rintro (h | h | h) <;>
            (have h1' := congrArg (fun t => t.1.val) h
             have h2' := congrArg (fun t => t.2.i.val) h
             have h3' := congrArg (fun t => t.2.j.val) h
             dsimp at h1' h2' h3'; omega)
        simp only [hnot, ↓reduceIte]

/-! ## Rank-`≤ (n - 1)` `F[[t]]`-Factorization of `Koszul(a(t) ⊗ b(t) ⊗ c(t))` -/

/-- `F[[t]]`-linear Koszul flattening of a formal tensor curve `T(t)`. -/
def koszulFPS (n : Nat) (T : Fin n → Fin n → Pair n → FPS F)
    (x : Fin n × Pair n → FPS F) (out : Fin n × Pair n) : FPS F :=
  fun d => finSum n (fun j => pairSum n (fun p =>
    fpsMul (fun t => (if out.1 = p.j then T p.i j out.2 t else 0) -
                     (if out.1 = p.i then T p.j j out.2 t else 0)) (x (j, p)) d))

/-- Every rank-1 `F[[t]]` tensor curve `a(t) ⊗ b(t) ⊗ c(t)` has Koszul flattening factoring
through `n - 1` `F[[t]]`-linear functionals `V_k : Fin (n - 1) → (Fin n × Pair n → FPS F)`. -/
theorem koszulFPS_rank1_factor (n : Nat) (hn : 1 ≤ n)
    (a b : Fin n → FPS F) (c : Pair n → FPS F) :
    ∃ (U : (Fin n × Pair n) → Fin (n - 1) → FPS F)
      (V : Fin (n - 1) → (Fin n × Pair n) → FPS F),
      ∀ (x : Fin n × Pair n → FPS F) (out : Fin n × Pair n) (d : Nat),
        koszulFPS n (fun i j q => fpsMul (fpsMul (a i) (b j)) (c q)) x out d =
        finSum (n - 1) (fun s =>
          fpsMul (U out s) (fun t => finSum n (fun j => pairSum n (fun p => fpsMul (V s (j, p)) (x (j, p)) t))) d) := by
  by_cases ha : ∃ d : Nat, ∃ i : Fin n, a i d ≠ 0
  · obtain ⟨m0, ⟨i0, hi0⟩, hm0_min_raw⟩ := nat_exists_min (fun d => ∃ i : Fin n, a i d ≠ 0) ha
    have hm0_min : ∀ d < m0, ∀ i : Fin n, a i d = 0 := fun d hd i =>
      Classical.byContradiction (fun hne => hm0_min_raw d hd ⟨i, hne⟩)
    let u : FPS F := fpsShift m0 (a i0)
    have hu0 : u 0 ≠ 0 := by change a i0 (0 + m0) ≠ 0; rw [Nat.zero_add]; exact hi0
    let uInv : FPS F := fpsInv u
    let a' : Fin n → FPS F := fun i => fpsShift m0 (a i)
    cases n with
    | zero => exact absurd hn (by omega)
    | succ m =>
      let fp : Pair (m + 1) → Fin (m + 1) → FPS F := fun p w t =>
        (if w = p.j then a p.i t else 0) - (if w = p.i then a p.j t else 0)
      have hfp_i0 : ∀ (p : Pair (m + 1)) (t : Nat),
          fpsMul u (fp p i0) t =
          -(finSum m (fun s => fpsMul (a' (removeIdx i0 s)) (fp p (removeIdx i0 s)) t)) := by
        intro p t
        have htot : finSum (m + 1) (fun w => fpsMul (a' w) (fp p w) t) = 0 := by
          have hdec : ∀ w : Fin (m + 1), fpsMul (a' w) (fp p w) t =
              (if w = p.j then fpsMul (a' w) (a p.i) t else 0) -
              (if w = p.i then fpsMul (a' w) (a p.j) t else 0) := by
            intro w
            have h1 : fp p w = fpsSub (if w = p.j then a p.i else fpsZero) (if w = p.i then a p.j else fpsZero) := by
              funext k; dsimp only [fp, fpsSub]
              congr 1
              · by_cases h1' : w = p.j <;> simp only [h1', ↓reduceIte, fpsZero]
              · by_cases h2' : w = p.i <;> simp only [h2', ↓reduceIte, fpsZero]
            rw [h1, fpsMul_sub]
            congr 1
            · by_cases h1' : w = p.j <;> simp only [h1', ↓reduceIte, fpsMul_zero]
            · by_cases h2' : w = p.i <;> simp only [h2', ↓reduceIte, fpsMul_zero]
          rw [finSum_congr hdec, finSum_sub, finSum_ite_eq, finSum_ite_eq]
          have hsym : fpsMul (a' p.j) (a p.i) t = fpsMul (a' p.i) (a p.j) t := by
            by_cases ht : t < m0
            · rw [fpsMul_comm, (fpsMul_shift_zero m0 (a p.i) (a' p.j) (fun d hd => hm0_min d hd p.i)).1 t ht,
                  fpsMul_comm (a' p.i), (fpsMul_shift_zero m0 (a p.j) (a' p.i) (fun d hd => hm0_min d hd p.j)).1 t ht]
            · have hteq : t = (t - m0) + m0 := by omega
              rw [hteq]
              have hL := (fpsMul_shift_zero m0 (a p.i) (a' p.j) (fun d hd => hm0_min d hd p.i)).2 (t - m0)
              have hR := (fpsMul_shift_zero m0 (a p.j) (a' p.i) (fun d hd => hm0_min d hd p.j)).2 (t - m0)
              rw [fpsMul_comm (a' p.j) (a p.i), hL, fpsMul_comm (a' p.i) (a p.j), hR, fpsMul_comm]
          rw [hsym, Field.sub_self]
        rw [finSum_split_idx i0] at htot
        exact Field.neg_unique (by rw [Field.add_comm]; exact htot)
      have hfp_i0_solved : ∀ (p : Pair (m + 1)) (t : Nat),
          fp p i0 t = -(finSum m (fun s => fpsMul (fpsMul uInv (a' (removeIdx i0 s))) (fp p (removeIdx i0 s)) t)) := by
        intro p t
        have h1 : fp p i0 t = fpsMul (fpsMul uInv u) (fp p i0) t := by
          have hinv : fpsMul uInv u = fpsOne := funext fun d => by rw [fpsMul_comm]; exact fpsMul_inv_cancel u hu0 d
          rw [hinv, fpsOne_mul]
        rw [h1, fpsMul_assoc]
        have h2 : fpsMul u (fp p i0) = fpsNeg (fun d => finSum m (fun s => fpsMul (a' (removeIdx i0 s)) (fp p (removeIdx i0 s)) d)) :=
          funext (hfp_i0 p)
        rw [h2, fpsMul_neg, fpsMul_finSum_right]
        congr 1; apply finSum_congr; intro s; exact (fpsMul_assoc _ _ _ t).symm
      let U : (Fin (m + 1) × Pair (m + 1)) → Fin m → FPS F := fun out s =>
        fpsMul (c out.2) (fpsSub (if out.1 = removeIdx i0 s then fpsOne else fpsZero)
                                 (if out.1 = i0 then fpsMul uInv (a' (removeIdx i0 s)) else fpsZero))
      let V : Fin m → (Fin (m + 1) × Pair (m + 1)) → FPS F := fun s inp =>
        fpsMul (b inp.1) (fp inp.2 (removeIdx i0 s))
      refine ⟨U, V, fun x out d => ?_⟩
      have hUV : ∀ (j : Fin (m + 1)) (p : Pair (m + 1)) (t : Nat),
          finSum m (fun s => fpsMul (U out s) (V s (j, p)) t) =
          fpsMul (fpsMul (fp p out.1) (b j)) (c out.2) t := by
        intro j p t
        let G : Fin m → FPS F := fun s =>
          fpsSub (if out.1 = removeIdx i0 s then fpsOne else fpsZero)
                 (if out.1 = i0 then fpsMul uInv (a' (removeIdx i0 s)) else fpsZero)
        have hG_sum : (fun r => finSum m (fun s => fpsMul (G s) (fp p (removeIdx i0 s)) r)) = fp p out.1 := by
          funext r
          by_cases hout : out.1 = i0
          · rw [hout]
            have hterm : ∀ s : Fin m,
                fpsMul (G s) (fp p (removeIdx i0 s)) r =
                -(fpsMul (fpsMul uInv (a' (removeIdx i0 s))) (fp p (removeIdx i0 s)) r) := by
              intro s; dsimp only [G]
              have hne : i0 ≠ removeIdx i0 s := Ne.symm (removeIdx_ne i0 s)
              rw [hout]; simp only [hne, ↓reduceIte]
              have hsub0 : fpsSub fpsZero (fpsMul uInv (a' (removeIdx i0 s))) =
                           fpsNeg (fpsMul uInv (a' (removeIdx i0 s))) :=
                funext fun k => Field.zero_sub _
              rw [hsub0, fpsNeg_mul]
            rw [finSum_congr hterm, finSum_neg, hfp_i0_solved p r]
          · have hne_val : out.1.val ≠ i0.val := fun h => hout (Fin.ext h)
            let s0 : Fin m :=
              if hlt : out.1.val < i0.val then ⟨out.1.val, by have := i0.isLt; omega⟩
              else ⟨out.1.val - 1, by have := out.1.isLt; omega⟩
            have hs0 : removeIdx i0 s0 = out.1 := by
              unfold removeIdx s0
              by_cases hlt : out.1.val < i0.val
              · simp only [hlt, ↓reduceDIte, ↓reduceIte]
              · simp only [hlt, ↓reduceDIte]
                have hge : ¬ (out.1.val - 1 < i0.val) := by omega
                simp only [hge, ↓reduceIte]
                exact Fin.ext (by dsimp; omega)
            have hrem_inj : ∀ s1 s2 : Fin m, removeIdx i0 s1 = removeIdx i0 s2 → s1 = s2 := by
              intro s1 s2 h
              have hv := congrArg Fin.val h
              unfold removeIdx at hv
              by_cases h1 : s1.val < i0.val <;> by_cases h2 : s2.val < i0.val <;>
                (simp only [h1, h2, ↓reduceIte] at hv; exact Fin.ext (by omega))
            have hterm : ∀ s : Fin m,
                fpsMul (G s) (fp p (removeIdx i0 s)) r =
                if s = s0 then fp p (removeIdx i0 s) r else 0 := by
              intro s; dsimp only [G]; simp only [hout, ↓reduceIte]
              have hsub0 : ∀ g : FPS F, fpsSub g fpsZero = g := fun g => funext fun k => Field.sub_zero _
              rw [hsub0]
              have hiff : out.1 = removeIdx i0 s ↔ s = s0 :=
                ⟨fun h => hrem_inj s s0 (h.symm.trans hs0.symm), fun h => by rw [h, hs0]⟩
              rw [ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)]
              by_cases hs : s = s0
              · simp only [hs, ↓reduceIte, fpsOne_mul]
              · simp only [hs, ↓reduceIte, fpsZero_mul]
            rw [finSum_congr hterm, finSum_ite_eq, hs0]
        rw [← hG_sum, fpsMul_assoc (fun r => finSum m (fun s => fpsMul (G s) (fp p (removeIdx i0 s)) r)) (b j) (c out.2),
            fpsMul_finSum_left]
        apply finSum_congr; intro s
        dsimp only [U, V, G]
        have hperm : ∀ P Q R S : FPS F,
            fpsMul (fpsMul P Q) (fpsMul R S) = fpsMul (fpsMul Q S) (fpsMul R P) := fun P Q R S => by
          rw [fpsMul_comm_fun P Q, fpsMul_assoc_fun Q P (fpsMul R S),
              ← fpsMul_assoc_fun P R S, fpsMul_comm_fun P R, fpsMul_assoc_fun R P S,
              fpsMul_comm_fun P S, ← fpsMul_assoc_fun R S P, fpsMul_comm_fun R S,
              ← fpsMul_assoc_fun Q (fpsMul S R) P, ← fpsMul_assoc_fun Q S R,
              fpsMul_assoc_fun (fpsMul Q S) R P]
        rw [hperm]
      unfold koszulFPS
      have hrhs : finSum m (fun s =>
          fpsMul (U out s) (fun t => finSum (m + 1) (fun j => pairSum (m + 1) (fun p => fpsMul (V s (j, p)) (x (j, p)) t))) d) =
          finSum (m + 1) (fun j => pairSum (m + 1) (fun p =>
            fpsMul (fun t => finSum m (fun s => fpsMul (U out s) (V s (j, p)) t)) (x (j, p)) d)) := by
        calc finSum m (fun s =>
              fpsMul (U out s) (fun t => finSum (m + 1) (fun j => pairSum (m + 1) (fun p => fpsMul (V s (j, p)) (x (j, p)) t))) d)
            = finSum m (fun s => finSum (m + 1) (fun j => pairSum (m + 1) (fun p =>
                fpsMul (U out s) (fpsMul (V s (j, p)) (x (j, p))) d))) := by
              apply finSum_congr; intro s
              rw [fpsMul_finSum_right]
              apply finSum_congr; intro j; unfold pairSum; exact fpsMul_finSum_right _ _ _ d
          _ = finSum (m + 1) (fun j => finSum m (fun s => pairSum (m + 1) (fun p =>
                fpsMul (U out s) (fpsMul (V s (j, p)) (x (j, p))) d))) := finSum_swap _ _ _
          _ = finSum (m + 1) (fun j => pairSum (m + 1) (fun p => finSum m (fun s =>
                fpsMul (fpsMul (U out s) (V s (j, p))) (x (j, p)) d))) := by
              apply finSum_congr; intro j; unfold pairSum; rw [finSum_swap]
              apply finSum_congr; intro k; apply finSum_congr; intro s
              exact (fpsMul_assoc _ _ _ d).symm
          _ = finSum (m + 1) (fun j => pairSum (m + 1) (fun p =>
                fpsMul (fun t => finSum m (fun s => fpsMul (U out s) (V s (j, p)) t)) (x (j, p)) d)) := by
              apply finSum_congr; intro j; unfold pairSum; apply finSum_congr; intro k
              exact (fpsMul_finSum_left m _ _ d).symm
      change finSum (m + 1) (fun j => pairSum (m + 1) (fun p =>
        fpsMul (fun t => (if out.1 = p.j then fpsMul (fpsMul (a p.i) (b j)) (c out.2) t else 0) -
                         (if out.1 = p.i then fpsMul (fpsMul (a p.j) (b j)) (c out.2) t else 0)) (x (j, p)) d)) =
        finSum m (fun s => fpsMul (U out s) (fun t => finSum (m + 1) (fun j => pairSum (m + 1) (fun p => fpsMul (V s (j, p)) (x (j, p)) t))) d)
      rw [hrhs]
      apply finSum_congr; intro j; unfold pairSum; apply finSum_congr; intro k
      dsimp only
      let p := finToPair (m + 1) k
      have harg : (fun t => finSum m (fun s => fpsMul (U out s) (V s (j, p)) t)) =
                  (fun t => (if out.1 = p.j then fpsMul (fpsMul (a p.i) (b j)) (c out.2) t else 0) -
                            (if out.1 = p.i then fpsMul (fpsMul (a p.j) (b j)) (c out.2) t else 0)) := by
        funext t
        rw [hUV j p t]
        have hfp_eq : fp p out.1 = fpsSub (if out.1 = p.j then a p.i else fpsZero) (if out.1 = p.i then a p.j else fpsZero) := by
          funext r; dsimp only [fp, fpsSub]
          congr 1
          · by_cases h1 : out.1 = p.j <;> simp only [h1, ↓reduceIte, fpsZero]
          · by_cases h2 : out.1 = p.i <;> simp only [h2, ↓reduceIte, fpsZero]
        rw [hfp_eq, fpsSub_mul_fun, fpsSub_mul]
        congr 1
        · by_cases h1 : out.1 = p.j <;> simp only [h1, ↓reduceIte, fpsZero_mul_fun, fpsZero_mul]
        · by_cases h2 : out.1 = p.i <;> simp only [h2, ↓reduceIte, fpsZero_mul_fun, fpsZero_mul]
      rw [harg]
  · have haz : ∀ i t, a i t = 0 := fun i t => Classical.byContradiction (fun hne => ha ⟨t, i, hne⟩)
    refine ⟨fun _ _ => fpsZero, fun _ _ => fpsZero, fun x out d => ?_⟩
    have hL : koszulFPS n (fun i j q => fpsMul (fpsMul (a i) (b j)) (c q)) x out d = 0 := by
      unfold koszulFPS
      rw [finSum_congr (g := fun _ => (0 : F))]
      · exact finSum_const_zero n
      · intro j; unfold pairSum
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_const_zero _
        · intro k; dsimp only
          have h0 : ∀ i, fpsMul (fpsMul (a i) (b j)) (c out.2) = fpsZero := fun i => by
            have hai : a i = fpsZero := funext (haz i)
            rw [hai, fpsZero_mul_fun, fpsZero_mul_fun]
          have hz : (fun t => (if out.1 = (finToPair n k).j then fpsMul (fpsMul (a (finToPair n k).i) (b j)) (c out.2) t else 0) -
                              (if out.1 = (finToPair n k).i then fpsMul (fpsMul (a (finToPair n k).j) (b j)) (c out.2) t else 0)) =
                    fpsZero := by
            funext t; rw [h0, h0]; simp [fpsZero, Field.sub_self]
          rw [hz, fpsZero_mul]
    have hR : finSum (n - 1) (fun s =>
        fpsMul fpsZero (fun t => finSum n (fun j => pairSum n (fun p => fpsMul fpsZero (x (j, p)) t))) d) = 0 := by
      rw [finSum_congr (g := fun _ => (0 : F))]
      · exact finSum_const_zero _
      · intro s; exact fpsZero_mul _ d
    rw [hL, hR]

/-! ## Theorem 2: All-`n` Koszul Border-Rank Lower Bound `R_bar_F(wedge_n) ≥ ⌈n² / 2⌉` -/

/-- Base case `n = 2`: `R_bar_F(wedge_2) ≥ 2` over EVERY field `F`. -/
private theorem wedge_border_lb_two (r : Nat) (h : HasBorderRank 2 (wedgeTensor (F := F) 2) r) : 2 ≤ r := by
  rcases h with ⟨D, a, b, c, hlow, htop⟩
  let p01 : Pair 2 := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by dsimp; omega⟩
  cases r with
  | zero =>
    have h1 := htop ⟨0, by omega⟩ ⟨1, by omega⟩ p01
    unfold fpsTensorEval at h1
    rw [finSum_zero] at h1
    unfold wedgeTensor altBasis at h1
    simp only [p01, and_self, ↓reduceIte] at h1
    exact absurd h1.symm Field.one_ne_zero
  | succ r' =>
    cases r' with
    | zero =>
      let V : Fin 1 → Fin 2 → FPS F := fun _ j => b ⟨0, by omega⟩ j
      obtain ⟨x, ⟨jx, hjx⟩, hVx⟩ := fps_exists_nonzero_kernel 1 2 (by omega) V
      have hzero : ∀ i : Fin 2, finSum 2 (fun j => wedgeTensor (F := F) 2 i j p01 * x j 0) = 0 := by
        intro i
        have hdegD : finSum 2 (fun j => fpsMul (fpsTensorEval 2 1 a b c i j p01) (x j) D) = 0 := by
          have hpull : finSum 2 (fun j => fpsMul (fpsTensorEval 2 1 a b c i j p01) (x j) D) =
                       fpsMul (fpsMul (a ⟨0, by omega⟩ i) (c ⟨0, by omega⟩ p01))
                              (fun t => finSum 2 (fun j => fpsMul (b ⟨0, by omega⟩ j) (x j) t)) D := by
            rw [fpsMul_finSum_right]
            apply finSum_congr; intro j
            have h1 : fpsTensorEval 2 1 a b c i j p01 =
                      fpsMul (fpsMul (a ⟨0, by omega⟩ i) (b ⟨0, by omega⟩ j)) (c ⟨0, by omega⟩ p01) := by
              funext t; unfold fpsTensorEval; rw [finSum_succ, finSum_zero, Field.zero_add]
            rw [h1, fpsMul_assoc_fun (a ⟨0, by omega⟩ i) (b ⟨0, by omega⟩ j) (c ⟨0, by omega⟩ p01),
                fpsMul_comm_fun (b ⟨0, by omega⟩ j) (c ⟨0, by omega⟩ p01),
                ← fpsMul_assoc_fun (a ⟨0, by omega⟩ i) (c ⟨0, by omega⟩ p01) (b ⟨0, by omega⟩ j),
                fpsMul_assoc]
          rw [hpull]
          have hkern : (fun t => finSum 2 (fun j => fpsMul (b ⟨0, by omega⟩ j) (x j) t)) = fpsZero :=
            funext (hVx ⟨0, by omega⟩)
          rw [hkern, fpsMul_zero]
        have heval : finSum 2 (fun j => fpsMul (fpsTensorEval 2 1 a b c i j p01) (x j) D) =
                     finSum 2 (fun j => wedgeTensor (F := F) 2 i j p01 * x j 0) := by
          apply finSum_congr; intro j
          unfold fpsMul
          rw [finSum_congr (g := fun k : Fin (D + 1) =>
            if k = ⟨D, Nat.lt_succ_self D⟩ then wedgeTensor (F := F) 2 i j p01 * x j 0 else 0)]
          · rw [finSum_ite_eq]
          · intro k
            by_cases hk : k = ⟨D, Nat.lt_succ_self D⟩
            · subst hk; simp only [↓reduceIte, Nat.sub_self, htop]
            · have hlt : k.val < D := by
                have := k.isLt; have hne : k.val ≠ D := fun h => hk (Fin.ext h); omega
              simp only [hk, ↓reduceIte, hlow i j p01 k.val hlt, Field.zero_mul]
        rw [← heval]; exact hdegD
      have h2sum : ∀ f : Fin 2 → F, finSum 2 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := fun f => by
        rw [finSum_succ, finSum_succ, finSum_zero, Field.zero_add]; rfl
      have h01_ne : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩ :=
        fun h => Nat.zero_ne_one (congrArg Fin.val h)
      have h10_ne : (⟨1, by omega⟩ : Fin 2) ≠ ⟨0, by omega⟩ :=
        fun h => Nat.zero_ne_one (congrArg Fin.val h).symm
      have hx1 : x ⟨1, by omega⟩ 0 = 0 := by
        have h0 := hzero ⟨0, by omega⟩
        rw [h2sum] at h0
        have hw0 : wedgeTensor (F := F) 2 ⟨0, by omega⟩ ⟨0, by omega⟩ p01 = 0 := by
          unfold wedgeTensor altBasis; dsimp only [p01]
          simp only [h01_ne, and_false, false_and, ↓reduceIte]
        have hw1 : wedgeTensor (F := F) 2 ⟨0, by omega⟩ ⟨1, by omega⟩ p01 = 1 := by
          unfold wedgeTensor altBasis; dsimp only [p01]
          simp only [and_self, ↓reduceIte]
        rw [hw0, hw1, Field.zero_mul, Field.zero_add, Field.one_mul] at h0
        exact h0
      have hx0 : x ⟨0, by omega⟩ 0 = 0 := by
        have h1 := hzero ⟨1, by omega⟩
        rw [h2sum] at h1
        have hw0 : wedgeTensor (F := F) 2 ⟨1, by omega⟩ ⟨0, by omega⟩ p01 = -(1 : F) := by
          unfold wedgeTensor altBasis; dsimp only [p01]
          simp only [h10_ne, false_and, and_self, ↓reduceIte]
        have hw1 : wedgeTensor (F := F) 2 ⟨1, by omega⟩ ⟨1, by omega⟩ p01 = 0 := by
          unfold wedgeTensor altBasis; dsimp only [p01]
          simp only [h10_ne, false_and, and_false, ↓reduceIte]
        rw [hw0, hw1, Field.zero_mul, Field.add_zero, Field.neg_mul, Field.one_mul] at h1
        exact Field.neg_eq_zero_iff.mp h1
      have hjx_cases : jx = ⟨0, by omega⟩ ∨ jx = ⟨1, by omega⟩ := by
        have hlt : jx.val < 2 := jx.isLt
        by_cases h0 : jx.val = 0
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext (show jx.val = 1 by omega))
      rcases hjx_cases with rfl | rfl
      · exact absurd hx0 hjx
      · exact absurd hx1 hjx
    | succ _ => omega

/-- **THEOREM 2 (`koszul_border_lb_all_n`):**
For EVERY field `F` with `char F ≠ 2` and EVERY `n ≥ 2`, the algebraic border rank of
`wedge_n` satisfies `R_bar_F(wedge_n) ≥ ⌈n² / 2⌉ = (n * n + 1) / 2`. -/
theorem koszul_border_lb_all_n (h2 : Field.CharNeTwo F) (n r : Nat) (hn : 2 ≤ n)
    (h : HasBorderRank n (wedgeTensor (F := F) n) r) :
    (n * n + 1) / 2 ≤ r := by
  by_cases hn2 : n = 2
  · subst hn2; exact wedge_border_lb_two r h
  · have hn3 : 3 ≤ n := by omega
    have hnm1 : 1 ≤ n - 1 := by omega
    -- Prove `n * choose2 n ≤ r * (n - 1)` by contradiction using `fps_exists_nonzero_kernel`!
    have hprod : n * choose2 n ≤ r * (n - 1) := by
      apply Classical.byContradiction
      intro hlt_not
      have hlt : r * (n - 1) < n * choose2 n := Nat.lt_of_not_le hlt_not
      rcases h with ⟨D, a, b, c, hlow, htop⟩
      -- Extract `(U_k, V_k)` for each `k : Fin r` via `Classical.choose`
      have hfac : ∀ k : Fin r,
          ∃ (U : (Fin n × Pair n) → Fin (n - 1) → FPS F)
            (V : Fin (n - 1) → (Fin n × Pair n) → FPS F),
            ∀ (x : Fin n × Pair n → FPS F) (out : Fin n × Pair n) (d : Nat),
              koszulFPS n (fun i j q => fpsMul (fpsMul (a k i) (b k j)) (c k q)) x out d =
              finSum (n - 1) (fun s =>
                fpsMul (U out s) (fun t => finSum n (fun j => pairSum n (fun p => fpsMul (V s (j, p)) (x (j, p)) t))) d) :=
        fun k => koszulFPS_rank1_factor n (by omega) (a k) (b k) (c k)
      let Uf : Fin r → (Fin n × Pair n) → Fin (n - 1) → FPS F := fun k => Classical.choose (hfac k)
      let Vf : Fin r → Fin (n - 1) → (Fin n × Pair n) → FPS F := fun k => Classical.choose (Classical.choose_spec (hfac k))
      have hUV : ∀ (k : Fin r) (x : Fin n × Pair n → FPS F) (out : Fin n × Pair n) (d : Nat),
          koszulFPS n (fun i j q => fpsMul (fpsMul (a k i) (b k j)) (c k q)) x out d =
          finSum (n - 1) (fun s =>
            fpsMul (Uf k out s) (fun t => finSum n (fun j => pairSum n (fun p => fpsMul (Vf k s (j, p)) (x (j, p)) t))) d) :=
        fun k => Classical.choose_spec (Classical.choose_spec (hfac k))
      -- Stack `Vf` into a single `(r * (n - 1)) × (n * choose2 n)` matrix `Vmat` over `FPS F`!
      let Vmat : Fin (r * (n - 1)) → Fin (n * choose2 n) → FPS F := fun row col =>
        let k : Fin r := ⟨row.val / (n - 1), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq row.isLt (Nat.mul_comm r (n - 1)))⟩
        let s : Fin (n - 1) := ⟨row.val % (n - 1), Nat.mod_lt row.val (by omega)⟩
        Vf k s (finToIdx n col)
      obtain ⟨xFin, ⟨col0, hcol0⟩, hVker⟩ := fps_exists_nonzero_kernel (r * (n - 1)) (n * choose2 n) hlt Vmat
      let x : Fin n × Pair n → FPS F := fun inp => xFin (idxToFin inp)
      -- Every row `(k, s)` kills `x`!
      have hx_kills_ks : ∀ (k : Fin r) (s : Fin (n - 1)) (t : Nat),
          finSum n (fun j => pairSum n (fun p => fpsMul (Vf k s (j, p)) (x (j, p)) t)) = 0 := by
        intro k s t
        rw [idxSum_eq_finSum n (fun inp => fpsMul (Vf k s inp) (x inp) t)]
        let row : Fin (r * (n - 1)) := ⟨k.val * (n - 1) + s.val, by
          have hk := k.isLt; have hs := s.isLt
          have h1 : k.val * (n - 1) + (n - 1) = (k.val + 1) * (n - 1) := by rw [Nat.add_mul, Nat.one_mul]
          have h2 : (k.val + 1) * (n - 1) ≤ r * (n - 1) := Nat.mul_le_mul_right _ hk
          omega⟩
        have hrow := hVker row t
        have hdiv : row.val / (n - 1) = k.val := by
          dsimp [row]; rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt s.isLt, Nat.add_zero]
        have hmod : row.val % (n - 1) = s.val := by
          dsimp [row]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
        have hmatch : finSum (n * choose2 n) (fun col => fpsMul (Vf k s (finToIdx n col)) (x (finToIdx n col)) t) =
                      finSum (n * choose2 n) (fun col => fpsMul (Vmat row col) (xFin col) t) := by
          apply finSum_congr; intro col
          dsimp only [Vmat, x]
          have hk_eq : (⟨row.val / (n - 1), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq row.isLt (Nat.mul_comm r (n - 1)))⟩ : Fin r) = k :=
            Fin.ext hdiv
          have hs_eq : (⟨row.val % (n - 1), Nat.mod_lt row.val (by omega)⟩ : Fin (n - 1)) = s :=
            Fin.ext hmod
          rw [hk_eq, hs_eq, idxToFin_finToIdx]
        rw [hmatch]; exact hrow
      -- Therefore `koszulFPS (fpsTensorEval n r a b c) x out D = 0` for all `out`!
      have hKfps0 : ∀ out : Fin n × Pair n, koszulFPS n (fpsTensorEval n r a b c) x out D = 0 := by
        intro out
        have hlin : koszulFPS n (fpsTensorEval n r a b c) x out D =
            finSum r (fun k => koszulFPS n (fun i j q => fpsMul (fpsMul (a k i) (b k j)) (c k q)) x out D) := by
          unfold koszulFPS fpsTensorEval
          have h1 : ∀ j p, fpsMul (fun t =>
              (if out.1 = p.j then finSum r (fun k => fpsMul (fpsMul (a k p.i) (b k j)) (c k out.2) t) else 0) -
              (if out.1 = p.i then finSum r (fun k => fpsMul (fpsMul (a k p.j) (b k j)) (c k out.2) t) else 0)) (x (j, p)) D =
              finSum r (fun k => fpsMul (fun t =>
                (if out.1 = p.j then fpsMul (fpsMul (a k p.i) (b k j)) (c k out.2) t else 0) -
                (if out.1 = p.i then fpsMul (fpsMul (a k p.j) (b k j)) (c k out.2) t else 0)) (x (j, p)) D) := by
            intro j p
            rw [← fpsMul_finSum_left]
            congr 1; funext t
            rw [finSum_sub]
            congr 1
            · by_cases h1' : out.1 = p.j
              · simp only [h1', ↓reduceIte]
              · simp only [h1', ↓reduceIte, finSum_const_zero]
            · by_cases h2' : out.1 = p.i
              · simp only [h2', ↓reduceIte]
              · simp only [h2', ↓reduceIte, finSum_const_zero]
          calc finSum n (fun j => pairSum n (fun p => fpsMul _ (x (j, p)) D))
              = finSum n (fun j => pairSum n (fun p => finSum r (fun k =>
                  fpsMul (fun t => (if out.1 = p.j then fpsMul (fpsMul (a k p.i) (b k j)) (c k out.2) t else 0) -
                                   (if out.1 = p.i then fpsMul (fpsMul (a k p.j) (b k j)) (c k out.2) t else 0)) (x (j, p)) D))) := by
                apply finSum_congr; intro j; unfold pairSum; apply finSum_congr; intro t; exact h1 j (finToPair n t)
            _ = finSum n (fun j => finSum r (fun k => pairSum n (fun p =>
                  fpsMul (fun t => (if out.1 = p.j then fpsMul (fpsMul (a k p.i) (b k j)) (c k out.2) t else 0) -
                                   (if out.1 = p.i then fpsMul (fpsMul (a k p.j) (b k j)) (c k out.2) t else 0)) (x (j, p)) D))) := by
                apply finSum_congr; intro j; unfold pairSum; exact finSum_swap _ _ _
            _ = finSum r (fun k => finSum n (fun j => pairSum n (fun p =>
                  fpsMul (fun t => (if out.1 = p.j then fpsMul (fpsMul (a k p.i) (b k j)) (c k out.2) t else 0) -
                                   (if out.1 = p.i then fpsMul (fpsMul (a k p.j) (b k j)) (c k out.2) t else 0)) (x (j, p)) D))) :=
                finSum_swap _ _ _
        rw [hlin]
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_const_zero r
        · intro k
          rw [hUV k x out D]
          rw [finSum_congr (g := fun _ => (0 : F))]
          · exact finSum_const_zero (n - 1)
          · intro s
            have hz : (fun t => finSum n (fun j => pairSum n (fun p => fpsMul (Vf k s (j, p)) (x (j, p)) t))) = fpsZero :=
              funext (hx_kills_ks k s)
            rw [hz, fpsMul_zero]
      -- On the other hand, at degree `D`, `koszulFPS (fpsTensorEval) x out D = koszulApply n (wedgeTensor n) (x · 0) out`!
      have hK_degD : ∀ out : Fin n × Pair n,
          koszulApply n (wedgeTensor (F := F) n) (fun inp => x inp 0) out = 0 := by
        intro out
        have heq : koszulFPS n (fpsTensorEval n r a b c) x out D =
                   koszulApply n (wedgeTensor (F := F) n) (fun inp => x inp 0) out := by
          unfold koszulFPS koszulApply
          apply finSum_congr; intro j; unfold pairSum; apply finSum_congr; intro k
          dsimp only
          generalize finToPair n k = p
          unfold fpsMul
          rw [finSum_congr (g := fun t : Fin (D + 1) =>
            if t = ⟨D, Nat.lt_succ_self D⟩ then
              ((if out.1 = p.j then wedgeTensor n p.i j out.2 else 0) -
               (if out.1 = p.i then wedgeTensor n p.j j out.2 else 0)) * x (j, p) 0
            else 0)]
          · rw [finSum_ite_eq]
          · intro t
            by_cases ht : t = ⟨D, Nat.lt_succ_self D⟩
            · subst ht; simp only [↓reduceIte, Nat.sub_self, htop]
            · have hlt' : t.val < D := by
                have := t.isLt; have hne : t.val ≠ D := fun h => ht (Fin.ext h); omega
              have hz1 : (if out.1 = p.j then fpsTensorEval n r a b c p.i j out.2 t.val else 0) = 0 := by
                by_cases h1 : out.1 = p.j <;> simp only [h1, ↓reduceIte, hlow p.i j out.2 t.val hlt']
              have hz2 : (if out.1 = p.i then fpsTensorEval n r a b c p.j j out.2 t.val else 0) = 0 := by
                by_cases h2' : out.1 = p.i <;> simp only [h2', ↓reduceIte, hlow p.j j out.2 t.val hlt']
              simp only [ht, ↓reduceIte, hz1, hz2, Field.sub_self, Field.zero_mul]
        rw [← heq]; exact hKfps0 out
      -- Apply `koszul_wedge_injective`!
      have hx0 : ∀ w q, x (w, q) 0 = 0 :=
        koszul_wedge_injective h2 n (fun inp => x inp 0) (fun w q => hK_degD (w, q))
      have hcontra := hx0 (finToIdx n col0).1 (finToIdx n col0).2
      dsimp only [x] at hcontra
      have heta : ((finToIdx n col0).1, (finToIdx n col0).2) = finToIdx n col0 := rfl
      rw [heta, idxToFin_finToIdx] at hcontra
      exact hcol0 hcontra
    -- Deduce `(n * n + 1) / 2 ≤ r` from `n * choose2 n ≤ r * (n - 1)`!
    have h2c : 2 * (n * choose2 n) = n * n * (n - 1) := by
      calc 2 * (n * choose2 n) = n * (2 * choose2 n) := by
            rw [← Nat.mul_assoc, Nat.mul_comm 2 n, Nat.mul_assoc]
        _ = n * (n * (n - 1)) := by rw [two_mul_choose2 n]
        _ = n * n * (n - 1) := (Nat.mul_assoc n n (n - 1)).symm
    have hmul2 : n * n * (n - 1) ≤ (2 * r) * (n - 1) := by
      rw [← h2c, Nat.mul_assoc 2 r (n - 1)]
      exact Nat.mul_le_mul_left 2 hprod
    have hsq : n * n ≤ 2 * r := Nat.le_of_mul_le_mul_right hmul2 (by omega)
    omega

end KoszulBorderLB

end WedgeRank
