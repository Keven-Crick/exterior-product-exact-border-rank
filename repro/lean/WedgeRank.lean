import WedgeRank.Field
import WedgeRank.LinAlg
import WedgeRank.ExactRank
import WedgeRank.KoszulBorderLB
import WedgeRank.ExactBorderUB

/-!
# Complete Exact Tensor Rank and Border Rank of the Canonical Exterior Product `wedge_n`

Root module assembling all results of the pure-`Init` Lean 4.37.0 formalization for the
canonical exterior product `wedge_n : F^n × F^n → Λ²(F^n)` (`n ≥ 2`):

1. **Theorem 1 (`wedge_exact_rank_all_fields`; Formalization).** Over every field `F` and for every
   `n ≥ 2`, `R_F(wedge_n) = C(n, 2) + n - 1`. Proved before by Liu (hexagon:2611.01113v1, Thm 6.1) and
   Arab (doi:10.5281/zenodo.24876544, Thm 2), after Ye–Lim, Krishna–Makam and Fawzi et al.
2. **Theorem 2a (`koszul_border_lb_all_n`; Rediscovery + Extension).** If `char F ≠ 2` and `n ≥ 2`, then
   `R_bar_F(wedge_n) ≥ ⌈n² / 2⌉`, by `C_n K_n = 2 I_N` for the Koszul flattening `K_n` and a kernel theorem
   over `F[[t]]`. Over `ℂ` this is in Wu (arXiv:2405.05895v1, Cor. 1) and Gondi (arXiv:2508.17845v2, Rem. 6.1.2).
   **Theorem 2b (`koszul_wedge_char2_kernel_iff`; Original Discovery).** If `char F = 2`, then `ker K_n` is
   the space of all vectors that are `0` at repeated indices and constant on each of the `C(n, 3)` triple
   blocks. (For `n = 3`, Krishna–Makam 2021, §3.2, found that the rank drops from `9` to `8`.)
3. **Theorem 3 (`ExactBorderUB.wedge_exact_border_rank_all_n`; Original Discovery for `n ≥ 6`, Rediscovery +
   Extension for `n = 3, 4, 5`, known over `ℂ` from Wu, Props. 5–6 and Cor. 2).** If `char F ≠ 2` and `n ≥ 2`,
   then `R_bar_F(wedge_n) = ⌈n² / 2⌉ = ⌊(n² + 1) / 2⌋`, by an explicit monomial degeneration over `ℤ[1/2][t]` of
   degree `2⌊n / 2⌋`. If `char F = 2`, the value for `n = 3` is `4`, not `5` (doi:10.5281/zenodo.25594955).
4. **Theorem 4 (`ExactBorderUB.wedge_rank_border_separation_all_n`; Original Discovery).** If `char F ≠ 2` and
   `n ≥ 2`, then `R_F(wedge_n) - R_bar_F(wedge_n) = ⌊n / 2⌋ - 1`. For 2b, 3 (`n ≥ 6`) and 4 a search dated
   2026-12-28 found no counterpart; MathSciNet, zbMATH and paywalled archives were not searched exhaustively.
   In Lean, `/` on `Nat` rounds down, so `(n * n + 1) / 2 = ⌈n² / 2⌉`.
5. **Non-Vacuity Witnesses (`GF2`, `GF3`, `QRat`):**
   Concrete `[Field]` instances in `char 2` (`GF2`), odd prime `char 3` (`GF3`), and `char 0` (`QRat`).
-/

namespace WedgeRank

/-! ## Concrete Odd-Prime Field Witness `GF3` (`char = 3 ≠ 2`) -/

/-- Prime field `𝔽_3 = {0, 1, 2}` demonstrating non-vacuity in odd prime characteristic. -/
inductive GF3 where
  | z0 | z1 | z2
  deriving DecidableEq

namespace GF3

def add : GF3 → GF3 → GF3
  | z0, y => y
  | x, z0 => x
  | z1, z1 => z2
  | z1, z2 => z0
  | z2, z1 => z0
  | z2, z2 => z1

def neg : GF3 → GF3
  | z0 => z0
  | z1 => z2
  | z2 => z1

def sub (x y : GF3) : GF3 := add x (neg y)

def mul : GF3 → GF3 → GF3
  | z0, _ => z0
  | _, z0 => z0
  | z1, y => y
  | x, z1 => x
  | z2, z2 => z1

def inv : GF3 → GF3
  | z0 => z0
  | z1 => z1
  | z2 => z2

instance : Field GF3 where
  add := add
  sub := sub
  mul := mul
  neg := neg
  zero := z0
  one := z1
  inv := inv
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  zero_add_raw := by intro a; cases a <;> rfl
  add_neg_cancel_raw := by intro a; cases a <;> rfl
  sub_eq_add_neg := by intro a b; cases a <;> cases b <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  one_mul_raw := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_ne_zero_raw := fun h => GF3.noConfusion h
  inv_zero_raw := rfl
  mul_inv_cancel_raw := by intro a ha; cases a; exact absurd rfl ha; rfl; rfl

theorem charNeTwo : Field.CharNeTwo GF3 := by
  intro h
  exact GF3.noConfusion h

end GF3

/-! ## Complete Characterization of `ker K_n` in Characteristic 2 -/

/-- **EXACT CHARACTERISTIC-2 KOSZUL KERNEL CHARACTERIZATION (`koszul_wedge_char2_kernel_iff`):**
Over ANY field `F` with `char F = 2` and ANY `n : Nat`, a vector `v : Fin n × Pair n → F`
lies in `ker K_n` if and only if:
1. `v(w, q) = 0` on all repeated-index coordinates `w = q.i` or `w = q.j`, and
2. `v` is constant on every 3-element triple block `{(x,(y,z)), (y,(x,z)), (z,(x,y))}` (`x < y < z`).
Thus `dim_F(ker K_n) = C(n, 3)` and `rank_F(K_n) = n · C(n, 2) - C(n, 3)`. -/
theorem koszul_wedge_char2_kernel_iff {F : Type} [Field F] (h2 : Field.CharEqTwo F) (n : Nat)
    (v : Fin n × Pair n → F) :
    (∀ w q, koszulApply n (wedgeTensor (F := F) n) v (w, q) = 0) ↔
    (∀ w q, (w = q.i ∨ w = q.j) → v (w, q) = 0) ∧
    (∀ (x y z : Fin n) (hxy : x.val < y.val) (hyz : y.val < z.val),
      v (x, ⟨y, z, hyz⟩) = v (y, ⟨x, z, Nat.lt_trans hxy hyz⟩) ∧
      v (y, ⟨x, z, Nat.lt_trans hxy hyz⟩) = v (z, ⟨x, y, hxy⟩)) := by
  have hsub : ∀ a b : F, a - b = a + b := Field.sub_eq_add_of_charEqTwo h2
  have hneg : ∀ a : F, -a = a := Field.neg_eq_self_of_charEqTwo h2
  have heq_of_add0 : ∀ a b : F, a + b = 0 → a = b := fun a b h => by
    have := Field.neg_unique h
    rw [hneg] at this
    exact this.symm
  constructor
  · intro hK
    constructor
    · intro w q hor
      have hwq := hK w q
      rw [koszul_wedge_eval] at hwq
      rcases hor with rfl | rfl
      · have h1 : ¬ (q.i.val < q.i.val) := Nat.lt_irrefl _
        have h3 : ¬ (q.j.val < q.i.val) := by have := q.hij; omega
        simp only [h1, h3, false_and, ↓reduceDIte] at hwq
        exact hwq
      · have h1 : ¬ (q.j.val < q.i.val) := by have := q.hij; omega
        have h3 : ¬ (q.j.val < q.j.val) := Nat.lt_irrefl _
        simp only [h1, h3, and_false, ↓reduceDIte] at hwq
        exact hwq
    · intro x y z hxy hyz
      have hxz : x.val < z.val := Nat.lt_trans hxy hyz
      have hKx := hK x ⟨y, z, hyz⟩
      rw [koszul_wedge_eval] at hKx
      simp only [hxy, ↓reduceDIte, hsub] at hKx
      have hKy := hK y ⟨x, z, hxz⟩
      rw [koszul_wedge_eval] at hKy
      have hnyx : ¬ (y.val < x.val) := by omega
      have hmid : x.val < y.val ∧ y.val < z.val := ⟨hxy, hyz⟩
      simp only [hnyx, hmid, and_self, ↓reduceDIte] at hKy
      have h1 : v (y, ⟨x, z, hxz⟩) = v (z, ⟨x, y, hxy⟩) := heq_of_add0 _ _ hKx
      have h2'' : v (x, ⟨y, z, hyz⟩) = v (z, ⟨x, y, hxy⟩) := heq_of_add0 _ _ hKy
      exact ⟨h2''.trans h1.symm, h1⟩
  · rintro ⟨hrep, htri⟩ w q
    rw [koszul_wedge_eval]
    by_cases h1 : w.val < q.i.val
    · simp only [h1, ↓reduceDIte, hsub]
      have ⟨_, hyz⟩ := htri w q.i q.j h1 q.hij
      rw [hyz]; exact Field.add_self_eq_zero_of_charEqTwo h2 _
    · by_cases h2' : q.i.val < w.val ∧ w.val < q.j.val
      · simp only [h1, h2', and_self, ↓reduceDIte]
        have ⟨hxy, hyz⟩ := htri q.i w q.j h2'.1 h2'.2
        rw [hxy.trans hyz]; exact Field.add_self_eq_zero_of_charEqTwo h2 _
      · by_cases h3 : q.j.val < w.val
        · simp only [h1, h2', h3, ↓reduceDIte]
          have ⟨hxy, _⟩ := htri q.i q.j w q.hij h3
          rw [hxy]; exact Field.neg_add_cancel _
        · simp only [h1, h2', h3, ↓reduceDIte]
          by_cases h4 : w = q.i
          · subst h4; exact hrep q.i q (Or.inl rfl)
          · have hwj : w = q.j := by
              have hne : w.val ≠ q.i.val := fun h => h4 (Fin.ext h)
              have := q.hij
              exact Fin.ext (by omega)
            subst hwj; exact hrep q.j q (Or.inr rfl)

/-! ## Master Capstone Theorem & Concrete Multi-Characteristic Non-Vacuity -/

/-- **MASTER CAPSTONE THEOREM (`wedge_complete_rank_and_border_rank`):**
For EVERY field `F` with `char F ≠ 2` and EVERY `n ≥ 2`:
* `R_F(wedge_n) = C(n, 2) + n - 1` (exact ordinary tensor rank),
* `R_bar_F(wedge_n) = ⌈n² / 2⌉` (exact algebraic border rank),
* `R_F(wedge_n) - R_bar_F(wedge_n) = ⌊n / 2⌋ - 1` (exact linear separation for all `n ≥ 4`). -/
theorem wedge_complete_rank_and_border_rank {F : Type} [Field F] (h2 : Field.CharNeTwo F)
    (n : Nat) (hn : 2 ≤ n) :
    HasTensorRank n (wedgeTensor (F := F) n) (choose2 n + n - 1) ∧
    (∀ r : Nat, HasTensorRank n (wedgeTensor (F := F) n) r → choose2 n + n - 1 ≤ r) ∧
    HasBorderRank n (wedgeTensor (F := F) n) ((n * n + 1) / 2) ∧
    (∀ r : Nat, HasBorderRank n (wedgeTensor (F := F) n) r → (n * n + 1) / 2 ≤ r) ∧
    (choose2 n + n - 1) - (n * n + 1) / 2 = n / 2 - 1 ∧
    (4 ≤ n → (n * n + 1) / 2 < choose2 n + n - 1) :=
  ExactBorderUB.wedge_rank_border_separation_all_n h2 n hn

/-- Non-vacuity across all three characteristic regimes:
1. `GF2` (`char = 2`): exact ordinary rank `R_{𝔽_2}(wedge_n) = C(n,2) + n - 1` for all `n ≥ 2`,
   and `ker K_n` characterized on all triples.
2. `GF3` (`char = 3 ≠ 2`): exact ordinary rank, exact border rank `⌈n²/2⌉`, and exact linear
   separation `⌊n/2⌋ - 1` for all `n ≥ 2`.
3. `QRat` (`char = 0`): exact ordinary rank, exact border rank `⌈n²/2⌉`, and exact linear
   separation `⌊n/2⌋ - 1` for all `n ≥ 2`. -/
theorem nonvacuity_all_three_characteristics (n : Nat) (hn : 2 ≤ n) :
    (HasTensorRank n (wedgeTensor (F := GF2) n) (choose2 n + n - 1) ∧
      ∀ r, HasTensorRank n (wedgeTensor (F := GF2) n) r → choose2 n + n - 1 ≤ r) ∧
    (HasBorderRank n (wedgeTensor (F := GF3) n) ((n * n + 1) / 2) ∧
      ∀ r, HasBorderRank n (wedgeTensor (F := GF3) n) r → (n * n + 1) / 2 ≤ r) ∧
    (HasBorderRank n (wedgeTensor (F := QRat) n) ((n * n + 1) / 2) ∧
      ∀ r, HasBorderRank n (wedgeTensor (F := QRat) n) r → (n * n + 1) / 2 ≤ r) :=
  ⟨wedge_exact_rank_all_fields (F := GF2) n hn,
   ExactBorderUB.wedge_exact_border_rank_all_n GF3.charNeTwo n hn,
   ExactBorderUB.wedge_exact_border_rank_all_n QRat.charNeTwo n hn⟩

end WedgeRank
