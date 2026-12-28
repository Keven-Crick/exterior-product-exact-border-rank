/-
Copyright (c) 2026 Keven Crick · SPDX-License-Identifier: Apache-2.0
Pure-Init Lean 4.37.0 foundation: commutative fields, finite sums,
triangular pair bijection `Pair n ≃ Fin (choose2 n)`, and concrete
non-vacuity witnesses `GF2` (`CharEqTwo`) and `QRat` (`CharZero`).
-/
import Init

namespace WedgeRank

/-- Minimal commutative field typeclass over pure `Init` Lean 4.37.0. -/
class Field (F : Type) extends Add F, Sub F, Mul F, Neg F where
  zero : F
  one : F
  inv : F → F
  add_assoc : ∀ a b c : F, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : F, a + b = b + a
  zero_add_raw : ∀ a : F, zero + a = a
  add_neg_cancel_raw : ∀ a : F, a + (-a) = zero
  sub_eq_add_neg : ∀ a b : F, a - b = a + (-b)
  mul_assoc : ∀ a b c : F, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : F, a * b = b * a
  one_mul_raw : ∀ a : F, one * a = a
  left_distrib : ∀ a b c : F, a * (b + c) = a * b + a * c
  one_ne_zero_raw : one ≠ zero
  inv_zero_raw : inv zero = zero
  mul_inv_cancel_raw : ∀ a : F, a ≠ zero → a * inv a = one

instance {F : Type} [Field F] : OfNat F 0 where ofNat := Field.zero
instance {F : Type} [Field F] : OfNat F 1 where ofNat := Field.one

namespace Field

variable {F : Type} [Field F]

theorem zero_add (a : F) : (0 : F) + a = a := zero_add_raw a
theorem add_neg_cancel (a : F) : a + (-a) = 0 := add_neg_cancel_raw a
theorem one_mul (a : F) : (1 : F) * a = a := one_mul_raw a
theorem one_ne_zero : (1 : F) ≠ 0 := one_ne_zero_raw
theorem inv_zero : inv (0 : F) = 0 := inv_zero_raw
theorem mul_inv_cancel (a : F) (ha : a ≠ 0) : a * inv a = 1 := mul_inv_cancel_raw a ha

theorem add_zero (a : F) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem neg_add_cancel (a : F) : (-a) + a = 0 := by
  rw [add_comm, add_neg_cancel]

theorem mul_one (a : F) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : F) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : F} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg ((-a) + ·) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : F} (h : a + c = b + c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem neg_unique {a b : F} (h : a + b = 0) : b = -a := by
  apply add_left_cancel (a := a)
  rw [h, add_neg_cancel]

theorem neg_zero : -(0 : F) = 0 := by
  symm; apply neg_unique; exact zero_add 0

theorem neg_neg (a : F) : -(-a) = a := by
  symm; apply neg_unique; exact neg_add_cancel a

theorem neg_add (a b : F) : -(a + b) = (-a) + (-b) := by
  symm; apply neg_unique
  calc (a + b) + ((-a) + (-b))
      = (a + (-a)) + (b + (-b)) := by
        rw [add_assoc, ← add_assoc b (-a), add_comm b (-a), add_assoc (-a) b, ← add_assoc]
    _ = 0 + 0 := by rw [add_neg_cancel, add_neg_cancel]
    _ = 0 := zero_add 0

theorem zero_mul (a : F) : (0 : F) * a = 0 := by
  apply add_left_cancel (a := (0 : F) * a)
  rw [← right_distrib, zero_add, add_zero]

theorem mul_zero (a : F) : a * (0 : F) = 0 := by
  rw [mul_comm, zero_mul]

theorem neg_mul (a b : F) : (-a) * b = -(a * b) := by
  apply neg_unique
  rw [← right_distrib, add_neg_cancel, zero_mul]

theorem mul_neg (a b : F) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_mul_neg (a b : F) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : F) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

theorem sub_zero (a : F) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem zero_sub (a : F) : (0 : F) - a = -a := by
  rw [sub_eq_add_neg, zero_add]

theorem add_sub_cancel (a b : F) : (a + b) - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

theorem sub_add_cancel (a b : F) : (a - b) + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

theorem eq_of_sub_eq_zero {a b : F} (h : a - b = 0) : a = b := by
  have h1 : (a - b) + b = 0 + b := congrArg (· + b) h
  rw [sub_add_cancel, zero_add] at h1
  exact h1

theorem sub_eq_zero_of_eq {a b : F} (h : a = b) : a - b = 0 := by
  rw [h, sub_self]

theorem mul_sub (a b c : F) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : F) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem neg_sub (a b : F) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]

theorem inv_mul_cancel {a : F} (ha : a ≠ 0) : inv a * a = 1 := by
  rw [mul_comm]; exact mul_inv_cancel a ha

theorem mul_eq_zero {a b : F} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 : inv a * (a * b) = inv a * 0 := congrArg (inv a * ·) h
    rw [← mul_assoc, inv_mul_cancel ha, one_mul, mul_zero] at h1
    exact h1

theorem mul_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases mul_eq_zero h with rfl | rfl
  · exact ha rfl
  · exact hb rfl

theorem mul_left_cancel {a b c : F} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 : inv a * (a * b) = inv a * (a * c) := congrArg (inv a * ·) h
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel ha, one_mul, one_mul] at h1
  exact h1

theorem mul_right_cancel {a b c : F} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  rw [mul_comm a c, mul_comm b c] at h
  exact mul_left_cancel hc h

theorem inv_ne_zero {a : F} (ha : a ≠ 0) : inv a ≠ 0 := by
  intro h
  have h1 := mul_inv_cancel a ha
  rw [h, mul_zero] at h1
  exact one_ne_zero h1.symm

theorem neg_eq_zero_iff {a : F} : -a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h1 := congrArg (- ·) h
    rw [neg_neg, neg_zero] at h1
    exact h1
  · intro h; rw [h, neg_zero]

/-- Canonical homomorphism `ℕ → F`. -/
def ofNat : Nat → F
  | 0 => 0
  | n + 1 => ofNat n + 1

/-- Canonical homomorphism `ℤ → F`. -/
def ofInt : Int → F
  | Int.ofNat n => ofNat n
  | Int.negSucc n => -(ofNat (n + 1))

theorem ofNat_zero : ofNat (F := F) 0 = 0 := rfl
theorem ofNat_one : ofNat (F := F) 1 = 1 := zero_add 1
theorem ofNat_two : ofNat (F := F) 2 = 1 + 1 := by simp only [ofNat, zero_add]

theorem ofNat_add (m n : Nat) : ofNat (F := F) (m + n) = ofNat m + ofNat n := by
  induction n with
  | zero => rw [Nat.add_zero, ofNat_zero, add_zero]
  | succ n ih => rw [Nat.add_succ, ofNat, ofNat, ih, add_assoc]

theorem ofNat_mul (m n : Nat) : ofNat (F := F) (m * n) = ofNat m * ofNat n := by
  induction n with
  | zero => rw [Nat.mul_zero, ofNat_zero, mul_zero]
  | succ n ih => rw [Nat.mul_succ, ofNat_add, ofNat, ih, left_distrib, mul_one]

theorem ofInt_ofNat (n : Nat) : ofInt (F := F) (Int.ofNat n) = ofNat n := rfl
theorem ofInt_zero : ofInt (F := F) 0 = 0 := rfl
theorem ofInt_one : ofInt (F := F) 1 = 1 := ofNat_one
theorem ofInt_two : ofInt (F := F) 2 = 1 + 1 := ofNat_two

theorem ofInt_neg (z : Int) : ofInt (F := F) (-z) = -ofInt z := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact neg_zero.symm
    | succ n => rfl
  | negSucc n =>
    change ofNat (n + 1) = -(-(ofNat (n + 1)))
    exact (neg_neg _).symm

private theorem ofNat_sub_aux (m n : Nat) :
    ofInt (F := F) ((m : Int) - (n : Int)) = ofNat m - ofNat n := by
  by_cases h : n ≤ m
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : ((n + k : Nat) : Int) - (n : Int) = (k : Int) := by omega
    rw [h1]
    change ofNat k = ofNat (n + k) - ofNat n
    rw [ofNat_add, add_comm (ofNat n), add_sub_cancel]
  · have hlt : m < n := Nat.lt_of_not_le h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    have h1 : (m : Int) - (n : Int) = Int.negSucc k := by omega
    have h2 : n = m + (k + 1) := by omega
    rw [h1, ofInt, h2]
    rw [ofNat_add m (k + 1), sub_eq_add_neg, neg_add, ← add_assoc, add_neg_cancel, zero_add]

theorem ofInt_add (a b : Int) : ofInt (F := F) (a + b) = ofInt a + ofInt b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNat_add m n
    | negSucc n =>
      have h : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        change (m : Int) + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int); omega
      rw [h, ofNat_sub_aux, sub_eq_add_neg]; rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        change Int.negSucc m + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int); omega
      rw [h, ofNat_sub_aux, sub_eq_add_neg, add_comm]; rfl
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [h, ofInt, ofInt, ofInt]
      have h2 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [h2, ofNat_add, neg_add]

theorem ofInt_sub (a b : Int) : ofInt (F := F) (a - b) = ofInt a - ofInt b := by
  rw [Int.sub_eq_add_neg, ofInt_add, ofInt_neg, sub_eq_add_neg]

theorem ofInt_mul (a b : Int) : ofInt (F := F) (a * b) = ofInt a * ofInt b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNat_mul m n
    | negSucc n =>
      have h : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        change Int.ofNat m * (-(Int.ofNat (n + 1))) = _
        rw [Int.mul_neg]; rfl
      rw [h, ofInt_neg, ofInt_ofNat, ofNat_mul, ofInt_ofNat, ofInt, mul_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        change (-(Int.ofNat (m + 1))) * Int.ofNat n = _
        rw [Int.neg_mul]; rfl
      rw [h, ofInt_neg, ofInt_ofNat, ofNat_mul]
      change -(ofNat (m + 1) * ofNat n) = -(ofNat (m + 1)) * ofNat n
      rw [neg_mul]
    | negSucc n =>
      have h : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        change (-(Int.ofNat (m + 1))) * (-(Int.ofNat (n + 1))) = _
        rw [Int.neg_mul_neg]; rfl
      rw [h, ofInt_ofNat, ofNat_mul, ofInt, ofInt, neg_mul_neg]

/-- Characteristic predicates over any `Field F`. -/
def CharNeTwo (F : Type) [Field F] : Prop := ofNat (F := F) 2 ≠ 0
def CharEqTwo (F : Type) [Field F] : Prop := ofNat (F := F) 2 = 0
def CharZero (F : Type) [Field F] : Prop := ∀ n : Nat, 1 ≤ n → ofNat (F := F) n ≠ 0
def CharGt (F : Type) [Field F] (M : Nat) : Prop := ∀ n : Nat, 1 ≤ n → n ≤ M → ofNat (F := F) n ≠ 0

theorem charGt_of_charZero (h : CharZero F) (M : Nat) : CharGt F M :=
  fun n h1 _ => h n h1

theorem charNeTwo_of_charZero (h : CharZero F) : CharNeTwo F :=
  h 2 (by omega)

theorem charNeTwo_of_charGt {M : Nat} (hM : 2 ≤ M) (h : CharGt F M) : CharNeTwo F :=
  h 2 (by omega) hM

theorem add_self_eq_zero_of_charEqTwo (h2 : CharEqTwo F) (a : F) : a + a = 0 := by
  have h : (1 + 1 : F) = 0 := by rw [← ofNat_two]; exact h2
  calc a + a = 1 * a + 1 * a := by rw [one_mul]
    _ = (1 + 1) * a := (right_distrib 1 1 a).symm
    _ = 0 * a := by rw [h]
    _ = 0 := zero_mul a

theorem neg_eq_self_of_charEqTwo (h2 : CharEqTwo F) (a : F) : -a = a := by
  symm; exact neg_unique (add_self_eq_zero_of_charEqTwo h2 a)

theorem sub_eq_add_of_charEqTwo (h2 : CharEqTwo F) (a b : F) : a - b = a + b := by
  rw [sub_eq_add_neg, neg_eq_self_of_charEqTwo h2]

theorem two_mul_eq_add (a : F) : ofNat 2 * a = a + a := by
  rw [ofNat_two, right_distrib, one_mul]

end Field

/-! ## Finite sums over `Fin n` -/

/-- Recursive finite sum `∑_{i : Fin n} f i` in any `Field F`. -/
def finSum {F : Type} [Field F] : (n : Nat) → (Fin n → F) → F
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Integer finite sum for `ofInt` transport. -/
def finSumInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSumInt n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

section FinSum
variable {F : Type} [Field F]

@[simp] theorem finSum_zero (f : Fin 0 → F) : finSum 0 f = 0 := rfl

theorem finSum_succ (n : Nat) (f : Fin (n + 1) → F) :
    finSum (n + 1) f = finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩ := rfl

theorem finSum_congr {n : Nat} {f g : Fin n → F} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum_succ]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem finSum_const_zero (n : Nat) : finSum n (fun _ : Fin n => (0 : F)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSum_succ, ih, Field.zero_add]

theorem finSum_add (n : Nat) (f g : Fin n → F) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => exact (Field.zero_add (0 : F)).symm
  | succ n ih =>
    simp only [finSum_succ, ih]
    rw [Field.add_assoc, Field.add_assoc]
    apply congrArg (finSum n (fun i => f i.castSucc) + ·)
    rw [← Field.add_assoc, Field.add_comm (finSum n (fun i => g i.castSucc)), Field.add_assoc]

theorem finSum_neg (n : Nat) (f : Fin n → F) :
    finSum n (fun i => -f i) = -finSum n f := by
  induction n with
  | zero => exact Field.neg_zero.symm
  | succ n ih => simp only [finSum_succ, ih, Field.neg_add]

theorem finSum_sub (n : Nat) (f g : Fin n → F) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  have h1 : (fun i => f i - g i) = (fun i => f i + (-g i)) := by
    funext i; exact Field.sub_eq_add_neg (f i) (g i)
  rw [h1, finSum_add, finSum_neg, ← Field.sub_eq_add_neg]

theorem finSum_mul_left (n : Nat) (c : F) (f : Fin n → F) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => exact (Field.mul_zero c).symm
  | succ n ih => simp only [finSum_succ, ih, Field.left_distrib]

theorem finSum_mul_right (n : Nat) (f : Fin n → F) (c : F) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => exact (Field.zero_mul c).symm
  | succ n ih => simp only [finSum_succ, ih, Field.right_distrib]

theorem finSum_swap (m n : Nat) (f : Fin m → Fin n → F) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => exact (finSum_const_zero n).symm
  | succ m ih => simp only [finSum_succ, ih, ← finSum_add]

theorem finSum_ite_eq (n : Nat) (j : Fin n) (v : Fin n → F) :
    finSum n (fun i => if i = j then v i else 0) = v j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [finSum_succ]
    by_cases hj : j.val = n
    · have hj_eq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hj
      subst hj_eq
      have h0 : finSum n (fun i : Fin n => if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then v i.castSucc else 0) = 0 := by
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_const_zero n
        · intro i
          have hne : i.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := by
            intro h; have := congrArg Fin.val h; exact Nat.ne_of_lt i.isLt this
          exact ite_eq_right (fun hc => absurd hc hne)
      rw [h0, Field.zero_add]; simp
    · have hlt : j.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hj
      let j' : Fin n := ⟨j.val, hlt⟩
      have hj_eq : j = j'.castSucc := Fin.ext rfl
      have hne_last : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ j := by
        intro h; exact hj (congrArg Fin.val h).symm
      rw [ite_eq_right (fun hc => absurd hc hne_last), Field.add_zero]
      have hcongr : finSum n (fun i : Fin n => if i.castSucc = j then v i.castSucc else 0) =
                    finSum n (fun i : Fin n => if i = j' then v i.castSucc else 0) := by
        apply finSum_congr; intro i
        have hiff : i.castSucc = j ↔ i = j' := by
          constructor
          · intro h; exact Fin.ext (show i.val = j.val from congrArg Fin.val h)
          · intro h; rw [h]; exact hj_eq.symm
        exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
      rw [hcongr, ih j' (fun i => v i.castSucc), ← hj_eq]

theorem finSum_ite_eq' (n : Nat) (j : Fin n) (v : Fin n → F) :
    finSum n (fun i => if j = i then v i else 0) = v j := by
  rw [finSum_congr (g := fun i => if i = j then v i else 0)]
  · exact finSum_ite_eq n j v
  · intro i
    by_cases h : j = i
    · simp [h]
    · simp [h, Ne.symm h]

theorem finSum_succ_first (n : Nat) (f : Fin (n + 1) → F) :
    finSum (n + 1) f = f ⟨0, Nat.zero_lt_succ n⟩ + finSum n (fun i => f i.succ) := by
  induction n with
  | zero =>
    rw [finSum_succ, finSum_zero, finSum_zero, Field.zero_add, Field.add_zero]
  | succ n ih =>
    rw [finSum_succ, ih (fun i => f i.castSucc), finSum_succ, Field.add_assoc]
    rfl

theorem finSum_ofInt (n : Nat) (f : Fin n → Int) :
    Field.ofInt (F := F) (finSumInt n f) = finSum n (fun i => Field.ofInt (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSumInt, finSum_succ, Field.ofInt_add, ih]

theorem finSum_add_split (m n : Nat) (f : Fin (m + n) → F) :
    finSum (m + n) f =
      finSum m (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩) +
      finSum n (fun j => f ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩) := by
  induction n with
  | zero =>
    rw [finSum_zero, Field.add_zero]
    apply finSum_congr; intro i; rfl
  | succ n ih =>
    have hstep : finSum (m + (n + 1)) f =
        finSum (m + n) (fun k => f k.castSucc) + f ⟨m + n, Nat.lt_succ_self (m + n)⟩ := rfl
    rw [hstep, ih (fun k => f k.castSucc), finSum_succ, Field.add_assoc]
    congr 1

/-- Reindex a `finSum` along an explicit bijection `e : Fin n → Fin n` with inverse `eInv`. -/
theorem finSum_bij {n : Nat} (e eInv : Fin n → Fin n)
    (hl : ∀ i, eInv (e i) = i) (hr : ∀ j, e (eInv j) = j) (f : Fin n → F) :
    finSum n (fun i => f (e i)) = finSum n f := by
  have h1 : finSum n (fun i => f (e i)) =
            finSum n (fun i => finSum n (fun j => if j = e i then f j else 0)) := by
    apply finSum_congr; intro i
    exact (finSum_ite_eq n (e i) f).symm
  rw [h1, finSum_swap]
  apply finSum_congr; intro j
  have h2 : finSum n (fun i => if j = e i then f j else 0) =
            finSum n (fun i => if i = eInv j then f j else 0) := by
    apply finSum_congr; intro i
    have hiff : j = e i ↔ i = eInv j := by
      constructor
      · intro h; rw [h, hl]
      · intro h; rw [h, hr]
    exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
  rw [h2, finSum_ite_eq]

/-- Swap two indices `p, q : Fin n` (an involution). -/
def swapIdx {n : Nat} (p q i : Fin n) : Fin n :=
  if i = p then q else if i = q then p else i

theorem swapIdx_invol {n : Nat} (p q i : Fin n) : swapIdx p q (swapIdx p q i) = i := by
  unfold swapIdx
  by_cases h1 : i = p
  · subst h1
    by_cases h2 : q = i
    · subst h2; simp
    · simp [h2]
  · by_cases h2 : i = q
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem finSum_swapIdx {n : Nat} (p q : Fin n) (f : Fin n → F) :
    finSum n (fun i => f (swapIdx p q i)) = finSum n f :=
  finSum_bij (swapIdx p q) (swapIdx p q) (swapIdx_invol p q) (swapIdx_invol p q) f

/-- Injection skipping a single index `p : Fin (n + 1)`. -/
def removeIdx {n : Nat} (p : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.val < p.val then ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem removeIdx_ne {n : Nat} (p : Fin (n + 1)) (i : Fin n) : removeIdx p i ≠ p := by
  unfold removeIdx
  by_cases h : i.val < p.val
  · simp only [h, ↓reduceIte]
    intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
  · simp only [h, ↓reduceIte]
    intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega

theorem finSum_split_idx {n : Nat} (p : Fin (n + 1)) (f : Fin (n + 1) → F) :
    finSum (n + 1) f = f p + finSum n (fun i => f (removeIdx p i)) := by
  induction n with
  | zero =>
    have hp : p = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    subst hp
    rw [finSum_succ, finSum_zero, finSum_zero, Field.zero_add, Field.add_zero]
  | succ n ih =>
    by_cases hp : p.val = n + 1
    · have hpeq : p = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := Fin.ext hp
      subst hpeq
      rw [finSum_succ, Field.add_comm]
      apply congrArg (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ + ·)
      apply finSum_congr; intro i
      unfold removeIdx
      simp only [i.isLt, ↓reduceIte]
      rfl
    · have hlt : p.val < n + 1 := by have := p.isLt; omega
      let p' : Fin (n + 1) := ⟨p.val, hlt⟩
      rw [finSum_succ, ih p' (fun i => f i.castSucc), finSum_succ, Field.add_assoc]
      have hp_eq : p'.castSucc = p := Fin.ext rfl
      rw [hp_eq]
      apply congrArg (f p + ·)
      congr 1
      · apply finSum_congr; intro i
        unfold removeIdx
        by_cases hi : i.val < p.val
        · simp only [Fin.val_castSucc, hi, ↓reduceIte, p']
          rfl
        · simp only [Fin.val_castSucc, hi, ↓reduceIte, p']
          rfl
      · unfold removeIdx
        have hge : ¬ (n < p.val) := by omega
        simp only [hge, ↓reduceIte]

end FinSum

/-! ## Triangular bijection `Pair n ≃ Fin (choose2 n)` -/

/-- `choose2 n = n(n-1)/2`. -/
def choose2 (n : Nat) : Nat := n * (n - 1) / 2

theorem choose2_zero : choose2 0 = 0 := rfl
theorem choose2_one : choose2 1 = 0 := rfl
theorem choose2_two : choose2 2 = 1 := rfl

theorem choose2_succ (n : Nat) : choose2 (n + 1) = choose2 n + n := by
  unfold choose2
  cases n with
  | zero => rfl
  | succ n =>
    have h1 : (n + 1 + 1) * (n + 1) = (n + 1) * n + 2 * (n + 1) := by
      have : (n + 1 + 1) * (n + 1) = (n + 1) * (n + 2) := Nat.mul_comm _ _
      rw [this, Nat.mul_add, Nat.mul_comm (n + 1) 2]
    have h2 : n + 1 + 1 - 1 = n + 1 := by omega
    have h3 : n + 1 - 1 = n := by omega
    rw [h2, h3, h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

theorem choose2_mono {a b : Nat} (h : a ≤ b) : choose2 a ≤ choose2 b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [choose2_succ]; omega

theorem two_mul_choose2 (n : Nat) : 2 * choose2 n = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [choose2_succ, Nat.mul_add, ih]
    cases n with
    | zero => rfl
    | succ n =>
      have h1 : n + 1 + 1 - 1 = n + 1 := by omega
      have h2 : n + 1 - 1 = n := by omega
      rw [h1, h2]
      have : (n + 1 + 1) * (n + 1) = (n + 1) * n + 2 * (n + 1) := by
        have hm : (n + 1 + 1) * (n + 1) = (n + 1) * (n + 2) := Nat.mul_comm _ _
        rw [hm, Nat.mul_add, Nat.mul_comm (n + 1) 2]
      omega

/-- Strictly ordered pair `(i, j)` with `0 ≤ i < j < n`. -/
structure Pair (n : Nat) where
  i : Fin n
  j : Fin n
  hij : i.val < j.val
deriving DecidableEq

theorem Pair.ext_val {n : Nat} {p q : Pair n} (hi : p.i = q.i) (hj : p.j = q.j) : p = q := by
  cases p; cases q; cases hi; cases hj; rfl

/-- Triangular index `pairToFin (i, j) = choose2 j + i < choose2 n`. -/
def pairToFin {n : Nat} (p : Pair n) : Fin (choose2 n) :=
  ⟨choose2 p.j.val + p.i.val, by
    have h1 : choose2 p.j.val + p.i.val < choose2 p.j.val + p.j.val := Nat.add_lt_add_left p.hij _
    have h2 : choose2 p.j.val + p.j.val = choose2 (p.j.val + 1) := (choose2_succ p.j.val).symm
    have h3 : choose2 (p.j.val + 1) ≤ choose2 n := choose2_mono p.j.isLt
    omega⟩

/-- Inverse `finToPair : Fin (choose2 n) → Pair n` by recursion on `n`. -/
def finToPair : (n : Nat) → Fin (choose2 n) → Pair n
  | 0, k => absurd k.isLt (Nat.not_lt_zero k.val)
  | n + 1, k =>
    if h : k.val < choose2 n then
      let p := finToPair n ⟨k.val, h⟩
      ⟨p.i.castSucc, p.j.castSucc, p.hij⟩
    else
      ⟨⟨k.val - choose2 n, by
          have hk : k.val < choose2 n + n := by
            have h1 := k.isLt; have h2 := choose2_succ n; omega
          omega⟩,
       ⟨n, Nat.lt_succ_self n⟩,
       by
          have hk : k.val < choose2 n + n := by
            have h1 := k.isLt; have h2 := choose2_succ n; omega
          dsimp; omega⟩

theorem finToPair_pairToFin : ∀ (n : Nat) (p : Pair n), finToPair n (pairToFin p) = p
  | 0, p => Fin.elim0 p.i
  | n + 1, p => by
    unfold finToPair pairToFin
    by_cases hj : p.j.val < n
    · have hlt : choose2 p.j.val + p.i.val < choose2 n := by
        have h1 : choose2 p.j.val + p.i.val < choose2 (p.j.val + 1) := by
          rw [choose2_succ]; exact Nat.add_lt_add_left p.hij _
        have h2 : choose2 (p.j.val + 1) ≤ choose2 n := choose2_mono hj
        omega
      simp only [hlt, ↓reduceDIte]
      let p' : Pair n := ⟨⟨p.i.val, Nat.lt_trans p.hij hj⟩, ⟨p.j.val, hj⟩, p.hij⟩
      have ih := finToPair_pairToFin n p'
      have harg : (⟨choose2 p.j.val + p.i.val, hlt⟩ : Fin (choose2 n)) = pairToFin p' := rfl
      rw [harg, ih]
      exact Pair.ext_val (Fin.ext rfl) (Fin.ext rfl)
    · have hjeq : p.j.val = n := by have := p.j.isLt; omega
      have hge : ¬ (choose2 p.j.val + p.i.val < choose2 n) := by rw [hjeq]; omega
      simp only [hge, ↓reduceDIte]
      apply Pair.ext_val
      · apply Fin.ext; simp [hjeq]
      · apply Fin.ext; simp [hjeq]

theorem pairToFin_finToPair : ∀ (n : Nat) (k : Fin (choose2 n)), pairToFin (finToPair n k) = k
  | 0, k => absurd k.isLt (Nat.not_lt_zero k.val)
  | n + 1, k => by
    unfold finToPair
    by_cases h : k.val < choose2 n
    · simp only [h, ↓reduceDIte]
      have ih := pairToFin_finToPair n ⟨k.val, h⟩
      apply Fin.ext
      exact show choose2 (finToPair n ⟨k.val, h⟩).j.val + (finToPair n ⟨k.val, h⟩).i.val = k.val
        from congrArg Fin.val ih
    · simp only [h, ↓reduceDIte]
      apply Fin.ext
      simp only [pairToFin]
      omega

/-- Sum over all `p : Pair n`. -/
def pairSum {F : Type} [Field F] (n : Nat) (f : Pair n → F) : F :=
  finSum (choose2 n) (fun k => f (finToPair n k))

theorem pairSum_ite_eq {F : Type} [Field F] (n : Nat) (q : Pair n) (f : Pair n → F) :
    pairSum n (fun p => if p = q then f p else 0) = f q := by
  unfold pairSum
  have hcongr : finSum (choose2 n) (fun k => if finToPair n k = q then f (finToPair n k) else 0) =
                finSum (choose2 n) (fun k => if k = pairToFin q then f (finToPair n k) else 0) := by
    apply finSum_congr; intro k
    have hiff : finToPair n k = q ↔ k = pairToFin q := by
      constructor
      · intro h; rw [← h, pairToFin_finToPair]
      · intro h; rw [h, finToPair_pairToFin]
    exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
  rw [hcongr, finSum_ite_eq, finToPair_pairToFin]

/-! ## Concrete Field Witnesses (Anti-Vacuity) -/

/-- The finite field `GF(2)` (characteristic 2 witness). -/
abbrev GF2 := Bool

instance : Field GF2 where
  zero := false
  one := true
  add := xor
  sub := xor
  neg := id
  mul := and
  inv := id
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  zero_add_raw := by intro a; cases a <;> rfl
  add_neg_cancel_raw := by intro a; cases a <;> rfl
  sub_eq_add_neg := by intro a b; cases a <;> cases b <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  one_mul_raw := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_ne_zero_raw := fun h => Bool.noConfusion h
  inv_zero_raw := rfl
  mul_inv_cancel_raw := by intro a ha; cases a; exact absurd rfl ha; rfl

theorem gf2_charEqTwo : Field.CharEqTwo GF2 := rfl

/-- Rational numbers `ℚ` as a quotient of `(num : Int, den : Nat, 0 < den)`. -/
structure RawRat where
  num : Int
  den : Nat
  pos : 0 < den

def rawRatRel (a b : RawRat) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)

theorem rawRatRel_refl (a : RawRat) : rawRatRel a a := rfl
theorem rawRatRel_symm {a b : RawRat} (h : rawRatRel a b) : rawRatRel b a := h.symm
theorem rawRatRel_trans {a b c : RawRat} (hab : rawRatRel a b) (hbc : rawRatRel b c) :
    rawRatRel a c := by
  unfold rawRatRel at *
  have hb : (b.den : Int) ≠ 0 := by have := b.pos; omega
  have h1 : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * c.den) * b.den = (a.num * b.den) * c.den := by ac_rfl
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by ac_rfl
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = (c.num * a.den) * b.den := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb h1

def rawRatSetoid : Setoid RawRat where
  r := rawRatRel
  iseqv := ⟨rawRatRel_refl, rawRatRel_symm, rawRatRel_trans⟩

/-- Concrete field of rational numbers `QRat` (characteristic 0 witness). -/
def QRat : Type := Quotient rawRatSetoid

namespace QRat

def mk (n : Int) (d : Nat) (h : 0 < d) : QRat := Quotient.mk rawRatSetoid ⟨n, d, h⟩
def zeroQ : QRat := mk 0 1 (by omega)
def oneQ : QRat := mk 1 1 (by omega)

def rawAdd (a b : RawRat) : RawRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.pos b.pos⟩

def rawNeg (a : RawRat) : RawRat := ⟨-a.num, a.den, a.pos⟩

def rawMul (a b : RawRat) : RawRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.pos b.pos⟩

def rawInv (a : RawRat) : RawRat :=
  if h : a.num = 0 then ⟨0, 1, by omega⟩
  else if 0 < a.num then ⟨(a.den : Int), a.num.natAbs, by omega⟩
  else ⟨-(a.den : Int), a.num.natAbs, by omega⟩

theorem rawAdd_resp {a a' b b' : RawRat} (ha : rawRatRel a a') (hb : rawRatRel b b') :
    rawRatRel (rawAdd a b) (rawAdd a' b') := by
  unfold rawRatRel rawAdd at *
  simp only [Int.natCast_mul]
  calc (a.num * b.den + b.num * a.den) * (a'.den * b'.den)
      = (a.num * a'.den) * (b.den * b'.den) + (b.num * b'.den) * (a.den * a'.den) := by
        rw [Int.add_mul]; congr 1 <;> ac_rfl
    _ = (a'.num * a.den) * (b.den * b'.den) + (b'.num * b.den) * (a.den * a'.den) := by rw [ha, hb]
    _ = (a'.num * b'.den + b'.num * a'.den) * (a.den * b.den) := by
        rw [Int.add_mul]; congr 1 <;> ac_rfl

theorem rawNeg_resp {a a' : RawRat} (ha : rawRatRel a a') :
    rawRatRel (rawNeg a) (rawNeg a') := by
  unfold rawRatRel rawNeg at *
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem rawMul_resp {a a' b b' : RawRat} (ha : rawRatRel a a') (hb : rawRatRel b b') :
    rawRatRel (rawMul a b) (rawMul a' b') := by
  unfold rawRatRel rawMul at *
  simp only [Int.natCast_mul]
  calc (a.num * b.num) * (a'.den * b'.den)
      = (a.num * a'.den) * (b.num * b'.den) := by ac_rfl
    _ = (a'.num * a.den) * (b'.num * b.den) := by rw [ha, hb]
    _ = (a'.num * b'.num) * (a.den * b.den) := by ac_rfl

theorem rawInv_spec (a : RawRat) (h : a.num ≠ 0) :
    (rawInv a).num * a.num = (a.den : Int) * ((rawInv a).den : Int) := by
  unfold rawInv
  simp only [h, ↓reduceDIte]
  by_cases hpos : 0 < a.num
  · simp only [hpos, ↓reduceIte]
    have : (a.num.natAbs : Int) = a.num := by omega
    rw [this]
  · simp only [hpos, ↓reduceIte]
    have : (a.num.natAbs : Int) = -a.num := by omega
    rw [this, Int.neg_mul, Int.mul_neg]

theorem rawInv_resp {a a' : RawRat} (ha : rawRatRel a a') :
    rawRatRel (rawInv a) (rawInv a') := by
  by_cases h0 : a.num = 0
  · have h0' : a'.num = 0 := by
      unfold rawRatRel at ha; rw [h0, Int.zero_mul] at ha
      have hpos : (a.den : Int) ≠ 0 := by have := a.pos; omega
      rcases Int.mul_eq_zero.mp ha.symm with h | h
      · exact h
      · exact absurd h hpos
    unfold rawRatRel rawInv
    simp only [h0, h0', ↓reduceDIte]
  · have h0' : a'.num ≠ 0 := by
      intro h; unfold rawRatRel at ha; rw [h, Int.zero_mul] at ha
      have hpos : (a'.den : Int) ≠ 0 := by have := a'.pos; omega
      rcases Int.mul_eq_zero.mp ha with h1 | h1
      · exact h0 h1
      · exact hpos h1
    have h1 := rawInv_spec a h0
    have h2 := rawInv_spec a' h0'
    unfold rawRatRel at *
    have hmul : ((rawInv a).num * (rawInv a').den) * (a.num * a'.num) =
                ((rawInv a').num * (rawInv a).den) * (a.num * a'.num) := by
      calc ((rawInv a).num * (rawInv a').den) * (a.num * a'.num)
          = ((rawInv a).num * a.num) * ((rawInv a').den * a'.num) := by ac_rfl
        _ = (a.den * (rawInv a).den) * ((rawInv a').den * a'.num) := by rw [h1]
        _ = ((a'.num * a.den) * (rawInv a').den) * (rawInv a).den := by ac_rfl
        _ = ((a.num * a'.den) * (rawInv a').den) * (rawInv a).den := by rw [← ha]
        _ = (a.num * (a'.den * (rawInv a').den)) * (rawInv a).den := by ac_rfl
        _ = (a.num * ((rawInv a').num * a'.num)) * (rawInv a).den := by rw [← h2]
        _ = ((rawInv a').num * (rawInv a).den) * (a.num * a'.num) := by ac_rfl
    exact Int.eq_of_mul_eq_mul_right (Int.mul_ne_zero h0 h0') hmul

def addQ : QRat → QRat → QRat :=
  Quotient.lift₂ (fun a b => Quotient.mk rawRatSetoid (rawAdd a b))
    (fun _ _ _ _ ha hb => Quotient.sound (rawAdd_resp ha hb))

def negQ : QRat → QRat :=
  Quotient.lift (fun a => Quotient.mk rawRatSetoid (rawNeg a))
    (fun _ _ ha => Quotient.sound (rawNeg_resp ha))

def mulQ : QRat → QRat → QRat :=
  Quotient.lift₂ (fun a b => Quotient.mk rawRatSetoid (rawMul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (rawMul_resp ha hb))

def invQ : QRat → QRat :=
  Quotient.lift (fun a => Quotient.mk rawRatSetoid (rawInv a))
    (fun _ _ ha => Quotient.sound (rawInv_resp ha))

def subQ (a b : QRat) : QRat := addQ a (negQ b)

instance : Field QRat where
  zero := zeroQ
  one := oneQ
  add := addQ
  sub := subQ
  neg := negQ
  mul := mulQ
  inv := invQ
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound; change rawRatRel _ _; unfold rawRatRel rawAdd; simp only [Int.natCast_mul]
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_assoc]
    congr 1; · ac_rfl
    congr 1 <;> ac_rfl
  add_comm := fun x y => Quotient.inductionOn₂ x y fun a b => by
    apply Quotient.sound; change rawRatRel _ _; unfold rawRatRel rawAdd; simp only [Int.natCast_mul]
    rw [Int.add_comm, Int.mul_comm (b.den : Int) (a.den : Int)]
  zero_add_raw := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound; change rawRatRel _ _; unfold rawRatRel rawAdd; simp
  add_neg_cancel_raw := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound; change rawRatRel _ _; unfold rawRatRel rawAdd rawNeg; dsimp
    rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]
  sub_eq_add_neg := fun _ _ => rfl
  mul_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound; change rawRatRel _ _; unfold rawRatRel rawMul; simp only [Int.natCast_mul]
    ac_rfl
  mul_comm := fun x y => Quotient.inductionOn₂ x y fun a b => by
    apply Quotient.sound; change rawRatRel _ _; unfold rawRatRel rawMul; simp only [Int.natCast_mul]
    ac_rfl
  one_mul_raw := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound; change rawRatRel _ _; unfold rawRatRel rawMul; simp
  left_distrib := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound; change rawRatRel _ _; unfold rawRatRel rawAdd rawMul; simp only [Int.natCast_mul]
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    congr 1 <;> ac_rfl
  one_ne_zero_raw := by
    intro h
    have h1 : rawRatRel ⟨1, 1, by omega⟩ ⟨0, 1, by omega⟩ := Quotient.exact h
    unfold rawRatRel at h1; dsimp at h1; omega
  inv_zero_raw := by
    apply Quotient.sound; change rawRatRel _ _; unfold rawRatRel rawInv; simp
  mul_inv_cancel_raw := fun x => Quotient.inductionOn x fun a ha => by
    have hne : a.num ≠ 0 := by
      intro h
      apply ha
      apply Quotient.sound; change rawRatRel _ _; unfold rawRatRel; dsimp; rw [h]; omega
    apply Quotient.sound; change rawRatRel _ _; unfold rawRatRel rawMul; simp only [Int.natCast_mul]
    have hs := rawInv_spec a hne
    change a.num * (rawInv a).num * 1 = 1 * ((a.den : Int) * ((rawInv a).den : Int))
    rw [Int.mul_one, Int.one_mul, Int.mul_comm a.num, hs]

theorem ofNat_eq (n : Nat) : Field.ofNat (F := QRat) n = mk n 1 (by omega) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change addQ (Field.ofNat n) oneQ = mk (n + 1) 1 (by omega)
    rw [ih]
    apply Quotient.sound; change rawRatRel _ _; unfold rawRatRel rawAdd; dsimp; omega

theorem charZero : Field.CharZero QRat := by
  intro n hn h0
  rw [ofNat_eq] at h0
  have h1 : rawRatRel ⟨n, 1, by omega⟩ ⟨0, 1, by omega⟩ := Quotient.exact h0
  unfold rawRatRel at h1; dsimp at h1; omega

theorem charNeTwo : Field.CharNeTwo QRat := Field.charNeTwo_of_charZero charZero

end QRat

end WedgeRank
