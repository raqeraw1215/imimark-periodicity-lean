import Misere.Columns
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Iterate

/-! # The core residues and their halving permutation -/

namespace Misere

/-- The exponent t is one less than the valuation of a. -/
structure Params where
  t : ℕ
  b : ℕ
  odd : b % 2 = 1

namespace Params

variable (P : Params)

def q : ℕ := 2 ^ P.t
def d : ℕ := 2 ^ (P.t + 1)
def a : ℕ := P.d * P.b

theorem q_pos : 0 < P.q := Nat.two_pow_pos _
theorem d_pos : 0 < P.d := Nat.two_pow_pos _
theorem b_pos : 0 < P.b := by have := P.odd; omega
theorem a_pos : 0 < P.a := Nat.mul_pos P.d_pos P.b_pos
theorem d_eq : P.d = P.q * 2 := pow_succ _ _
theorem val_a : Val (P.t + 1) P.a := ⟨P.b, P.odd, rfl⟩
theorem even_a : P.a % 2 = 0 := P.val_a.even
theorem d_dvd_a : P.d ∣ P.a := dvd_mul_right _ _

/-- Divide out powers of two until reaching an odd quotient. -/
private theorem factor {n : ℕ} (hn : 0 < n) : ∃ t, Val t n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases ho : n % 2 = 1
    · exact ⟨0, n, ho, by simp⟩
    obtain ⟨t, m, hm, eq⟩ := ih (n / 2) (by omega) (by omega)
    refine ⟨t + 1, m, hm, ?_⟩
    rw [pow_succ, Nat.mul_right_comm, ← eq]
    omega

theorem of_even {a : ℕ} (ha : 0 < a) (he : Even a) : ∃ P : Params, P.a = a := by
  have he' := Nat.even_iff.mp he
  obtain ⟨t, b, hb, h⟩ := factor (n := a / 2) (by omega)
  refine ⟨⟨t, b, hb⟩, ?_⟩
  change 2 ^ (t + 1) * b = a
  rw [pow_succ, Nat.mul_right_comm, ← h]
  omega

theorem residue_lt (u : Fin P.b) : P.d * u.val < P.a :=
  (Nat.mul_lt_mul_left P.d_pos).mpr u.isLt

/-- Every residue is in a lower layer or is a multiple of d. -/
theorem classify {r : ℕ} (hr : r < P.a) :
    (∃ t, t ≤ P.t ∧ Val t r) ∨ (∃ u : Fin P.b, r = P.d * u.val) := by
  by_cases h : P.d ∣ r
  · obtain ⟨m, rfl⟩ := h
    exact Or.inr ⟨⟨m, (Nat.mul_lt_mul_left P.d_pos).mp hr⟩, rfl⟩
  · have hr' : 0 < r := Nat.pos_of_ne_zero fun e => h (e ▸ dvd_zero _)
    obtain ⟨t, v⟩ := factor hr'
    refine Or.inl ⟨t, ?_, v⟩
    by_contra ht
    exact h (dvd_trans (pow_dvd_pow 2 (by omega : P.t + 1 ≤ t)) ((val_iff t r).mp v).1)

/-- On the odd modulus, T inverts doubling. -/
def T : Equiv.Perm (Fin P.b) where
  toFun u := ⟨if u.val % 2 = 0 then u.val / 2 else (u.val + P.b) / 2, by
    have := u.isLt
    split <;> omega⟩
  invFun v := ⟨if 2 * v.val < P.b then 2 * v.val else 2 * v.val - P.b, by
    have := v.isLt
    split <;> omega⟩
  left_inv u := by
    apply Fin.ext
    have := u.isLt
    have := P.odd
    dsimp
    split_ifs <;> omega
  right_inv u := by
    apply Fin.ext
    have := u.isLt
    have := P.odd
    dsimp
    split_ifs <;> omega

theorem T_val (u : Fin P.b) :
    (P.T u).val = if u.val % 2 = 0 then u.val / 2 else (u.val + P.b) / 2 := rfl

theorem T_double (u : Fin P.b) : 2 * (P.T u).val % P.b = u.val := by
  have := u.isLt
  have := P.odd
  rw [T_val]
  split
  · rw [show 2 * (u.val / 2) = u.val by omega, Nat.mod_eq_of_lt u.isLt]
  · rw [show 2 * ((u.val + P.b) / 2) = u.val + P.b by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt u.isLt]

theorem T_pos {u : Fin P.b} (hu : 0 < u.val) : 0 < (P.T u).val := by
  have := P.b_pos
  rw [T_val]
  split <;> omega

theorem T_zero {u : Fin P.b} (hu : u.val = 0) : P.T u = u := by
  apply Fin.ext
  simp [T_val, hu]

/-- Row k of the core column indexed by u. -/
def Y (u : Fin P.b) (k : ℕ) : Prop := X P.a (P.d * u.val) k

theorem Y_separated (u : Fin P.b) (k : ℕ) : ¬ (P.Y u k ∧ P.Y u (k + 1)) :=
  separated P.even_a (P.residue_lt u) k

def numerator (u : Fin P.b) (k : ℕ) := if k % 2 = 0 then u.val else u.val + P.b

theorem half_eq (u : Fin P.b) (k : ℕ) :
    halfRes P.a (P.d * u.val) k = P.q * P.numerator u k := by
  unfold halfRes numerator a
  rw [P.d_eq]
  split
  · rw [Nat.mul_right_comm]
    omega
  · rw [Nat.mul_right_comm P.q 2 P.b, Nat.mul_right_comm P.q 2 u.val, Nat.mul_add]
    omega

theorem numerator_even (u : Fin P.b) (k : ℕ) :
    P.numerator u k % 2 = 0 ↔ k % 2 = u.val % 2 := by
  have := P.odd
  unfold numerator
  split <;> omega

theorem half_same (u : Fin P.b) {k : ℕ} (h : k % 2 = u.val % 2) :
    halfRes P.a (P.d * u.val) k = P.d * (P.T u).val := by
  rw [P.half_eq, P.d_eq, Nat.mul_assoc, P.T_val]
  have := P.odd
  apply congrArg (P.q * ·)
  unfold numerator
  split_ifs <;> omega

theorem half_other (u : Fin P.b) {k : ℕ} (h : k % 2 ≠ u.val % 2) :
    Val P.t (halfRes P.a (P.d * u.val) k) := by
  exact ⟨P.numerator u k, Nat.mod_two_not_eq_zero.mp (mt (P.numerator_even u k).mp h),
    P.half_eq u k⟩

theorem half_core_iff (u : Fin P.b) (k : ℕ) :
    P.d ∣ halfRes P.a (P.d * u.val) k ↔ k % 2 = u.val % 2 := by
  constructor
  · intro hd
    by_contra h
    exact ((val_iff _ _).mp (P.half_other u h)).2 hd
  · intro h
    rw [P.half_same u h]
    exact dvd_mul_right _ _

/-- No assumption on the eventual behavior of the other core column occurs here. -/
theorem half_loss (u : Fin P.b) (k : ℕ) :
    X P.a (halfRes P.a (P.d * u.val) k) (k / 2) ↔
    (if k % 2 = u.val % 2 then P.Y (P.T u) (k / 2) else Profile P.t (k / 2)) := by
  split
  next h => rw [P.half_same u h]; rfl
  next h =>
    exact lower_column P.d_dvd_a (halfRes_lt (P.residue_lt u) k) (P.half_other u h) _

theorem Y_iff (u : Fin P.b) {k : ℕ} (hk : 2 ≤ k) (h : 3 * P.q ≤ k / 2 + 2) :
    P.Y u k ↔ ¬P.Y u (k - 1) ∧ ¬P.Y u (k - 2) ∧
      ¬(if k % 2 = u.val % 2 then P.Y (P.T u) (k / 2) else k / 2 % 3 = 1) := by
  have hr : P.d * u.val % 2 = 0 := by
    rw [P.d_eq, Nat.mul_right_comm]; omega
  unfold Y
  rw [even_column_iff P.even_a (P.residue_lt u) hr, P.half_loss]
  simp only [profile_late h, show 0 < k by omega, show 1 ≤ k by omega, hk, true_or,
    true_and, true_implies, Y]

end Params
end Misere
