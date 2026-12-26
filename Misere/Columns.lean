import Misere.Game

/-! # Exact lower columns and the exceptional residue zero -/

namespace Misere

/-- Clearing the subtractions in K(t) = 3 * 2^t - 2 preserves the strict early cutoff. -/
def Profile (t k : ℕ) : Prop :=
  (3 * 2 ^ t ≤ k + 2 ∧ k % 3 = 1) ∨
  (k + 4 < 3 * 2 ^ t ∧ k % 3 = if t % 2 = 1 then 0 else 2)

private theorem row_residues (k : ℕ) (hk : 2 ≤ k) :
    (k - 1) % 3 = (k % 6 + 2) % 3 ∧ (k - 2) % 3 = (k % 6 + 1) % 3 ∧
    k % 3 = k % 6 % 3 ∧ k / 2 % 3 = k % 6 / 2 ∧ k % 2 = k % 6 % 2 := by
  refine ⟨?_, ?_, (Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6)).symm,
    (Nat.mod_mul_right_div_self k 2 3).symm, (Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 6)).symm⟩
  · rw [← Nat.mod_add_mod, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6), Nat.mod_add_mod,
      show k + 2 = k - 1 + 3 by omega, Nat.add_mod_right]
  · rw [← Nat.mod_add_mod, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6), Nat.mod_add_mod,
      show k + 1 = k - 2 + 3 by omega, Nat.add_mod_right]

theorem mod_six_cases (k : ℕ) :
    k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega

/-- The six residues of k determine all four phases in the recursive step. -/
private theorem profile_step (t k : ℕ) :
    Profile (t + 1) k ↔
      (1 ≤ k → ¬ Profile (t + 1) (k - 1)) ∧
      (2 ≤ k → ¬ Profile (t + 1) (k - 2)) ∧ ¬ Profile t (k / 2) := by
  have := Nat.two_pow_pos t
  have htwo : t % 2 = 1 → 2 ≤ 2^t := fun h => Nat.le_pow (by omega)
  unfold Profile
  rw [pow_succ]
  by_cases hk : k < 2
  · have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl|rfl <;> rcases Nat.mod_two_eq_zero_or_one t with ht|ht <;>
      simp [ht, Nat.add_mod t 1 2] <;> omega
  obtain ⟨h₁, h₂, h₃, h₄, _⟩ := row_residues k (by omega)
  rw [h₁, h₂, h₃, h₄]
  rcases mod_six_cases k with h|h|h|h|h|h <;> rw [h] <;>
    rcases Nat.mod_two_eq_zero_or_one t with ht|ht <;>
    simp [ht, Nat.add_mod t 1 2] <;> omega

def zeroPhase (t : ℕ) := if t % 2 = 0 then 1 else 2

private theorem zero_step (t k : ℕ) : k % 3 = zeroPhase t ↔
      0 < k ∧ (1 ≤ k → (k - 1) % 3 ≠ zeroPhase t) ∧
      (2 ≤ k → (k - 2) % 3 ≠ zeroPhase t) ∧
      (if k % 2 = 0 then (k / 2) % 3 ≠ zeroPhase t else ¬ Profile t (k / 2)) := by
  have := Nat.two_pow_pos t
  have htwo : t % 2 = 1 → 2 ≤ 2^t := fun h => Nat.le_pow (by omega)
  unfold zeroPhase Profile
  by_cases hk : k < 2
  · have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl|rfl <;> rcases Nat.mod_two_eq_zero_or_one t with ht|ht <;>
      simp [ht]
    omega
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := row_residues k (by omega)
  rw [h₁, h₂, h₃, h₄, h₅]
  rcases mod_six_cases k with h|h|h|h|h|h <;> rw [h] <;>
    rcases Nat.mod_two_eq_zero_or_one t with ht|ht <;>
    simp [ht] <;> omega

/-- A divisibility-based specification of v₂(r) = t. -/
def Val (t r : ℕ) : Prop := ∃ m, m % 2 = 1 ∧ r = 2 ^ t * m

theorem val_iff (t r : ℕ) :
    Val t r ↔ 2 ^ t ∣ r ∧ ¬ 2 ^ (t + 1) ∣ r := by
  constructor
  · rintro ⟨m, hm, rfl⟩
    refine ⟨dvd_mul_right _ _, ?_⟩
    rintro ⟨x, hx⟩
    rw [pow_succ, Nat.mul_assoc] at hx
    have := Nat.mul_left_cancel (Nat.two_pow_pos t) hx
    omega
  · rintro ⟨⟨m, rfl⟩, hn⟩
    refine ⟨m, ?_, rfl⟩
    by_contra h
    apply hn
    refine ⟨m / 2, ?_⟩
    rw [pow_succ, Nat.mul_assoc, show 2 * (m / 2) = m by omega]

theorem Val.pos {t r : ℕ} (v : Val t r) : 0 < r := by
  obtain ⟨m, hm, rfl⟩ := v
  exact Nat.mul_pos (Nat.two_pow_pos t) (by omega)

theorem Val.even {t r : ℕ} (v : Val (t + 1) r) : r % 2 = 0 := by
  obtain ⟨m, _, rfl⟩ := v
  rw [pow_succ, Nat.mul_right_comm]
  omega

theorem Val.halve {t r : ℕ} (v : Val (t + 1) r) : Val t (r / 2) := by
  obtain ⟨m, hm, rfl⟩ := v
  refine ⟨m, hm, ?_⟩
  rw [pow_succ, Nat.mul_right_comm]
  omega

theorem Val.add {t r a : ℕ} (v : Val t r) (hd : 2 ^ (t + 1) ∣ a) : Val t (a + r) := by
  obtain ⟨m, hm, rfl⟩ := v
  obtain ⟨x, rfl⟩ := hd
  exact ⟨2 * x + m, by omega, by rw [pow_succ]; ring⟩

theorem halfRes_val {a r t : ℕ} (hd : 2 ^ (t + 2) ∣ a)
    (v : Val (t + 1) r) (k : ℕ) : Val t (halfRes a r k) := by
  unfold halfRes
  split
  · exact v.halve
  · exact (v.add hd).halve

/-- If the residue has lower valuation than the step, its entire column is explicit. -/
theorem lower_column {a t r : ℕ} (hd : 2 ^ (t + 1) ∣ a)
    (hr : r < a) (v : Val t r) (k : ℕ) : X a r k ↔ Profile t k := by
  induction t generalizing r k with
  | zero =>
    obtain ⟨m, hm, rfl⟩ := v
    have he : a % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    rw [odd_column he hr (by simpa using hm)]
    simp only [Profile, pow_zero]
    omega
  | succ t ih =>
    have he : a % 2 = 0 := by
      obtain ⟨l,hl⟩ := hd
      rw [hl, pow_succ, Nat.mul_right_comm]
      omega
    have hd' : 2 ^ (t + 1) ∣ a := dvd_trans (pow_dvd_pow _ (by omega)) hd
    have hh (i : ℕ) : X a (halfRes a r i) (i / 2) ↔ Profile t (i / 2) :=
      ih hd' (halfRes_lt hr i) (halfRes_val hd v i) _
    induction k using Nat.strong_induction_on with
    | h k prev =>
      rw [even_column_iff he hr v.even, hh, profile_step]
      have h₁ : (1 ≤ k → ¬ X a r (k - 1)) ↔ (1 ≤ k → ¬ Profile (t + 1) (k - 1)) :=
        forall_congr' fun _ => not_congr (prev _ (by omega))
      have h₂ : (2 ≤ k → ¬ X a r (k - 2)) ↔ (2 ≤ k → ¬ Profile (t + 1) (k - 2)) :=
        forall_congr' fun _ => not_congr (prev _ (by omega))
      simp only [h₁, h₂, v.pos, or_true, true_and]

theorem profile_late {t k : ℕ} (hk : 3 * 2 ^ t ≤ k + 2) : Profile t k ↔ k % 3 = 1 := by
  unfold Profile
  omega

/-- The zero column has the indicated phase at every row, including row zero. -/
theorem zero_column {a t : ℕ} (v : Val (t + 1) a) (k : ℕ) :
    X a 0 k ↔ k % 3 = zeroPhase t := by
  have ha := v.pos
  have hh : Val t (a / 2) := v.halve
  have hd := ((val_iff _ _).mp v).1
  induction k using Nat.strong_induction_on with
  | h k prev =>
    by_cases hk : k = 0
    · subst k
      simp [X, zeroPhase]
      split <;> decide
    have h₁ : (1 ≤ k → ¬ X a 0 (k - 1)) ↔ (1 ≤ k → (k - 1) % 3 ≠ zeroPhase t) :=
      forall_congr' fun _ => not_congr (prev _ (by omega))
    have h₂ : (2 ≤ k → ¬ X a 0 (k - 2)) ↔ (2 ≤ k → (k - 2) % 3 ≠ zeroPhase t) :=
      forall_congr' fun _ => not_congr (prev _ (by omega))
    rw [even_column_iff v.even ha (by decide), h₁, h₂, zero_step]
    by_cases he : k % 2 = 0
    · simp only [halfRes, he, ↓reduceIte, Nat.zero_div, prev (k / 2) (by omega), or_false,
        lt_self_iff_false]
    · simp only [halfRes, he, ↓reduceIte, Nat.add_zero,
        lower_column hd (by omega : a / 2 < a) hh, or_false, lt_self_iff_false]

end Misere
