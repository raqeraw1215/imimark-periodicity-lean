import Misere.Transitions

/-! # The doubled time scale and fixed losing phases -/

namespace Misere.Params

variable (P : Params)

/-- A change of parity along an edge of the halving permutation. -/
def Cross (u : Fin P.b) : Prop := u.val % 2 ≠ (P.T u).val % 2

/-- The competing neighbor entry in the update of A. -/
def rival (u : Fin P.b) (i : ℕ) : Prop :=
  if u.val % 2 = 0 then P.Y (P.T u) (3 * i + 2) else P.Y (P.T u) (3 * i)

theorem transition (u : Fin P.b) {i : ℕ} (hi : P.q ≤ i) :
    P.A u i ↔ P.Y (P.T u) (3 * i + 1) ∨ (P.A u (i - 1) ∧ ¬ P.rival u i) := by
  rcases Nat.mod_two_eq_zero_or_one u.val with hu | hu
  · simpa only [rival, hu, ↓reduceIte] using (P.even_block u hu hi).step
  · simpa [rival, hu] using (P.odd_block u hu hi).step

/-- In the odd update the rival is exactly the complement of the input
when both residues have the same parity. It vanishes at a parity change. -/
private theorem rival_odd (u : Fin P.b) {i : ℕ} (hi : P.q ≤ i) :
    P.rival u (2 * i + 1) ↔ ¬P.Cross u ∧ ¬P.A (P.T u) i := by
  unfold rival Cross
  rw [show 3 * (2 * i + 1) = 6 * i + 3 by omega, Nat.add_assoc]
  rcases Nat.mod_two_eq_zero_or_one (P.T u).val with hv | hv
  · have b := P.even_block _ hv hi
    rcases Nat.mod_two_eq_zero_or_one u.val with hu | hu <;>
      simp [hu, hv, b.three, b.five]
  · have b := P.odd_block _ hv hi
    rcases Nat.mod_two_eq_zero_or_one u.val with hu | hu <;>
      simp [hu, hv, b.three, b.five]

/-- On the next update a rival can only occur in the same circumstances. -/
private theorem rival_even (u : Fin P.b) {i : ℕ} (hi : P.q ≤ i) :
    P.rival u (2 * i + 2) → ¬P.Cross u ∧ ¬P.A (P.T u) i := by
  unfold rival Cross
  rw [show 3 * (2 * i + 2) = 6 * (i + 1) by omega]
  rcases Nat.mod_two_eq_zero_or_one (P.T u).val with hv | hv
  · have b := P.even_block _ hv (show P.q ≤ i + 1 by omega)
    rcases Nat.mod_two_eq_zero_or_one u.val with hu | hu <;>
      simp [hu, hv, b.zero, b.two]
    exact fun h _ => h
  · have b := P.odd_block _ hv (show P.q ≤ i + 1 by omega)
    rcases Nat.mod_two_eq_zero_or_one u.val with hu | hu <;>
      simp [hu, hv, b.zero, b.two]

/-- A pair of consecutive updates starts with a copy, or with a Boolean OR. -/
theorem odd_update (u : Fin P.b) {i : ℕ} (hi : P.q ≤ i) :
    P.A u (2 * i + 1) ↔ P.A (P.T u) i ∨ (P.Cross u ∧ P.A u (2 * i)) := by
  rw [P.transition u (by omega), P.rival_odd u hi,
    show 3 * (2 * i + 1) + 1 = 6 * i + 4 by omega, Nat.add_sub_cancel]
  change (P.A (P.T u) i ∨ _) ↔ _
  tauto

/-- The next update repeats the preceding value, even during the transient. -/
theorem paired (u : Fin P.b) {i : ℕ} (hi : P.q ≤ i) :
    P.A u (2 * i + 2) ↔ P.A u (2 * i + 1) := by
  have odd := P.odd_update u hi
  have rival := P.rival_even u hi
  have mid : P.Y (P.T u) (6 * (i + 1) + 1) → P.A (P.T u) i := by
    rcases Nat.mod_two_eq_zero_or_one (P.T u).val with hv | hv
    · exact (P.even_block _ hv (show P.q ≤ i + 1 by omega)).one.mp
    · exact fun h => ((P.odd_block _ hv (show P.q ≤ i + 1 by omega)).one.mp h).1
  rw [P.transition u (by omega), show 2 * i + 2 - 1 = 2 * i + 1 by omega,
    show 3 * (2 * i + 2) = 6 * (i + 1) by omega]
  tauto

/-- At a parity change the state cannot decrease from time 2q on. -/
theorem latch {u : Fin P.b} (hc : P.Cross u) {i : ℕ} (hi : 2 * P.q ≤ i) :
    P.A u i → P.A u (i + 1) := by
  have h : P.q ≤ i / 2 := by omega
  rcases Nat.mod_two_eq_zero_or_one i with h₀ | h₁
  · simpa only [show 2 * (i / 2) = i by omega] using
      (fun ha => (P.odd_update u h).mpr (.inr ⟨hc, ha⟩) :
        P.A u (2 * (i / 2)) → P.A u (2 * (i / 2) + 1))
  · simpa only [show 2 * (i / 2) + 1 = i by omega,
        show 2 * (i / 2) + 2 = i + 1 by omega] using (P.paired u h).mpr

/-- Phase 1 for a true state. For a false state the phase depends on parity. -/
def phase (u : Fin P.b) (c : Bool) : ℕ :=
  if c then 1 else if u.val % 2 = 0 then 2 else 0

theorem phase_lt (u : Fin P.b) (c : Bool) : P.phase u c < 3 := by
  unfold phase
  split_ifs <;> decide

/-- Two equal successive states fix all six rows of the latter block. -/
theorem block_phase (u : Fin P.b) {i : ℕ} (hi : P.q ≤ i) (c : Bool)
    (prev : P.A u (i - 1) ↔ c = true) (cur : P.A u i ↔ c = true)
    {j : ℕ} (hj : j < 6) : P.Y u (6 * i + j) ↔ j % 3 = P.phase u c := by
  have cases_j : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  have four : P.Y u (6 * i + 4) ↔ c = true := cur
  rcases Nat.mod_two_eq_zero_or_one u.val with hu | hu
  · obtain ⟨h₀, h₁, h₂, h₃, h₅, hs⟩ := P.even_block u hu hi
    have mid : ¬ P.A u i → ¬ P.Y (P.T u) (3 * i + 1) := fun h y => h (hs.mpr (.inl y))
    rcases cases_j with rfl|rfl|rfl|rfl|rfl|rfl <;> cases c <;>
      simp [phase, hu] <;> grind only
  · obtain ⟨h₀, h₁, h₂, h₃, h₅, hs⟩ := P.odd_block u hu hi
    have sep := P.Y_separated (P.T u) (3 * i)
    rcases cases_j with rfl|rfl|rfl|rfl|rfl|rfl <;> cases c <;>
      simp [phase, hu] <;> grind only

theorem fixed_phase (u : Fin P.b) (c : Bool) {m : ℕ} (hm : P.q ≤ m)
    (hc : ∀ i ≥ m, P.A u i ↔ c = true) {k : ℕ} (hk : 6 * (m + 1) ≤ k) :
    P.Y u k ↔ k % 3 = P.phase u c := by
  have e := P.block_phase u (show P.q ≤ k / 6 by omega) c
    (hc _ (by omega)) (hc _ (by omega)) (Nat.mod_lt k (by decide : 0 < 6))
  rwa [Nat.div_add_mod, Nat.mod_mod_of_dvd k (by decide : 3 ∣ 6)] at e

end Misere.Params
