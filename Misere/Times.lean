import Misere.Stability
import Mathlib.Data.Nat.Find

/-! # Computing the first true state and the start of the final true run

All tests in the initial interval use q ≤ i ≤ 2q. First times propagate
from a seed. Final times propagate from a parity-changing edge.
-/

namespace Misere.Params

open Function

variable (P : Params)

/-- First true entry among indices at least q. -/
def First (u : Fin P.b) (f : ℕ) : Prop :=
  P.q ≤ f ∧ P.A u f ∧ ∀ j, P.q ≤ j → j < f → ¬ P.A u j

/-- First index at least q from which the column state stays true. -/
def Start (u : Fin P.b) (m : ℕ) : Prop :=
  P.q ≤ m ∧ P.On u m ∧ (m = P.q ∨ ¬ P.A u (m - 1))

theorem first_unique {u : Fin P.b} {f g : ℕ} (hf : P.First u f) (hg : P.First u g) :
    f = g := by
  rcases lt_trichotomy f g with h | h | h
  · exact (hg.2.2 f hf.1 h hf.2.1).elim
  · exact h
  · exact (hf.2.2 g hg.1 h hg.2.1).elim

theorem start_min {u : Fin P.b} {m j : ℕ} (hm : P.Start u m) (hj : P.q ≤ j)
    (h : P.On u j) : m ≤ j := by
  by_contra hh
  rcases hm.2.2 with e | e
  · omega
  · exact e (h _ (by omega))

theorem start_unique {u : Fin P.b} {m n : ℕ} (hm : P.Start u m) (hn : P.Start u n) :
    m = n := le_antisymm (P.start_min hm hn.1 hn.2.1) (P.start_min hn hm.1 hm.2.1)

theorem seed_next {u : Fin P.b} (hu : 0 < u.val) : P.Seed (P.T u) ↔ P.Seed u := by
  constructor
  · rintro ⟨j, i, hi, hi', h⟩
    exact ⟨j + 1, i, hi, hi', h⟩
  · rintro ⟨j, i, hi, hi', h⟩
    obtain ⟨l, hl, _, e⟩ := P.cycle hu
    obtain ⟨n, hn, _, he⟩ := P.reach hl e 0 j
    obtain _ | n := n
    · omega
    refine ⟨n, i, hi, hi', ?_⟩
    rw [← he] at h
    exact h

theorem times_exist {u : Fin P.b} (hu : 0 < u.val) (hs : P.Seed u) :
    (∃ f, P.First u f) ∧ (∃ m, P.Start u m) := by
  classical
  have hq := P.horizon_ge
  have hOn := P.seeded_on hu hs
  have h : ∃ i, P.q ≤ i ∧ P.A u i := ⟨P.horizon, by omega, hOn _ (by omega)⟩
  have h' : ∃ i, P.q ≤ i ∧ P.On u i := ⟨P.horizon - 1, by omega, hOn⟩
  constructor
  · exact ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2,
      fun _ hj hj' a => Nat.find_min h hj' ⟨hj, a⟩⟩
  · have h₁ := (Nat.find_spec h').1
    have h₂ := (Nat.find_spec h').2
    refine ⟨Nat.find h', h₁, h₂, ?_⟩
    by_cases e : Nat.find h' = P.q
    · exact Or.inl e
    right
    intro a
    apply Nat.find_min h' (show Nat.find h' - 1 < Nat.find h' by omega)
    refine ⟨by omega, ?_⟩
    intro j hj
    rcases hj.eq_or_lt with rfl | hlt
    · exact a
    · exact h₂ j (by omega)

/-- If the neighbor is silent up to f and the latch starts off, the
reading column is silent through the even time 2f. -/
private theorem silent_until (u : Fin P.b) {f : ℕ} (hf : P.First (P.T u) f)
    (hoff : ¬ P.A u (2 * P.q)) {j : ℕ} (lo : 2 * P.q ≤ j) (hi : j ≤ 2 * f) :
    ¬ P.A u j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases e : j = 2 * P.q
    · rwa [e]
    let i := (j - 1) / 2
    have hiq : P.q ≤ i := by dsimp [i]; omega
    have hij : j = 2 * i + 1 ∨ j = 2 * i + 2 := by dsimp [i]; omega
    have hprev := ih (2 * i) (by omega) (by omega) (by omega)
    have no := hf.2.2 i hiq (by omega)
    have hodd : ¬ P.A u (2 * i + 1) := by rw [P.odd_update u hiq]; tauto
    rcases hij with h₁ | h₂
    · rwa [h₁]
    · rwa [h₂, P.paired u hiq]

/-- Compute a first time when the entire initial interval of u is false. -/
theorem first_step (u : Fin P.b) {f : ℕ} (hf : P.First (P.T u) f)
    (hempty : ∀ j, P.q ≤ j → j ≤ 2 * P.q → ¬ P.A u j) :
    P.First u (2 * f + 1) := by
  have := hf.1
  refine ⟨by omega, (P.odd_update u hf.1).mpr (.inl hf.2.1), ?_⟩
  intro j hj hl
  by_cases h : j ≤ 2 * P.q
  · exact hempty j hj h
  · exact P.silent_until u hf (hempty _ (by omega) le_rfl) (by omega) (by omega)

/-- The initial interval's final run, allowing the empty run at its right edge. -/
def InitialRun (u : Fin P.b) (m : ℕ) : Prop :=
  P.q ≤ m ∧ m ≤ 2 * P.q + 1 ∧ (m = P.q ∨ ¬ P.A u (m - 1)) ∧
  ∀ j, m ≤ j → j ≤ 2 * P.q → P.A u j

private theorem extend_initial {u : Fin P.b} {m : ℕ} (h : P.InitialRun u m)
    (h' : P.On u (2 * P.q + 1)) : P.Start u m := by
  refine ⟨h.1, ?_, h.2.2.1⟩
  intro j hj
  by_cases he : j ≤ 2 * P.q
  · exact h.2.2.2 _ hj he
  · exact h' _ (by omega)

/-- At a change of parity, an already true state persists. -/
theorem start_cross_on {u : Fin P.b} (hc : P.Cross u) (ha : P.A u (2 * P.q))
    {m : ℕ} (h : P.InitialRun u m) : P.Start u m :=
  P.extend_initial h fun _ hj => P.stays_on hc le_rfl ha _ (by omega)

/-- At a change of parity with a false initial state, wait for the first input. -/
theorem start_cross_off {u : Fin P.b} (hc : P.Cross u) (ha : ¬ P.A u (2 * P.q))
    {f : ℕ} (hf : P.First (P.T u) f) : P.Start u (2 * f + 1) := by
  have := hf.1
  have h := (P.odd_update u hf.1).mpr (.inl hf.2.1)
  exact ⟨by omega, P.stays_on hc (by omega) h,
    Or.inr (P.silent_until u hf ha (by omega) (by omega))⟩

/-- If the input has been true since q, the initial run determines the result. -/
theorem start_from_initial (u : Fin P.b) (hv : P.Start (P.T u) P.q)
    {m : ℕ} (h : P.InitialRun u m) : P.Start u m :=
  P.extend_initial h (P.on_step u le_rfl hv.2.1)

/-- On a same-parity edge the last false entry of the input is copied twice. -/
theorem start_same {u : Fin P.b} (hc : ¬ P.Cross u) {m : ℕ}
    (hv : P.Start (P.T u) m) (hm : P.q < m) : P.Start u (2 * m + 1) := by
  refine ⟨by omega, P.on_step u hv.1 hv.2.1, Or.inr ?_⟩
  have ht : P.q ≤ m - 1 := by omega
  have hne := hv.2.2.resolve_left (by omega)
  rw [show 2 * m + 1 - 1 = 2 * (m - 1) + 2 by omega, P.paired u ht, P.odd_update u ht]
  tauto

end Misere.Params
