import Misere.Minimality
import Misere.TwiceOddOnset

/-!
# Misère integral subtraction and division

Main endpoints:
* Misere.eventual_periodicity and Misere.least_eventual_period
* Misere.effective_period and Misere.Params.onset_iff
* Misere.window_iff and Misere.exact_window_iff
* Misere.power_two_onset, Misere.twice_odd_log and Misere.onset_lower_bound
-/

namespace Misere

/-- An exact description of all shifts that work on a tail. -/
theorem eventual_period_iff (a p : ℕ) (ha : 0 < a) (he : Even a) :
    (∃ N : ℕ, ∀ n ≥ N, L a (n + p) = L a n) ↔ 3 * a ∣ p := by
  refine ⟨fun h => period_dvd ha he h, ?_⟩
  rintro ⟨j, rfl⟩
  obtain ⟨N, hN⟩ := periodic_even a ha he
  rw [Nat.mul_comm (3 * a) j]
  exact ⟨N, hN.mul j⟩

/-- There is a unique least onset across all positive periods. -/
theorem unique_onset (a : ℕ) (ha : 0 < a) (he : Even a) : ∃! N, ExactOnset a N := by
  classical
  have h := periodic_even a ha he
  unfold EventualPeriod at h
  have hN : ExactOnset a (Nat.find h) := by
    refine ⟨Nat.find_spec h, ?_⟩
    intro M hM p hp per
    exact Nat.find_min h hM (per.transfer hp h)
  refine ⟨_, hN, ?_⟩
  intro M hM
  have hlo := Nat.find_min' h hM.1
  exact le_antisymm (le_of_not_gt (fun e => hM.2 _ e _ (by omega) hN.1)) hlo

end Misere
