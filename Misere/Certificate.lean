import Misere.Period

/-!
# Finite certificates for the preperiod

This file gives a second way of checking a proposed onset. It uses the
heap recurrence directly, without a bound on the length of a T-cycle.
-/

namespace Misere

/-- A shift by 6a is even and induces a shift by 3a after halving. -/
private theorem double_step {a m : ℕ} (ha : 0 < a) (hm : 2 * a ≤ m)
    (h₁ : L a (m - a + 6 * a) = L a (m - a))
    (h₂ : L a (m - 2 * a + 6 * a) = L a (m - 2 * a))
    (hh : L a (m / 2 + 3 * a) = L a (m / 2)) :
    L a (m + 6 * a) = L a m := by
  rw [Bool.eq_iff_iff, L_iff, L_iff,
    show m + 6 * a - a = m - a + 6 * a by omega,
    show m + 6 * a - 2 * a = m - 2 * a + 6 * a by omega,
    show (m + 6 * a) / 2 = m / 2 + 3 * a by omega,
    show (m + 6 * a) % 2 = m % 2 by omega, h₁, h₂, hh]
  simp [ha, hm, show a ≤ m by omega, show 0 < m by omega, show a ≤ m + 6 * a by omega,
    show 2 * a ≤ m + 6 * a by omega, show 0 < m + 6 * a by omega]

/-- Exclusive upper end for the indices that must be compared with their 3a-shifts. -/
def stop (a N : ℕ) := max (2 * N) (N + 2 * a) + 3 * a

/-- A finite test for the entire infinite tail. No evenness assumption is needed here. -/
theorem window_iff {a : ℕ} (ha : 0 < a) (N : ℕ) :
    PeriodFrom a (3 * a) N ↔
      ∀ n, N ≤ n → n < stop a N → L a (n + 3 * a) = L a n := by
  refine ⟨fun h n hn _ => h n hn, ?_⟩
  intro w n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hs : n < stop a N
    · exact w n hn hs
    unfold stop at hs
    let m := n - 3 * a
    have he : m + 3 * a = n := by dsimp [m]; omega
    have hN : 2 * N ≤ m ∧ N + 2 * a ≤ m := by omega
    have twice (j : ℕ) (hj : N ≤ j) (hjm : j < m) :
        L a (j + 6 * a) = L a j := by
      rw [show j + 6 * a = j + 3 * a + 3 * a by omega,
        ih (j + 3 * a) (by omega) (by omega), ih j (by omega) hj]
    have same := double_step ha (by omega : 2 * a ≤ m)
      (twice (m - a) (by omega) (by omega)) (twice (m - 2 * a) (by omega) (by omega))
      (ih (m / 2) (by omega) (by omega))
    have earlier := ih m (by omega) (by omega)
    rw [he] at earlier
    rw [show n + 3 * a = m + 6 * a by omega, same, earlier]

/-- A period from N remains a period after any number of repetitions. -/
theorem PeriodFrom.mul {a p N : ℕ} (h : PeriodFrom a p N) (t : ℕ) :
    PeriodFrom a (t * p) N := by
  intro n hn
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih]

/-- Once a positive period works from N, every eventual period works from N. -/
theorem PeriodFrom.transfer {a p N r : ℕ} (h : PeriodFrom a p N) (hp : 0 < p)
    (hr : EventualPeriod a r) : PeriodFrom a r N := by
  obtain ⟨M, hM⟩ := hr
  intro n hn
  have := Nat.le_mul_of_pos_right M hp
  calc
    L a (n + r) = L a (n + r + M * p) := (h.mul M _ (by omega)).symm
    _ = L a (n + M * p + r) := by rw [Nat.add_right_comm]
    _ = L a (n + M * p) := hM _ (by omega)
    _ = L a n := h.mul M _ hn

/-- Least onset among all positive periods, independently of the chosen shift. -/
def ExactOnset (a N : ℕ) : Prop :=
  PeriodFrom a (3 * a) N ∧ ∀ M < N, ∀ p, 0 < p → ¬ PeriodFrom a p M

theorem exact_of_last {a m : ℕ} (h : PeriodFrom a (3 * a) (m + 1))
    (bad : L a (m + 3 * a) ≠ L a m) : ExactOnset a (m + 1) := by
  refine ⟨h, ?_⟩
  intro M hM p hp h'
  exact bad (h'.transfer hp ⟨_, h⟩ m (by omega))

/-- A last mismatch plus finitely many successful comparisons certifies exactness. -/
theorem exact_window {a m : ℕ} (ha : 0 < a)
    (bad : L a (m + 3 * a) ≠ L a m)
    (w : ∀ n, m + 1 ≤ n → n < stop a (m + 1) → L a (n + 3 * a) = L a n) :
    ExactOnset a (m + 1) := exact_of_last ((window_iff ha _).mpr w) bad

theorem exact_window_iff {a m : ℕ} (ha : 0 < a) :
    ExactOnset a (m + 1) ↔ L a (m + 3 * a) ≠ L a m ∧
      ∀ n, m + 1 ≤ n → n < stop a (m + 1) → L a (n + 3 * a) = L a n := by
  refine ⟨?_, fun h => exact_window ha h.1 h.2⟩
  rintro ⟨per, least⟩
  refine ⟨?_, (window_iff ha _).mp per⟩
  intro h
  apply least m (by omega) (3 * a) (by omega)
  intro n hn
  rcases hn.eq_or_lt with rfl | hlt
  · exact h
  · exact per n hlt

end Misere
