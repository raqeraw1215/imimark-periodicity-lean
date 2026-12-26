import Misere.Period

/-! # All eventual periods, via the boundary of the odd-heap word -/

namespace Misere

private theorem middle_third {c : ℕ} (hc : 0 < c) (m : ℕ) :
    m / c % 3 = 1 ↔ c ≤ m % (3 * c) ∧ m % (3 * c) < 2 * c := by
  rw [← Nat.mod_mul_left_div_self]
  constructor
  · intro h
    have e₁ := (Nat.le_div_iff_mul_le (x := 1) (y := m % (3 * c)) hc).mp h.ge
    have e₂ := (Nat.div_lt_iff_lt_mul (x := m % (3 * c)) (y := 2) hc).mp (by omega)
    omega
  · intro h
    exact Nat.div_eq_of_lt_le (by omega) h.2

theorem odd_heap {a n : ℕ} (ha : 0 < a) (he : Even a) (ho : n % 2 = 1) :
    L a n = true ↔ n / a % 3 = 1 := by
  have hr : n % a % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd n (even_iff_two_dvd.mp he), ho]
  have h := odd_column (Nat.even_iff.mp he) (Nat.mod_lt n ha) hr (n / a)
  unfold X at h
  rwa [Nat.div_add_mod'] at h

/-- Index the odd heaps by m, so that the subtraction step in this word is c. -/
theorem odd_word {c : ℕ} (hc : 0 < c) (m : ℕ) :
    L (2 * c) (2 * m + 1) = true ↔ c ≤ m % (3 * c) ∧ m % (3 * c) < 2 * c := by
  rw [odd_heap (by omega) (Nat.even_iff.mpr (by omega)) (by omega),
    ← Nat.div_div_eq_div_mul, show (2 * m + 1) / 2 = m by omega, middle_third hc]

/-- A rising edge in the odd word occurs in just one residue class. -/
private theorem edge {c m : ℕ} (hc : 0 < c) :
    (L (2 * c) (2 * m + 1) = true ∧ L (2 * c) (2 * (m - 1) + 1) = false) ↔
      m % (3 * c) = c := by
  have hr (h : c ≤ m % (3 * c)) : (m - 1) % (3 * c) = m % (3 * c) - 1 := by
    have e := Nat.mod_add_div m (3 * c)
    have := Nat.mod_lt m (by omega : 0 < 3 * c)
    calc
      _ = (m % (3 * c) - 1 + 3 * c * (m / (3 * c))) % (3 * c) := by congr 1; omega
      _ = _ := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [Bool.eq_false_iff, ne_eq, odd_word hc, odd_word hc]
  constructor
  · rintro ⟨⟨h, h'⟩, h''⟩
    rw [hr h] at h''
    omega
  · intro h
    rw [hr h.ge]
    omega

/-- Complete characterization of periods of the odd restriction, including zero. -/
theorem odd_word_periods {c : ℕ} (hc : 0 < c) (d : ℕ) :
    (∃ M, ∀ m ≥ M, L (2 * c) (2 * (m + d) + 1) = L (2 * c) (2 * m + 1)) ↔
      3 * c ∣ d := by
  constructor
  · rintro ⟨M, h⟩
    let m := c + 3 * c * M
    have hM : M < m := by
      have := Nat.le_mul_of_pos_left M (by omega : 0 < 3 * c)
      unfold m; omega
    have hm : m % (3 * c) = c := by
      unfold m
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hmd : (m + d) % (3 * c) = c := by
      rw [← edge hc, h m hM.le, show m + d - 1 = m - 1 + d by omega,
        h (m - 1) (by omega)]
      exact (edge hc).mpr hm
    have hx := Nat.mod_add_div (m + d) (3 * c)
    have hy := Nat.mod_add_div m (3 * c)
    refine ⟨(m + d) / (3 * c) - m / (3 * c), ?_⟩
    rw [Nat.mul_sub]
    omega
  · rintro ⟨t, rfl⟩
    refine ⟨0, fun m _ => ?_⟩
    rw [Bool.eq_iff_iff, odd_word hc, odd_word hc, Nat.add_mul_mod_self_left]

theorem even_period_dvd {a p : ℕ} (ha : 0 < a) (he : Even a)
    (hp : Even p) (h : EventualPeriod a p) : 3 * a ∣ p := by
  obtain ⟨c, rfl⟩ := even_iff_two_dvd.mp he
  obtain ⟨d, rfl⟩ := even_iff_two_dvd.mp hp
  obtain ⟨M, h⟩ := h
  have hd : 3 * c ∣ d := by
    apply (odd_word_periods (by omega : 0 < c) d).mp
    refine ⟨M, fun m hm => ?_⟩
    rw [show 2 * (m + d) + 1 = 2 * m + 1 + 2 * d by omega]
    exact h _ (by omega)
  rw [show 3 * (2 * c) = 2 * (3 * c) by ring]
  exact Nat.mul_dvd_mul_left 2 hd

/-- Only a step of valuation one could pass the arithmetic test for an odd period. -/
theorem half_shift {a p : ℕ} (ha : 0 < a) (he : Even a)
    (ho : p % 2 = 1) (hd : 3 * a ∣ 2 * p) :
    Val 1 a ∧ p % (3 * a) = 3 * a / 2 := by
  have ha' := Nat.even_iff.mp he
  have h₁ : p % (3 * a) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd p (show 2 ∣ 3 * a by omega), ho]
  have h₂ : (2 * (p % (3 * a))) % (3 * a) = 0 := by
    rw [Nat.mul_mod_mod, Nat.dvd_iff_mod_eq_zero.mp hd]
  have hr := Nat.mod_lt p (by omega : 0 < 3 * a)
  have hr' : 3 * a ≤ 2 * (p % (3 * a)) := by
    by_contra h
    rw [Nat.mod_eq_of_lt (by omega)] at h₂
    omega
  rw [Nat.mod_eq_sub_mod hr', Nat.mod_eq_of_lt (by omega)] at h₂
  exact ⟨⟨a / 2, by omega, by simp; omega⟩, by omega⟩

theorem multiple_wins {a n : ℕ} (ha : 0 < a) (he : Even a) (hd : 3 * a ∣ n) :
    L a n = false := by
  obtain ⟨P, rfl⟩ := Params.of_even ha he
  obtain ⟨m, rfl⟩ := hd
  apply Bool.eq_false_iff.mpr
  rw [show 3 * P.a * m = (3 * m) * P.a + 0 by ring]
  change ¬ X P.a 0 (3 * m)
  rw [zero_column P.val_a, Nat.mul_mod_right]
  unfold zeroPhase
  split <;> decide

theorem no_odd_period {a p : ℕ} (ha : 0 < a) (he : Even a) (ho : p % 2 = 1) :
    ¬ EventualPeriod a p := by
  rintro ⟨N, h⟩
  have he' := Nat.even_iff.mp he
  have hd : 3 * a ∣ 2 * p := by
    apply even_period_dvd ha he (Nat.even_iff.mpr (by omega))
    refine ⟨N, fun n hn => ?_⟩
    rw [show n + 2 * p = n + p + p by omega, h (n + p) (by omega), h n hn]
  have hs := (half_shift ha he ho hd).2
  let n := p + 3 * a * N
  have hn : N ≤ n := by
    have := Nat.le_mul_of_pos_left N (by omega : 0 < 3 * a)
    unfold n; omega
  have hno : n % 2 = 1 := by
    unfold n
    rw [Nat.add_mod, Nat.mul_mod (3 * a) N, show 3 * a % 2 = 0 by omega, ho]
    simp
  have hnL : L a n = true := by
    rw [odd_heap ha he hno, middle_third ha]
    unfold n
    rw [Nat.add_mul_mod_self_left]
    omega
  have hnD : 3 * a ∣ n + p := by
    rw [show n + p = 2 * p + 3 * a * N by unfold n; omega]
    exact Nat.dvd_add hd (dvd_mul_right _ _)
  have hnW := multiple_wins ha he hnD
  rw [h n hn, hnL] at hnW
  contradiction

/-- Necessity for every eventual period, including the trivial shift zero. -/
theorem period_dvd {a p : ℕ} (ha : 0 < a) (he : Even a)
    (h : EventualPeriod a p) : 3 * a ∣ p := by
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp
  · exact even_period_dvd ha he (Nat.even_iff.mpr hp) h
  · exact (no_odd_period ha he hp h).elim

/-- The requested least positive period, with existence and divisibility together. -/
theorem least_eventual_period (a : ℕ) (ha : 4 ≤ a) (he : Even a) :
    (∃ N : ℕ, ∀ n ≥ N, L a (n + 3 * a) = L a n) ∧
    ∀ p : ℕ, 0 < p → (∃ N : ℕ, ∀ n ≥ N, L a (n + p) = L a n) → 3 * a ∣ p :=
  ⟨eventual_periodicity a ha he, fun _ _ h => period_dvd (by omega) he h⟩

end Misere
