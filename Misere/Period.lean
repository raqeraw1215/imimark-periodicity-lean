import Misere.Stability

/-! # Periodicity for every positive even step -/

namespace Misere

/-- The period relation, beginning at heap N. -/
def PeriodFrom (a p N : ℕ) : Prop := ∀ n ≥ N, L a (n + p) = L a n

def EventualPeriod (a p : ℕ) : Prop := ∃ N, PeriodFrom a p N

namespace Params

variable (P : Params)

/-- Every column has exactly one losing phase on the common tail. -/
theorem column_phase {r : ℕ} (hr : r < P.a) :
    ∃ j : ℕ, j < 3 ∧ ∀ k ≥ 6 * P.horizon, X P.a r k ↔ k % 3 = j := by
  rcases P.classify hr with ⟨t, ht, v⟩ | ⟨u, rfl⟩
  · refine ⟨1, by decide, fun k hk => ?_⟩
    have hd : 2 ^ (t + 1) ∣ P.a :=
      dvd_trans (pow_dvd_pow 2 (Nat.succ_le_succ ht)) P.d_dvd_a
    have hp : 2 ^ t ≤ P.q := Nat.pow_le_pow_right (by decide) ht
    have := P.horizon_ge
    exact (lower_column hd hr v k).trans (profile_late (by omega))
  · by_cases hu : u.val = 0
    · rw [hu, Nat.mul_zero]
      refine ⟨zeroPhase P.t, ?_, fun k _ => zero_column P.val_a k⟩
      unfold zeroPhase
      split <;> decide
    · obtain ⟨c, _, hc⟩ := P.core_phase (Nat.pos_of_ne_zero hu)
      exact ⟨P.phase u c, P.phase_lt u c, hc⟩

theorem row_period {r k : ℕ} (hr : r < P.a) (hk : 6 * P.horizon ≤ k) :
    X P.a r (k + 3) ↔ X P.a r k := by
  obtain ⟨j, _, h⟩ := P.column_phase hr
  rw [h _ (by omega), h _ hk, Nat.add_mod_right]

/-- The row threshold expressed in heap units. -/
def bound : ℕ := 6 * P.horizon * P.a

theorem bound_eq :
    P.bound = 6 * P.a * P.b * 2 ^ (P.b - 1) * (P.d + 1) := by
  unfold bound horizon
  rw [P.d_eq]
  ring

theorem period_from : PeriodFrom P.a (3 * P.a) P.bound := by
  intro n hn
  have hk : 6 * P.horizon ≤ n / P.a := (Nat.le_div_iff_mul_le P.a_pos).mpr hn
  have h := P.row_period (Nat.mod_lt n P.a_pos) hk
  unfold X at h
  rw [Nat.add_mul, Nat.add_right_comm, Nat.div_add_mod'] at h
  exact Bool.eq_iff_iff.mpr h

end Params

/-- Explicit preperiod bound for a = 2^(t+1) b with b odd. -/
theorem effective_period {a t b : ℕ} (hb : Odd b) (ha : a = 2 ^ (t + 1) * b) :
    ∀ n ≥ 6 * a * b * 2 ^ (b - 1) * (2 ^ (t + 1) + 1),
      L a (n + 3 * a) = L a n := by
  let P : Params := ⟨t, b, Nat.odd_iff.mp hb⟩
  have e : P.a = a := ha.symm
  have h := P.period_from
  rw [P.bound_eq, e] at h
  exact h

/-- The statement also holds for the previously known step a = 2. -/
theorem periodic_even (a : ℕ) (ha : 0 < a) (he : Even a) :
    EventualPeriod a (3 * a) := by
  obtain ⟨P, rfl⟩ := Params.of_even ha he
  exact ⟨P.bound, P.period_from⟩

/-- Sopena's Question (7), with the quantifiers written out. -/
theorem eventual_periodicity (a : ℕ) (ha : 4 ≤ a) (he : Even a) :
    ∃ N : ℕ, ∀ n ≥ N, L a (n + 3 * a) = L a n :=
  periodic_even a (by omega) he

end Misere
