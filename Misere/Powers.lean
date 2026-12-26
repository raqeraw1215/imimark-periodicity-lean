import Misere.Certificate

/-! # Last lower-layer exception and the sharp answer for powers of two -/

namespace Misere

/-- A missing late-phase position is already impossible two rows before K. -/
theorem profile_tail {t k : ℕ} (hk : 3 * 2 ^ t ≤ k + 4) :
    Profile t k ↔ k % 3 = 1 := by
  have h : k % 3 = 1 → 3 * 2 ^ t ≤ k + 2 := by
    intro he
    have hq : 2 ^ t ≤ k / 3 + 1 := by omega
    omega
  unfold Profile
  omega

namespace Params

variable (P : Params)

/-- The last mismatch outside the core when the step is divisible by four. -/
def lastLower : ℕ := (3 * P.q - 5) * P.a + (P.a - P.q)

theorem a_eq : P.a = P.q * (2 * P.b) := by rw [a, d_eq, Nat.mul_assoc]

theorem q_le_a : P.q ≤ P.a := by
  rw [P.a_eq]
  exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) P.b_pos)

theorem last_val : Val P.t (P.a - P.q) := by
  have hb := P.b_pos
  refine ⟨2 * P.b - 1, by omega, ?_⟩
  change P.a - P.q = P.q * (2 * P.b - 1)
  rw [Nat.mul_sub, Nat.mul_one, P.a_eq]

theorem last_jump (hq : 2 ≤ P.q) :
    L P.a (P.lastLower + 3 * P.a) ≠ L P.a P.lastLower := by
  have hp := P.q_pos
  have ha := P.a_pos
  have hr : P.a - P.q < P.a := by omega
  let k := 3 * P.q - 5
  have e : k + 5 = 3 * 2 ^ P.t := by change k + 5 = 3 * P.q; dsimp [k]; omega
  have hmod : k % 3 = 1 := by dsimp [k]; omega
  have early : ¬ X P.a (P.a - P.q) k := by
    rw [lower_column P.d_dvd_a hr P.last_val]
    unfold Profile
    split <;> omega
  have late : X P.a (P.a - P.q) (k + 3) := by
    rw [lower_column P.d_dvd_a hr P.last_val, profile_late (by omega), Nat.add_mod_right]
    exact hmod
  have e' : P.lastLower + 3 * P.a = (k + 3) * P.a + (P.a - P.q) := by
    unfold lastLower k
    rw [Nat.add_mul, Nat.add_right_comm]
  rw [e']
  exact fun h => early (h.symm.trans late)

theorem lower_bound (hq : 2 ≤ P.q) {p N : ℕ} (hp : 0 < p) (h : PeriodFrom P.a p N) :
    P.lastLower + 1 ≤ N := by
  by_contra hn
  exact P.last_jump hq (h.transfer hp ⟨_, P.period_from⟩ _ (by omega))

theorem lower_settled {r k t : ℕ} (hr : r < P.a) (ht : t ≤ P.t) (hv : Val t r)
    (h : P.lastLower < k * P.a + r) : X P.a r k ↔ k % 3 = 1 := by
  have hd := dvd_trans (pow_dvd_pow 2 (Nat.succ_le_succ ht)) P.d_dvd_a
  rw [lower_column hd hr hv]
  apply profile_tail
  unfold lastLower at h
  have hrow : 3 * P.q - 5 ≤ k := by
    by_contra hk
    have hle := Nat.mul_le_mul_right P.a (show k + 1 ≤ 3 * P.q - 5 by omega)
    rw [Nat.succ_mul] at hle
    omega
  rcases ht.eq_or_lt with rfl | hlt
  · have hres : r + P.q ≤ P.a := by
      obtain ⟨m, _, hm⟩ := hv
      change r = P.q * m at hm
      rw [hm, P.a_eq] at hr
      have hm' := (Nat.mul_lt_mul_left P.q_pos).mp hr
      rw [hm, P.a_eq, ← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hm'
    have hne : k ≠ 3 * P.q - 5 := by
      intro heq
      rw [heq] at h
      omega
    change 3 * P.q ≤ k + 4
    omega
  · have hpow : 2 ^ (t + 1) ≤ P.q := Nat.pow_le_pow_right (by decide) hlt
    rw [pow_succ] at hpow
    have := Nat.two_pow_pos t
    omega

/-- With b = 1 only the zero column remains outside the lower layers. -/
theorem exact_power (hb : P.b = 1) (hq : 2 ≤ P.q) :
    ExactOnset P.a (P.lastLower + 1) := by
  apply exact_of_last _ (P.last_jump hq)
  intro n hn
  let r := n % P.a
  let k := n / P.a
  have e : k * P.a + r = n := Nat.div_add_mod' n P.a
  have hr : r < P.a := Nat.mod_lt _ P.a_pos
  have H : X P.a r (k + 3) ↔ X P.a r k := by
    rcases P.classify hr with ⟨t, ht, v⟩ | ⟨u, hu⟩
    · have he : P.lastLower < (k + 3) * P.a + r := by rw [Nat.add_mul]; omega
      rw [P.lower_settled hr ht v he, P.lower_settled hr ht v (by omega), Nat.add_mod_right]
    · have := u.isLt
      rw [hu, show u.val = 0 by omega, Nat.mul_zero, zero_column P.val_a, zero_column P.val_a,
        Nat.add_mod_right]
  unfold X at H
  rw [Nat.add_mul, Nat.add_right_comm, e] at H
  exact Bool.eq_iff_iff.mpr H

end Params

/-- For every a = 2^(t+2), the least onset for any positive period is 3a(a−3)/2 + 1. -/
theorem power_two_onset (t : ℕ) :
    let a := 2 ^ (t + 2)
    ExactOnset a (3 * a * (a - 3) / 2 + 1) := by
  let P : Params := ⟨t + 1, 1, rfl⟩
  have hb : P.b = 1 := rfl
  have hq : 2 ≤ P.q := Nat.le_pow (Nat.succ_pos t)
  have ha : P.a = 2 ^ (t + 2) := by change 2 ^ (t + 2) * 1 = _; rw [Nat.mul_one]
  have hqa : P.a = 2 * P.q := by rw [P.a_eq, hb]; ring
  have hx : P.lastLower = 3 * P.a * (P.a - 3) / 2 := by
    unfold Params.lastLower
    rw [hqa]
    have e₁ : 3 * P.q - 5 + 5 = 3 * P.q := by omega
    have e₂ : 2 * P.q - 3 + 3 = 2 * P.q := by omega
    have e₃ : 2 * P.q - P.q = P.q := by omega
    rw [e₃]
    have hmul₁ := congrArg (fun z => z * (2 * P.q)) e₁
    have hmul₂ := congrArg (fun z => 3 * P.q * z) e₂
    dsimp at hmul₁ hmul₂
    rw [Nat.add_mul] at hmul₁
    rw [Nat.mul_add] at hmul₂
    have e₅ : 3 * (2 * P.q) * (2 * P.q - 3) = 2 * (3 * P.q * (2 * P.q - 3)) := by ring
    omega
  have h := P.exact_power hb hq
  rw [hx, ha] at h
  exact h

end Misere
