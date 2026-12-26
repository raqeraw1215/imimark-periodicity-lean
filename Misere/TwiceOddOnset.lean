import Misere.TwiceOdd

/-! # Closed preperiod for twice an odd number -/

namespace Misere

/-- A delay in marker time, measured from the first block. -/
def switchTime (h t : ℕ) := 2 ^ h * delay t - 1

theorem delay_pos (j t : ℕ) : 0 < 2 ^ j * delay t :=
  Nat.mul_pos (Nat.two_pow_pos j) (by have := delay_range t; omega)

theorem delay_bounds (j t : ℕ) :
    2 ^ j ≤ 2 ^ j * delay t ∧ 2 ^ j * delay t ≤ 2 ^ (j + 1) := by
  rcases delay_range t with h | h <;> rw [h, pow_succ] <;> omega

private theorem smaller_pow {i j : ℕ} (h : 2 ^ i < 2 ^ j) : i < j := by
  by_contra g
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ i by omega)
  omega

/-- The choice z = 1 at the largest permitted power of two maximizes the
delay. Among ties it maximizes the residue u. -/
theorem dominant_delay {b u h t j z v : ℕ} (hu : u < b)
    (hi : b - 1 < 2 ^ (h + 2)) (ht : Val t (b - 1))
    (hz : z % 2 = 1) (e : b - u = 2 ^ (j + 1) * z) (hodd : u % 2 = 1)
    (hv : Val v (b - z)) :
    switchTime j v < switchTime h t ∨
    (switchTime j v = switchTime h t ∧ u ≤ b - 2 ^ (h + 1)) := by
  have hpos := delay_pos j v
  have hpos' := delay_pos h t
  have ha := delay_bounds j v
  have hb := delay_bounds h t
  unfold switchTime
  by_cases one : z = 1
  · subst z
    obtain rfl := hv.unique ht
    rw [Nat.mul_one] at e
    have hj := smaller_pow (by omega : 2 ^ (j + 1) < 2 ^ (h + 2))
    by_cases eq : j = h
    · subst j; omega
    have hlt : 2 ^ j < 2 ^ h := by
      have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j + 1 ≤ h)
      rw [pow_succ] at hh
      have := Nat.two_pow_pos j
      omega
    have := (Nat.mul_lt_mul_right (by have := delay_range v; omega : 0 < delay v)).mpr hlt
    omega
  · have hm := Nat.mul_le_mul_left (2 ^ (j + 1)) (show 3 ≤ z by omega)
    rw [pow_succ _ (h + 1)] at hi
    have hj := smaller_pow (by omega : 2 ^ (j + 1) < 2 ^ (h + 1))
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j + 1 ≤ h)
    rw [pow_succ _ h] at hb ⊢
    omega

namespace Params

variable (P : Params) (hp : P.t = 0)
include hp

/-- The last candidate from the longest odd run. -/
def twiceLast (h t : ℕ) := (6 * switchTime h t + 1) * P.a + 2 * (P.b - 2 ^ (h + 1))

theorem twice_jump {h t : ℕ} (lo : 2 ^ (h + 1) ≤ P.b - 1) (ht : Val t (P.b - 1)) :
    L P.a (P.twiceLast h t + 3 * P.a) ≠ L P.a (P.twiceLast h t) := by
  have hpow := Nat.two_pow_pos (h + 1)
  let u : Fin P.b := ⟨P.b - 2 ^ (h + 1), by omega⟩
  have ho : u.val % 2 = 1 := by
    have := P.odd
    dsimp [u]
    rw [pow_succ] at lo ⊢
    omega
  have e : P.b - u.val = 2 ^ (h + 1) * 1 := by dsimp [u]; omega
  have he (i : ℕ) : P.A u i ↔ switchTime h t ≤ i := by
    unfold switchTime
    exact (P.odd_delay hp ho (by decide : 1 % 2 = 1) e ht i).trans (by omega)
  obtain ⟨hbad, hgood, _⟩ := P.odd_last hp ho he
  have hex : P.twiceLast h t = (6 * switchTime h t + 1) * P.a + P.d * u.val := by
    rw [P.unit_d hp]; rfl
  rw [hex, Nat.add_right_comm, ← Nat.add_mul]
  exact fun eq => hbad (eq.symm.trans hgood)

/-- Any odd index has a last discrepancy no later than the claimed maximum. -/
theorem odd_tail {h t : ℕ} (hi : P.b - 1 < 2 ^ (h + 2)) (ht : Val t (P.b - 1))
    {u : Fin P.b} (hu : u.val % 2 = 1) {k : ℕ}
    (hk : P.twiceLast h t < k * P.a + P.d * u.val) :
    P.Y u k ↔ k % 3 = 1 := by
  have hb := P.odd
  have hr := u.isLt
  obtain ⟨R, hR⟩ := Params.of_even (by omega : 0 < P.b - u.val) (Nat.even_iff.mpr (by omega))
  have e : P.b - u.val = 2 ^ (R.t + 1) * R.b := hR.symm
  have hle := Nat.le_mul_of_pos_left R.b (Nat.two_pow_pos (R.t + 1))
  obtain ⟨V, hV⟩ := Params.of_even (by omega : 0 < P.b - R.b)
    (Nat.even_iff.mpr (by have := R.odd; omega))
  have hv : Val (V.t + 1) (P.b - R.b) := by rw [← hV]; exact V.val_a
  have he (i : ℕ) : P.A u i ↔ switchTime R.t (V.t + 1) ≤ i := by
    unfold switchTime
    exact (P.odd_delay hp hu R.odd e hv i).trans (by omega)
  apply (P.odd_last hp hu he).2.2
  have hmax := dominant_delay hr hi ht R.odd e hu hv
  by_contra hk'
  have hres := P.residue_lt u
  unfold twiceLast at hk
  rcases hmax with hl | ⟨eq, hx⟩
  · have e' := Nat.mul_le_mul_right P.a (by omega : k + 1 ≤ 6 * switchTime h t + 1)
    rw [Nat.succ_mul] at e'
    omega
  · have e' := Nat.mul_le_mul_right P.a (by omega : k ≤ 6 * switchTime h t + 1)
    rw [P.unit_d hp] at hk
    omega

theorem twice_tail {h t : ℕ} (lo : 2 ^ (h + 1) ≤ P.b - 1)
    (hi : P.b - 1 < 2 ^ (h + 2)) (ht : Val t (P.b - 1))
    {r k : ℕ} (hr : r < P.a) (hk : P.twiceLast h t < k * P.a + r) :
    X P.a r k ↔ k % 3 = 1 := by
  rcases P.classify hr with ⟨t', ht', v⟩ | ⟨u, rfl⟩
  · have : t' = 0 := by omega
    subst t'
    obtain ⟨m, hm, rfl⟩ := v
    exact odd_column P.even_a hr (by simpa using hm) k
  rcases Nat.mod_two_eq_zero_or_one u.val with he | ho
  · by_cases hx : 1 < k
    · exact P.row_after hp (u := u) (m := 0) (fun j _ => P.even_always hp he j) hx
    have he' : 6 * switchTime h t + 1 ≤ k := by
      by_contra hh
      have hm := Nat.mul_le_mul_right P.a (by omega : k + 1 ≤ 6 * switchTime h t + 1)
      rw [Nat.succ_mul] at hm
      unfold twiceLast at hk
      omega
    have hm : switchTime h t = 0 := by omega
    have hk' : k = 1 := by omega
    have hh : h = 0 := by
      have := (delay_bounds h t).1
      unfold switchTime at hm
      by_contra hpos
      have htwo : 2 ≤ 2 ^ h := Nat.le_pow (by omega)
      omega
    subst h
    have hb := P.odd
    have hb' : P.b = 3 := by
      change 2 ≤ P.b - 1 at lo
      change P.b - 1 < 4 at hi
      omega
    rw [hk'] at hk ⊢
    unfold twiceLast at hk
    rw [hm, P.unit_d hp] at hk
    simp at hk
    have hu : u.val = 2 := by have := u.isLt; omega
    have hv : Val 1 u.val := ⟨1, rfl, by rw [hu]; rfl⟩
    exact iff_of_true ((P.even_one_val hp he hv).mpr rfl) rfl
  · exact P.odd_tail hp hi ht ho hk

theorem exact_twice {h t : ℕ} (lo : 2 ^ (h + 1) ≤ P.b - 1)
    (hi : P.b - 1 < 2 ^ (h + 2)) (ht : Val t (P.b - 1)) :
    ExactOnset P.a (P.twiceLast h t + 1) := by
  apply exact_of_last _ (P.twice_jump hp lo ht)
  intro n hn
  let r := n % P.a
  let k := n / P.a
  have e : k * P.a + r = n := Nat.div_add_mod' n P.a
  have hr : r < P.a := Nat.mod_lt _ P.a_pos
  have H : X P.a r (k + 3) ↔ X P.a r k := by
    have h' : P.twiceLast h t < (k + 3) * P.a + r := by rw [Nat.add_mul]; omega
    rw [P.twice_tail hp lo hi ht hr h', P.twice_tail hp lo hi ht hr (by omega), Nat.add_mod_right]
  unfold X at H
  rw [Nat.add_mul, Nat.add_right_comm, e] at H
  exact Bool.eq_iff_iff.mpr H

end Params

/-- For b odd and at least three, 2^(h+1) is the largest power of two
strictly below b. The two possibilities for the delay depend on v₂(b−1). -/
theorem twice_odd_onset {b h t : ℕ} (hb : Odd b) (lo : 2 ^ (h + 1) ≤ b - 1)
    (hi : b - 1 < 2 ^ (h + 2)) (ht : Val t (b - 1)) :
    ExactOnset (2 * b)
      ((6 * (2 ^ h * (if t % 2 = 1 then 1 else 2) - 1) + 1) * (2 * b)
        + 2 * (b - 2 ^ (h + 1)) + 1) :=
  let P : Params := ⟨0, b, Nat.odd_iff.mp hb⟩
  P.exact_twice rfl lo hi ht

/-- Computing h from the binary length of b−1 discharges both power inequalities. -/
theorem twice_odd_log {b t : ℕ} (hb : Odd b) (hb' : 3 ≤ b) (ht : Val t (b - 1)) :
    let h := (b - 1).log2 - 1
    ExactOnset (2 * b)
      ((6 * switchTime h t + 1) * (2 * b) + 2 * (b - 2 ^ (h + 1)) + 1) := by
  have hne : b - 1 ≠ 0 := by omega
  have hl : 1 ≤ (b - 1).log2 := (Nat.le_log2 hne).mpr (by change 2 ≤ b - 1; omega)
  have h := (Nat.log2_eq_iff hne).mp
    (show (b - 1).log2 = (b - 1).log2 - 1 + 1 by omega)
  exact twice_odd_onset hb h.1 h.2 ht

/-- A universal lower bound. In particular, the even instances with a ≥ 4
are never purely periodic for any positive period. -/
theorem onset_lower_bound {a p N : ℕ} (ha : 4 ≤ a) (he : Even a)
    (hp : 0 < p) (h : PeriodFrom a p N) : a + 3 ≤ N := by
  obtain ⟨P, rfl⟩ := Params.of_even (by omega) he
  by_cases hq : 2 ≤ P.q
  · have h₁ := P.lower_bound hq hp h
    have h₂ := Nat.le_mul_of_pos_left P.a (by omega : 0 < 3 * P.q - 5)
    have h₃ : P.d ≤ P.a := Nat.le_of_dvd P.a_pos P.d_dvd_a
    rw [P.d_eq] at h₃
    unfold Params.lastLower at h₁
    omega
  have ht : P.t = 0 := by
    by_contra hn
    exact hq (Nat.le_pow (by omega : 0 < P.t))
  have e : P.a = 2 * P.b := by rw [Params.a, P.unit_d ht]
  have ho := P.odd
  have hb : 3 ≤ P.b := by omega
  obtain ⟨V, hV⟩ := Params.of_even (by omega : 0 < P.b - 1)
    (Nat.even_iff.mpr (by omega))
  have hv : Val (V.t + 1) (P.b - 1) := by rw [← hV]; exact V.val_a
  have hon := twice_odd_log (Nat.odd_iff.mpr ho) hb hv
  let j := (P.b - 1).log2 - 1
  have hlo : 2 ^ (j + 1) ≤ P.b - 1 := by
    have hl : 1 ≤ (P.b - 1).log2 :=
      (Nat.le_log2 (by omega : P.b - 1 ≠ 0)).mpr (by change 2 ≤ P.b - 1; omega)
    rw [show j + 1 = (P.b - 1).log2 by dsimp [j]; omega]
    exact Nat.log2_self_le (by omega)
  have hmul := Nat.le_mul_of_pos_left (2 * P.b)
    (by omega : 0 < 6 * switchTime j (V.t + 1) + 1)
  rw [e] at h ⊢
  by_contra hn
  exact hon.2 N (by change N < (6 * switchTime j (V.t + 1) + 1) * (2 * P.b)
    + 2 * (P.b - 2 ^ (j + 1)) + 1; omega) p hp h

end Misere
