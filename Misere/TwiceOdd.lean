import Misere.Onset

/-!
# Dynamics when a is twice an odd integer

Here q = 1. All even core indices have true markers from block zero.
At an odd index the delay doubles along each same-parity edge.
-/

namespace Misere

theorem Val.unique {m n r : ℕ} (h : Val m r) (g : Val n r) : m = n := by
  have u := (val_iff _ _).mp h
  have v := (val_iff _ _).mp g
  rcases lt_trichotomy m n with e | e | e
  · exact (u.2 (dvd_trans (pow_dvd_pow _ e) v.1)).elim
  · exact e
  · exact (v.2 (dvd_trans (pow_dvd_pow _ e) u.1)).elim

/-- Outcome below the subtraction threshold, for any even step. -/
theorem row_zero {a r t : ℕ} (he : a % 2 = 0) (hr : r < a) (hv : Val t r) :
    X a r 0 ↔ t % 2 = 1 := by
  induction t generalizing r with
  | zero =>
    obtain ⟨m, hm, rfl⟩ := hv
    rw [odd_column he hr (by simpa using hm)]
  | succ t ih =>
    have h := ih (by omega : r / 2 < a) hv.halve
    rw [even_column_iff he hr hv.even]
    simp [hv.pos, halfRes, h]
    omega

/-- One or two units of delay according to the valuation at the first even index. -/
def delay (t : ℕ) : ℕ := if t % 2 = 1 then 1 else 2

theorem delay_range (t : ℕ) : delay t = 1 ∨ delay t = 2 := by
  unfold delay; split <;> simp

namespace Params

variable (P : Params) (ht : P.t = 0)
include ht

theorem unit_q : P.q = 1 := by simp [q, ht]
theorem unit_d : P.d = 2 := by simp [d, ht]

theorem odd_zero {u : Fin P.b} (h : u.val % 2 = 1) : P.Y u 0 := by
  have v : Val 1 (P.d * u.val) := ⟨u.val, h, by rw [P.unit_d ht]; rfl⟩
  exact (row_zero P.even_a (P.residue_lt u) v).mpr rfl

theorem odd_not_one {u : Fin P.b} (h : u.val % 2 = 1) : ¬ P.Y u 1 :=
  fun h' => P.Y_separated u 0 ⟨P.odd_zero ht h, h'⟩

theorem even_one {u : Fin P.b} (h : u.val % 2 = 0) : P.Y u 1 ↔ ¬ P.Y u 0 := by
  unfold Y
  have e : P.d * u.val % 2 = 0 := by rw [P.unit_d ht]; omega
  rw [even_column_iff P.even_a (P.residue_lt u) e, P.half_loss]
  simp [h, Profile, ht]

theorem even_one_val {u : Fin P.b} {t : ℕ} (h : u.val % 2 = 0) (hv : Val t u.val) :
    P.Y u 1 ↔ t % 2 = 1 := by
  have v : Val (t + 1) (P.d * u.val) := by
    obtain ⟨m, hm, e⟩ := hv
    exact ⟨m, hm, by rw [P.unit_d ht, e, pow_succ]; ring⟩
  rw [P.even_one ht h]
  unfold Y
  rw [row_zero P.even_a (P.residue_lt u) v]
  omega

theorem never_two (u : Fin P.b) : ¬ P.Y u 2 := by
  have := P.unit_q ht
  have h := P.Y_iff u (by decide : 2 ≤ 2) (by omega)
  rcases Nat.mod_two_eq_zero_or_one u.val with he | ho
  · have h₁ := P.even_one ht he
    simp [he] at h
    tauto
  · simp [ho] at h
    exact h

theorem even_initial {u : Fin P.b} (h : u.val % 2 = 0) : P.A u 0 := by
  have := P.unit_q ht
  have h₃ := P.Y_iff u (by decide : 2 ≤ 3) (by omega)
  have h₄ := P.Y_iff u (by decide : 2 ≤ 4) (by omega)
  simp [h, P.never_two ht] at h₃ h₄
  change P.Y u 4
  tauto

theorem odd_initial {u : Fin P.b} (h : u.val % 2 = 1) :
    P.A u 0 ↔ P.Y (P.T u) 1 := by
  have := P.unit_q ht
  have h₃ := P.Y_iff u (by decide : 2 ≤ 3) (by omega)
  have h₄ := P.Y_iff u (by decide : 2 ≤ 4) (by omega)
  simp [h, P.never_two ht, P.odd_not_one ht h] at h₃ h₄
  change P.Y u 4 ↔ _
  tauto

theorem never_five (u : Fin P.b) : ¬ P.Y u 5 := by
  rcases Nat.mod_two_eq_zero_or_one u.val with he | ho
  · exact fun h => P.Y_separated u 4 ⟨P.even_initial ht he, h⟩
  · have := P.unit_q ht
    have h₄ := P.Y_iff u (by decide : 2 ≤ 4) (by omega)
    have h₅ := P.Y_iff u (by decide : 2 ≤ 5) (by omega)
    simp [ho, P.never_two ht] at h₄ h₅
    tauto

theorem even_always {u : Fin P.b} (hu : u.val % 2 = 0) (i : ℕ) : P.A u i := by
  have hq := P.unit_q ht
  induction i using Nat.strong_induction_on generalizing u with
  | h i ih =>
    by_cases hi : i = 0
    · subst i; exact P.even_initial ht hu
    apply (P.even_block u hu (show P.q ≤ i by omega)).step.mpr
    refine Or.inr ⟨ih (i - 1) (by omega) hu, ?_⟩
    let v := P.T u
    change ¬ P.Y v (3 * i + 2)
    let j := i / 2
    by_cases hj : j = 0
    · have : i = 1 := by dsimp [j] at hj; omega
      subst i; exact P.never_five ht v
    have hjq : P.q ≤ j := by omega
    have hrow : 3 * i + 2 = 6 * j + 2 ∨ 3 * i + 2 = 6 * j + 5 := by dsimp [j]; omega
    rcases Nat.mod_two_eq_zero_or_one v.val with hv | hv
    · have b := P.even_block v hv hjq
      rcases hrow with e | e
      · rw [e, b.two]
        exact fun h => h.1 (ih _ (by omega) hv)
      · rw [e, b.five]
        exact not_not.mpr (ih _ (by omega) hv)
    · have b := P.odd_block v hv hjq
      rcases hrow with e | e
      · rw [e]; exact b.two
      · rw [e]; exact b.five

/-- Phase 1 from row 6m+2, including the case m = 0. -/
theorem row_after {u : Fin P.b} {k m : ℕ} (h : P.On u m) (hk : 6 * m + 1 < k) :
    P.Y u k ↔ k % 3 = 1 := by
  have := P.unit_q ht
  by_cases hb : 6 * (m + 1) ≤ k
  · have e := P.block_phase u (show P.q ≤ k / 6 by omega) true
      (iff_of_true (h _ (by omega)) rfl) (iff_of_true (h _ (by omega)) rfl)
      (Nat.mod_lt k (by decide : 0 < 6))
    rw [Nat.div_add_mod, Nat.mod_mod_of_dvd k (by decide : 3 ∣ 6)] at e
    exact e
  have a : P.Y u (6 * m + 4) := h m le_rfl
  have b := (P.Y_iff u (by omega : 2 ≤ 6 * m + 4) (by omega)).mp a
  rw [show 6 * m + 4 - 1 = 6 * m + 3 by omega, show 6 * m + 4 - 2 = 6 * m + 2 by omega] at b
  have e : k = 6 * m + 2 ∨ k = 6 * m + 3 ∨ k = 6 * m + 4 ∨ k = 6 * m + 5 := by omega
  rcases e with rfl | rfl | rfl | rfl
  · exact iff_of_false b.2.1 (by omega)
  · exact iff_of_false b.1 (by omega)
  · exact iff_of_true a (by omega)
  · exact iff_of_false (fun z => P.Y_separated u (6 * m + 4) ⟨a, z⟩) (by omega)

/-- For two adjacent odd indices the copying rule also holds at input time zero. -/
theorem copy_odd {u : Fin P.b} (hu : u.val % 2 = 1) (hv : (P.T u).val % 2 = 1) (i : ℕ) :
    (P.A u (2 * i + 1) ↔ P.A (P.T u) i) ∧ (P.A u (2 * i + 2) ↔ P.A (P.T u) i) := by
  have := P.unit_q ht
  by_cases hi : i = 0
  · subst i
    have h₀ : ¬ P.A u 0 := (P.odd_initial ht hu).not.mpr (P.odd_not_one ht hv)
    have h₁ : P.A u 1 ↔ P.A (P.T u) 0 := by
      rw [(P.odd_block u hu (by omega : P.q ≤ 1)).step]
      change (_ ∨ (P.A u 0 ∧ _)) ↔ _
      simp only [h₀, false_and, or_false]
      rfl
    have b := P.odd_block _ hv (by omega : P.q ≤ 1)
    have h₂ := (P.odd_block u hu (by omega : P.q ≤ 2)).step
    have v₀ := b.zero
    have v₁ := b.one
    simp at h₂ v₀ v₁
    change (P.A u 1 ↔ _) ∧ (P.A u 2 ↔ _)
    exact ⟨h₁, by grind only⟩
  · have hc : ¬P.Cross u := by simp [Cross, hu, hv]
    have hj : P.q ≤ i := by omega
    rw [P.paired u hj, P.odd_update u hj]
    simp [hc]


/-- Write b−u = 2^(j+1) z with z odd. The first even neighbor on the
forward path is b−z. Its valuation t specifies the initial delay. -/
theorem odd_delay {u : Fin P.b} (hu : u.val % 2 = 1)
    {j z t : ℕ} (hz : z % 2 = 1) (e : P.b - u.val = 2 ^ (j + 1) * z)
    (hv : Val t (P.b - z)) (i : ℕ) :
    P.A u i ↔ 2 ^ j * delay t ≤ i + 1 := by
  have hq := P.unit_q ht
  have hb := P.odd
  induction j generalizing u i with
  | zero =>
    have hu' := u.isLt
    change P.b - u.val = 2 * z at e
    have hw : (P.T u).val = P.b - z := by rw [P.T_val, hu]; simp; omega
    have hwe : (P.T u).val % 2 = 0 := by omega
    have hwv : Val t (P.T u).val := hw.symm ▸ hv
    by_cases hi : i = 0
    · subst i
      rw [P.odd_initial ht hu, P.even_one_val ht hwe hwv]
      simp [delay]
      split <;> omega
    · have h1 : P.Y (P.T u) (3 * i + 1) := by
        apply (P.row_after ht (u := P.T u) (m := 0)
          (fun j _ => P.even_always ht hwe j) (by omega : 6 * 0 + 1 < 3 * i + 1)).mpr
        omega
      have h2 := (P.odd_block u hu (show P.q ≤ i by omega)).step.mpr (.inl h1)
      exact iff_of_true h2 (by rw [pow_zero, one_mul]; have := delay_range t; omega)
  | succ j ih =>
    have hu' := u.isLt
    rw [pow_succ _ (j + 1), Nat.mul_right_comm] at e
    have hw : P.b - (P.T u).val = 2 ^ (j + 1) * z := by rw [P.T_val, hu]; simp; omega
    have hwo : (P.T u).val % 2 = 1 := by
      rw [pow_succ, Nat.mul_right_comm] at hw
      have := (P.T u).isLt
      omega
    have hpow : 0 < 2 ^ j * delay t :=
      Nat.mul_pos (Nat.two_pow_pos _) (by have := delay_range t; omega)
    rw [pow_succ, Nat.mul_right_comm]
    by_cases hi : i = 0
    · subst i
      rw [P.odd_initial ht hu]
      exact iff_of_false (P.odd_not_one ht hwo) (by omega)
    let l := (i - 1) / 2
    have hi' : i = 2 * l + 1 ∨ i = 2 * l + 2 := by dsimp [l]; omega
    have e' : P.A u i ↔ P.A (P.T u) l := by
      rcases hi' with e₁ | e₂
      · rw [e₁]; exact (P.copy_odd ht hu hwo l).1
      · rw [e₂]; exact (P.copy_odd ht hu hwo l).2
    exact e'.trans ((ih hwo hw l).trans (by omega))

/-- Both the last discrepancy and the phase beyond it in an odd column.
The parameter m is allowed to be zero. -/
theorem odd_last {u : Fin P.b} (hu : u.val % 2 = 1) {m : ℕ}
    (h : ∀ i, P.A u i ↔ m ≤ i) :
    (¬ P.Y u (6 * m + 1)) ∧ P.Y u (6 * m + 4) ∧
      ∀ k, 6 * m + 1 < k → (P.Y u k ↔ k % 3 = 1) := by
  have hq := P.unit_q ht
  have persist : P.On u m := fun i hi => (h i).mpr hi
  refine ⟨?_, persist m le_rfl, fun _ hk => P.row_after ht persist hk⟩
  by_cases hm : m = 0
  · subst m
    exact P.odd_not_one ht hu
  · intro hy
    have hprev := ((P.odd_block u hu (by omega : P.q ≤ m)).one.mp hy).1
    have := (h _).mp hprev
    omega

end Params
end Misere
