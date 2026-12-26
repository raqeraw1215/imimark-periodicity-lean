import Misere.Times
import Misere.Powers

/-!
# The exact preperiod from a short prefix and one candidate per active column

A final change of the state from false to true at m > q produces a last
mismatch at row 6m+1. The rows from 6m+2 onward already have phase 1.
-/

namespace Misere.Params

variable (P : Params)

/-- End of the direct scan, excluding the three rows needed for comparisons. -/
def prefixEnd : ℕ := 6 * (P.q + 1) * P.a

def candidate (u : Fin P.b) (m : ℕ) : ℕ := (6 * m + 1) * P.a + P.d * u.val

theorem candidate_bad {u : Fin P.b} {m : ℕ} (hm : P.Start u m) (hl : P.q < m) :
    L P.a (P.candidate u m + 3 * P.a) ≠ L P.a (P.candidate u m) := by
  have prev := hm.2.2.resolve_left (by omega)
  have cur := hm.2.1 m le_rfl
  have e : ¬ P.Y u (6 * m + 1) := by
    rcases Nat.mod_two_eq_zero_or_one u.val with hu | hu
    · exact fun h => prev ((P.even_block u hu hm.1).one.mp h)
    · exact fun h => prev (((P.odd_block u hu hm.1).one.mp h).1)
  unfold candidate
  rw [Nat.add_right_comm, ← Nat.add_mul]
  exact fun h => e (h.symm.trans cur)

/-- Once the final run begins, only the first two rows of the first block
can still differ from the final phase. -/
theorem phase_from_start {u : Fin P.b} {m k : ℕ} (hm : P.Start u m)
    (hk : 6 * m + 1 < k) : P.Y u k ↔ k % 3 = 1 := by
  by_cases h : 6 * (m + 1) ≤ k
  · exact P.fixed_phase u true hm.1
      (fun i hi => iff_of_true (hm.2.1 i hi) rfl) h
  have hc : P.A u m := hm.2.1 m le_rfl
  have ha : P.Y u (6 * m + 4) := hc
  have hx : k = 6 * m + 2 ∨ k = 6 * m + 3 ∨ k = 6 * m + 4 ∨ k = 6 * m + 5 := by omega
  have hn : ¬P.Y u (6 * m + 2) ∧ ¬P.Y u (6 * m + 3) ∧ ¬P.Y u (6 * m + 5) := by
    rcases Nat.mod_two_eq_zero_or_one u.val with hu | hu
    · obtain ⟨_, _, b, c, d, s⟩ := P.even_block u hu hm.1
      tauto
    · obtain ⟨_, _, b, c, d, _⟩ := P.odd_block u hu hm.1
      tauto
  rcases hx with rfl | rfl | rfl | rfl
  · exact iff_of_false hn.1 (by omega)
  · exact iff_of_false hn.2.1 (by omega)
  · exact iff_of_true ha (by omega)
  · exact iff_of_false hn.2.2 (by omega)

theorem off_phase (u : Fin P.b) (hs : ¬ P.Seed u) {k : ℕ} (hk : 6 * (P.q + 1) ≤ k) :
    P.Y u k ↔ k % 3 = P.phase u false :=
  P.fixed_phase u false le_rfl
    (fun _ hi => iff_of_false (fun h => hs (P.detects u hi h)) (by decide)) hk

/-- The early comparisons and the candidate heaps give a necessary and sufficient test.
For each nonzero seeded u there is a unique m satisfying Start. -/
theorem onset_iff (N : ℕ) :
    PeriodFrom P.a (3 * P.a) N ↔
      (∀ n, N ≤ n → n < P.prefixEnd → L P.a (n + 3 * P.a) = L P.a n) ∧
      (∀ u : Fin P.b, 0 < u.val → ∀ m, P.Start u m → P.q < m → P.candidate u m < N) := by
  constructor
  · intro h
    refine ⟨fun n hn _ => h n hn, ?_⟩
    intro u _ m hm hl
    by_contra hc
    exact P.candidate_bad hm hl (h _ (by omega))
  rintro ⟨small, late⟩ n hn
  by_cases hp : n < P.prefixEnd
  · exact small n hn hp
  let k := n / P.a
  let r := n % P.a
  have e : k * P.a + r = n := Nat.div_add_mod' n P.a
  have hr : r < P.a := Nat.mod_lt _ P.a_pos
  have hk : 6 * (P.q + 1) ≤ k := (Nat.le_div_iff_mul_le P.a_pos).mpr (le_of_not_gt hp)
  have hrow : X P.a r (k + 3) ↔ X P.a r k := by
    rcases P.classify hr with ⟨t, ht, hv⟩ | ⟨u, hu⟩
    · have hd := dvd_trans (pow_dvd_pow 2 (Nat.succ_le_succ ht)) P.d_dvd_a
      have hw : 2 ^ t ≤ P.q := Nat.pow_le_pow_right (by decide) ht
      rw [lower_column hd hr hv, lower_column hd hr hv, profile_late (by omega),
        profile_late (by omega), Nat.add_mod_right]
    rw [hu]
    by_cases hz : u.val = 0
    · rw [hz, Nat.mul_zero, zero_column P.val_a, zero_column P.val_a, Nat.add_mod_right]
    change P.Y u (k + 3) ↔ P.Y u k
    by_cases hs : P.Seed u
    · have pos := Nat.pos_of_ne_zero hz
      obtain ⟨m, hm⟩ := (P.times_exist pos hs).2
      have hkm : 6 * m + 1 < k := by
        by_cases hl : P.q < m
        · have hlt := late u pos m hm hl
          unfold candidate at hlt
          by_contra h
          have hmul := Nat.mul_le_mul_right P.a (show k ≤ 6 * m + 1 by omega)
          omega
        · omega
      rw [P.phase_from_start hm (by omega), P.phase_from_start hm hkm, Nat.add_mod_right]
    · rw [P.off_phase u hs (by omega), P.off_phase u hs hk, Nat.add_mod_right]
  unfold X at hrow
  rw [Nat.add_mul, Nat.add_right_comm, e] at hrow
  exact Bool.eq_iff_iff.mpr hrow

end Misere.Params
