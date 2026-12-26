import Misere.Dynamics
import Misere.Orbits

/-!
# Stabilization with an explicit time bound

A true entry acts on the column that reads it at time i ↦ 2i+1.
After crossing a parity change it persists. A first true entry cannot
appear arbitrarily late, by the paired-update identity.
-/

namespace Misere

open Function

/-- Iterating i ↦ 2i+1 exactly n times. -/
def tick (n i : ℕ) := 2 ^ n * (i + 1) - 1

theorem tick_add_one (n i : ℕ) : tick n i + 1 = 2 ^ n * (i + 1) :=
  Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos n) (Nat.succ_pos i))

@[simp] theorem tick_zero (i : ℕ) : tick 0 i = i := by simp [tick]

theorem tick_succ (n i : ℕ) : tick (n + 1) i = 2 * tick n i + 1 := by
  have e := tick_add_one (n + 1) i
  rw [pow_succ, Nat.mul_right_comm, ← tick_add_one] at e
  omega

theorem le_tick (n i : ℕ) : i ≤ tick n i := by
  induction n with
  | zero => simp
  | succ n ih => rw [tick_succ]; omega

namespace Params

variable (P : Params)

/-- Distance from the endpoint toward which T moves along a run of one parity. -/
def weight (u : Fin P.b) : ℕ := if u.val % 2 = 0 then u.val else P.b - u.val

theorem weight_bounds {u : Fin P.b} (hu : 0 < u.val) :
    0 < P.weight u ∧ P.weight u < P.b := by
  have := u.isLt
  unfold weight
  split <;> omega

theorem weight_half (u : Fin P.b) (hc : ¬P.Cross u) :
    2 * P.weight (P.T u) = P.weight u := by
  have h : (P.T u).val % 2 = u.val % 2 := (not_not.mp hc).symm
  have := P.odd
  have := u.isLt
  unfold weight
  rw [h, P.T_val]
  split <;> omega

/-- A parity-changing edge occurs after at most log₂(b−1) steps. -/
theorem cross_reachable {u : Fin P.b} (hu : 0 < u.val) :
    ∃ d : ℕ, 2 ^ d ≤ P.weight u ∧ P.Cross (P.T^[d] u) := by
  suffices aux : ∀ m, ∀ v : Fin P.b, 0 < v.val → P.weight v = m →
      ∃ d : ℕ, 2 ^ d ≤ m ∧ P.Cross (P.T^[d] v) from aux _ u hu rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro v hv e
    by_cases hc : P.Cross v
    · exact ⟨0, by rw [pow_zero, ← e]; exact (P.weight_bounds hv).1, hc⟩
    have hw := P.weight_half v hc
    have := (P.weight_bounds hv).1
    obtain ⟨d, hd, hcross⟩ := ih (P.weight (P.T v)) (by omega) (P.T v) (P.T_pos hv) rfl
    exact ⟨d + 1, by rw [pow_succ]; omega, hcross⟩

/-- The test is confined to the states from q through 2q on one orbit. -/
def Seed (u : Fin P.b) : Prop :=
  ∃ j i : ℕ, P.q ≤ i ∧ i ≤ 2 * P.q ∧ P.A (P.T^[j] u) i

theorem seed_bounded {u : Fin P.b} (hu : 0 < u.val) :
    P.Seed u ↔ ∃ j i : ℕ, j < P.b ∧ P.q ≤ i ∧ i ≤ 2 * P.q ∧ P.A (P.T^[j] u) i := by
  obtain ⟨l, hl, hb, he⟩ := P.cycle hu
  constructor
  · rintro ⟨j, i, hq, hq', h⟩
    exact ⟨j % l, i, lt_trans (Nat.mod_lt _ hl) hb, hq, hq', by rwa [P.iter_mod he]⟩
  · rintro ⟨j, i, _, hq, hq', h⟩
    exact ⟨j, i, hq, hq', h⟩

/-- Trace a true entry back to a seed, without assuming periodicity. -/
theorem detects (u : Fin P.b) {i : ℕ} (hi : P.q ≤ i) (h : P.A u i) : P.Seed u := by
  induction i using Nat.strong_induction_on generalizing u with
  | h i ih =>
    by_cases hb : i ≤ 2 * P.q
    · exact ⟨0, i, hi, hb, h⟩
    let j := (i - 1) / 2
    have hj : P.q ≤ j := by dsimp [j]; omega
    have he : i = 2 * j + 1 ∨ i = 2 * j + 2 := by dsimp [j]; omega
    have odd : P.A u (2 * j + 1) := by
      rcases he with h₁ | h₂
      · rwa [← h₁]
      · apply (P.paired u hj).mp
        rwa [← h₂]
    rcases (P.odd_update u hj).mp odd with h' | h'
    · obtain ⟨n, t, ht, ht', htA⟩ := ih j (by omega) (P.T u) hj h'
      exact ⟨n + 1, t, ht, ht', htA⟩
    · exact ih (2 * j) (by omega) u (by omega) h'.2

/-- Propagation of a single true entry against the direction of T. -/
theorem propagate (u : Fin P.b) (n : ℕ) {i : ℕ} (hi : P.q ≤ i)
    (h : P.A (P.T^[n] u) i) : P.A u (tick n i) := by
  induction n generalizing u with
  | zero => rwa [tick_zero]
  | succ n ih =>
    rw [tick_succ]
    exact (P.odd_update u (hi.trans (le_tick n i))).mpr (.inl (ih (P.T u) h))

def On (u : Fin P.b) (m : ℕ) : Prop := ∀ i ≥ m, P.A u i

theorem stays_on {u : Fin P.b} {m : ℕ} (hc : P.Cross u)
    (hm : 2 * P.q ≤ m) (ha : P.A u m) : P.On u m := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact ha
  | succ j hj ih => exact P.latch hc (hm.trans hj) ih

theorem on_step (u : Fin P.b) {m : ℕ} (hm : P.q ≤ m) (h : P.On (P.T u) m) :
    P.On u (2 * m + 1) := by
  intro i hi
  let j := (i - 1) / 2
  have hj : m ≤ j := by dsimp [j]; omega
  have hq := hm.trans hj
  have odd := (P.odd_update u hq).mpr (.inl (h j hj))
  have he : i = 2 * j + 1 ∨ i = 2 * j + 2 := by dsimp [j]; omega
  rcases he with h₁ | h₂
  · rwa [h₁]
  · rw [h₂]; exact (P.paired u hq).mpr odd

theorem propagate_on (u : Fin P.b) (n : ℕ) {m : ℕ} (hm : P.q ≤ m)
    (h : P.On (P.T^[n] u) m) : P.On u (tick n m) := by
  induction n generalizing u with
  | zero => rwa [tick_zero]
  | succ n ih =>
    rw [tick_succ]
    exact P.on_step u (hm.trans (le_tick n m)) (ih (P.T u) h)

/-- A common bound in units of six rows, before converting back to heap size. -/
def horizon : ℕ := P.b * 2 ^ (P.b - 1) * (2 * P.q + 1)

theorem horizon_ge : 2 * P.q + 1 ≤ P.horizon := by
  have h := Nat.mul_pos P.b_pos (Nat.two_pow_pos (P.b - 1))
  exact Nat.le_mul_of_pos_left _ h

/-- Send a seed to a change of parity and then back to the requested column. -/
theorem seeded_on {u : Fin P.b} (hu : 0 < u.val) (hs : P.Seed u) :
    P.On u (P.horizon - 1) := by
  obtain ⟨j, i, hi, hi', ha⟩ := hs
  obtain ⟨l, hl, hb, he⟩ := P.cycle hu
  obtain ⟨d, hd, hc⟩ := P.cross_reachable hu
  obtain ⟨n, hn, hn', en⟩ := P.reach hl he d j
  have signal := P.propagate (P.T^[d] u) n hi (by rwa [en])
  have ht : 2 * P.q ≤ tick n i := by
    obtain _ | n := n
    · omega
    rw [tick_succ]
    have := le_tick n i
    omega
  have h := P.propagate_on u d (show P.q ≤ tick n i by omega) (P.stays_on hc ht signal)
  have hbound : tick d (tick n i) + 1 ≤ P.horizon := by
    rw [tick_add_one, tick_add_one, ← Nat.mul_assoc]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul (hd.trans (P.weight_bounds hu).2.le)
        (Nat.pow_le_pow_right (by decide) (by omega : n ≤ P.b - 1)))
      (by omega)
  exact fun k hk => h k (by omega)

/-- The seed criterion characterizes every sufficiently late state. -/
theorem stable_iff {u : Fin P.b} (hu : 0 < u.val) {i : ℕ} (hi : P.horizon ≤ i + 1) :
    P.A u i ↔ P.Seed u := by
  have := P.horizon_ge
  exact ⟨P.detects u (by omega), fun hs => P.seeded_on hu hs i (by omega)⟩

theorem core_phase {u : Fin P.b} (hu : 0 < u.val) :
    ∃ c : Bool, (c = true ↔ P.Seed u) ∧
      ∀ k ≥ 6 * P.horizon, P.Y u k ↔ k % 3 = P.phase u c := by
  classical
  let c := decide (P.Seed u)
  have hc : c = true ↔ P.Seed u := decide_eq_true_iff
  refine ⟨c, hc, fun k hk => ?_⟩
  have := P.horizon_ge
  exact P.fixed_phase u c (m := P.horizon - 1) (by omega)
    (fun _ h => (P.stable_iff hu (by omega)).trans hc.symm) (by omega)

end Params
end Misere
