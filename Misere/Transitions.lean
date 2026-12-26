import Misere.Core

/-!
# Six-row transitions

All block equations follow from the game at rows 6j+3 through 6j+11.
In particular we do not prescribe a phase for the input column T(u).
-/

namespace Misere.Params

variable (P : Params)

def A (u : Fin P.b) (i : ℕ) : Prop := P.Y u (6 * i + 4)

/-- Convenient indexing of the same recurrence, including the previous block's tail. -/
private theorem step_at (u : Fin P.b) {j : ℕ} (hj : P.q ≤ j + 1)
    (n : ℕ) (hn : 3 ≤ n) :
    P.Y u (6 * j + n) ↔
      ¬ P.Y u (6 * j + (n - 1)) ∧ ¬ P.Y u (6 * j + (n - 2)) ∧
      ¬ (if n % 2 = u.val % 2 then P.Y (P.T u) (3 * j + n / 2) else n / 2 % 3 = 1) := by
  rw [P.Y_iff u (by omega) (by omega),
    show 6 * j + n - 1 = 6 * j + (n - 1) by omega,
    show 6 * j + n - 2 = 6 * j + (n - 2) by omega,
    show (6 * j + n) % 2 = n % 2 by omega,
    show (6 * j + n) / 2 = 3 * j + n / 2 by omega,
    show (3 * j + n / 2) % 3 = n / 2 % 3 by omega]

structure EvenBlock (u : Fin P.b) (i : ℕ) : Prop where
  zero : ¬ P.Y u (6 * i)
  one : P.Y u (6 * i + 1) ↔ P.A u (i - 1)
  two : P.Y u (6 * i + 2) ↔ ¬ P.A u (i - 1) ∧ ¬ P.Y (P.T u) (3 * i + 1)
  three : ¬ P.Y u (6 * i + 3)
  five : P.Y u (6 * i + 5) ↔ ¬ P.A u i
  step : P.A u i ↔ P.Y (P.T u) (3 * i + 1) ∨ (P.A u (i - 1) ∧ ¬ P.Y (P.T u) (3 * i + 2))

structure OddBlock (u : Fin P.b) (i : ℕ) : Prop where
  zero : P.Y u (6 * i) ↔ ¬ P.A u (i - 1)
  one : P.Y u (6 * i + 1) ↔ P.A u (i - 1) ∧ ¬ P.Y (P.T u) (3 * i)
  two : ¬ P.Y u (6 * i + 2)
  three : P.Y u (6 * i + 3) ↔ ¬ P.A u i
  five : ¬ P.Y u (6 * i + 5)
  step : P.A u i ↔ P.Y (P.T u) (3 * i + 1) ∨ (P.A u (i - 1) ∧ ¬ P.Y (P.T u) (3 * i))

theorem even_block (u : Fin P.b) (hu : u.val % 2 = 0) {i : ℕ} (hi : P.q ≤ i) :
    P.EvenBlock u i := by
  obtain _ | j := i
  · have := P.q_pos; omega
  have r3 := P.step_at u hi 3 (by decide)
  have r4 := P.step_at u hi 4 (by decide)
  have r5 := P.step_at u hi 5 (by decide)
  have r6 := P.step_at u hi 6 (by decide)
  have r7 := P.step_at u hi 7 (by decide)
  have r8 := P.step_at u hi 8 (by decide)
  have r9 := P.step_at u hi 9 (by decide)
  have r10 := P.step_at u hi 10 (by decide)
  have r11 := P.step_at u hi 11 (by decide)
  have sep := P.Y_separated (P.T u) (3 * j + 4)
  simp [hu] at r3 r4 r5 r6 r7 r8 r9 r10 r11
  constructor <;> simp only [A, Nat.succ_sub_one, Nat.mul_succ, Nat.add_assoc] <;> grind only

theorem odd_block (u : Fin P.b) (hu : u.val % 2 = 1) {i : ℕ} (hi : P.q ≤ i) :
    P.OddBlock u i := by
  obtain _ | j := i
  · have := P.q_pos; omega
  have r2 : ¬ P.Y u (6 * j + 2) := by
    rw [P.Y_iff u (by omega) (by omega), hu,
      show (6 * j + 2) % 2 = 0 by omega,
      show (6 * j + 2) / 2 % 3 = 1 by omega]
    simp
  have r3 := P.step_at u hi 3 (by decide)
  have r4 := P.step_at u hi 4 (by decide)
  have r5 := P.step_at u hi 5 (by decide)
  have r6 := P.step_at u hi 6 (by decide)
  have r7 := P.step_at u hi 7 (by decide)
  have r8 := P.step_at u hi 8 (by decide)
  have r9 := P.step_at u hi 9 (by decide)
  have r10 := P.step_at u hi 10 (by decide)
  have r11 := P.step_at u hi 11 (by decide)
  have sep := P.Y_separated (P.T u) (3 * j + 3)
  simp [hu] at r3 r4 r5 r6 r7 r8 r9 r10 r11
  constructor <;> simp only [A, Nat.succ_sub_one, Nat.mul_succ, Nat.add_assoc] <;> grind only

end Misere.Params
