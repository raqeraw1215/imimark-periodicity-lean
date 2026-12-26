import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# The game and its residue columns

The Boolean value true means that the next player loses. The recursion uses
the three moves themselves. Arithmetic descriptions of its values come later.
-/

namespace Misere

/-- Legal moves from one heap. The guards also make the definition total at a = 0. -/
def Move (a n m : ℕ) : Prop :=
  (0 < a ∧ a ≤ n ∧ m = n - a) ∨
  (0 < a ∧ 2 * a ≤ n ∧ m = n - 2 * a) ∨
  (0 < n ∧ n % 2 = 0 ∧ m = n / 2)

theorem move_lt {a n m : ℕ} (h : Move a n m) : m < n := by
  unfold Move at h
  omega

/-- Misère play on one heap. A terminal heap is winning. -/
def L (a n : ℕ) : Bool :=
  if (0 < a ∧ a ≤ n) ∨ (0 < n ∧ n % 2 = 0) then
    !((if _h : 0 < a ∧ a ≤ n then L a (n - a) else false) ||
      (if _h : 0 < a ∧ 2 * a ≤ n then L a (n - 2 * a) else false) ||
      (if _h : 0 < n ∧ n % 2 = 0 then L a (n / 2) else false))
  else false
termination_by n
decreasing_by all_goals omega

/-- A propositional form of the recursive equation. -/
theorem L_iff (a n : ℕ) :
    L a n = true ↔
      ((0 < a ∧ a ≤ n) ∨ (0 < n ∧ n % 2 = 0)) ∧
      ((0 < a ∧ a ≤ n) → L a (n - a) ≠ true) ∧
      ((0 < a ∧ 2 * a ≤ n) → L a (n - 2 * a) ≠ true) ∧
      ((0 < n ∧ n % 2 = 0) → L a (n / 2) ≠ true) := by
  rw [L]
  by_cases h : 0 < a ∧ a ≤ n <;> by_cases h' : 0 < a ∧ 2 * a ≤ n <;>
    by_cases h'' : 0 < n ∧ n % 2 = 0 <;>
    simp [h, h', h'', and_assoc] <;> grind

/-- The executable recurrence agrees with the move relation, including at terminals. -/
theorem game_spec (a n : ℕ) :
    L a n = true ↔ (∃ m, Move a n m) ∧ ∀ m, Move a n m → L a m = false := by
  rw [L_iff]
  have hex : (∃ m, Move a n m) ↔ (0 < a ∧ a ≤ n) ∨ (0 < n ∧ n % 2 = 0) := by
    constructor
    · rintro ⟨m, hm⟩
      unfold Move at hm
      omega
    · rintro (h | h)
      · exact ⟨_, Or.inl ⟨h.1, h.2, rfl⟩⟩
      · exact ⟨_, Or.inr <| Or.inr ⟨h.1, h.2, rfl⟩⟩
  rw [hex]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h₁, h₂, h₃⟩ m (⟨ha, hn, rfl⟩ | ⟨ha, hn, rfl⟩ | ⟨hn, he, rfl⟩)
    · exact Bool.eq_false_iff.mpr (h₁ ⟨ha, hn⟩)
    · exact Bool.eq_false_iff.mpr (h₂ ⟨ha, hn⟩)
    · exact Bool.eq_false_iff.mpr (h₃ ⟨hn, he⟩)
  · intro h
    refine ⟨fun hh => ?_, fun hh => ?_, fun hh => ?_⟩
    · exact Bool.eq_false_iff.mp (h _ (.inl ⟨hh.1, hh.2, rfl⟩))
    · exact Bool.eq_false_iff.mp (h _ (.inr (.inl ⟨hh.1, hh.2, rfl⟩)))
    · exact Bool.eq_false_iff.mp (h _ (.inr (.inr ⟨hh.1, hh.2, rfl⟩)))

theorem terminal {a n : ℕ} (h : ¬ ∃ m, Move a n m) : L a n = false :=
  Bool.eq_false_iff.mpr fun hl => h ((game_spec a n).mp hl).1

@[simp] theorem empty (a : ℕ) : L a 0 = false :=
  terminal (by rintro ⟨m, hm⟩; exact Nat.not_lt_zero m (move_lt hm))

/-- Row k of the column with residue r. -/
def X (a r k : ℕ) : Prop := L a (k * a + r) = true

/-- The residue in the halved heap. -/
def halfRes (a r k : ℕ) : ℕ := if k % 2 = 0 then r / 2 else (a + r) / 2

theorem half_column (a r k : ℕ) :
    (k * a + r) / 2 = k / 2 * a + halfRes a r k := by
  unfold halfRes
  split
  · have e : k * a = 2 * (k / 2 * a) := by
      rw [← Nat.mul_assoc, show 2 * (k / 2) = k by omega]
    omega
  · have e : k * a = 2 * (k / 2 * a) + a := by
      calc
        k * a = (2 * (k / 2) + 1) * a := by congr 1; omega
        _ = _ := by ring
    omega

theorem halfRes_lt {a r : ℕ} (hr : r < a) (k : ℕ) : halfRes a r k < a := by
  unfold halfRes
  split <;> omega

theorem column_parity {a : ℕ} (he : a % 2 = 0) (r k : ℕ) :
    (k * a + r) % 2 = r % 2 := by
  rw [Nat.add_mod, Nat.mul_mod, he]
  simp

theorem row_div {a r : ℕ} (hr : r < a) (k : ℕ) :
    (k * a + r) / a = k := by
  rw [Nat.mul_comm k a, Nat.mul_add_div (by omega : 0 < a), Nat.div_eq_of_lt hr,
    Nat.add_zero]

theorem row_sub {a r k i : ℕ} (hi : i ≤ k) :
    k * a + r - i * a = (k - i) * a + r := by
  have h := Nat.mul_le_mul_right a hi
  rw [Nat.sub_mul]
  omega

/-- Complete column rule. The first conjunct enforces the misère terminal condition. -/
theorem column_iff {a r : ℕ} (he : a % 2 = 0) (hr : r < a) (k : ℕ) :
    X a r k ↔
      (0 < k ∨ (0 < r ∧ r % 2 = 0)) ∧
      (1 ≤ k → ¬ X a r (k - 1)) ∧
      (2 ≤ k → ¬ X a r (k - 2)) ∧
      (r % 2 = 0 → ¬ X a (halfRes a r k) (k / 2)) := by
  have ha : 0 < a := by omega
  have h₁ : a ≤ k * a + r ↔ 1 ≤ k := by
    simpa only [row_div hr, one_mul] using
      (Nat.le_div_iff_mul_le (x := 1) (y := k * a + r) ha).symm
  have h₂ : 2 * a ≤ k * a + r ↔ 2 ≤ k := by
    simpa only [row_div hr] using (Nat.le_div_iff_mul_le (x := 2) (y := k * a + r) ha).symm
  have hn : 0 < k * a + r ↔ 0 < k ∨ 0 < r := by
    by_cases hk : k = 0
    · simp [hk]
    · have := Nat.mul_pos (Nat.pos_of_ne_zero hk) ha
      omega
  have e₁ (h : 1 ≤ k) : k * a + r - a = (k - 1) * a + r := by
    simpa using (row_sub (a := a) (r := r) h)
  have e₂ (h : 2 ≤ k) : k * a + r - 2 * a = (k - 2) * a + r :=
    row_sub h
  unfold X
  rw [L_iff, column_parity he, half_column, hn, h₁, h₂]
  by_cases h : 1 ≤ k
  · rw [e₁ h]
    by_cases g : 2 ≤ k
    · rw [e₂ g]
      simp [ha, h, g, show 0 < k by omega]
    · simp [ha, h, g, show 0 < k by omega]
  · have g : ¬ 2 ≤ k := by omega
    simp only [ha, true_and, h, g, false_implies, show ¬ 0 < k by omega, false_or]
    tauto

theorem even_column_iff {a r : ℕ} (he : a % 2 = 0) (hr : r < a) (hr₂ : r % 2 = 0)
    (k : ℕ) :
    X a r k ↔ (0 < k ∨ 0 < r) ∧
      (1 ≤ k → ¬ X a r (k - 1)) ∧
      (2 ≤ k → ¬ X a r (k - 2)) ∧
      ¬ X a (halfRes a r k) (k / 2) := by
  simp only [column_iff he hr k, hr₂, and_true, true_implies]

theorem separated {a r : ℕ} (he : a % 2 = 0) (hr : r < a) (k : ℕ) :
    ¬ (X a r k ∧ X a r (k + 1)) := by
  rintro ⟨hk, hk'⟩
  exact ((column_iff he hr _).mp hk').2.1 (by omega) hk

theorem odd_column {a r : ℕ} (he : a % 2 = 0) (hr : r < a) (ho : r % 2 = 1)
    (k : ℕ) : X a r k ↔ k % 3 = 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [column_iff he hr]
    have h₁ : (1 ≤ k → ¬ X a r (k - 1)) ↔ (1 ≤ k → (k - 1) % 3 ≠ 1) :=
      forall_congr' fun _ => not_congr (ih _ (by omega))
    have h₂ : (2 ≤ k → ¬ X a r (k - 2)) ↔ (2 ≤ k → (k - 2) % 3 ≠ 1) :=
      forall_congr' fun _ => not_congr (ih _ (by omega))
    rw [h₁, h₂]
    omega

end Misere
