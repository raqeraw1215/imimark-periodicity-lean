import Misere.Certificate

/-!
# A kernel-checkable finite certificate format

The bit at index n of an arbitrary natural number is a proposed value
of L a n. The proof checks the complete recurrence up to the end of the
required window and transfers all comparisons to the actual game.
-/

namespace Misere.Table

/-- A proposed word, with heap zero in the least significant bit. -/
def bit (w j : ℕ) : Bool := w / 2 ^ j % 2 == 1

/-- Re-evaluate one game equation on the word. The step a must be positive. -/
def update (a w n : ℕ) : Bool :=
  let sub := decide (a ≤ n)
  let half := decide (0 < n ∧ n % 2 = 0)
  (sub || half) &&
    !((sub && bit w (n - a)) || (decide (2 * a ≤ n) && bit w (n - 2 * a)) ||
      (half && bit w (n / 2)))

def valid (a w : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => (bit w n == update a w n) && valid a w n

theorem valid_at {a w size : ℕ} (hw : valid a w size = true) {n : ℕ} (hn : n < size) :
    bit w n = update a w n := by
  induction size with
  | zero => omega
  | succ size ih =>
    rw [valid, Bool.and_eq_true, beq_iff_eq] at hw
    by_cases h : n = size
    · exact h.symm ▸ hw.1
    · exact ih hw.2 (by omega)

/-- Recurrence checks on a prefix imply equality with every actual outcome there. -/
theorem valid_sound {a w size : ℕ} (ha : 0 < a) (hw : valid a w size = true)
    (n : ℕ) (hn : n < size) : bit w n = L a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [valid_at hw hn, L]
    have sub (h : a ≤ n) : bit w (n - a) = L a (n - a) := ih _ (by omega) (by omega)
    have twice (h : 2 * a ≤ n) : bit w (n - 2 * a) = L a (n - 2 * a) :=
      ih _ (by omega) (by omega)
    have half (h : 0 < n) : bit w (n / 2) = L a (n / 2) := ih _ (by omega) (by omega)
    by_cases h₁ : a ≤ n <;> by_cases h₂ : 2 * a ≤ n <;>
      by_cases h₃ : 0 < n <;> by_cases h₄ : n % 2 = 0 <;>
      first | omega | simp [update, ha, h₁, h₂, h₃, h₄, sub, twice, half]

/-- Number of disagreements of f with a shift by k in the first N positions. -/
def diff (f : ℕ → Bool) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => diff f k n + if f n == f (n + k) then 0 else 1

theorem diff_congr {f g : ℕ → Bool} {k N : ℕ}
    (h : ∀ n < N + k, f n = g n) : diff f k N = diff g k N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [diff]
    rw [h N (by omega), h (N + k) (by omega), ih (fun n hn => h n (by omega))]

/-- A multiple of the period that carries every index into the final tail. -/
def toTail (a N : ℕ) := N + (3 * a - N % (3 * a))

theorem tail_shift {a : ℕ} (ha : 0 < a) (N : ℕ) :
    3 * a ∣ toTail a N ∧ N ≤ toTail a N ∧ toTail a N ≤ N + 3 * a := by
  unfold toTail
  have := Nat.mod_lt N (by omega : 0 < 3 * a)
  have := Nat.mod_add_div N (3 * a)
  refine ⟨⟨N / (3 * a) + 1, ?_⟩, by omega⟩
  rw [Nat.mul_succ]
  omega

/-- A slice of width m starting at position k. -/
def part (w k m : ℕ) := w / 2 ^ k % 2 ^ m

theorem part_bit {w k m i : ℕ} (hi : i < m) :
    bit (part w k m) i = bit w (k + i) := by
  have hd : 2 ^ i * 2 ∣ 2 ^ m := by
    rw [← pow_succ]
    exact pow_dvd_pow _ hi
  unfold bit part
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd,
    Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, pow_add]

/-- Computable certificate check. Widths and offsets follow from the window lemma. -/
def test (a N d e w : ℕ) : Bool :=
  let width := stop a N - N
  valid a w (stop a N + 3 * a) &&
  part w N width == part w (N + 3 * a) width &&
  (bit w (N - 1) != bit w (N - 1 + 3 * a)) &&
  diff (bit w) (3 * a) N == d &&
  diff (bit w) (toTail a N) N == e

/-- A row gives the *least* onset and both exception counts for the actual game. -/
def Entry (a N d e : ℕ) : Prop :=
  ExactOnset a N ∧ diff (L a) (3 * a) N = d ∧ diff (L a) (toTail a N) N = e

theorem test_sound {a N d e : ℕ} (w : ℕ) (ha : 0 < a) (hN : 0 < N)
    (h : test a N d e w = true) : Entry a N d e := by
  simp only [test, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨hw, hwnd⟩, hm⟩, hd⟩, he⟩ := h
  have read := valid_sound ha hw
  have hstop : 2 * N + 3 * a ≤ stop a N := by unfold stop; omega
  have window : PeriodFrom a (3 * a) N := by
    apply (window_iff ha N).mpr
    intro n hn hn'
    have hbit := congrArg (fun v => bit v (n - N)) hwnd
    dsimp only at hbit
    have hi : n - N < stop a N - N := by omega
    rw [part_bit hi, part_bit hi, show N + (n - N) = n by omega,
      show N + 3 * a + (n - N) = n + 3 * a by omega, read _ (by omega),
      read _ (by omega)] at hbit
    exact hbit.symm
  have b := (tail_shift ha N).2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [read _ (by omega), read _ (by omega)] at hm
    have h' : PeriodFrom a (3 * a) (N - 1 + 1) := by rwa [Nat.sub_add_cancel hN]
    have cert := exact_of_last h' (Ne.symm hm)
    rwa [Nat.sub_add_cancel hN] at cert
  · exact (diff_congr (f := bit w) (g := L a) (k := 3 * a) (N := N)
      (fun n hn => read n (by omega))).symm.trans hd
  · exact (diff_congr (f := bit w) (g := L a) (k := toTail a N) (N := N)
      (fun n hn => read n (by omega))).symm.trans he

end Misere.Table
