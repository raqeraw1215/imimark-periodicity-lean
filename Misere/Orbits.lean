import Misere.Core

/-! # Quantitative facts about the cycles of T -/

namespace Misere.Params

open Function

variable (P : Params)

theorem iter_pos {u : Fin P.b} (hu : 0 < u.val) (j : ℕ) : 0 < (P.T^[j] u).val := by
  induction j with
  | zero => exact hu
  | succ j ih => rw [iterate_succ_apply']; exact P.T_pos ih

/-- There are b - 1 possible nonzero residues. Every nonzero orbit is already a cycle. -/
theorem cycle {u : Fin P.b} (hu : 0 < u.val) :
    ∃ l : ℕ, 0 < l ∧ l < P.b ∧ P.T^[l] u = u := by
  let f : Fin P.b → Fin (P.b - 1) := fun i =>
    ⟨(P.T^[i.val] u).val - 1, by
      have := P.iter_pos hu i.val
      have := (P.T^[i.val] u).isLt
      omega⟩
  have hn : ¬ Injective f := by
    intro hf
    have h := Fintype.card_le_of_injective f hf
    rw [Fintype.card_fin, Fintype.card_fin] at h
    have := P.b_pos
    omega
  have collision : ∃ i j : Fin P.b, i.val < j.val ∧ f i = f j := by
    by_contra h
    apply hn
    intro i j he
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact (h ⟨i, j, hlt, he⟩).elim
    · exact Fin.ext heq
    · exact (h ⟨j, i, hgt, he.symm⟩).elim
  obtain ⟨i, j, hlt, he⟩ := collision
  have he' := congrArg Fin.val he
  dsimp only [f] at he'
  have hi := P.iter_pos hu i.val
  have hj := P.iter_pos hu j.val
  refine ⟨j.val - i.val, by omega, by omega, ?_⟩
  apply P.T.injective.iterate i.val
  rw [← iterate_add_apply, show i.val + (j.val - i.val) = j.val by omega]
  apply Fin.ext
  omega

theorem iter_mod {u : Fin P.b} {l : ℕ} (hl : P.T^[l] u = u) (j : ℕ) :
    P.T^[j % l] u = P.T^[j] u := by
  have h : P.T^[l * (j / l)] u = u := by
    rw [iterate_mul]
    exact iterate_fixed hl _
  calc
    P.T^[j % l] u = P.T^[j % l] (P.T^[l * (j / l)] u) := by rw [h]
    _ = P.T^[j] u := by rw [← iterate_add_apply, Nat.mod_add_div]

/-- From any point we can reach any other point on its cycle with at least
one step and at most one full turn. -/
theorem reach {u : Fin P.b} {l : ℕ} (hl : 0 < l) (he : P.T^[l] u = u) (d j : ℕ) :
    ∃ n : ℕ, 0 < n ∧ n ≤ l ∧ P.T^[n] (P.T^[d] u) = P.T^[j] u := by
  have := Nat.mod_lt j hl
  have := Nat.mod_lt d hl
  rw [← P.iter_mod he d, ← P.iter_mod he j]
  by_cases h : d % l < j % l
  · refine ⟨j % l - d % l, by omega, by omega, ?_⟩
    rw [← iterate_add_apply, Nat.sub_add_cancel h.le]
  · refine ⟨j % l + l - d % l, by omega, by omega, ?_⟩
    rw [← iterate_add_apply, Nat.sub_add_cancel (by omega), iterate_add_apply, he]

end Misere.Params
