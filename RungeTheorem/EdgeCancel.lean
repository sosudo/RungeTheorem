import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Architect

open scoped BigOperators
namespace RungeTheorem

/-- Discrete boundary cancellation: internal edges indexed by a permutation cancel in pairs;
only edges whose neighboring cell is absent survive. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem sum_shift_boundary {ι A : Type*} [DecidableEq ι] [AddCommGroup A]
    (s : Finset ι) (e : ι ≃ ι) (F : ι → A) :
    (∑ i ∈ s, (F i - F (e i))) =
      (∑ i ∈ s with e.symm i ∉ s, F i) - (∑ i ∈ s with e i ∉ s, F (e i)) := by
  classical
  have hpair : (∑ i ∈ s with e i ∈ s, F (e i)) =
      ∑ i ∈ s with e.symm i ∈ s, F i := by
    apply Finset.sum_bij (fun i _ => e i)
    · intro i hi
      simp only [Finset.mem_filter] at hi ⊢
      exact ⟨hi.2, by simpa using hi.1⟩
    · intro a ha b hb h
      exact e.injective h
    · intro b hb
      simp only [Finset.mem_filter] at hb
      refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
      simp only [Finset.mem_filter, e.apply_symm_apply]
      exact ⟨hb.2, hb.1⟩
    · intro a ha
      rfl
  have h₁ := Finset.sum_filter_add_sum_filter_not s (fun i => e.symm i ∈ s) F
  have h₂ := Finset.sum_filter_add_sum_filter_not s (fun i => e i ∈ s) (fun i => F (e i))
  rw [Finset.sum_sub_distrib]
  rw [← h₁, ← h₂, hpair]
  abel

/-- For a lattice direction, opposite face terms of adjacent cells cancel, leaving
exactly the lower and upper exposed faces. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem sum_grid_direction_boundary {ι A : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup A]
    (s : Finset (ι → ℤ)) (d : ι) (F : (ι → ℤ) → A) :
    (∑ i ∈ s, (F i - F (i + Pi.single d 1))) =
      (∑ i ∈ s with i - Pi.single d 1 ∉ s, F i) -
        (∑ i ∈ s with i + Pi.single d 1 ∉ s, F (i + Pi.single d 1)) := by
  classical
  simpa [Equiv.addRight, Equiv.addRight_symm, sub_eq_add_neg] using
    (sum_shift_boundary s (Equiv.addRight (Pi.single d (1 : ℤ))) F)

end RungeTheorem
