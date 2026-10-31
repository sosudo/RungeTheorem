import Mathlib.Analysis.Convex.Integral
import Architect

open MeasureTheory Set
open scoped MeasureTheory

/-- A Bochner integral over a finite measure of a function taking values in a closed real
subspace stays in that subspace.  This follows by averaging and rescaling. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem integral_mem_closed_submodule {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure α) [IsFiniteMeasure μ] (S : Submodule ℝ E) (hS : IsClosed (S : Set E))
    {f : α → E} (hf : Integrable f μ) (h : ∀ᵐ x ∂μ, f x ∈ S) :
    (∫ x, f x ∂μ) ∈ S := by
  by_cases hμ : μ = 0
  · simp [hμ]
  · letI : NeZero μ := ⟨hμ⟩
    have ha : (⨍ x, f x ∂μ) ∈ S := S.convex.average_mem hS h hf
    have hs := S.smul_mem (μ.real univ) ha
    simpa only [measure_smul_average] using hs

/-- The integral of a finite-measure integrable function lies in the closed linear span of
its values. Apply the preceding lemma to that closed span. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem integral_mem_closed_span_range {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure α) [IsFiniteMeasure μ] {f : α → E} (hf : Integrable f μ) :
    (∫ x, f x ∂μ) ∈ (Submodule.span ℝ (range f)).topologicalClosure := by
  apply integral_mem_closed_submodule μ _ (Submodule.isClosed_topologicalClosure _) hf
  exact Filter.Eventually.of_forall fun x =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, rfl⟩)
