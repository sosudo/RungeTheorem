import RungeTheorem.GridFinish
import RungeTheorem.EdgeContinuity
open Set
open scoped BigOperators
namespace RungeTheorem
/-- The exposed contour depends continuously on poles in the interior of the grid union. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem gridExposedIntegral_continuousOn (n : ℕ) [NeZero n] (s : Finset (Fin 2 → ℤ))
    (U : Set ℂ) (f : ℂ → ℂ) (hf : ContinuousOn f U)
    (hWU : complexGridCoordinates ⁻¹' (⋃ k ∈ s,
      (BoxIntegral.unitPartition.box n k).Icc) ⊆ U) :
    ContinuousOn (gridExposedIntegral n s f)
      (interior (complexGridCoordinates ⁻¹' (⋃ k ∈ s,
        (BoxIntegral.unitPartition.box n k).Icc))) := by
  classical
  let W := complexGridCoordinates ⁻¹' (⋃ k ∈ s, (BoxIntegral.unitPartition.box n k).Icc)
  have hdis : Disjoint (frontier W) (interior W) := disjoint_interior_frontier.symm
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hle (i : Fin 2 → ℤ) (k : Fin 2) : (i k : ℝ) / n ≤ ((i k : ℝ) + 1) / n := by
    gcongr; linarith
  have hl (i : Fin 2 → ℤ) (d e : Fin 2) (hi : i ∈ s) (hp : i - Pi.single d 1 ∉ s) :
      ContinuousOn (fun z => gridLowerFaceIntegral n i d e (fun w => f w * (w-z)⁻¹)) (interior W) := by
    apply edge_integral_continuous (interior W) isOpen_interior _ _ (hle i e)
      (complexGridFacePath n i d e ((i d : ℝ) / n))
      (fun t => f (complexGridFacePath n i d e ((i d : ℝ) / n) t))
    · exact (continuous_complexGridFacePath n i d e _).continuousOn
    · exact continuousOn_complexGridFacePath_comp n s U f hWU hf i d e _ hi ⟨le_rfl, hle i d⟩
    · intro t ht z hz heq
      exact (complexGridFacePath_lower_avoids n s (interior W) i d e hi hp hdis t ht) (heq ▸ hz)
  have hu (i : Fin 2 → ℤ) (d e : Fin 2) (hi : i ∈ s) (hp : i + Pi.single d 1 ∉ s) :
      ContinuousOn (fun z => gridUpperFaceIntegral n i d e (fun w => f w * (w-z)⁻¹)) (interior W) := by
    apply edge_integral_continuous (interior W) isOpen_interior _ _ (hle i e)
      (complexGridFacePath n i d e (((i d : ℝ) + 1) / n))
      (fun t => f (complexGridFacePath n i d e (((i d : ℝ) + 1) / n) t))
    · exact (continuous_complexGridFacePath n i d e _).continuousOn
    · exact continuousOn_complexGridFacePath_comp n s U f hWU hf i d e _ hi ⟨hle i d, le_rfl⟩
    · intro t ht z hz heq
      exact (complexGridFacePath_upper_avoids n s (interior W) i d e hi hp hdis t ht) (heq ▸ hz)
  unfold gridExposedIntegral
  apply ContinuousOn.sub
  · apply ContinuousOn.sub
    · apply continuousOn_finset_sum
      intro i hi
      exact hl i 1 0 (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    · apply continuousOn_finset_sum
      intro i hi
      exact hu i 1 0 (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
  · apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.sub
    · apply continuousOn_finset_sum
      intro i hi
      exact hl i 0 1 (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    · apply continuousOn_finset_sum
      intro i hi
      exact hu i 0 1 (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
end RungeTheorem
