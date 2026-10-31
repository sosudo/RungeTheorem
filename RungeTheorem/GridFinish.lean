import RungeTheorem.GridCauchy
import RungeTheorem.IntervalApprox
open Set
open scoped BigOperators
namespace RungeTheorem
/-- Once the exposed contour is continuous on the grid-union interior, the dense
irrational-coordinate Cauchy identity gives polynomial approximation on the compact set. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem polyApprox_of_grid_continuity {K U : Set ℂ} (hK : IsCompact K)
    (hKc : IsConnected Kᶜ) (hU : IsOpen U) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f U) (n : ℕ) [NeZero n] (s : Finset (Fin 2 → ℤ))
    (hKW : K ⊆ interior (complexGridCoordinates ⁻¹' (⋃ k ∈ s,
      (BoxIntegral.unitPartition.box n k).Icc)))
    (hWU : complexGridCoordinates ⁻¹' (⋃ k ∈ s,
      (BoxIntegral.unitPartition.box n k).Icc) ⊆ U)
    (hdis : Disjoint (frontier (complexGridCoordinates ⁻¹' (⋃ k ∈ s,
      (BoxIntegral.unitPartition.box n k).Icc))) K)
    (hG : ContinuousOn (gridExposedIntegral n s f)
      (interior (complexGridCoordinates ⁻¹' (⋃ k ∈ s,
        (BoxIntegral.unitPartition.box n k).Icc)))) : PolyApprox K f := by
  let W := complexGridCoordinates ⁻¹' (⋃ k ∈ s, (BoxIntegral.unitPartition.box n k).Icc)
  have hrep : Set.EqOn (gridExposedIntegral n s f)
      (fun z => (2 * Real.pi * Complex.I) * f z) (interior W) := by
    apply eqOn_of_irrational_grid_coordinates isOpen_interior hG
      (continuousOn_const.mul (hf.continuousOn.mono (interior_subset.trans hWU)))
    intro z hz
    have hw := interior_subset hz.1
    change complexGridCoordinates z ∈ ⋃ k ∈ s, (BoxIntegral.unitPartition.box n k).Icc at hw
    have h := grid_cell_sum_cauchy_irrational n s U hU f hf hWU z hz.2 hw
    rw [sum_grid_cell_boundary_integrals] at h
    exact h
  have hc : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have ha := polyApprox_const_mul (polyApprox_gridExposed hK hKc n s f hf.continuousOn hWU hdis)
    ((2 * Real.pi * Complex.I : ℂ)⁻¹)
  intro ε hε
  obtain ⟨p, hp⟩ := ha ε hε
  refine ⟨p, fun z hz => ?_⟩
  have heq := hrep (hKW hz)
  have heq' : (2 * Real.pi * Complex.I : ℂ)⁻¹ * gridExposedIntegral n s f z = f z := by
    rw [heq, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  simpa only [heq'] using hp z hz
end RungeTheorem
