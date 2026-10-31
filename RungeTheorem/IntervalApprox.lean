import RungeTheorem.UniformClosure
import RungeTheorem.EdgeAssembly
open Set
open scoped Topology Interval
namespace RungeTheorem
/-- An interval integral of weighted inverse kernels with exterior poles is uniformly
approximable by polynomials, without needing a global continuity assumption in the pole. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem polyApprox_interval_kernel {K : Set ℂ} (hK : IsCompact K)
    (hKc : IsConnected Kᶜ) {l r : ℝ} (hlr : l ≤ r)
    (a c : ℝ → ℂ) (ha : ContinuousOn a (Icc l r)) (hc : ContinuousOn c (Icc l r))
    (haK : ∀ t ∈ Icc l r, a t ∉ K) :
    PolyApprox K (fun z => ∫ t in l..r, c t * (a t - z)⁻¹) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨F, hF, hval⟩ := interval_kernel_integral hK hKc hlr a c ha hc haK
  change F ∈ ((polynomialMap K).range.topologicalClosure : Set C(K, ℂ)) at hF
  rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hF
  intro ε hε
  obtain ⟨g, ⟨p, rfl⟩, hp⟩ := hF ε hε
  refine ⟨p, ?_⟩
  intro z hz
  have h := (ContinuousMap.dist_lt_iff hε).mp hp ⟨z, hz⟩
  simpa only [polynomialMap, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk,
    dist_eq_norm, hval, norm_sub_rev] using h
end RungeTheorem

namespace RungeTheorem
/-- Every exposed lower face integral of a holomorphic weight is uniformly approximable. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem polyApprox_grid_lower {K U : Set ℂ} (hK : IsCompact K)
    (hKc : IsConnected Kᶜ) (n : ℕ) [NeZero n] (s : Finset (Fin 2 → ℤ))
    (f : ℂ → ℂ) (hf : ContinuousOn f U)
    (hWU : complexGridCoordinates ⁻¹' (⋃ k ∈ s,
      (BoxIntegral.unitPartition.box n k).Icc) ⊆ U)
    (hdis : Disjoint (frontier (complexGridCoordinates ⁻¹' (⋃ k ∈ s,
      (BoxIntegral.unitPartition.box n k).Icc))) K)
    (i : Fin 2 → ℤ) (d e : Fin 2) (hi : i ∈ s) (hprev : i - Pi.single d 1 ∉ s) :
    PolyApprox K (fun z => gridLowerFaceIntegral n i d e (fun w => f w * (w-z)⁻¹)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hle (k : Fin 2) : (i k : ℝ) / n ≤ ((i k : ℝ) + 1) / n := by gcongr; linarith
  apply polyApprox_interval_kernel hK hKc (hle e)
    (complexGridFacePath n i d e ((i d : ℝ) / n))
    (fun t => f (complexGridFacePath n i d e ((i d : ℝ) / n) t))
  · exact (continuous_complexGridFacePath n i d e _).continuousOn
  · exact continuousOn_complexGridFacePath_comp n s U f hWU hf i d e _ hi ⟨le_rfl, hle d⟩
  · exact complexGridFacePath_lower_avoids n s K i d e hi hprev hdis

/-- Every exposed upper face integral of a holomorphic weight is uniformly approximable. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem polyApprox_grid_upper {K U : Set ℂ} (hK : IsCompact K)
    (hKc : IsConnected Kᶜ) (n : ℕ) [NeZero n] (s : Finset (Fin 2 → ℤ))
    (f : ℂ → ℂ) (hf : ContinuousOn f U)
    (hWU : complexGridCoordinates ⁻¹' (⋃ k ∈ s,
      (BoxIntegral.unitPartition.box n k).Icc) ⊆ U)
    (hdis : Disjoint (frontier (complexGridCoordinates ⁻¹' (⋃ k ∈ s,
      (BoxIntegral.unitPartition.box n k).Icc))) K)
    (i : Fin 2 → ℤ) (d e : Fin 2) (hi : i ∈ s) (hnext : i + Pi.single d 1 ∉ s) :
    PolyApprox K (fun z => gridUpperFaceIntegral n i d e (fun w => f w * (w-z)⁻¹)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hle (k : Fin 2) : (i k : ℝ) / n ≤ ((i k : ℝ) + 1) / n := by gcongr; linarith
  apply polyApprox_interval_kernel hK hKc (hle e)
    (complexGridFacePath n i d e (((i d : ℝ) + 1) / n))
    (fun t => f (complexGridFacePath n i d e (((i d : ℝ) + 1) / n) t))
  · exact (continuous_complexGridFacePath n i d e _).continuousOn
  · exact continuousOn_complexGridFacePath_comp n s U f hWU hf i d e _ hi ⟨hle d, le_rfl⟩
  · exact complexGridFacePath_upper_avoids n s K i d e hi hnext hdis
end RungeTheorem

namespace RungeTheorem
open scoped BigOperators
/-- The sum of exposed oriented face integrals around a selected grid union. -/
@[blueprint "RungeTheorem.MainTheorem"]
noncomputable def gridExposedIntegral (n : ℕ) (s : Finset (Fin 2 → ℤ))
    (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((∑ i ∈ s with i - Pi.single 1 1 ∉ s, gridLowerFaceIntegral n i 1 0 (fun w => f w * (w-z)⁻¹)) -
   (∑ i ∈ s with i + Pi.single 1 1 ∉ s, gridUpperFaceIntegral n i 1 0 (fun w => f w * (w-z)⁻¹))) -
  Complex.I * ((∑ i ∈ s with i - Pi.single 0 1 ∉ s, gridLowerFaceIntegral n i 0 1 (fun w => f w * (w-z)⁻¹)) -
   (∑ i ∈ s with i + Pi.single 0 1 ∉ s, gridUpperFaceIntegral n i 0 1 (fun w => f w * (w-z)⁻¹)))

/-- The exposed contour expression belongs to the uniform polynomial closure. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem polyApprox_gridExposed {K U : Set ℂ} (hK : IsCompact K)
    (hKc : IsConnected Kᶜ) (n : ℕ) [NeZero n] (s : Finset (Fin 2 → ℤ))
    (f : ℂ → ℂ) (hf : ContinuousOn f U)
    (hWU : complexGridCoordinates ⁻¹' (⋃ k ∈ s,
      (BoxIntegral.unitPartition.box n k).Icc) ⊆ U)
    (hdis : Disjoint (frontier (complexGridCoordinates ⁻¹' (⋃ k ∈ s,
      (BoxIntegral.unitPartition.box n k).Icc))) K) :
    PolyApprox K (gridExposedIntegral n s f) := by
  classical
  have hl (d e : Fin 2) : PolyApprox K (fun z =>
      ∑ i ∈ s with i - Pi.single d 1 ∉ s,
        gridLowerFaceIntegral n i d e (fun w => f w * (w-z)⁻¹)) := by
    apply polyApprox_sum
    intro i hi
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hi
    exact polyApprox_grid_lower hK hKc n s f hf hWU hdis i d e hi hp
  have hu (d e : Fin 2) : PolyApprox K (fun z =>
      ∑ i ∈ s with i + Pi.single d 1 ∉ s,
        gridUpperFaceIntegral n i d e (fun w => f w * (w-z)⁻¹)) := by
    apply polyApprox_sum
    intro i hi
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hi
    exact polyApprox_grid_upper hK hKc n s f hf hWU hdis i d e hi hp
  have hsub {g h : ℂ → ℂ} (hg : PolyApprox K g) (hh : PolyApprox K h) :
      PolyApprox K (fun z => g z - h z) := by
    simpa [sub_eq_add_neg] using polyApprox_add hg (polyApprox_const_mul hh (-1))
  exact hsub (hsub (hl 1 0) (hu 1 0))
    (polyApprox_const_mul (hsub (hl 0 1) (hu 0 1)) Complex.I)
end RungeTheorem
