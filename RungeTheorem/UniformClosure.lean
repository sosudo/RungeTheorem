import RungeTheorem.Kernel
import RungeTheorem.Quadrature
open Set
open scoped Topology
namespace RungeTheorem
/-- Restrict the evaluation map for complex polynomials to a prescribed compact set. -/
@[blueprint "RungeTheorem.MainTheorem"]
noncomputable def polynomialMap (K : Set ℂ) : Polynomial ℂ →ₗ[ℝ] C(K, ℂ) where
  toFun p := ⟨fun z => p.eval z, p.continuous.comp continuous_subtype_val⟩
  map_add' p q := by ext z; simp [Polynomial.eval_add]
  map_smul' c p := by ext z; simp [Polynomial.eval_smul]

/-- Uniform approximation on a compact set is membership in the sup-norm closure of
the range of the polynomial evaluation map; the equivalence follows from the metric
characterization of closure and the uniform norm. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem polyApprox_iff_mem_closure {K : Set ℂ} (hK : IsCompact K) (f : ℂ → ℂ) (hc : ContinuousOn f K) :
  PolyApprox K f ↔
  (⟨fun z => f z, hc.restrict⟩ : C(K, ℂ)) ∈ (polynomialMap K).range.topologicalClosure := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  change PolyApprox K f ↔ (⟨fun z => f z, hc.restrict⟩ : C(K, ℂ)) ∈ ((polynomialMap K).range.topologicalClosure : Set C(K, ℂ))
  rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  constructor
  · intro hf ε hε
    obtain ⟨p, hp⟩ := hf ε hε
    refine ⟨polynomialMap K p, ⟨p, rfl⟩, ?_⟩
    rw [ContinuousMap.dist_lt_iff hε]
    intro z
    simpa only [polynomialMap, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, dist_comm,
      dist_eq_norm, norm_sub_rev] using hp z z.property
  · intro hf ε hε
    obtain ⟨g, ⟨p, rfl⟩, hg⟩ := hf ε hε
    refine ⟨p, ?_⟩
    intro z hz
    have := (ContinuousMap.dist_lt_iff hε).mp hg ⟨z, hz⟩
    simpa only [polynomialMap, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, dist_comm,
      dist_eq_norm, norm_sub_rev] using this
end RungeTheorem

namespace RungeTheorem
/-- Every pole outside a compact set with connected complement gives a kernel in the
closed polynomial subspace. This follows from the inverse-kernel approximation theorem. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem inverse_kernel_mem_closed_polynomials {K : Set ℂ} (hK : IsCompact K)
    (hKc : IsConnected Kᶜ) {a : ℂ} (ha : a ∉ K) (g : C(K, ℂ))
    (hg : ∀ z : K, g z = (a - z)⁻¹) :
    g ∈ (polynomialMap K).range.topologicalClosure := by
  have hc : ContinuousOn (fun z : ℂ => (a - z)⁻¹) K := by
    apply ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id)
    intro z hz
    exact sub_ne_zero.mpr (fun heq => ha (heq ▸ hz))
  have H := (polyApprox_iff_mem_closure hK (fun z => (a-z)⁻¹) hc).mp
    (inverse_kernel_approx hK hKc a ha)
  have hg' : g = (⟨fun z : K => (a-z)⁻¹, hc.restrict⟩ : C(K, ℂ)) := by ext z; exact hg z
  rwa [hg']
end RungeTheorem

namespace RungeTheorem
/-- A complex multiple of any exterior inverse kernel is in the closed polynomial subspace.
This uses uniform approximation by scaled polynomials. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem weighted_kernel_mem_closed_polynomials {K : Set ℂ} (hK : IsCompact K)
    (hKc : IsConnected Kᶜ) {a : ℂ} (ha : a ∉ K) (c : ℂ) (g : C(K, ℂ))
    (hg : ∀ z : K, g z = c * (a - z)⁻¹) :
    g ∈ (polynomialMap K).range.topologicalClosure := by
  have hc : ContinuousOn (fun z : ℂ => c * (a - z)⁻¹) K := by
    apply continuousOn_const.mul
    apply ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id)
    intro z hz
    exact sub_ne_zero.mpr (fun heq => ha (heq ▸ hz))
  have H := (polyApprox_iff_mem_closure hK (fun z => c * (a-z)⁻¹) hc).mp
    (polyApprox_const_mul (inverse_kernel_approx hK hKc a ha) c)
  have hg' : g = (⟨fun z : K => c * (a-z)⁻¹, hc.restrict⟩ : C(K, ℂ)) := by ext z; exact hg z
  rwa [hg']
end RungeTheorem

namespace RungeTheorem
open MeasureTheory
/-- A finite-measure integral of a family of weighted exterior kernels is uniformly
approximable by polynomials on a compact set with connected complement. The closed
polynomial subspace contains each integrand and is stable under integration. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem integral_weighted_kernels_mem_closed_polynomials {K : Set ℂ} (hK : IsCompact K)
    (hKc : IsConnected Kᶜ) [CompactSpace K] {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (F : α → C(K, ℂ)) (hF : Integrable F μ)
    (hkernel : ∀ᵐ x ∂μ, ∃ a ∉ K, ∃ c : ℂ, ∀ z : K, F x z = c * (a-z)⁻¹) :
    (∫ x, F x ∂μ) ∈ (polynomialMap K).range.topologicalClosure := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  apply integral_mem_closed_submodule μ _ (Submodule.isClosed_topologicalClosure _) hF
  filter_upwards [hkernel] with x hx
  obtain ⟨a, ha, c, hc⟩ := hx
  exact weighted_kernel_mem_closed_polynomials hK hKc ha c (F x) hc
end RungeTheorem

namespace RungeTheorem
open MeasureTheory
/-- A Cauchy representation by an integrable family of exterior kernels implies uniform
polynomial approximation; integration preserves the closed polynomial subspace. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem polyApprox_of_integral_kernels {K : Set ℂ} (hK : IsCompact K)
    (hKc : IsConnected Kᶜ) [CompactSpace K] {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (F : α → C(K, ℂ)) (hF : Integrable F μ)
    (hkernel : ∀ᵐ x ∂μ, ∃ a ∉ K, ∃ c : ℂ, ∀ z : K, F x z = c * (a-z)⁻¹)
    {f : ℂ → ℂ} (hf : ContinuousOn f K)
    (hrep : (∫ x, F x ∂μ) = (⟨fun z : K => f z, hf.restrict⟩ : C(K, ℂ))) :
    PolyApprox K f := by
  apply (polyApprox_iff_mem_closure hK f hf).mpr
  rw [← hrep]
  exact integral_weighted_kernels_mem_closed_polynomials hK hKc μ F hF hkernel
end RungeTheorem

namespace RungeTheorem
/-- A continuous family of exterior poles and weights defines a continuous map into the
space of continuous functions on K. Joint continuity of the resolvent implies continuity
in the compact-open topology by currying. -/
@[blueprint "RungeTheorem.MainTheorem"]
noncomputable def continuousWeightedKernel {K : Set ℂ} {α : Type*} [TopologicalSpace α]
    (a c : α → ℂ) (ha : Continuous a) (hc : Continuous c) (hK : ∀ x, a x ∉ K) :
    C(α, C(K, ℂ)) := by
  let H : C(α × K, ℂ) := ⟨fun p => c p.1 * (a p.1 - p.2)⁻¹, by
    apply (hc.comp continuous_fst).mul
    apply Continuous.inv₀ ((ha.comp continuous_fst).sub (continuous_subtype_val.comp continuous_snd))
    intro p
    apply sub_ne_zero.mpr
    intro heq
    change a p.1 = (p.2 : ℂ) at heq
    exact hK p.1 (heq ▸ p.2.property)⟩
  exact H.curry

@[simp, blueprint "RungeTheorem.MainTheorem"]
theorem continuousWeightedKernel_apply {K : Set ℂ} {α : Type*} [TopologicalSpace α]
    (a c : α → ℂ) (ha : Continuous a) (hc : Continuous c) (hK : ∀ x, a x ∉ K)
    (x : α) (z : K) : continuousWeightedKernel a c ha hc hK x z = c x * (a x - z)⁻¹ := rfl
end RungeTheorem

namespace RungeTheorem
open MeasureTheory
/-- A pointwise integral representation of a holomorphic candidate by a continuous exterior
kernel family suffices for uniform polynomial approximation. Evaluation commutes with the
Bochner integral, reducing this to the closed-subspace integral theorem. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem polyApprox_of_pointwise_integral {K : Set ℂ} (hK : IsCompact K)
    (hKc : IsConnected Kᶜ) [CompactSpace K] {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (a c : α → ℂ) (ha : Continuous a) (hc : Continuous c) (haK : ∀ x, a x ∉ K)
    (hF : Integrable (continuousWeightedKernel a c ha hc haK) μ)
    {f : ℂ → ℂ} (hf : ContinuousOn f K)
    (hrep : ∀ z : K, (∫ x, c x * (a x - z)⁻¹ ∂μ) = f z) : PolyApprox K f := by
  apply polyApprox_of_integral_kernels hK hKc μ (continuousWeightedKernel a c ha hc haK) hF
  · exact Filter.Eventually.of_forall fun x => ⟨a x, haK x, c x, fun z => rfl⟩
  · ext z
    rw [ContinuousMap.integral_apply hF]
    exact hrep z
  · exact hf
end RungeTheorem

namespace RungeTheorem
open MeasureTheory Set
/-- Integrating a continuous compactly parameterized exterior kernel gives a member
of the closed polynomial subspace, and its point evaluations are the scalar integrals. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem compact_kernel_integral {K : Set ℂ} (hK : IsCompact K)
    (hKc : IsConnected Kᶜ) [CompactSpace K] {α : Type*} [TopologicalSpace α]
    [CompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ]
    (a c : α → ℂ) (ha : Continuous a) (hc : Continuous c) (haK : ∀ x, a x ∉ K) :
    ∃ F ∈ (polynomialMap K).range.topologicalClosure,
      ∀ z : K, F z = ∫ x, c x * (a x - z)⁻¹ ∂μ := by
  let G := continuousWeightedKernel a c ha hc haK
  have hG : Integrable G μ := G.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace G)
  refine ⟨∫ x, G x ∂μ, ?_, ?_⟩
  · apply integral_weighted_kernels_mem_closed_polynomials hK hKc μ G hG
    exact Filter.Eventually.of_forall fun x => ⟨a x, haK x, c x, fun z => rfl⟩
  · intro z
    exact ContinuousMap.integral_apply hG z
end RungeTheorem

namespace RungeTheorem
open MeasureTheory Set
/-- A weighted kernel integrated along a compact real interval whose poles avoid K is
an element of the closed polynomial subspace. The interval integral is transported
from the finite measure on the compact interval subtype. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem interval_kernel_integral {K : Set ℂ} (hK : IsCompact K)
    (hKc : IsConnected Kᶜ) [CompactSpace K] {l r : ℝ} (hlr : l ≤ r)
    (a c : ℝ → ℂ) (ha : ContinuousOn a (Icc l r)) (hc : ContinuousOn c (Icc l r))
    (haK : ∀ t ∈ Icc l r, a t ∉ K) :
    ∃ F ∈ (polynomialMap K).range.topologicalClosure,
      ∀ z : K, F z = ∫ t in l..r, c t * (a t - z)⁻¹ := by
  let α := Icc l r
  letI : CompactSpace α := isCompact_iff_compactSpace.mp isCompact_Icc
  letI : MeasureSpace α := Measure.Subtype.measureSpace
  letI : IsFiniteMeasure (volume : Measure α) := ⟨by
    rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top⟩
  obtain ⟨F, hF, hval⟩ := compact_kernel_integral hK hKc (volume : Measure α)
    (fun t => a t) (fun t => c t) ha.restrict hc.restrict (fun t => haK t t.property)
  refine ⟨F, hF, fun z => ?_⟩
  rw [hval z, intervalIntegral.integral_of_le hlr, ← integral_Icc_eq_integral_Ioc]
  exact integral_subtype (s := Icc l r) measurableSet_Icc (fun t => c t * (a t - z)⁻¹)
end RungeTheorem

namespace RungeTheorem
open MeasureTheory Set
/-- A finite sum of interval-integrated exterior kernels represents a uniformly
polynomial-approximable function on K. Each edge integral lies in the closed
polynomial subspace, and the subspace is closed under finite sums. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem polyApprox_of_interval_kernels {K : Set ℂ} (hK : IsCompact K)
    (hKc : IsConnected Kᶜ) [CompactSpace K] {ι : Type*} (s : Finset ι)
    (l r : ι → ℝ) (a c : ι → ℝ → ℂ)
    (hlr : ∀ i ∈ s, l i ≤ r i)
    (ha : ∀ i ∈ s, ContinuousOn (a i) (Icc (l i) (r i)))
    (hc : ∀ i ∈ s, ContinuousOn (c i) (Icc (l i) (r i)))
    (haK : ∀ i ∈ s, ∀ t ∈ Icc (l i) (r i), a i t ∉ K)
    {f : ℂ → ℂ} (hf : ContinuousOn f K)
    (hrep : ∀ z : K, (∑ i ∈ s, ∫ t in (l i)..(r i), c i t * (a i t - z)⁻¹) = f z) :
    PolyApprox K f := by
  classical
  have hex : ∀ i ∈ s, ∃ F ∈ (polynomialMap K).range.topologicalClosure,
      ∀ z : K, F z = ∫ t in (l i)..(r i), c i t * (a i t - z)⁻¹ := by
    intro i hi
    exact interval_kernel_integral hK hKc (hlr i hi) (a i) (c i) (ha i hi) (hc i hi) (haK i hi)
  have hex' : ∀ i, ∃ F : C(K, ℂ), i ∈ s →
      F ∈ (polynomialMap K).range.topologicalClosure ∧
      ∀ z : K, F z = ∫ t in (l i)..(r i), c i t * (a i t - z)⁻¹ := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨F, hF, hv⟩ := hex i hi
      exact ⟨F, fun _ => ⟨hF, hv⟩⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose F hF using hex'
  apply (polyApprox_iff_mem_closure hK f hf).mpr
  have hsum : (∑ i ∈ s, F i) ∈ (polynomialMap K).range.topologicalClosure := by
    exact Submodule.sum_mem _ fun i hi => (hF i hi).1
  convert hsum using 1
  ext z
  simp only [ContinuousMap.sum_apply]
  change f z = ∑ i ∈ s, F i z
  rw [← hrep z]
  apply Finset.sum_congr rfl
  intro i hi
  exact ((hF i hi).2 z).symm
end RungeTheorem
