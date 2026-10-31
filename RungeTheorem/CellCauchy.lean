import RungeTheorem.UniformClosure

open Set
open scoped Topology Interval

namespace RungeTheorem
/-- The integral of the Cauchy kernel weighted by a holomorphic function around a
rectangle avoiding its pole vanishes. This is Cauchy-Goursat applied to the quotient. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem rectangle_kernel_integral_eq_zero {U : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (a b z : ℂ) (hrect : ([[a.re, b.re]] ×ℂ [[a.im, b.im]]) ⊆ U)
    (hz : z ∉ ([[a.re, b.re]] ×ℂ [[a.im, b.im]])) :
    (∫ x : ℝ in a.re..b.re, f (x + a.im * Complex.I) * (x + a.im * Complex.I - z)⁻¹) -
      (∫ x : ℝ in a.re..b.re, f (x + b.im * Complex.I) * (x + b.im * Complex.I - z)⁻¹) +
      Complex.I * (∫ y : ℝ in a.im..b.im, f (b.re + y * Complex.I) * (b.re + y * Complex.I - z)⁻¹) -
      Complex.I * (∫ y : ℝ in a.im..b.im, f (a.re + y * Complex.I) * (a.re + y * Complex.I - z)⁻¹) = 0 := by
  have hd : DifferentiableOn ℂ (fun w => f w * (w-z)⁻¹)
      ([[a.re, b.re]] ×ℂ [[a.im, b.im]]) := by
    apply (hf.mono hrect).mul
    apply DifferentiableOn.inv (differentiableOn_id.sub (differentiableOn_const z))
    intro w hw
    apply sub_ne_zero.mpr
    intro h
    change w = z at h
    exact hz (h ▸ hw)
  simpa only [smul_eq_mul] using Complex.integral_boundary_rect_eq_zero_of_differentiableOn _ a b hd
/-- The removable difference quotient of a holomorphic function has zero integral around
any closed rectangle contained in its domain. This is the regular part of the Cauchy kernel
when the pole lies inside the rectangle. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem rectangle_dslope_integral_eq_zero {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (a b z : ℂ) (hz : z ∈ U)
    (hrect : ([[a.re, b.re]] ×ℂ [[a.im, b.im]]) ⊆ U) :
    (∫ x : ℝ in a.re..b.re, dslope f z (x + a.im * Complex.I)) -
      (∫ x : ℝ in a.re..b.re, dslope f z (x + b.im * Complex.I)) +
      Complex.I * (∫ y : ℝ in a.im..b.im, dslope f z (b.re + y * Complex.I)) -
      Complex.I * (∫ y : ℝ in a.im..b.im, dslope f z (a.re + y * Complex.I)) = 0 := by
  have hd : DifferentiableOn ℂ (dslope f z) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds hz)).mpr hf
  simpa only [smul_eq_mul] using
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn (dslope f z) a b (hd.mono hrect)
end RungeTheorem
