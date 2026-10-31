import RungeTheorem.CellCauchy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open Set
open scoped Interval
/-- Integral of the Cauchy kernel along the bottom of the unit square. The odd real part vanishes, and the imaginary part is the arctangent integral. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem lower_kernel : (∫ x : ℝ in (-1 : ℝ)..1, ((x : ℂ) - Complex.I)⁻¹) = (Real.pi / 2 : ℝ) * Complex.I := by
  let f : ℝ → ℂ := fun x => ((x : ℂ) - Complex.I)⁻¹
  have hn (x : ℝ) : (x : ℂ) - Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
  have hc : Continuous f := by
    exact (Complex.continuous_ofReal.sub continuous_const).inv₀ hn
  have hi : IntervalIntegrable f MeasureTheory.volume (-1) 1 := hc.intervalIntegrable _ _
  have hr : (∫ x : ℝ in (-1 : ℝ)..1, (f x).re) = 0 := by
    have hs := intervalIntegral.integral_comp_neg (fun x : ℝ => (f x).re) (a := (-1:ℝ)) (b := 1)
    have hf : (fun x : ℝ => (f (-x)).re) = fun x => -(f x).re := by
      funext x
      simp [f, Complex.inv_re, Complex.normSq_apply]
      ring_nf
    rw [hf, intervalIntegral.integral_neg] at hs
    simp only [neg_neg] at hs
    linarith
  have him : (∫ x : ℝ in (-1 : ℝ)..1, (f x).im) = Real.pi / 2 := by
    have hf : (fun x : ℝ => (f x).im) = fun x => (1 + x ^ 2)⁻¹ := by
      funext x
      simp [f, Complex.inv_im, Complex.normSq_apply, div_eq_mul_inv, pow_two, add_comm]
    rw [hf, integral_inv_one_add_sq, Real.arctan_neg, Real.arctan_one]
    ring
  apply Complex.ext
  · simpa [f] using (Complex.reCLM.intervalIntegral_comp_comm hi).symm.trans hr
  · simpa [f] using (Complex.imCLM.intervalIntegral_comp_comm hi).symm.trans him

/-- The Cauchy kernel integral around the unit square is 2πi. The four sides are rotations or reflections of the bottom side. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem unit_square_kernel :
    (∫ x : ℝ in (-1:ℝ)..1, ((x:ℂ) - Complex.I)⁻¹) -
    (∫ x : ℝ in (-1:ℝ)..1, ((x:ℂ) + Complex.I)⁻¹) +
    Complex.I * (∫ y : ℝ in (-1:ℝ)..1, (1 + (y:ℂ) * Complex.I)⁻¹) -
    Complex.I * (∫ y : ℝ in (-1:ℝ)..1, (-1 + (y:ℂ) * Complex.I)⁻¹) =
      2 * Real.pi * Complex.I := by
  let f : ℝ → ℂ := fun x => ((x:ℂ) - Complex.I)⁻¹
  have hbase : (∫ x : ℝ in (-1:ℝ)..1, f x) = (Real.pi / 2 : ℝ) * Complex.I := by
    exact lower_kernel
  have hneg : (∫ x : ℝ in (-1:ℝ)..1, f (-x)) = ∫ x : ℝ in (-1:ℝ)..1, f x := by
    simpa using intervalIntegral.integral_comp_neg f (a := (-1:ℝ)) (b := 1)
  have ha (x : ℝ) : ((x:ℂ) + Complex.I)⁻¹ = -f (-x) := by
    dsimp [f]
    push_cast
    have hh : -(↑x + Complex.I) = -(↑x : ℂ) - Complex.I := by ring
    rw [← hh, inv_neg, neg_neg]
  have hb (x : ℝ) : Complex.I * (1 + (x:ℂ) * Complex.I)⁻¹ = f x := by
    dsimp [f]
    have hh : 1 + (x:ℂ) * Complex.I = Complex.I * ((x:ℂ) - Complex.I) := by
      simp [mul_sub, Complex.I_mul_I, mul_comm, add_comm]
    rw [hh, mul_inv_rev, Complex.inv_I]
    calc
      Complex.I * ((↑x - Complex.I)⁻¹ * -Complex.I) = (↑x - Complex.I)⁻¹ * (-(Complex.I * Complex.I)) := by ring
      _ = _ := by simp
  have hd (x : ℝ) : Complex.I * (-1 + (x:ℂ) * Complex.I)⁻¹ = -f (-x) := by
    have hh : -1 + (x:ℂ) * Complex.I = Complex.I * ((x:ℂ) + Complex.I) := by
      simp [mul_add, Complex.I_mul_I, mul_comm, add_comm]
    rw [hh, mul_inv_rev, Complex.inv_I]
    calc
      Complex.I * ((↑x + Complex.I)⁻¹ * -Complex.I) = (↑x + Complex.I)⁻¹ * (-(Complex.I * Complex.I)) := by ring
      _ = _ := by simp [ha]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  simp_rw [ha, hb, hd, intervalIntegral.integral_neg, hneg]
  change _ = _
  rw [hbase]
  push_cast
  ring
