import RungeTheorem.UnitSquare
open Set
open scoped Interval
/-- An affine change of variables removes the scale factor from an interval integral. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem affine_integral (r c : ℝ) (hr : r ≠ 0) (g : ℝ → ℂ) :
    (∫ x : ℝ in (c-r)..(c+r), (r:ℂ)⁻¹ * g ((x-c)/r)) = ∫ t : ℝ in (-1:ℝ)..1, g t := by
  let f : ℝ → ℂ := fun x => (r:ℂ)⁻¹ * g ((x-c)/r)
  have hh := intervalIntegral.integral_comp_mul_add f hr c (a := (-1:ℝ)) (b := 1)
  have hf : (fun t : ℝ => f (r*t+c)) = fun t => (r:ℂ)⁻¹ * g t := by
    funext t
    dsimp [f]
    congr 2
    field_simp
    <;> ring
  rw [hf, intervalIntegral.integral_const_mul] at hh
  simp only [mul_neg, mul_one, neg_mul, one_mul] at hh
  have hc : (r:ℂ) ≠ 0 := by exact_mod_cast hr
  have := congrArg (fun z : ℂ => (r:ℂ) * z) hh
  simp only [Complex.real_smul, ← Complex.ofReal_inv, mul_assoc, mul_inv_cancel₀ hc, one_mul] at this
  simpa [f, sub_eq_add_neg, add_comm, hr] using this.symm

/-- The horizontal Cauchy kernel scales about its pole. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem horiz (r : ℝ) (z : ℂ) (hr : r ≠ 0) (x k : ℝ) :
  ((x:ℂ) + ((z.im+r*k):ℝ) * Complex.I-z)⁻¹ =
    (r:ℂ)⁻¹ * (((((x-z.re)/r:ℝ):ℂ) + (k:ℂ)*Complex.I)⁻¹) := by
  have hc : (r:ℂ) ≠ 0 := by exact_mod_cast hr
  have hh : (x:ℂ) + ((z.im+r*k):ℝ) * Complex.I-z =
      (r:ℂ) * (((((x-z.re)/r:ℝ):ℂ) + (k:ℂ)*Complex.I)) := by
    push_cast
    field_simp
    linear_combination Complex.re_add_im z
  rw [hh, mul_inv_rev]
  ring

/-- The vertical Cauchy kernel scales about its pole. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem vert (r : ℝ) (z : ℂ) (hr : r ≠ 0) (y k : ℝ) :
  (((z.re+r*k:ℝ):ℂ) + (y:ℂ)*Complex.I-z)⁻¹ =
    (r:ℂ)⁻¹ * (((k:ℂ) + ((((y-z.im)/r:ℝ):ℂ))*Complex.I)⁻¹) := by
  have hc : (r:ℂ) ≠ 0 := by exact_mod_cast hr
  have hh : (((z.re+r*k:ℝ):ℂ) + (y:ℂ)*Complex.I-z) =
      (r:ℂ) * ((k:ℂ) + ((((y-z.im)/r:ℝ):ℂ))*Complex.I) := by
    push_cast
    field_simp
    linear_combination Complex.re_add_im z
  rw [hh, mul_inv_rev]
  ring
/-- The Cauchy kernel has integral 2πi around any nondegenerate square centered at its pole; scale and translate the unit-square computation. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem square_kernel (r : ℝ) (z : ℂ) (hr : r ≠ 0) :
    (∫ x : ℝ in (z.re-r)..(z.re+r), ((x:ℂ) + ((z.im-r):ℝ)*Complex.I-z)⁻¹) -
    (∫ x : ℝ in (z.re-r)..(z.re+r), ((x:ℂ) + ((z.im+r):ℝ)*Complex.I-z)⁻¹) +
    Complex.I * (∫ y : ℝ in (z.im-r)..(z.im+r), (((z.re+r:ℝ):ℂ) + (y:ℂ)*Complex.I-z)⁻¹) -
    Complex.I * (∫ y : ℝ in (z.im-r)..(z.im+r), (((z.re-r:ℝ):ℂ) + (y:ℂ)*Complex.I-z)⁻¹) =
    2 * Real.pi * Complex.I := by
  have hhor (k : ℝ) :
      (∫ x : ℝ in (z.re-r)..(z.re+r), ((x:ℂ) + ((z.im+r*k):ℝ)*Complex.I-z)⁻¹) =
      ∫ t : ℝ in (-1:ℝ)..1, ((t:ℂ) + (k:ℂ)*Complex.I)⁻¹ := by
    calc
      _ = ∫ x : ℝ in (z.re-r)..(z.re+r), (r:ℂ)⁻¹ * (((((x-z.re)/r:ℝ):ℂ) + (k:ℂ)*Complex.I)⁻¹) := by
        apply intervalIntegral.integral_congr
        intro x _
        exact horiz r z hr x k
      _ = _ := affine_integral r z.re hr (fun t => ((t:ℂ) + (k:ℂ)*Complex.I)⁻¹)
  have hver (k : ℝ) :
      (∫ y : ℝ in (z.im-r)..(z.im+r), (((z.re+r*k:ℝ):ℂ) + (y:ℂ)*Complex.I-z)⁻¹) =
      ∫ t : ℝ in (-1:ℝ)..1, ((k:ℂ) + (t:ℂ)*Complex.I)⁻¹ := by
    calc
      _ = ∫ y : ℝ in (z.im-r)..(z.im+r), (r:ℂ)⁻¹ * (((k:ℂ) + ((((y-z.im)/r:ℝ):ℂ))*Complex.I)⁻¹) := by
        apply intervalIntegral.integral_congr
        intro y _
        exact vert r z hr y k
      _ = _ := affine_integral r z.im hr (fun t => ((k:ℂ) + (t:ℂ)*Complex.I)⁻¹)
  have h1 := hhor (-1)
  have h2 := hhor 1
  have h3 := hver 1
  have h4 := hver (-1)
  simp only [mul_neg, mul_one, one_mul, neg_one_mul, Complex.ofReal_neg, Complex.ofReal_one,
    neg_mul, sub_eq_add_neg] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]
  simpa only [sub_eq_add_neg] using unit_square_kernel
