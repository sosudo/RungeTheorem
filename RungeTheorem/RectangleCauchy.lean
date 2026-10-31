import RungeTheorem.RectanglePole
open Set
open scoped Interval

/-- Rectangle boundary integration is additive when the edge restrictions are interval integrable. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem rectB_add (f g : ℂ → ℂ) (l r b t : ℝ)
    (hfb : IntervalIntegrable (fun x : ℝ => f (x+b*Complex.I)) MeasureTheory.volume l r)
    (hft : IntervalIntegrable (fun x : ℝ => f (x+t*Complex.I)) MeasureTheory.volume l r)
    (hfr : IntervalIntegrable (fun y : ℝ => f (r+y*Complex.I)) MeasureTheory.volume b t)
    (hfl : IntervalIntegrable (fun y : ℝ => f (l+y*Complex.I)) MeasureTheory.volume b t)
    (hgb : IntervalIntegrable (fun x : ℝ => g (x+b*Complex.I)) MeasureTheory.volume l r)
    (hgt : IntervalIntegrable (fun x : ℝ => g (x+t*Complex.I)) MeasureTheory.volume l r)
    (hgr : IntervalIntegrable (fun y : ℝ => g (r+y*Complex.I)) MeasureTheory.volume b t)
    (hgl : IntervalIntegrable (fun y : ℝ => g (l+y*Complex.I)) MeasureTheory.volume b t) :
    rectB (fun w => f w + g w) l r b t = rectB f l r b t + rectB g l r b t := by
  simp only [rectB, intervalIntegral.integral_add hfb hgb, intervalIntegral.integral_add hft hgt,
    intervalIntegral.integral_add hfr hgr, intervalIntegral.integral_add hfl hgl]
  ring

/-- Rectangle boundary integration commutes with multiplication by a constant. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem rectB_const_mul (f : ℂ → ℂ) (c : ℂ) (l r b t : ℝ) :
    rectB (fun w => c*f w) l r b t = c * rectB f l r b t := by
  simp only [rectB, intervalIntegral.integral_const_mul]
  ring

/-- The removable difference quotient is integrable on horizontal edges in the holomorphic domain. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem dslope_horiz_integrable {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (z : ℂ) (hz : z ∈ U) (l r b t y : ℝ)
    (hrect : ([[l,r]] ×ℂ [[b,t]]) ⊆ U) (hy : y ∈ [[b,t]]) :
    IntervalIntegrable (fun x : ℝ => dslope f z ((x:ℂ)+y*Complex.I)) MeasureTheory.volume l r := by
  have hd := ((Complex.differentiableOn_dslope (hU.mem_nhds hz)).mpr hf).continuousOn
  apply ContinuousOn.intervalIntegrable
  apply hd.comp (by fun_prop)
  intro x hx
  apply hrect
  simp only [Complex.mem_reProdIm, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
    Complex.add_im, Complex.mul_im, zero_mul, zero_add]
  exact ⟨hx, hy⟩

/-- The removable difference quotient is integrable on vertical edges in the holomorphic domain. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem dslope_vert_integrable {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (z : ℂ) (hz : z ∈ U) (l r b t x : ℝ)
    (hrect : ([[l,r]] ×ℂ [[b,t]]) ⊆ U) (hx : x ∈ [[l,r]]) :
    IntervalIntegrable (fun y : ℝ => dslope f z ((x:ℂ)+y*Complex.I)) MeasureTheory.volume b t := by
  have hd := ((Complex.differentiableOn_dslope (hU.mem_nhds hz)).mpr hf).continuousOn
  apply ContinuousOn.intervalIntegrable
  apply hd.comp (by fun_prop)
  intro y hy
  apply hrect
  simp only [Complex.mem_reProdIm, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
    Complex.add_im, Complex.mul_im, zero_mul, zero_add]
  exact ⟨hx, hy⟩

/-- For a holomorphic function, its weighted Cauchy kernel integral around a rectangle enclosing the pole equals 2πi times the function value; subtract the removable difference quotient. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem rectangle_cauchy (U : Set ℂ) (hU : IsOpen U) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f U) (z : ℂ) (l r b t : ℝ)
    (hrect : ([[l,r]] ×ℂ [[b,t]]) ⊆ U)
    (hl : l < z.re) (hr : z.re < r) (hb : b < z.im) (ht : z.im < t) :
    rectB (fun w => f w * (w-z)⁻¹) l r b t = (2 * Real.pi * Complex.I) * f z := by
  have hz : z ∈ U := hrect (by
    simp only [Complex.mem_reProdIm, Set.mem_uIcc]
    exact ⟨Or.inl ⟨hl.le, hr.le⟩, Or.inl ⟨hb.le, ht.le⟩⟩)
  let d := dslope f z
  let k : ℂ → ℂ := fun w => (w-z)⁻¹
  have hdb := dslope_horiz_integrable hU hf z hz l r b t b hrect Set.left_mem_uIcc
  have hdt := dslope_horiz_integrable hU hf z hz l r b t t hrect Set.right_mem_uIcc
  have hdl := dslope_vert_integrable hU hf z hz l r b t l hrect Set.left_mem_uIcc
  have hdr := dslope_vert_integrable hU hf z hz l r b t r hrect Set.right_mem_uIcc
  have hkb := (horizontal_integrable z b (ne_of_lt hb) l r).const_mul (f z)
  have hkt := (horizontal_integrable z t (ne_of_gt ht) l r).const_mul (f z)
  have hkl := (vertical_integrable z l (ne_of_lt hl) b t).const_mul (f z)
  have hkr := (vertical_integrable z r (ne_of_gt hr) b t).const_mul (f z)
  have hreg : rectB d l r b t = 0 := by
    have h := RungeTheorem.rectangle_dslope_integral_eq_zero hU hf ⟨l,b⟩ ⟨r,t⟩ z hz (by simpa using hrect)
    simpa [rectB, d] using h
  have hk : rectB k l r b t = 2 * Real.pi * Complex.I := rectangle_kernel_pole z l r b t hl hr hb ht
  have hadd : rectB (fun w => d w + f z * k w) l r b t = (2 * Real.pi * Complex.I) * f z := by
    rw [rectB_add _ _ _ _ _ _ hdb hdt hdr hdl hkb hkt hkr hkl, rectB_const_mul, hreg, hk]
    ring
  have heq (w : ℂ) (hw : w ≠ z) : f w * (w-z)⁻¹ = d w + f z * k w := by
    dsimp [d,k]
    rw [dslope_of_ne _ hw, slope_def_field, div_eq_mul_inv]
    ring
  have hbot (x : ℝ) : (x:ℂ) + b*Complex.I ≠ z := by
    intro he
    have hi := congrArg Complex.im he
    simp at hi
    linarith
  have htop (x : ℝ) : (x:ℂ) + t*Complex.I ≠ z := by
    intro he
    have hi := congrArg Complex.im he
    simp at hi
    linarith
  have hleft (y : ℝ) : (l:ℂ) + y*Complex.I ≠ z := by
    intro he
    have hi := congrArg Complex.re he
    simp at hi
    linarith
  have hright (y : ℝ) : (r:ℂ) + y*Complex.I ≠ z := by
    intro he
    have hi := congrArg Complex.re he
    simp at hi
    linarith
  have hb' : (∫ x : ℝ in l..r, f (x+b*Complex.I) * (x+b*Complex.I-z)⁻¹) =
      ∫ x : ℝ in l..r, d (x+b*Complex.I) + f z * k (x+b*Complex.I) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact heq _ (hbot x)
  have ht' : (∫ x : ℝ in l..r, f (x+t*Complex.I) * (x+t*Complex.I-z)⁻¹) =
      ∫ x : ℝ in l..r, d (x+t*Complex.I) + f z * k (x+t*Complex.I) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact heq _ (htop x)
  have hl' : (∫ y : ℝ in b..t, f (l+y*Complex.I) * (l+y*Complex.I-z)⁻¹) =
      ∫ y : ℝ in b..t, d (l+y*Complex.I) + f z * k (l+y*Complex.I) := by
    apply intervalIntegral.integral_congr
    intro y _
    exact heq _ (hleft y)
  have hr' : (∫ y : ℝ in b..t, f (r+y*Complex.I) * (r+y*Complex.I-z)⁻¹) =
      ∫ y : ℝ in b..t, d (r+y*Complex.I) + f z * k (r+y*Complex.I) := by
    apply intervalIntegral.integral_congr
    intro y _
    exact heq _ (hright y)
  unfold rectB at ⊢ hadd
  rw [hb', ht', hl', hr']
  exact hadd
