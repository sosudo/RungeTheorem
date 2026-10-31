import RungeTheorem.RectanglePartition
open Set
open scoped Interval

/-- A rectangle boundary kernel integral vanishes if the pole is outside. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem kernel_rect_zero (z : ℂ) (l r b t : ℝ)
    (hz : z ∉ ([[l,r]] ×ℂ [[b,t]])) : rectB (fun w => (w-z)⁻¹) l r b t = 0 := by
  have h := RungeTheorem.rectangle_kernel_integral_eq_zero
    (U := Set.univ) (f := fun _ => (1:ℂ)) (differentiableOn_const 1)
    ⟨l,b⟩ ⟨r,t⟩ z (Set.subset_univ _) (by simpa using hz)
  simpa [rectB] using h

/-- The kernel restricted to a vertical line not through the pole is interval integrable. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem vertical_integrable (z : ℂ) (x : ℝ) (hx : x ≠ z.re) (a b : ℝ) :
    IntervalIntegrable (fun y : ℝ => (((x:ℂ)+y*Complex.I)-z)⁻¹) MeasureTheory.volume a b := by
  apply Continuous.intervalIntegrable
  apply Continuous.inv₀
  · fun_prop
  · intro y h
    apply hx
    have := congrArg Complex.re h
    exact sub_eq_zero.mp (by simpa using this)

/-- The kernel restricted to a horizontal line not through the pole is interval integrable. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem horizontal_integrable (z : ℂ) (y : ℝ) (hy : y ≠ z.im) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => (((x:ℂ)+y*Complex.I)-z)⁻¹) MeasureTheory.volume a b := by
  apply Continuous.intervalIntegrable
  apply Continuous.inv₀
  · fun_prop
  · intro x h
    apply hy
    have := congrArg Complex.im h
    exact sub_eq_zero.mp (by simpa using this)

/-- The oriented Cauchy kernel integral around a rectangle containing its pole in its interior is 2πi, by partitioning into a centered square and four pole-free bands. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem rectangle_kernel_pole (z : ℂ) (l r b t : ℝ)
    (hl : l < z.re) (hr : z.re < r) (hb : b < z.im) (ht : z.im < t) :
    rectB (fun w => (w-z)⁻¹) l r b t = 2 * Real.pi * Complex.I := by
  let δ := min (min (z.re-l) (r-z.re)) (min (z.im-b) (t-z.im)) / 2
  have hd : 0 < δ := by dsimp [δ]; exact div_pos (lt_min (lt_min (sub_pos.mpr hl) (sub_pos.mpr hr)) (lt_min (sub_pos.mpr hb) (sub_pos.mpr ht))) (by norm_num)
  have h1 : l < z.re-δ := by dsimp [δ]; have := min_le_left (min (z.re-l) (r-z.re)) (min (z.im-b) (t-z.im)); have := min_le_left (z.re-l) (r-z.re); linarith
  have h2 : z.re+δ < r := by dsimp [δ]; have := min_le_left (min (z.re-l) (r-z.re)) (min (z.im-b) (t-z.im)); have := min_le_right (z.re-l) (r-z.re); linarith
  have h3 : b < z.im-δ := by dsimp [δ]; have := min_le_right (min (z.re-l) (r-z.re)) (min (z.im-b) (t-z.im)); have := min_le_left (z.im-b) (t-z.im); linarith
  have h4 : z.im+δ < t := by dsimp [δ]; have := min_le_right (min (z.re-l) (r-z.re)) (min (z.im-b) (t-z.im)); have := min_le_right (z.im-b) (t-z.im); linarith
  have hlint := vertical_integrable z l (ne_of_lt hl)
  have hrint := vertical_integrable z r (ne_of_gt hr)
  have hbint := horizontal_integrable z (z.im-δ) (by linarith)
  have htint := horizontal_integrable z (z.im+δ) (by linarith)
  have hp := annulus_partition (fun w => (w-z)⁻¹) l (z.re-δ) (z.re+δ) r b (z.im-δ) (z.im+δ) t hlint hrint hbint htint
  have hbzero : rectB (fun w => (w-z)⁻¹) l r b (z.im-δ) = 0 := by
    apply kernel_rect_zero
    simp only [Complex.mem_reProdIm, Set.mem_uIcc, not_and_or]
    right
    intro h
    rcases h with h | h <;> linarith
  have htzero : rectB (fun w => (w-z)⁻¹) l r (z.im+δ) t = 0 := by
    apply kernel_rect_zero
    simp only [Complex.mem_reProdIm, Set.mem_uIcc, not_and_or]
    right
    intro h
    rcases h with h | h <;> linarith
  have hlzero : rectB (fun w => (w-z)⁻¹) l (z.re-δ) (z.im-δ) (z.im+δ) = 0 := by
    apply kernel_rect_zero
    simp only [Complex.mem_reProdIm, Set.mem_uIcc, not_and_or]
    left
    intro h
    rcases h with h | h <;> linarith
  have hrzero : rectB (fun w => (w-z)⁻¹) (z.re+δ) r (z.im-δ) (z.im+δ) = 0 := by
    apply kernel_rect_zero
    simp only [Complex.mem_reProdIm, Set.mem_uIcc, not_and_or]
    left
    intro h
    rcases h with h | h <;> linarith
  have hs : rectB (fun w => (w-z)⁻¹) (z.re-δ) (z.re+δ) (z.im-δ) (z.im+δ) = 2 * Real.pi * Complex.I := by
    exact square_kernel δ z (ne_of_gt hd)
  rw [hbzero, htzero, hlzero, hrzero, hs] at hp
  simpa using hp
