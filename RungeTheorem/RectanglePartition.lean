import RungeTheorem.ScaledSquare
open Set
open scoped Interval
/-- Oriented rectangle boundary integral written as four interval integrals. -/
@[blueprint "RungeTheorem.MainTheorem"]
noncomputable def rectB (f : ℂ → ℂ) (l r b t : ℝ) : ℂ :=
 (∫ x : ℝ in l..r, f (x+b*Complex.I)) - (∫ x : ℝ in l..r, f (x+t*Complex.I)) +
 Complex.I * (∫ y : ℝ in b..t, f (r+y*Complex.I)) - Complex.I * (∫ y : ℝ in b..t, f (l+y*Complex.I))

/-- A vertical cut adds rectangle boundary integrals; shared edges cancel. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem splitX (f : ℂ → ℂ) (l m r b t : ℝ)
  (hbl : IntervalIntegrable (fun x : ℝ => f (x+b*Complex.I)) MeasureTheory.volume l m)
  (hbr : IntervalIntegrable (fun x : ℝ => f (x+b*Complex.I)) MeasureTheory.volume m r)
  (htl : IntervalIntegrable (fun x : ℝ => f (x+t*Complex.I)) MeasureTheory.volume l m)
  (htr : IntervalIntegrable (fun x : ℝ => f (x+t*Complex.I)) MeasureTheory.volume m r) :
  rectB f l r b t = rectB f l m b t + rectB f m r b t := by
  unfold rectB
  rw [← intervalIntegral.integral_add_adjacent_intervals hbl hbr,
      ← intervalIntegral.integral_add_adjacent_intervals htl htr]
  ring

/-- A horizontal cut adds rectangle boundary integrals; shared edges cancel. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem splitY (f : ℂ → ℂ) (l r b m t : ℝ)
  (hll : IntervalIntegrable (fun y : ℝ => f (l+y*Complex.I)) MeasureTheory.volume b m)
  (hlr : IntervalIntegrable (fun y : ℝ => f (l+y*Complex.I)) MeasureTheory.volume m t)
  (hrl : IntervalIntegrable (fun y : ℝ => f (r+y*Complex.I)) MeasureTheory.volume b m)
  (hrr : IntervalIntegrable (fun y : ℝ => f (r+y*Complex.I)) MeasureTheory.volume m t) :
  rectB f l r b t = rectB f l r b m + rectB f l r m t := by
  unfold rectB
  rw [← intervalIntegral.integral_add_adjacent_intervals hll hlr,
      ← intervalIntegral.integral_add_adjacent_intervals hrl hrr]
  ring
/-- A rectangle splits into a center rectangle and four non-overlapping boundary bands; adjacent edges cancel. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem annulus_partition (f : ℂ → ℂ) (l l' r' r b b' t' t : ℝ)
  (hl : ∀ a c, IntervalIntegrable (fun y : ℝ => f (l+y*Complex.I)) MeasureTheory.volume a c)
  (hr : ∀ a c, IntervalIntegrable (fun y : ℝ => f (r+y*Complex.I)) MeasureTheory.volume a c)
  (hb : ∀ a c, IntervalIntegrable (fun x : ℝ => f (x+b'*Complex.I)) MeasureTheory.volume a c)
  (ht : ∀ a c, IntervalIntegrable (fun x : ℝ => f (x+t'*Complex.I)) MeasureTheory.volume a c) :
  rectB f l r b t = rectB f l r b b' + rectB f l r t' t +
    rectB f l l' b' t' + rectB f r' r b' t' + rectB f l' r' b' t' := by
  have h1 := splitY f l r b b' t (hl _ _) (hl _ _) (hr _ _) (hr _ _)
  have h2 := splitY f l r b' t' t (hl _ _) (hl _ _) (hr _ _) (hr _ _)
  have h3 := splitX f l l' r b' t' (hb _ _) (hb _ _) (ht _ _) (ht _ _)
  have h4 := splitX f l' r' r b' t' (hb _ _) (hb _ _) (ht _ _) (ht _ _)
  linear_combination h1 + h2 + h3 + h4
