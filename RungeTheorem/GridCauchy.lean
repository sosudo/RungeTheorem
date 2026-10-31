import RungeTheorem.RectangleCauchy
import RungeTheorem.GridDense
import RungeTheorem.EdgeAssembly
open Set
open scoped BigOperators Interval
namespace RungeTheorem

/-- The grid cell boundary integral agrees with the oriented rectangle integral. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem grid_rectangle_eq (n : ℕ) (i : Fin 2 → ℤ) (g : ℂ → ℂ) :
  gridCellBoundaryIntegral n i g = rectB g ((i 0 : ℝ)/n) (((i 0 : ℝ)+1)/n) ((i 1 : ℝ)/n) (((i 1 : ℝ)+1)/n) := by
  rw [gridCellBoundaryIntegral, grid_face_integrals_rectangle]
  simp only [rectB, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_intCast]
  ring

/-- A grid cell contributes 2πi times the function value when the pole lies strictly inside it. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem gridCellCauchy_interior (n : ℕ) (i : Fin 2 → ℤ) (U : Set ℂ) (hU : IsOpen U)
  (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f U) (z : ℂ)
  (hrect : ([[((i 0:ℝ)/n), (((i 0:ℝ)+1)/n)]] ×ℂ
    [[((i 1:ℝ)/n), (((i 1:ℝ)+1)/n)]]) ⊆ U)
  (hl : ((i 0:ℝ)/n) < z.re) (hr : z.re < (((i 0:ℝ)+1)/n))
  (hb : ((i 1:ℝ)/n) < z.im) (ht : z.im < (((i 1:ℝ)+1)/n)) :
  gridCellBoundaryIntegral n i (fun w => f w * (w-z)⁻¹) = (2 * Real.pi * Complex.I) * f z := by
  rw [grid_rectangle_eq]
  exact rectangle_cauchy U hU f hf z _ _ _ _ hrect hl hr hb ht

/-- A grid cell contributes zero when the pole lies outside it. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem gridCellCauchy_exterior (n : ℕ) (i : Fin 2 → ℤ) (U : Set ℂ)
  (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f U) (z : ℂ)
  (hrect : ([[((i 0:ℝ)/n), (((i 0:ℝ)+1)/n)]] ×ℂ
    [[((i 1:ℝ)/n), (((i 1:ℝ)+1)/n)]]) ⊆ U)
  (hz : z ∉ ([[((i 0:ℝ)/n), (((i 0:ℝ)+1)/n)]] ×ℂ
    [[((i 1:ℝ)/n), (((i 1:ℝ)+1)/n)]])) :
  gridCellBoundaryIntegral n i (fun w => f w * (w-z)⁻¹) = 0 := by
  rw [grid_rectangle_eq]
  have h := rectangle_kernel_integral_eq_zero hf ⟨((i 0:ℝ)/n), ((i 1:ℝ)/n)⟩
    ⟨(((i 0:ℝ)+1)/n), (((i 1:ℝ)+1)/n)⟩ z (by simpa using hrect) (by simpa using hz)
  simpa [rectB] using h
end RungeTheorem

namespace RungeTheorem
/-- Coordinate grid boxes coincide with the corresponding complex rectangles. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem grid_box_eq_rectangle (n : ℕ) [NeZero n] (i : Fin 2 → ℤ) :
    complexGridCoordinates ⁻¹' (BoxIntegral.unitPartition.box n i).Icc =
      ([[((i 0 : ℝ) / n), (((i 0 : ℝ) + 1) / n)]] ×ℂ
        [[((i 1 : ℝ) / n), (((i 1 : ℝ) + 1) / n)]]) := by
  ext z
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  simp only [mem_preimage, BoxIntegral.Box.Icc_eq_pi, Set.mem_pi, mem_univ,
    true_implies, BoxIntegral.unitPartition.box_lower, BoxIntegral.unitPartition.box_upper,
    Complex.mem_reProdIm, Set.uIcc_of_le (by gcongr; linarith : (i 0 : ℝ) / n ≤ ((i 0 : ℝ) + 1) / n),
    Set.uIcc_of_le (by gcongr; linarith : (i 1 : ℝ) / n ≤ ((i 1 : ℝ) + 1) / n)]
  constructor
  · intro h
    exact ⟨by simpa [complexGridCoordinates] using h 0,
      by simpa [complexGridCoordinates] using h 1⟩
  · rintro ⟨h0, h1⟩ d
    fin_cases d
    · simpa [complexGridCoordinates] using h0
    · simpa [complexGridCoordinates] using h1
end RungeTheorem

namespace RungeTheorem
/-- At irrational-coordinate points in the union, cell Cauchy integrals sum to the
Cauchy normalization times the function. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem grid_cell_sum_cauchy_irrational (n : ℕ) [NeZero n]
    (s : Finset (Fin 2 → ℤ)) (U : Set ℂ) (hU : IsOpen U)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f U)
    (hWU : complexGridCoordinates ⁻¹' (⋃ i ∈ s,
      (BoxIntegral.unitPartition.box n i).Icc) ⊆ U)
    (z : ℂ) (hz : ∀ d, Irrational (complexGridCoordinates z d))
    (hW : complexGridCoordinates z ∈ ⋃ i ∈ s, (BoxIntegral.unitPartition.box n i).Icc) :
    (∑ i ∈ s, gridCellBoundaryIntegral n i (fun w => f w * (w-z)⁻¹)) =
      (2 * Real.pi * Complex.I) * f z := by
  apply sum_grid_cells_of_irrational n s z hz hW
  · intro i hi hint
    apply gridCellCauchy_interior n i U hU f hf z
    · rw [← grid_box_eq_rectangle]
      intro w hw
      exact hWU (Set.mem_iUnion₂.mpr ⟨i, hi, hw⟩)
    · simpa [complexGridCoordinates] using (hint 0).1
    · simpa [complexGridCoordinates] using (hint 0).2
    · simpa [complexGridCoordinates] using (hint 1).1
    · simpa [complexGridCoordinates] using (hint 1).2
  · intro i hi hout
    apply gridCellCauchy_exterior n i U f hf z
    · rw [← grid_box_eq_rectangle]
      intro w hw
      exact hWU (Set.mem_iUnion₂.mpr ⟨i, hi, hw⟩)
    · rw [← grid_box_eq_rectangle]
      exact hout
end RungeTheorem
