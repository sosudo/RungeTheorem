import RungeTheorem.EdgePath
import RungeTheorem.EdgeCancel
import Architect

open Set
open scoped BigOperators
namespace RungeTheorem

/-- The integral over a lower coordinate face, with increasing tangent parameter. -/
@[blueprint "RungeTheorem.MainTheorem"]
noncomputable def gridLowerFaceIntegral (n : ℕ) (i : Fin 2 → ℤ) (d e : Fin 2)
    (g : ℂ → ℂ) : ℂ :=
  ∫ t in ((i e : ℝ) / n)..(((i e : ℝ) + 1) / n),
    g (complexGridFacePath n i d e ((i d : ℝ) / n) t)

/-- The integral over an upper coordinate face, with increasing tangent parameter. -/
@[blueprint "RungeTheorem.MainTheorem"]
noncomputable def gridUpperFaceIntegral (n : ℕ) (i : Fin 2 → ℤ) (d e : Fin 2)
    (g : ℂ → ℂ) : ℂ :=
  ∫ t in ((i e : ℝ) / n)..(((i e : ℝ) + 1) / n),
    g (complexGridFacePath n i d e (((i d : ℝ) + 1) / n) t)

/-- Adjacent grid cells have exactly the same integral over their common face. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem gridUpperFaceIntegral_eq_lower (n : ℕ) (i : Fin 2 → ℤ) (d e : Fin 2)
    (h : e ≠ d) (g : ℂ → ℂ) :
    gridUpperFaceIntegral n i d e g =
      gridLowerFaceIntegral n (i + Pi.single d 1) d e g := by
  exact complexGridFaceIntegral_upper_eq_next_lower n i d e h g

/-- Summing face integrals with opposite orientation cancels every shared face, leaving
only faces bordering an absent neighboring cell. This is discrete boundary cancellation
applied to the actual parameterized interval integrals. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem sum_grid_face_integrals_boundary (n : ℕ) (s : Finset (Fin 2 → ℤ))
    (d e : Fin 2) (h : e ≠ d) (g : ℂ → ℂ) :
    (∑ i ∈ s, (gridLowerFaceIntegral n i d e g - gridUpperFaceIntegral n i d e g)) =
      (∑ i ∈ s with i - Pi.single d 1 ∉ s, gridLowerFaceIntegral n i d e g) -
      (∑ i ∈ s with i + Pi.single d 1 ∉ s, gridUpperFaceIntegral n i d e g) := by
  classical
  simp_rw [gridUpperFaceIntegral_eq_lower n _ d e h g]
  exact sum_grid_direction_boundary s d (fun i => gridLowerFaceIntegral n i d e g)

/-- A horizontal grid face is the standard complex horizontal line parameterization. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem complexGridFacePath_horizontal (n : ℕ) (i : Fin 2 → ℤ) (u t : ℝ) :
    complexGridFacePath n i 1 0 u t = (t : ℂ) + u * Complex.I := by
  apply complexGridCoordinates.injective
  rw [complexGridFacePath, Homeomorph.apply_symm_apply]
  funext k
  fin_cases k
  · change gridFacePoint n i 1 0 u t 0 = ((t : ℂ) + u * Complex.I).re
    simp [gridFacePoint]
  · change gridFacePoint n i 1 0 u t 1 = ((t : ℂ) + u * Complex.I).im
    simp [gridFacePoint]

/-- A vertical grid face is the standard complex vertical line parameterization. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem complexGridFacePath_vertical (n : ℕ) (i : Fin 2 → ℤ) (u t : ℝ) :
    complexGridFacePath n i 0 1 u t = (u : ℂ) + t * Complex.I := by
  apply complexGridCoordinates.injective
  rw [complexGridFacePath, Homeomorph.apply_symm_apply]
  funext k
  fin_cases k
  · change gridFacePoint n i 0 1 u t 0 = ((u : ℂ) + t * Complex.I).re
    simp [gridFacePoint]
  · change gridFacePoint n i 0 1 u t 1 = ((u : ℂ) + t * Complex.I).im
    simp [gridFacePoint]

/-- The lower and upper grid-face integrals agree with the standard rectangle
integrals, so Cauchy-Goursat formulas can be used without a change of parameter. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem grid_face_integrals_rectangle (n : ℕ) (i : Fin 2 → ℤ) (g : ℂ → ℂ) :
    gridLowerFaceIntegral n i 1 0 g - gridUpperFaceIntegral n i 1 0 g +
      Complex.I * (gridUpperFaceIntegral n i 0 1 g - gridLowerFaceIntegral n i 0 1 g) =
    (∫ x in ((i 0 : ℝ) / n)..(((i 0 : ℝ) + 1) / n),
      g ((x : ℂ) + ((i 1 : ℝ) / n) * Complex.I)) -
    (∫ x in ((i 0 : ℝ) / n)..(((i 0 : ℝ) + 1) / n),
      g ((x : ℂ) + (((i 1 : ℝ) + 1) / n) * Complex.I)) +
    Complex.I * ((∫ y in ((i 1 : ℝ) / n)..(((i 1 : ℝ) + 1) / n),
      g ((((i 0 : ℝ) + 1) / n : ℝ) + (y : ℂ) * Complex.I)) -
    (∫ y in ((i 1 : ℝ) / n)..(((i 1 : ℝ) + 1) / n),
      g (((i 0 : ℝ) / n : ℝ) + (y : ℂ) * Complex.I))) := by
  simp only [gridLowerFaceIntegral, gridUpperFaceIntegral,
    complexGridFacePath_horizontal, complexGridFacePath_vertical]
  push_cast
  rfl

/-- The oriented rectangle integral, in terms of its four grid face integrals. -/
@[blueprint "RungeTheorem.MainTheorem"]
noncomputable def gridCellBoundaryIntegral (n : ℕ) (i : Fin 2 → ℤ) (g : ℂ → ℂ) : ℂ :=
  gridLowerFaceIntegral n i 1 0 g - gridUpperFaceIntegral n i 1 0 g +
    Complex.I * (gridUpperFaceIntegral n i 0 1 g - gridLowerFaceIntegral n i 0 1 g)

/-- The sum of all rectangle contours is the sum over exposed faces, with
counterclockwise signs on horizontal and vertical faces. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem sum_grid_cell_boundary_integrals (n : ℕ) (s : Finset (Fin 2 → ℤ)) (g : ℂ → ℂ) :
    (∑ i ∈ s, gridCellBoundaryIntegral n i g) =
      ((∑ i ∈ s with i - Pi.single 1 1 ∉ s, gridLowerFaceIntegral n i 1 0 g) -
       (∑ i ∈ s with i + Pi.single 1 1 ∉ s, gridUpperFaceIntegral n i 1 0 g)) -
      Complex.I * ((∑ i ∈ s with i - Pi.single 0 1 ∉ s, gridLowerFaceIntegral n i 0 1 g) -
       (∑ i ∈ s with i + Pi.single 0 1 ∉ s, gridUpperFaceIntegral n i 0 1 g)) := by
  classical
  have hh := sum_grid_face_integrals_boundary n s 1 0 (by decide) g
  have hv := sum_grid_face_integrals_boundary n s 0 1 (by decide) g
  simp only [gridCellBoundaryIntegral, Finset.sum_add_distrib, ← Finset.mul_sum] 
  rw [← hh, ← hv]
  simp only [Finset.sum_sub_distrib]
  ring

end RungeTheorem
