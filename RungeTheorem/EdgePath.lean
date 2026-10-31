import RungeTheorem.Boundary
import RungeTheorem.GridCover
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Architect

open Set
namespace RungeTheorem

/-- The complex path tracing a coordinate grid face segment. -/
@[blueprint "RungeTheorem.MainTheorem"]
noncomputable def complexGridFacePath (n : ℕ) (i : Fin 2 → ℤ) (d e : Fin 2)
    (u t : ℝ) : ℂ :=
  complexGridCoordinates.symm (gridFacePoint n i d e u t)

/-- Each grid face path varies continuously in its real parameter. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem continuous_complexGridFacePath (n : ℕ) (i : Fin 2 → ℤ) (d e : Fin 2) (u : ℝ) :
    Continuous (complexGridFacePath n i d e u) := by
  apply complexGridCoordinates.symm.continuous.comp
  apply continuous_pi_iff.mpr
  intro k
  simp only [gridFacePoint]
  split_ifs <;> fun_prop

/-- Points on an exposed upper face in the complex plane avoid any compact set disjoint from
    the frontier of the selected grid union. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem complexGridFacePath_upper_avoids (n : ℕ) [NeZero n] (s : Finset (Fin 2 → ℤ))
    (K : Set ℂ) (i : Fin 2 → ℤ) (d e : Fin 2) (hi : i ∈ s)
    (hnext : i + Pi.single d (1 : ℤ) ∉ s)
    (hdis : Disjoint (frontier (complexGridCoordinates ⁻¹' (⋃ k ∈ s,
      (BoxIntegral.unitPartition.box n k).Icc))) K)
    (t : ℝ) (ht : t ∈ Icc ((i e : ℝ) / n) (((i e : ℝ) + 1) / n)) :
    complexGridFacePath n i d e (((i d : ℝ) + 1) / n) t ∉ K := by
  apply Set.disjoint_left.mp hdis _
  rw [← complexGridCoordinates.preimage_frontier]
  simpa [complexGridFacePath] using gridFacePoint_upper_frontier n s i d e hi hnext t ht

/-- Points on an exposed lower face in the complex plane avoid any compact set disjoint from
    the frontier of the selected grid union. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem complexGridFacePath_lower_avoids (n : ℕ) [NeZero n] (s : Finset (Fin 2 → ℤ))
    (K : Set ℂ) (i : Fin 2 → ℤ) (d e : Fin 2) (hi : i ∈ s)
    (hprev : i - Pi.single d (1 : ℤ) ∉ s)
    (hdis : Disjoint (frontier (complexGridCoordinates ⁻¹' (⋃ k ∈ s,
      (BoxIntegral.unitPartition.box n k).Icc))) K)
    (t : ℝ) (ht : t ∈ Icc ((i e : ℝ) / n) (((i e : ℝ) + 1) / n)) :
    complexGridFacePath n i d e ((i d : ℝ) / n) t ∉ K := by
  apply Set.disjoint_left.mp hdis _
  rw [← complexGridCoordinates.preimage_frontier]
  simpa [complexGridFacePath] using gridFacePoint_lower_frontier n s i d e hi hprev t ht

/-- A parameterized face of a selected cell remains in the grid union. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem complexGridFacePath_mem_union (n : ℕ) [NeZero n] (s : Finset (Fin 2 → ℤ))
    (i : Fin 2 → ℤ) (d e : Fin 2) (u t : ℝ) (hi : i ∈ s)
    (hu : u ∈ Icc ((i d : ℝ) / n) (((i d : ℝ) + 1) / n))
    (ht : t ∈ Icc ((i e : ℝ) / n) (((i e : ℝ) + 1) / n)) :
    complexGridFacePath n i d e u t ∈ complexGridCoordinates ⁻¹' (⋃ k ∈ s,
      (BoxIntegral.unitPartition.box n k).Icc) := by
  simp only [Set.mem_preimage, complexGridFacePath, Homeomorph.apply_symm_apply]
  exact mem_iUnion₂.mpr ⟨i, hi, gridFacePoint_mem n i d e u t hu ht⟩

/-- A continuous function on a neighborhood of the grid union gives continuous face weights. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem continuousOn_complexGridFacePath_comp (n : ℕ) [NeZero n]
    (s : Finset (Fin 2 → ℤ)) (U : Set ℂ) (f : ℂ → ℂ)
    (hWU : complexGridCoordinates ⁻¹' (⋃ k ∈ s,
      (BoxIntegral.unitPartition.box n k).Icc) ⊆ U) (hf : ContinuousOn f U)
    (i : Fin 2 → ℤ) (d e : Fin 2) (u : ℝ) (hi : i ∈ s)
    (hu : u ∈ Icc ((i d : ℝ) / n) (((i d : ℝ) + 1) / n)) :
    ContinuousOn (fun t => f (complexGridFacePath n i d e u t))
      (Icc ((i e : ℝ) / n) (((i e : ℝ) + 1) / n)) := by
  apply hf.comp (continuous_complexGridFacePath n i d e u).continuousOn
  intro t ht
  exact hWU (complexGridFacePath_mem_union n s i d e u t hi hu ht)

/-- The upper face of a cell and lower face of its neighbor are the same parameterized path. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem complexGridFacePath_upper_eq_next_lower (n : ℕ) (i : Fin 2 → ℤ)
    (d e : Fin 2) (t : ℝ) :
    complexGridFacePath n i d e (((i d : ℝ) + 1) / n) t =
      complexGridFacePath n (i + Pi.single d (1 : ℤ) : Fin 2 → ℤ) d e
        (((i + Pi.single d (1 : ℤ) : Fin 2 → ℤ) d : ℝ) / n) t := by
  simp only [complexGridFacePath]
  congr 1
  funext k
  by_cases h : k = d
  · subst k
    simp [gridFacePoint]
  · simp [gridFacePoint, h, Pi.single_apply]

/-- Tangential coordinate bounds do not change when moving to the neighbor across a face. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem grid_neighbor_tangent_coordinate (i : Fin 2 → ℤ) (d e : Fin 2) (h : e ≠ d) :
    (i + Pi.single d (1 : ℤ) : Fin 2 → ℤ) e = i e := by
  simp [Pi.single_apply, h]

/-- Integrating an arbitrary function on a shared face gives the same integral from either cell. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem complexGridFaceIntegral_upper_eq_next_lower (n : ℕ) (i : Fin 2 → ℤ)
    (d e : Fin 2) (h : e ≠ d) (g : ℂ → ℂ) :
    (∫ t in ((i e : ℝ) / n)..(((i e : ℝ) + 1) / n),
      g (complexGridFacePath n i d e (((i d : ℝ) + 1) / n) t)) =
    (∫ t in (((i + Pi.single d (1 : ℤ) : Fin 2 → ℤ) e : ℝ) / n)..
        ((((i + Pi.single d (1 : ℤ) : Fin 2 → ℤ) e : ℝ) + 1) / n),
      g (complexGridFacePath n (i + Pi.single d (1 : ℤ)) d e
        (((i + Pi.single d (1 : ℤ) : Fin 2 → ℤ) d : ℝ) / n) t)) := by
  simp only [grid_neighbor_tangent_coordinate i d e h]
  congr 1
  funext t
  rw [complexGridFacePath_upper_eq_next_lower]

end RungeTheorem
