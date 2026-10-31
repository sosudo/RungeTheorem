import RungeTheorem.EdgePath
import Mathlib.Topology.Instances.Irrational
import Architect

open Set
namespace RungeTheorem

/-- Points with irrational coordinates are dense in the complex plane. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem dense_irrational_grid_coordinates :
    Dense {z : ℂ | ∀ d : Fin 2, Irrational (complexGridCoordinates z d)} := by
  have h : Dense (Set.univ.pi (fun _ : Fin 2 => {x : ℝ | Irrational x})) :=
    dense_pi Set.univ (by intro i hi; exact dense_irrational)
  have := h.preimage complexGridCoordinates.isOpenMap
  simpa [Set.pi] using this

/-- Irrational coordinate points avoid every rational grid line, independently of mesh. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem irrational_grid_coordinates_ne (z : ℂ)
    (hz : ∀ d : Fin 2, Irrational (complexGridCoordinates z d))
    (n : ℕ) (i : ℤ) (d : Fin 2) : complexGridCoordinates z d ≠ (i : ℝ) / n := by
  simpa using (hz d).ne_rational i (n : ℤ)

/-- Equality of continuous functions on irrational-coordinate points of an open set extends
across all grid lines, by density in that open set. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem eqOn_of_irrational_grid_coordinates {V : Set ℂ} {f g : ℂ → ℂ}
    (hV : IsOpen V) (hf : ContinuousOn f V) (hg : ContinuousOn g V)
    (h : Set.EqOn f g (V ∩ {z : ℂ | ∀ d : Fin 2,
      Irrational (complexGridCoordinates z d)})) : Set.EqOn f g V := by
  apply h.of_subset_closure hf hg inter_subset_left
  simpa [inter_comm] using dense_irrational_grid_coordinates.open_subset_closure_inter hV

/-- An irrational-coordinate point in a closed grid box lies strictly between both faces
in each coordinate, hence lies in the half-open partition box as well. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem irrational_mem_grid_box_strict (n : ℕ) [NeZero n] (i : Fin 2 → ℤ) (z : ℂ)
    (hz : ∀ d : Fin 2, Irrational (complexGridCoordinates z d))
    (hbox : complexGridCoordinates z ∈ (BoxIntegral.unitPartition.box n i).Icc) :
    ∀ d, (i d : ℝ) / n < complexGridCoordinates z d ∧
      complexGridCoordinates z d < ((i d : ℝ) + 1) / n := by
  intro d
  have hb : ∀ d, complexGridCoordinates z d ∈
      Icc ((i d : ℝ) / n) (((i d : ℝ) + 1) / n) := by
    simpa [BoxIntegral.Box.Icc_eq_pi, BoxIntegral.unitPartition.box_lower,
      BoxIntegral.unitPartition.box_upper, Pi.le_def, forall_and] using hbox
  have hl := irrational_grid_coordinates_ne z hz n (i d) d
  have hu := irrational_grid_coordinates_ne z hz n (i d + 1) d
  have hu' : complexGridCoordinates z d ≠ ((i d : ℝ) + 1) / n := by
    simpa using hu
  exact ⟨lt_of_le_of_ne (hb d).1 (Ne.symm hl), lt_of_le_of_ne (hb d).2 hu'⟩

/-- An irrational-coordinate point belongs to at most one closed grid box. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem irrational_grid_box_unique (n : ℕ) [NeZero n] (z : ℂ)
    (hz : ∀ d : Fin 2, Irrational (complexGridCoordinates z d))
    (i j : Fin 2 → ℤ)
    (hi : complexGridCoordinates z ∈ (BoxIntegral.unitPartition.box n i).Icc)
    (hj : complexGridCoordinates z ∈ (BoxIntegral.unitPartition.box n j).Icc) : i = j := by
  have mem (k : Fin 2 → ℤ)
      (hk : complexGridCoordinates z ∈ (BoxIntegral.unitPartition.box n k).Icc) :
      complexGridCoordinates z ∈ BoxIntegral.unitPartition.box n k := by
    rw [BoxIntegral.Box.mem_def]
    intro d
    have h := irrational_mem_grid_box_strict n k z hz hk d
    simpa [BoxIntegral.unitPartition.box_lower, BoxIntegral.unitPartition.box_upper] using
      (show complexGridCoordinates z d ∈ Ioc ((k d : ℝ) / n)
        (((k d : ℝ) + 1) / n) from ⟨h.1, h.2.le⟩)
  exact (BoxIntegral.unitPartition.mem_box_iff_index.mp (mem i hi)).symm.trans
    (BoxIntegral.unitPartition.mem_box_iff_index.mp (mem j hj))

/-- Cellwise reproduction and off-cell vanishing imply the finite-cell sum reproduces at
irrational-coordinate points of the union. The unique containing cell contributes the value. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem sum_grid_cells_of_irrational (n : ℕ) [NeZero n]
    (s : Finset (Fin 2 → ℤ)) (z : ℂ)
    (hz : ∀ d : Fin 2, Irrational (complexGridCoordinates z d))
    (hW : complexGridCoordinates z ∈ ⋃ i ∈ s, (BoxIntegral.unitPartition.box n i).Icc)
    (F : (Fin 2 → ℤ) → ℂ) (v : ℂ)
    (hinside : ∀ i ∈ s, (∀ d, (i d : ℝ) / n < complexGridCoordinates z d ∧
      complexGridCoordinates z d < ((i d : ℝ) + 1) / n) → F i = v)
    (houtside : ∀ i ∈ s, complexGridCoordinates z ∉
      (BoxIntegral.unitPartition.box n i).Icc → F i = 0) :
    ∑ i ∈ s, F i = v := by
  classical
  obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp hW
  rw [Finset.sum_eq_single i]
  · exact hinside i hi (irrational_mem_grid_box_strict n i z hz hzi)
  · intro j hj hji
    apply houtside j hj
    intro hzj
    exact hji (irrational_grid_box_unique n z hz j i hzj hzi)
  · intro hn
    exact (hn hi).elim

/-- A continuous exposed-edge expression agrees with the reproduced function throughout an
open subset of the grid union, if it agrees off grid lines with cell sums satisfying the usual
interior and exterior Cauchy formulas. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem grid_sum_reproduction_on_open (n : ℕ) [NeZero n]
    (s : Finset (Fin 2 → ℤ)) (V : Set ℂ) (f G : ℂ → ℂ)
    (F : (Fin 2 → ℤ) → ℂ → ℂ)
    (hV : IsOpen V) (hVW : V ⊆ complexGridCoordinates ⁻¹'
      (⋃ i ∈ s, (BoxIntegral.unitPartition.box n i).Icc))
    (hf : ContinuousOn f V) (hG : ContinuousOn G V)
    (hsum : ∀ z ∈ V, (∀ d, Irrational (complexGridCoordinates z d)) →
      G z = ∑ i ∈ s, F i z)
    (hinside : ∀ z ∈ V, ∀ i ∈ s,
      (∀ d, (i d : ℝ) / n < complexGridCoordinates z d ∧
        complexGridCoordinates z d < ((i d : ℝ) + 1) / n) → F i z = f z)
    (houtside : ∀ z ∈ V, ∀ i ∈ s, complexGridCoordinates z ∉
      (BoxIntegral.unitPartition.box n i).Icc → F i z = 0) :
    Set.EqOn G f V := by
  apply eqOn_of_irrational_grid_coordinates hV hG hf
  intro z hz
  rw [hsum z hz.1 hz.2]
  exact sum_grid_cells_of_irrational n s z hz.2 (hVW hz.1) (fun i => F i z) (f z)
    (hinside z hz.1) (houtside z hz.1)

end RungeTheorem
