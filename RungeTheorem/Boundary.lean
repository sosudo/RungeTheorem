import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Topology.Closure
import Mathlib.Data.Finset.Lattice.Fold
import Architect

open Set
namespace RungeTheorem

/-- When regular closed cells have disjoint interiors, a point shared between a selected cell
and an unselected cell belongs to the frontier of their selected union. This identifies exposed
square edges as exterior to any compact set lying in the union's interior. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem shared_cell_subset_frontier {α ι : Type*} [TopologicalSpace α] [DecidableEq ι]
    (s : Finset ι) (cell : ι → Set α)
    (hregular : ∀ i, closure (interior (cell i)) = cell i)
    (hdis : ∀ i j, i ≠ j → Disjoint (interior (cell i)) (interior (cell j)))
    {i j : ι} (hi : i ∉ s) (hj : j ∈ s) :
    cell i ∩ cell j ⊆ frontier (⋃ k ∈ s, cell k) := by
  let W := ⋃ k ∈ s, cell k
  have hd : Disjoint (interior (cell i)) W := by
    rw [disjoint_iUnion_right]
    intro k
    rw [disjoint_iUnion_right]
    intro hk
    have hne : i ≠ k := by
      intro heq
      subst k
      exact hi hk
    have hh := (hdis i k hne).closure_right isOpen_interior
    simpa only [hregular] using hh
  intro x hx
  rw [frontier_eq_closure_inter_closure]
  constructor
  · exact subset_closure (mem_iUnion₂.mpr ⟨j, hj, hx.2⟩)
  · rw [← hregular i] at hx
    exact closure_mono hd.subset_compl_right hx.1

/-- A finite-dimensional closed box is the closure of its interior. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem box_regular_closed {ι : Type*} [Fintype ι] (B : BoxIntegral.Box ι) :
    closure (interior B.Icc) = B.Icc := by
  rw [BoxIntegral.Box.Icc_eq_pi, interior_pi_set (Set.toFinite _), closure_pi_set]
  apply Set.pi_congr rfl
  intro i hi
  exact closure_interior_Icc (ne_of_lt (B.lower_lt_upper i))

/-- The interiors of distinct cells of a uniform grid are disjoint. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem grid_cell_interiors_disjoint {ι : Type*} [Fintype ι] (n : ℕ) [NeZero n]
    {i j : ι → ℤ} (hij : i ≠ j) :
    Disjoint (interior (BoxIntegral.unitPartition.box n i).Icc)
      (interior (BoxIntegral.unitPartition.box n j).Icc) := by
  have hsub (k : ι → ℤ) : interior (BoxIntegral.unitPartition.box n k).Icc ⊆
      (BoxIntegral.unitPartition.box n k : Set (ι → ℝ)) := by
    rw [BoxIntegral.Box.Icc_eq_pi, interior_pi_set (Set.toFinite _),
      BoxIntegral.Box.coe_eq_pi]
    apply Set.pi_mono
    intro x hx
    rw [interior_Icc]
    exact Ioo_subset_Ioc_self
  exact ((BoxIntegral.unitPartition.disjoint.mp hij).mono (hsub i) (hsub j))

/-- The upper coordinate face of a grid cell also belongs to its next neighboring cell. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem grid_upper_face_subset_next {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) [NeZero n] (i : ι → ℤ) (d : ι) (x : ι → ℝ)
    (hx : x ∈ (BoxIntegral.unitPartition.box n i).Icc)
    (hface : x d = ((i d : ℝ) + 1) / n) :
    x ∈ (BoxIntegral.unitPartition.box n (i + Pi.single d 1)).Icc := by
  rw [BoxIntegral.Box.Icc_eq_pi, Set.mem_pi] at hx ⊢
  intro k hk
  have h := hx k hk
  simp only [BoxIntegral.unitPartition.box_lower, BoxIntegral.unitPartition.box_upper,
    Set.mem_Icc, Pi.add_apply] at h ⊢
  by_cases hkd : k = d
  · subst k
    simp only [Pi.single_eq_same, Int.cast_add, Int.cast_one]
    rw [hface]
    constructor
    · exact le_rfl
    · have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
      apply div_le_div_of_nonneg_right _ hn.le
      linarith
  · simp only [Pi.single_eq_of_ne hkd, add_zero]
    exact h

/-- An upper grid face without a neighboring selected cell lies in the union's frontier. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem grid_exposed_upper_face_frontier {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) [NeZero n] (s : Finset (ι → ℤ)) (i : ι → ℤ) (d : ι)
    (hi : i ∈ s) (hnext : i + Pi.single d 1 ∉ s) (x : ι → ℝ)
    (hx : x ∈ (BoxIntegral.unitPartition.box n i).Icc)
    (hface : x d = ((i d : ℝ) + 1) / n) :
    x ∈ frontier (⋃ k ∈ s, (BoxIntegral.unitPartition.box n k).Icc) := by
  apply shared_cell_subset_frontier s (fun k => (BoxIntegral.unitPartition.box n k).Icc)
    (fun k => box_regular_closed _) (fun a b h => grid_cell_interiors_disjoint n h)
    hnext hi
  exact ⟨grid_upper_face_subset_next n i d x hx hface, hx⟩

/-- The lower coordinate face of a grid cell also belongs to its previous neighboring cell. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem grid_lower_face_subset_prev {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) [NeZero n] (i : ι → ℤ) (d : ι) (x : ι → ℝ)
    (hx : x ∈ (BoxIntegral.unitPartition.box n i).Icc)
    (hface : x d = (i d : ℝ) / n) :
    x ∈ (BoxIntegral.unitPartition.box n (i - Pi.single d 1)).Icc := by
  rw [BoxIntegral.Box.Icc_eq_pi, Set.mem_pi] at hx ⊢
  intro k hk
  have h := hx k hk
  simp only [BoxIntegral.unitPartition.box_lower, BoxIntegral.unitPartition.box_upper,
    Set.mem_Icc, Pi.sub_apply] at h ⊢
  by_cases hkd : k = d
  · subst k
    simp only [Pi.single_eq_same, Int.cast_sub, Int.cast_one]
    rw [hface]
    constructor
    · have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
      apply div_le_div_of_nonneg_right _ hn.le
      linarith
    · simp only [sub_add_cancel, le_refl]
  · simp only [Pi.single_eq_of_ne hkd, sub_zero]
    exact h

/-- A lower grid face without a neighboring selected cell lies in the union's frontier. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem grid_exposed_lower_face_frontier {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) [NeZero n] (s : Finset (ι → ℤ)) (i : ι → ℤ) (d : ι)
    (hi : i ∈ s) (hprev : i - Pi.single d 1 ∉ s) (x : ι → ℝ)
    (hx : x ∈ (BoxIntegral.unitPartition.box n i).Icc)
    (hface : x d = (i d : ℝ) / n) :
    x ∈ frontier (⋃ k ∈ s, (BoxIntegral.unitPartition.box n k).Icc) := by
  apply shared_cell_subset_frontier s (fun k => (BoxIntegral.unitPartition.box n k).Icc)
    (fun k => box_regular_closed _) (fun a b h => grid_cell_interiors_disjoint n h)
    hprev hi
  exact ⟨grid_lower_face_subset_prev n i d x hx hface, hx⟩
/-- A line segment along a grid face, with all remaining coordinates fixed at
    their lower endpoints. -/
@[blueprint "RungeTheorem.MainTheorem"]
noncomputable def gridFacePoint {ι : Type*} [DecidableEq ι]
    (n : ℕ) (i : ι → ℤ) (d e : ι) (u t : ℝ) : ι → ℝ :=
  fun k => if k = d then u else if k = e then t else (i k : ℝ) / n

/-- Parameter values between the endpoints trace points in the grid cell. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem gridFacePoint_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) [NeZero n] (i : ι → ℤ) (d e : ι) (u t : ℝ)
    (hu : u ∈ Set.Icc ((i d : ℝ) / n) (((i d : ℝ) + 1) / n))
    (ht : t ∈ Set.Icc ((i e : ℝ) / n) (((i e : ℝ) + 1) / n)) :
    gridFacePoint n i d e u t ∈ (BoxIntegral.unitPartition.box n i).Icc := by
  rw [BoxIntegral.Box.Icc_eq_pi, Set.mem_pi]
  intro k hk
  simp only [BoxIntegral.unitPartition.box_lower, BoxIntegral.unitPartition.box_upper]
  by_cases hkd : k = d
  · subst k; simpa [gridFacePoint] using hu
  · by_cases hke : k = e
    · subst k; simpa [gridFacePoint, hkd] using ht
    · simp only [gridFacePoint, hkd, hke, if_false, Set.mem_Icc, le_refl, true_and]
      exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)

/-- Every point on an exposed upper grid segment belongs to the frontier. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem gridFacePoint_upper_frontier {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) [NeZero n] (s : Finset (ι → ℤ)) (i : ι → ℤ) (d e : ι)
    (hi : i ∈ s) (hnext : i + Pi.single d 1 ∉ s) (t : ℝ)
    (ht : t ∈ Set.Icc ((i e : ℝ) / n) (((i e : ℝ) + 1) / n)) :
    gridFacePoint n i d e (((i d : ℝ) + 1) / n) t ∈
      frontier (⋃ k ∈ s, (BoxIntegral.unitPartition.box n k).Icc) := by
  apply grid_exposed_upper_face_frontier n s i d hi hnext
  · apply gridFacePoint_mem n i d e _ t _ ht
    exact ⟨div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n), le_rfl⟩
  · simp [gridFacePoint]

/-- Every point on an exposed lower grid segment belongs to the frontier. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem gridFacePoint_lower_frontier {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) [NeZero n] (s : Finset (ι → ℤ)) (i : ι → ℤ) (d e : ι)
    (hi : i ∈ s) (hprev : i - Pi.single d 1 ∉ s) (t : ℝ)
    (ht : t ∈ Set.Icc ((i e : ℝ) / n) (((i e : ℝ) + 1) / n)) :
    gridFacePoint n i d e ((i d : ℝ) / n) t ∈
      frontier (⋃ k ∈ s, (BoxIntegral.unitPartition.box n k).Icc) := by
  apply grid_exposed_lower_face_frontier n s i d hi hprev
  · apply gridFacePoint_mem n i d e _ t _ ht
    exact ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)⟩
  · simp [gridFacePoint]
end RungeTheorem
