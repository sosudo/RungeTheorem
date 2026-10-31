import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.UniformSpace.Equiv
import Architect

open Set

namespace RungeTheorem

/-- Filtering a finite compact-cell cover by the cells that meet an open neighborhood of `K`
produces a compact union containing a neighborhood of `K`. If all such cells lie in `U`, so does
that union. Its frontier consequently misses `K`. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem compact_cell_neighborhood {α ι : Type*} [TopologicalSpace α]
    (K U V : Set α) (s : Finset ι) (cell : ι → Set α)
    (hV : IsOpen V) (hKV : K ⊆ V)
    (hcover : V ⊆ ⋃ i ∈ s, cell i)
    (hcompact : ∀ i ∈ s, IsCompact (cell i))
    (hU : ∀ i ∈ s, (cell i ∩ V).Nonempty → cell i ⊆ U) :
    ∃ t ⊆ s, IsCompact (⋃ i ∈ t, cell i) ∧ K ⊆ interior (⋃ i ∈ t, cell i) ∧
      (⋃ i ∈ t, cell i) ⊆ U ∧ Disjoint (frontier (⋃ i ∈ t, cell i)) K := by
  classical
  let t := s.filter fun i => (cell i ∩ V).Nonempty
  let W := ⋃ i ∈ t, cell i
  have hVW : V ⊆ W := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcover hx)
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, ⟨x, hxi, hx⟩⟩, hxi⟩
  have hKW : K ⊆ interior W := hKV.trans ((by simpa only [hV.interior_eq] using interior_mono hVW))
  refine ⟨t, Finset.filter_subset _ _, ?_, hKW, ?_, ?_⟩
  · exact t.isCompact_biUnion fun i hi => hcompact i (Finset.mem_filter.mp hi).1
  · intro x hx
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
    exact hU i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2 hx
  · rw [Set.disjoint_left]
    intro x hx hxK
    exact hx.2 (hKW hxK)

/-- Sufficiently small compact cells covering a buffered compact set have a subunion between
`K` and `U`. This reduces grid geometry to a finite mesh cover and a diameter estimate. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem compact_small_cell_neighborhood {α ι : Type*} [MetricSpace α]
    (K U : Set α)
    (s : Finset ι) (cell : ι → Set α) (δ : ℝ) (hδ : 0 < δ)
    (hbuffer : Metric.thickening δ K ⊆ U)
    (hcover : Metric.thickening (δ / 2) K ⊆ ⋃ i ∈ s, cell i)
    (hcompact : ∀ i ∈ s, IsCompact (cell i))
    (hdiam : ∀ i ∈ s, Metric.diam (cell i) ≤ δ / 2) :
    ∃ t ⊆ s, IsCompact (⋃ i ∈ t, cell i) ∧ K ⊆ interior (⋃ i ∈ t, cell i) ∧
      (⋃ i ∈ t, cell i) ⊆ U ∧ Disjoint (frontier (⋃ i ∈ t, cell i)) K := by
  apply compact_cell_neighborhood K U (Metric.thickening (δ / 2) K) s cell
    Metric.isOpen_thickening (Metric.self_subset_thickening (by linarith) K) hcover hcompact
  intro i hi hmeet x hx
  obtain ⟨y, hycell, hynear⟩ := hmeet
  obtain ⟨z, hzK, hyz⟩ := Metric.mem_thickening_iff.mp hynear
  apply hbuffer
  apply Metric.mem_thickening_iff.mpr
  refine ⟨z, hzK, ?_⟩
  have hxy := Metric.dist_le_diam_of_mem (hcompact i hi).isBounded hx hycell
  have htri := dist_triangle x y z
  have hd := hdiam i hi
  linarith

/-- A compact subset of an open set in finite-dimensional real coordinate space has a
compact neighborhood formed from finitely many equally sized closed grid boxes. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem compact_grid_neighborhood {ι : Type*} [Fintype ι] (K U : Set (ι → ℝ))
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (n : ℕ) (_ : NeZero n) (t : Finset (ι → ℤ)),
      let W := ⋃ i ∈ t, BoxIntegral.Box.Icc (BoxIntegral.unitPartition.box n i)
      IsCompact W ∧ K ⊆ interior W ∧ W ⊆ U ∧ Disjoint (frontier W) K := by
  classical
  obtain ⟨δ, hδ, hbuffer⟩ := hK.exists_thickening_subset_open hU hKU
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hδ)
  let n := m + 1
  haveI : NeZero n := ⟨Nat.succ_ne_zero m⟩
  have hn : 1 / (n : ℝ) ≤ δ / 2 := by
    exact le_of_lt (by simpa [n, Nat.cast_add] using hm)
  obtain ⟨B, hB, hV⟩ := BoxIntegral.le_hasIntegralVertices_of_isBounded
    (hK.isBounded.thickening (δ := δ / 2))
  let s := BoxIntegral.unitPartition.admissibleIndex n B
  let cell := fun (i : ι → ℤ) => BoxIntegral.Box.Icc (BoxIntegral.unitPartition.box n i)
  have hcover : Metric.thickening (δ / 2) K ⊆ ⋃ i ∈ s, cell i := by
    intro x hx
    let i := BoxIntegral.unitPartition.index n x
    have hi : i ∈ s := BoxIntegral.unitPartition.mem_admissibleIndex_of_mem_box n hB (hV hx)
    have hxbox : x ∈ BoxIntegral.unitPartition.box n i :=
      BoxIntegral.unitPartition.mem_box_iff_index.mpr rfl
    exact mem_iUnion₂.mpr ⟨i, hi, BoxIntegral.Box.coe_subset_Icc hxbox⟩
  have hc : ∀ i ∈ s, IsCompact (cell i) := fun i _ => (BoxIntegral.unitPartition.box n i).isCompact_Icc
  have hd : ∀ i ∈ s, Metric.diam (cell i) ≤ δ / 2 :=
    fun i _ => (BoxIntegral.unitPartition.diam_boxIcc n i).trans hn
  obtain ⟨t, _, ht⟩ := compact_small_cell_neighborhood K U s cell δ hδ hbuffer hcover hc hd
  exact ⟨n, inferInstance, t, ht⟩

/-- Complex plane grid coordinates, taking real and imaginary parts. -/
@[blueprint "RungeTheorem.MainTheorem"]
noncomputable def complexGridCoordinates : ℂ ≃ₜ (Fin 2 → ℝ) :=
  Complex.equivRealProdCLM.toHomeomorph.trans (UniformEquiv.finTwoArrow ℝ).toHomeomorph.symm

/-- Every compact set in an open region of the complex plane has a neighborhood given by
finitely many closed coordinate grid squares; the frontier avoids the compact set. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem complex_compact_grid_neighborhood (K U : Set ℂ)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (n : ℕ) (_ : NeZero n) (t : Finset (Fin 2 → ℤ)),
      let W := complexGridCoordinates ⁻¹' (⋃ i ∈ t,
        BoxIntegral.Box.Icc (BoxIntegral.unitPartition.box n i))
      IsCompact W ∧ K ⊆ interior W ∧ W ⊆ U ∧ Disjoint (frontier W) K := by
  let e := complexGridCoordinates
  obtain ⟨n, hn, t, hc, hki, hwu, hdis⟩ := compact_grid_neighborhood
    (e '' K) (e '' U) (hK.image e.continuous) (e.isOpenMap _ hU) (Set.image_mono hKU)
  refine ⟨n, hn, t, ?_, ?_, ?_, ?_⟩
  · exact e.isCompact_preimage.mpr hc
  · rw [← e.preimage_interior]
    intro z hz
    exact hki ⟨z, hz, rfl⟩
  · intro z hz
    obtain ⟨w, hw, heq⟩ := hwu hz
    exact e.injective heq ▸ hw
  · rw [← e.preimage_frontier, Set.disjoint_left]
    intro z hz hzK
    exact Set.disjoint_left.mp hdis hz ⟨z, hzK, rfl⟩

end RungeTheorem
