import RungeTheorem.GridCauchy
open Set MeasureTheory
open scoped Interval

/-- A compact interval of continuously weighted poles disjoint from an open set gives a continuously parameterized Cauchy integral there, by continuity of parametric integration. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem edge_integral_continuous (V : Set ℂ) (hV : IsOpen V) (l r : ℝ) (hlr : l ≤ r)
    (a c : ℝ → ℂ) (ha : ContinuousOn a (Icc l r)) (hc : ContinuousOn c (Icc l r))
    (havoids : ∀ t ∈ Icc l r, ∀ z ∈ V, a t ≠ z) :
    ContinuousOn (fun z => ∫ t in l..r, c t * (a t-z)⁻¹) V := by
  let X := V
  let Y := Icc l r
  letI : LocallyCompactSpace X := hV.locallyCompactSpace
  letI : CompactSpace Y := isCompact_iff_compactSpace.mp isCompact_Icc
  letI : MeasureSpace Y := Measure.Subtype.measureSpace
  letI : IsFiniteMeasure (volume : Measure Y) := ⟨by
    rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top⟩
  let F : X → Y → ℂ := fun z t => c t * (a t-z)⁻¹
  have hF : Continuous (Function.uncurry F) := by
    have ha' : Continuous (fun p : X × Y => a p.2) := ha.restrict.comp continuous_snd
    have hc' : Continuous (fun p : X × Y => c p.2) := hc.restrict.comp continuous_snd
    have hz' : Continuous (fun p : X × Y => (p.1 : ℂ)) := continuous_subtype_val.comp continuous_fst
    apply hc'.mul
    apply (ha'.sub hz').inv₀
    intro p
    exact sub_ne_zero.mpr (havoids p.2 p.2.property p.1 p.1.property)
  have hcont := continuous_parametric_integral_of_continuous (μ := (volume : Measure Y)) hF (s := Set.univ) isCompact_univ
  apply continuousOn_iff_continuous_restrict.mpr
  convert hcont using 1
  ext z
  simp only [Set.restrict_apply, Measure.restrict_univ]
  rw [intervalIntegral.integral_of_le hlr, ← integral_Icc_eq_integral_Ioc]
  exact (integral_subtype (s := Icc l r) measurableSet_Icc (fun t => c t * (a t-z)⁻¹)).symm
