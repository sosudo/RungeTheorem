import Mathlib.Analysis.Complex.CauchyIntegral
import RungeTheorem.GridContinuity

namespace RungeTheorem

open scoped Topology

/-- **Runge's theorem (statement)**: a holomorphic function on an open set can be approximated
uniformly on a compact subset (with connected complement) by polynomials. -/
@[blueprint "RungeTheorem.MainTheorem"]
theorem MainTheorem {U K : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hKc : IsConnected (Kᶜ)) (hf : DifferentiableOn ℂ f U) :
    ∀ ε > 0, ∃ p : Polynomial ℂ, ∀ z ∈ K, ‖p.eval z - f z‖ < ε := by
  obtain ⟨n, hn, s, hWcompact, hKW, hWU, hdis⟩ :=
    complex_compact_grid_neighborhood K U hK hU hKU
  letI : NeZero n := hn
  exact polyApprox_of_grid_continuity hK hKc hU f hf n s hKW hWU hdis
    (gridExposedIntegral_continuousOn n s U f hf.continuousOn hWU)

end RungeTheorem

