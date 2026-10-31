import Mathlib
import Architect
namespace RungeTheorem
open scoped BigOperators Topology
open Filter
/-- A remote inverse kernel is approximable by polynomials. The proof uses finite geometric sums and a uniform geometric error bound. -/
@[blueprint "RungeTheorem.MainTheorem"]
lemma far_pole {K : Set ℂ} {a : ℂ} {q B : ℝ} (ha : a ≠ 0)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hB : 0 < B)
    (hr : ∀ z ∈ K, ‖z / a‖ ≤ q) (hbound : ∀ z ∈ K, ‖(a-z)⁻¹‖ ≤ B) :
    ∀ ε > 0, ∃ p : Polynomial ℂ, ∀ z ∈ K, ‖p.eval z - (a-z)⁻¹‖ < ε := by
  intro ε hε
  have ht : Tendsto (fun n : ℕ => q^n * B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const B
  obtain ⟨n, hn⟩ := (eventually_atTop.mp (ht.eventually (Iio_mem_nhds hε)))
  refine ⟨∑ i ∈ Finset.range n, Polynomial.C (a⁻¹) * (Polynomial.X * Polynomial.C (a⁻¹)) ^ i, ?_⟩
  intro z hz
  have hza : z / a ≠ 1 := by
    intro heq
    have : ‖z / a‖ = 1 := by rw [heq]; norm_num
    linarith [hr z hz]
  have haz : a - z ≠ 0 := by
    intro h
    have : z = a := by linear_combination -h
    subst z
    simp [ha] at hza
  have heval : (∑ i ∈ Finset.range n, Polynomial.C (a⁻¹) * (Polynomial.X * Polynomial.C (a⁻¹)) ^ i : Polynomial ℂ).eval z = a⁻¹ * ∑ i ∈ Finset.range n, (z / a)^i := by
    simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum, div_eq_mul_inv]
  rw [heval]
  have hid : a⁻¹ * (∑ i ∈ Finset.range n, (z / a)^i) - (a-z)⁻¹ = -(z/a)^n * (a-z)⁻¹ := by
    rw [geom_sum_eq hza]
    field_simp [ha, haz, sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp haz))]
    <;> ring
  rw [hid, norm_mul, norm_neg, norm_pow]
  exact lt_of_le_of_lt (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hr z hz) n) (hbound z hz) (norm_nonneg _) (pow_nonneg hq0 _)) (hn n le_rfl)

/-- Uniform polynomial approximability of a complex function on a set. -/
@[blueprint "RungeTheorem.MainTheorem"]
def PolyApprox (K : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ ε > 0, ∃ p : Polynomial ℂ, ∀ z ∈ K, ‖p.eval z - f z‖ < ε

/-- Sums of uniformly polynomial-approximable functions are approximable, by splitting the error. -/
@[blueprint "RungeTheorem.MainTheorem"]
lemma polyApprox_add {K : Set ℂ} {f g : ℂ → ℂ}
    (hf : PolyApprox K f) (hg : PolyApprox K g) : PolyApprox K (fun z => f z + g z) := by
  intro ε hε
  obtain ⟨p, hp⟩ := hf (ε/2) (by positivity)
  obtain ⟨q, hq⟩ := hg (ε/2) (by positivity)
  refine ⟨p + q, ?_⟩
  intro z hz
  simp only [Polynomial.eval_add]
  calc
    ‖p.eval z + q.eval z - (f z + g z)‖ = ‖(p.eval z - f z) + (q.eval z - g z)‖ := by congr 1 <;> ring
    _ ≤ ‖p.eval z - f z‖ + ‖q.eval z - g z‖ := norm_add_le _ _
    _ < ε := by linarith [hp z hz, hq z hz]

/-- Products of bounded uniformly polynomial-approximable functions are approximable, by the product error estimate. -/
@[blueprint "RungeTheorem.MainTheorem"]
lemma polyApprox_mul {K : Set ℂ} {f g : ℂ → ℂ} {M : ℝ}
    (hf : PolyApprox K f) (hg : PolyApprox K g)
    (hM : 0 ≤ M) (hfM : ∀ z ∈ K, ‖f z‖ ≤ M) (hgM : ∀ z ∈ K, ‖g z‖ ≤ M) :
    PolyApprox K (fun z => f z * g z) := by
  intro ε hε
  let δ := min 1 (ε / (2 * (M + 1)))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨p, hp⟩ := hf δ hδ
  obtain ⟨q, hq⟩ := hg δ hδ
  refine ⟨p*q, ?_⟩
  intro z hz
  have hp' : ‖p.eval z‖ ≤ M+1 := by
    have : ‖p.eval z‖ ≤ ‖p.eval z - f z‖ + ‖f z‖ := by
      calc
        ‖p.eval z‖ = ‖(p.eval z - f z) + f z‖ := by congr 1 <;> ring
        _ ≤ _ := norm_add_le _ _
    have hd : δ ≤ 1 := min_le_left _ _
    linarith [hp z hz, hfM z hz]
  have hd : δ ≤ ε / (2 * (M+1)) := min_le_right _ _
  have hδM : δ * (2 * (M+1)) ≤ ε := by
    exact (le_div_iff₀ (by positivity)).mp hd
  simp only [Polynomial.eval_mul]
  calc
    ‖p.eval z * q.eval z - f z * g z‖ = ‖p.eval z * (q.eval z - g z) + (p.eval z - f z) * g z‖ := by congr 1 <;> ring
    _ ≤ ‖p.eval z‖ * ‖q.eval z - g z‖ + ‖p.eval z - f z‖ * ‖g z‖ := by simpa only [norm_mul] using norm_add_le (p.eval z * (q.eval z - g z)) ((p.eval z - f z) * g z)
    _ < ε := by
      have hq' := hq z hz
      have hp'' := hp z hz
      have hgm := hgM z hz
      have hpn := norm_nonneg (p.eval z)
      have hgn := norm_nonneg (g z)
      have hen := norm_nonneg (p.eval z - f z)
      nlinarith
/-- Uniform limits of polynomial-approximable functions are approximable, by splitting the error. -/
@[blueprint "RungeTheorem.MainTheorem"]
lemma polyApprox_of_uniform {K : Set ℂ} {f : ℂ → ℂ}
    (h : ∀ ε > 0, ∃ g : ℂ → ℂ, PolyApprox K g ∧
      ∀ z ∈ K, ‖g z - f z‖ < ε) : PolyApprox K f := by
  intro ε hε
  obtain ⟨g, hg, hgf⟩ := h (ε/2) (by positivity)
  obtain ⟨p, hp⟩ := hg (ε/2) (by positivity)
  refine ⟨p, ?_⟩
  intro z hz
  calc
    ‖p.eval z - f z‖ = ‖(p.eval z - g z) + (g z - f z)‖ := by congr 1 <;> ring
    _ ≤ ‖p.eval z - g z‖ + ‖g z - f z‖ := norm_add_le _ _
    _ < ε := by linarith [hp z hz, hgf z hz]
/-- Powers of a bounded polynomial-approximable function are approximable, by induction and product closure. -/
@[blueprint "RungeTheorem.MainTheorem"]
lemma polyApprox_pow {K : Set ℂ} {f : ℂ → ℂ} {M : ℝ}
    (hf : PolyApprox K f) (hM : 0 ≤ M) (hfM : ∀ z ∈ K, ‖f z‖ ≤ M) :
    ∀ n : ℕ, PolyApprox K (fun z => f z ^ n) := by
  intro n
  induction n with
  | zero =>
    intro ε hε
    refine ⟨1, ?_⟩
    simp [hε]
  | succ n ih =>
    have hpow : ∀ z ∈ K, ‖f z ^ n‖ ≤ M^n := by
      intro z hz
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hfM z hz) n
    have h := polyApprox_mul hf ih (M := max M (M^n))
      (le_trans hM (le_max_left _ _))
      (fun z hz => le_trans (hfM z hz) (le_max_left _ _))
      (fun z hz => le_trans (hpow z hz) (le_max_right _ _))
    simpa only [pow_succ'] using h
/-- Constant multiples are approximable, by scaling the error tolerance. -/
@[blueprint "RungeTheorem.MainTheorem"]
lemma polyApprox_const_mul {K : Set ℂ} {f : ℂ → ℂ} (hf : PolyApprox K f) (c : ℂ) :
    PolyApprox K (fun z => c * f z) := by
  intro ε hε
  obtain ⟨p, hp⟩ := hf (ε / (‖c‖ + 1)) (by positivity)
  refine ⟨Polynomial.C c * p, ?_⟩
  intro z hz
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  rw [← mul_sub, norm_mul]
  have h := hp z hz
  have hc : 0 < ‖c‖ + 1 := by positivity
  have hh : (‖c‖ + 1) * ‖p.eval z - f z‖ < ε := by simpa [mul_comm] using (lt_div_iff₀ hc).mp h
  have hn := norm_nonneg (p.eval z - f z)
  nlinarith

/-- Finite sums are approximable, by induction on the finite set. -/
@[blueprint "RungeTheorem.MainTheorem"]
lemma polyApprox_sum {K : Set ℂ} {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (h : ∀ i ∈ s, PolyApprox K (f i)) : PolyApprox K (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    refine ⟨0, ?_⟩
    simp [hε]
  | @insert i s hi ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at h
    simpa [Finset.sum_insert, hi] using polyApprox_add h.1 (ih h.2)
/-- The resolvent of a bounded approximable function is approximable when its geometric ratio is uniformly below one, using geometric partial sums. -/
@[blueprint "RungeTheorem.MainTheorem"]
lemma polyApprox_resolvent {K : Set ℂ} {f : ℂ → ℂ} {M q B : ℝ} {t : ℂ}
    (hf : PolyApprox K f) (hM : 0 ≤ M) (hfM : ∀ z ∈ K, ‖f z‖ ≤ M)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hq : ∀ z ∈ K, ‖t * f z‖ ≤ q)
    (hB : ∀ z ∈ K, ‖f z / (1 - t * f z)‖ ≤ B) :
    PolyApprox K (fun z => f z / (1 - t * f z)) := by
  apply polyApprox_of_uniform
  intro ε hε
  have ht : Tendsto (fun n : ℕ => q^n * B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const B
  obtain ⟨n, hn⟩ := (eventually_atTop.mp (ht.eventually (Iio_mem_nhds hε)))
  refine ⟨fun z => ∑ i ∈ Finset.range n, t^i * f z^(i+1), ?_, ?_⟩
  · apply polyApprox_sum
    intro i hi
    exact polyApprox_const_mul (polyApprox_pow hf hM hfM (i+1)) (t^i)
  · intro z hz
    have hne : t * f z ≠ 1 := by
      intro heq
      have : ‖t * f z‖ = 1 := by rw [heq]; norm_num
      linarith [hq z hz]
    have hid : (∑ i ∈ Finset.range n, t ^ i * f z ^ (i+1)) - f z / (1-t*f z) = -(t*f z)^n * (f z / (1-t*f z)) := by
      have hs : (∑ i ∈ Finset.range n, t ^ i * f z ^ (i+1)) = f z * ∑ i ∈ Finset.range n, (t*f z)^i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [mul_pow, pow_succ]
        ring
      rw [hs, geom_sum_eq hne]
      have h1 : 1 - f z * t ≠ 0 := by simpa [mul_comm] using (sub_ne_zero.mpr (Ne.symm hne))
      have h2 : f z * t - 1 ≠ 0 := by simpa [mul_comm] using (sub_ne_zero.mpr hne)
      field_simp [h1, h2, mul_comm]
      <;> ring
    rw [hid, norm_mul, norm_neg, norm_pow]
    exact lt_of_le_of_lt (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hq z hz) n) (hB z hz) (norm_nonneg _) (pow_nonneg hq0 _)) (hn n le_rfl)
/-- Approximability of an inverse kernel transfers to a sufficiently close pole by the resolvent identity. -/
@[blueprint "RungeTheorem.MainTheorem"]
lemma polyApprox_near_pole {K : Set ℂ} {a b : ℂ} {M B : ℝ}
    (ha : PolyApprox K (fun z => (a-z)⁻¹))
    (hM : 0 ≤ M) (haM : ∀ z ∈ K, ‖(a-z)⁻¹‖ ≤ M)
    (hnear : ‖a-b‖ * M < 1)
    (hbB : ∀ z ∈ K, ‖(b-z)⁻¹‖ ≤ B)
    (haK : ∀ z ∈ K, a - z ≠ 0) (hbK : ∀ z ∈ K, b - z ≠ 0) :
    PolyApprox K (fun z => (b-z)⁻¹) := by
  have heq : ∀ z ∈ K, (a-z)⁻¹ / (1 - (a-b)*(a-z)⁻¹) = (b-z)⁻¹ := by
    intro z hz
    field_simp [haK z hz, hbK z hz]
    <;> ring
  have h := polyApprox_resolvent ha hM haM (q := ‖a-b‖ * M)
    (mul_nonneg (norm_nonneg _) hM) hnear
    (fun z hz => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (haM z hz) (norm_nonneg _))
    (B := B) (fun z hz => by rw [heq z hz]; exact hbB z hz)
  intro ε hε
  obtain ⟨p, hp⟩ := h ε hε
  refine ⟨p, ?_⟩
  intro z hz
  simpa only [heq z hz] using hp z hz
/-- An inverse kernel with pole outside a compact set is bounded by continuity and compactness. -/
@[blueprint "RungeTheorem.MainTheorem"]
lemma inverse_kernel_bounded {K : Set ℂ} (hK : IsCompact K) {a : ℂ} (ha : a ∉ K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K, ‖(a-z)⁻¹‖ ≤ M := by
  have hne : ∀ z ∈ K, a-z ≠ 0 := by
    intro z hz h
    have : a = z := sub_eq_zero.mp h
    exact ha (this ▸ hz)
  have hc : ContinuousOn (fun z : ℂ => (a-z)⁻¹) K :=
    (continuousOn_const.sub continuousOn_id).inv₀ hne
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  exact ⟨max M 0, le_max_right _ _, fun z hz => le_trans (hM z hz) (le_max_left _ _)⟩
/-- The set of approximable poles outside a compact set is open, by local propagation. -/
@[blueprint "RungeTheorem.MainTheorem"]
lemma inverse_kernel_set_open {K : Set ℂ} (hK : IsCompact K) :
    IsOpen {a : ℂ | a ∉ K ∧ PolyApprox K (fun z => (a-z)⁻¹)} := by
  rw [Metric.isOpen_iff]
  intro a ⟨ha, hap⟩
  obtain ⟨M, hM, haM⟩ := inverse_kernel_bounded hK ha
  obtain ⟨δ, hδ, hδball⟩ := (Metric.isOpen_iff.mp hK.isClosed.isOpen_compl) a ha
  refine ⟨min δ (1 / (M+1)), by positivity, ?_⟩
  intro b hb
  have hbδ : dist b a < δ := lt_of_lt_of_le hb (min_le_left _ _)
  have hbK : b ∉ K := hδball hbδ
  obtain ⟨B, hB, hbB⟩ := inverse_kernel_bounded hK hbK
  have hba : ‖a-b‖ < 1 / (M+1) := by
    rw [← dist_eq_norm, dist_comm]
    exact lt_of_lt_of_le hb (min_le_right _ _)
  have hnear : ‖a-b‖ * M < 1 := by
    have h := (lt_div_iff₀ (show 0 < M+1 by positivity)).mp hba
    have hn := norm_nonneg (a-b)
    nlinarith
  refine ⟨hbK, polyApprox_near_pole hap hM haM hnear hbB ?_ ?_⟩
  · intro z hz h; exact ha ((sub_eq_zero.mp h) ▸ hz)
  · intro z hz h; exact hbK ((sub_eq_zero.mp h) ▸ hz)
/-- The inverse kernel is uniformly bounded near a pole, using the resolvent identity and a triangle inequality. -/
@[blueprint "RungeTheorem.MainTheorem"]
lemma inverse_kernel_near_bound {K : Set ℂ} {a b : ℂ} {M : ℝ}
    (hM : 0 ≤ M) (haM : ∀ z ∈ K, ‖(a-z)⁻¹‖ ≤ M)
    (ha : a ∉ K) (hb : b ∉ K) (hd : ‖a-b‖ * M < 1/2) :
    ∀ z ∈ K, ‖(b-z)⁻¹‖ ≤ 2*M := by
  intro z hz
  have ha' : a-z ≠ 0 := by intro h; exact ha ((sub_eq_zero.mp h) ▸ hz)
  have hb' : b-z ≠ 0 := by intro h; exact hb ((sub_eq_zero.mp h) ▸ hz)
  have heq : (b-z)⁻¹ = (a-z)⁻¹ + (a-b) * (a-z)⁻¹ * (b-z)⁻¹ := by
    field_simp [ha', hb']
    <;> ring
  have htri := norm_add_le ((a-z)⁻¹) ((a-b) * (a-z)⁻¹ * (b-z)⁻¹)
  rw [← heq, norm_mul, norm_mul] at htri
  have hprod : ‖a-b‖ * ‖(a-z)⁻¹‖ ≤ ‖a-b‖ * M :=
    mul_le_mul_of_nonneg_left (haM z hz) (norm_nonneg _)
  have hprod2 := mul_le_mul_of_nonneg_right hprod (norm_nonneg ((b-z)⁻¹))
  have hhalf : (‖a-b‖ * M) * ‖(b-z)⁻¹‖ ≤ (1/2 : ℝ) * ‖(b-z)⁻¹‖ :=
    mul_le_mul_of_nonneg_right hd.le (norm_nonneg _)
  nlinarith [haM z hz]
/-- The set of nonapproximable poles outside the compact set is open, using symmetric local propagation. -/
@[blueprint "RungeTheorem.MainTheorem"]
lemma inverse_kernel_nonapprox_open {K : Set ℂ} (hK : IsCompact K) :
    IsOpen {a : ℂ | a ∉ K ∧ ¬ PolyApprox K (fun z => (a-z)⁻¹)} := by
  rw [Metric.isOpen_iff]
  intro a ⟨ha, han⟩
  obtain ⟨M, hM, haM⟩ := inverse_kernel_bounded hK ha
  obtain ⟨δ, hδ, hδball⟩ := (Metric.isOpen_iff.mp hK.isClosed.isOpen_compl) a ha
  refine ⟨min δ (1 / (4*(M+1))), by positivity, ?_⟩
  intro b hb
  have hbδ : dist b a < δ := lt_of_lt_of_le hb (min_le_left _ _)
  have hbK : b ∉ K := hδball hbδ
  have hba : ‖a-b‖ < 1 / (4*(M+1)) := by
    rw [← dist_eq_norm, dist_comm]
    exact lt_of_lt_of_le hb (min_le_right _ _)
  have hm : ‖a-b‖ * M < 1/4 := by
    have h := (lt_div_iff₀ (show 0 < 4*(M+1) by positivity)).mp hba
    have hn := norm_nonneg (a-b)
    nlinarith
  have hbM : ∀ z ∈ K, ‖(b-z)⁻¹‖ ≤ 2*M := inverse_kernel_near_bound hM haM ha hbK (by linarith)
  have hnear : ‖b-a‖ * (2*M) < 1 := by rw [norm_sub_rev]; nlinarith
  refine ⟨hbK, fun hbp => han (polyApprox_near_pole hbp (by positivity) hbM hnear haM ?_ ?_)⟩
  · intro z hz h; exact hbK ((sub_eq_zero.mp h) ▸ hz)
  · intro z hz h; exact ha ((sub_eq_zero.mp h) ▸ hz)
/-- A sufficiently distant pole is approximable, by a geometric expansion. -/
@[blueprint "RungeTheorem.MainTheorem"]
lemma exists_approximable_pole {K : Set ℂ} (hK : IsCompact K) :
    ∃ a : ℂ, a ∉ K ∧ PolyApprox K (fun z => (a-z)⁻¹) := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (f := fun z : ℂ => z) continuousOn_id
  let M := max R 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hnorm : ∀ z ∈ K, ‖z‖ ≤ M := fun z hz => le_trans (hR z hz) (le_max_left _ _)
  let a : ℂ := ((2*M : ℝ) : ℂ)
  have ha_norm : ‖a‖ = 2*M := by simp [a, hM.le]
  have ha : a ≠ 0 := by intro h; rw [h, norm_zero] at ha_norm; linarith
  have haK : a ∉ K := by intro h; have := hnorm a h; linarith
  obtain ⟨B, hB, hb⟩ := inverse_kernel_bounded hK haK
  refine ⟨a, haK, far_pole ha (q := 1/2) (B := B+1) (by norm_num) (by norm_num) (by positivity) ?_ ?_⟩
  · intro z hz
    rw [norm_div, ha_norm]
    apply (div_le_iff₀ (by positivity : 0 < 2*M)).2
    have := hnorm z hz
    linarith
  · intro z hz; have := hb z hz; linarith
/-- Every inverse kernel with pole outside a compact set with connected complement is approximable. The approximable poles form a nonempty clopen subset of the complement. -/
@[blueprint "RungeTheorem.MainTheorem"]
lemma inverse_kernel_approx {K : Set ℂ} (hK : IsCompact K) (hc : IsConnected Kᶜ) :
    ∀ a ∉ K, PolyApprox K (fun z => (a-z)⁻¹) := by
  let P : Set ℂ := {a | a ∉ K ∧ PolyApprox K (fun z => (a-z)⁻¹)}
  let Q : Set ℂ := {a | a ∉ K ∧ ¬PolyApprox K (fun z => (a-z)⁻¹)}
  have hP : IsOpen P := inverse_kernel_set_open hK
  have hQ : IsOpen Q := inverse_kernel_nonapprox_open hK
  have hdis : Disjoint P Q := by
    apply Set.disjoint_left.mpr
    intro a ha hb
    exact hb.2 ha.2
  have hcover : Kᶜ ⊆ P ∪ Q := by
    intro a ha
    by_cases h : PolyApprox K (fun z => (a-z)⁻¹)
    · exact Or.inl ⟨ha, h⟩
    · exact Or.inr ⟨ha, h⟩
  obtain hp | hq := hc.isPreconnected.subset_or_subset hP hQ hdis hcover
  · intro a ha
    exact (hp ha).2
  · obtain ⟨a, ha, hap⟩ := exists_approximable_pole hK
    exact False.elim ((hq ha).2 hap)
/-- Finite weighted sums of inverse kernels are approximable, using closure under sums and scalar multiplication. -/
@[blueprint "RungeTheorem.MainTheorem"]
lemma finite_kernel_sum_approx {K : Set ℂ} (hK : IsCompact K) (hc : IsConnected Kᶜ)
    {ι : Type*} (s : Finset ι) (a c : ι → ℂ) (ha : ∀ i ∈ s, a i ∉ K) :
    PolyApprox K (fun z => ∑ i ∈ s, c i * (a i-z)⁻¹) := by
  apply polyApprox_sum
  intro i hi
  exact polyApprox_const_mul (inverse_kernel_approx hK hc (a i) (ha i hi)) (c i)
/-- A uniform limit of finite kernel sums is polynomial-approximable, by uniform closure. -/
@[blueprint "RungeTheorem.MainTheorem"]
lemma polyApprox_of_kernel_sums {K : Set ℂ} {f : ℂ → ℂ}
    (hK : IsCompact K) (hc : IsConnected Kᶜ)
    (h : ∀ ε > 0, ∃ (s : Finset ℕ) (a c : ℕ → ℂ),
      (∀ i ∈ s, a i ∉ K) ∧ ∀ z ∈ K, ‖(∑ i ∈ s, c i * (a i-z)⁻¹) - f z‖ < ε) :
    PolyApprox K f := by
  apply polyApprox_of_uniform
  intro ε hε
  obtain ⟨s, a, c, ha, hs⟩ := h ε hε
  exact ⟨_, finite_kernel_sum_approx hK hc s a c ha, hs⟩

end RungeTheorem
