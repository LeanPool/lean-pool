/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22V.OscillatoryLaguerreKernel
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! Identification of the Taylor coefficients of the rational kernel with the
actual weighted half-line matrix elements. The ordinary Laguerre family is
specified by its classical generating function. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Complex Filter Metric
open scoped Topology
namespace U22V.Laguerre

/-- The n-th ordinary Laguerre polynomial evaluated at t, using its
classical generating function convention. -/
def ordinary (n : ℕ) (t : ℝ) : ℂ :=
  iteratedDeriv n (gen t) 0 / (n.factorial : ℂ)

/-- The angular Cauchy weight for the `n`th coefficient on the circle of radius `r`. -/
def cauchyWeight (r : ℝ) (n : ℕ) (θ : ℝ) : ℂ :=
  (2*(Real.pi:ℂ)*I)⁻¹ * (circleMap 0 r θ * I) * (1 / (circleMap 0 r θ)^(n+1))

/-- Integrate around the radius-`r` circle to extract the `n`th Taylor coefficient. -/
def extract (r : ℝ) (n : ℕ) (f : ℂ → ℂ) : ℂ :=
  ∫ θ : ℝ in Icc 0 (2*Real.pi), cauchyWeight r n θ * f (circleMap 0 r θ)

theorem extract_eq {r : ℝ} (hr : 0 < r) (n : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall 0 r)) :
    extract r n f = iteratedDeriv n f 0 / (n.factorial : ℂ) := by
  have h := hf.circleIntegral_one_div_sub_center_pow_smul hr n
  rw [circleIntegral_def_Icc] at h
  simp only [sub_zero, smul_eq_mul, deriv_circleMap] at h
  unfold extract cauchyWeight
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  simp_rw [mul_assoc] at h
  rw [h]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem norm_arg (r θ : ℝ) (hr : 0 ≤ r) : ‖circleMap 0 r θ‖ = r := by
  simp [abs_of_nonneg hr]

private theorem gen_diff (t : ℝ) {r : ℝ} (hr : r ≤ 1 / 8) :
    DifferentiableOn ℂ (gen t) (closedBall 0 r) := by
  intro z hz
  have hn : ‖z‖ ≤ r := by simpa [mem_closedBall] using hz
  have hne : 1-z ≠ 0 := by
    intro he
    rw [←sub_eq_zero.mp he, norm_one] at hn
    linarith
  unfold gen
  fun_prop

theorem ordinary_extract (n : ℕ) (t : ℝ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 8) :
    extract r n (gen t) = ordinary n t :=
  extract_eq hr n (gen_diff t hr')

/-- Convergent generating series on a neighborhood of zero fixes the
normalization of every function in the family. -/
theorem hasSum_ordinary (t : ℝ) {z : ℂ} (hz : ‖z‖ < 1 / 8) :
    HasSum (fun n : ℕ => ordinary n t * z^n) (gen t z) := by
  have h := Complex.hasSum_taylorSeries_on_ball
    ((gen_diff t (r := 1/8) le_rfl).mono ball_subset_closedBall)
    (show z ∈ ball (0:ℂ) (1/8) by simpa [mem_ball] using hz)
  convert h using 1
  ext n
  simp [ordinary,div_eq_mul_inv]
  ring

theorem ordinary_measurable (n : ℕ) : Measurable (ordinary n) := by
  have he (t : ℝ) := ordinary_extract n t (r := 1/8) (by norm_num) le_rfl
  simp_rw [← funext he]
  unfold extract
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  unfold Function.uncurry cauchyWeight gen
  fun_prop

private theorem norm_gen {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) :
    ‖gen t z‖ ≤ 2*Real.exp (t/4) := by
  have hb := norm_sub_norm_le (1:ℂ) z
  rw [norm_one] at hb
  have hd : ‖(1:ℂ)-z‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num : (0:ℝ)<2)]
    linarith
  have hq := (abs_le.mp ((Complex.abs_re_le_norm _).trans (frac_small hz))).1
  have he : (-(t:ℂ)*(z/(1-z))).re ≤ t/4 := by
    rw [neg_mul,neg_re,mul_re]
    simp only [ofReal_re,ofReal_im,zero_mul,sub_zero]
    nlinarith [mul_le_mul_of_nonneg_left hq ht]
  rw [gen, norm_mul, norm_inv, Complex.norm_exp]
  exact mul_le_mul hd (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by norm_num)

theorem ordinary_norm {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ‖ordinary n t‖ ≤ (2*(8:ℝ)^n) * Real.exp (t/4) := by
  have hc := ((gen_diff t (r:=1/8) le_rfl).mono closure_ball_subset_closedBall).diffContOnCl
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (by norm_num : (0:ℝ)<1/8) hc (fun z hz => norm_gen ht (by simpa [mem_sphere] using hz.le))
  rw [ordinary,norm_div,show ‖(n.factorial:ℂ)‖ = (n.factorial:ℝ) by simp,
    div_le_iff₀ (by exact_mod_cast n.factorial_pos)]
  convert h using 1
  simp [div_eq_mul_inv]
  ring

theorem weight_norm (r : ℝ) (n : ℕ) (θ : ℝ) : ‖cauchyWeight r n θ‖ = ‖cauchyWeight r n 0‖ := by
  simp [cauchyWeight]

/-- Cauchy coefficient extraction commutes with the half-line integral.
The majorant holds on the entire compact extraction circle. -/
private theorem extract_integral (n : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 8)
    {f : ℝ → ℂ} (hf : Measurable f)
    (hint : IntegrableOn (fun t => ‖f t‖ * Real.exp (t / 4)) (Ioi 0)) :
    extract r n (fun z => ∫ t : ℝ in Ioi 0, f t * gen t z) =
      ∫ t : ℝ in Ioi 0, f t * ordinary n t := by
  let μ : Measure ℝ := volume.restrict (Icc 0 (2*Real.pi))
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let W := cauchyWeight r n
  let Z := circleMap 0 r
  let F (θ t : ℝ) := W θ * (f t * gen t (Z θ))
  have hi : Integrable (Function.uncurry F) (μ.prod ν) := by
    have hdom := (integrable_const (μ := μ) (2*‖W 0‖)).mul_prod hint
    apply hdom.mono'
    · apply Measurable.aestronglyMeasurable
      dsimp [F,W,Z,Function.uncurry,cauchyWeight,gen]
      fun_prop
    · have htime : ∀ᵐ t ∂ν, 0<t := ae_restrict_mem measurableSet_Ioi
      filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).tendsto_ae
          htime] with x hx
      dsimp [Function.uncurry,F]
      have hgen := norm_gen hx.le (z := Z x.1) ((norm_arg r x.1 hr.le).le.trans hr')
      simp only [norm_mul, show ‖W x.1‖ = ‖W 0‖ from weight_norm _ _ _]
      calc
        _ ≤ ‖W 0‖*(‖f x.2‖*(2*Real.exp (x.2/4))) := by gcongr
        _ = _ := by ring
  have hswap := integral_integral_swap hi
  change (∫ θ, W θ * (∫ t, f t * gen t (Z θ) ∂ν) ∂μ) =
    ∫ t, f t * ordinary n t ∂ν
  calc
    _ = ∫ θ, ∫ t, F θ t ∂ν ∂μ := by
      congr 1; ext θ; exact (integral_const_mul _ _).symm
    _ = ∫ t, ∫ θ, F θ t ∂μ ∂ν := hswap
    _ = _ := by
      congr 1; ext t
      rw [← ordinary_extract n t hr hr']
      change (∫ θ, W θ * (f t * gen t (Z θ)) ∂μ) =
        f t * (∫ θ, W θ * gen t (Z θ) ∂μ)
      rw [← integral_const_mul]
      congr 1; ext θ; ring

private def phaseWeight (σ t : ℝ) : ℂ := Complex.exp (-((1:ℂ)+I*σ)*t)

private theorem phase_norm (σ t : ℝ) : ‖phaseWeight σ t‖ = Real.exp (-t) := by
  simp [phaseWeight,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

private theorem weighted_integrable (σ : ℝ) {g : ℝ → ℂ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ t : ℝ, 0≤t → ‖g t‖ ≤ C*Real.exp (t/4)) :
    IntegrableOn (fun t => ‖phaseWeight σ t * g t‖ * Real.exp (t/4)) (Ioi 0) := by
  have hd := (integrableOn_exp_mul_Ioi (a := -(1/2)) (by norm_num) 0).const_mul C
  apply hd.mono'
  · apply Measurable.aestronglyMeasurable
    unfold phaseWeight
    fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le), norm_mul,phase_norm]
    calc
      _ ≤ Real.exp (-t)*(C*Real.exp (t/4))*Real.exp (t/4) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC t ht.le) (Real.exp_pos _).le)
          (Real.exp_pos _).le
      _ = C * Real.exp (-(1/2)*t) := by
        rw [show -(1/2)*t = -t+t/4+t/4 by ring, Real.exp_add,Real.exp_add]; ring

private theorem affine_coeff (A B : ℂ) (hA : A ≠ 0) (n : ℕ) :
    iteratedDeriv n (fun v : ℂ => (A-B*v)⁻¹) 0 / (n.factorial : ℂ) = A⁻¹*(B/A)^n := by
  by_cases hB : B=0
  · subst B
    cases n <;> simp [iteratedDeriv_const]
  have hf := (Complex.one_div_sub_hasFPowerSeriesOnBall_zero (div_ne_zero hA hB)).hasFPowerSeriesAt
  have ha : AnalyticAt ℂ (fun x : ℂ => 1 / (A / B - x)) 0 := hf.analyticAt
  have ht := ha.hasFPowerSeriesAt
  have he := FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    (HasFPowerSeriesAt.eq_formalMultilinearSeries ht hf)
  have hg := congrFun he n
  change iteratedDeriv n (fun x : ℂ => 1/(A/B-x)) 0 / (n.factorial:ℂ) =
    ((A/B)^(n+1))⁻¹ at hg
  have heq : (fun v : ℂ => (A-B*v)⁻¹) = fun v => B⁻¹ * (1/(A/B-v)) := by
    ext v
    have h : A-B*v = B*(A/B-v) := by field_simp
    rw [h,mul_inv_rev,one_div,mul_comm]
  rw [heq,iteratedDeriv_const_mul_field, mul_div_assoc, hg, pow_succ, div_pow,div_pow]
  field_simp

private theorem extract_congr (r : ℝ) (n : ℕ) {f g : ℂ → ℂ}
    (h : ∀ θ, f (circleMap 0 r θ) = g (circleMap 0 r θ)) :
    extract r n f = extract r n g := by
  unfold extract
  simp_rw [h]

private theorem extract_column {σ K : ℝ} (hK : 1 + |σ| ≤ K) (j : ℕ) {r : ℝ}
    (hr : 0 < r) (hrd : r ≤ radiusStep K) {z : ℂ} (hz : ‖z‖ ≤ 1 + radiusStep K) :
    extract r j (fun v => (den σ z v)⁻¹) = column σ j z := by
  have hKpos : 0 < K := by linarith [abs_nonneg σ]
  have hnon {v : ℂ} (hv : ‖v‖ ≤ r) : den σ z v ≠ 0 :=
    norm_pos_iff.mp <| lt_of_lt_of_le (by positivity) (bidisk_estimate hK hz (hv.trans hrd)).1
  have hA : base σ z ≠ 0 := by
    simpa [den_eq] using (hnon (v:=0) (by simp [hr.le]))
  rw [extract_eq hr j]
  · change iteratedDeriv j (fun v => (den σ z v)⁻¹) 0 / _ = _
    simp_rw [den_eq]
    exact affine_coeff _ _ hA j
  · intro v hv
    have hne := hnon (v:=v) (by simpa [mem_closedBall] using hv)
    unfold den at *
    fun_prop

/-- The rational coefficient is exactly the oscillatory Laguerre matrix
element with Lebesgue measure on the positive half-line. -/
theorem coeff_eq_weighted_integral (σ : ℝ) (l j : ℕ) :
    coeff σ l j = ∫ t : ℝ in Ioi 0,
      Complex.exp (-((1:ℂ)+I*σ)*t) * ordinary l t * ordinary j t := by
  let K := 1+|σ|
  have hK : 1+|σ| ≤ K := le_rfl
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hd : 0 < radiusStep K := by unfold radiusStep; positivity
  let r := min (1/8) (radiusStep K)
  have hr : 0<r := lt_min (by norm_num) hd
  have hr' : r ≤ 1/8 := min_le_left _ _
  have hrd : r ≤ radiusStep K := min_le_right _ _
  have hR : r ≤ 1+radiusStep K := by linarith
  have hcir (θ : ℝ) : ‖circleMap 0 r θ‖ ≤ r := (norm_arg r θ hr.le).le
  have hpM : Measurable (phaseWeight σ) := by unfold phaseWeight; fun_prop
  have hfun {z : ℂ} (hz : ‖z‖ ≤ r) :
      column σ j z = ∫ t : ℝ in Ioi 0, (phaseWeight σ t * gen t z) * ordinary j t := by
    have hgm : Measurable (fun t : ℝ => gen t z) := by unfold gen; fun_prop
    rw [← extract_integral j hr hr' (f := fun t => phaseWeight σ t * gen t z) (hf := hpM.mul hgm)]
    · rw [← extract_column hK j hr hrd (hz.trans hR)]
      apply extract_congr
      intro θ
      exact (integral_gen_mul_gen σ (hz.trans hr') ((hcir θ).trans hr')).symm
    · exact weighted_integrable σ hgm (fun t ht => norm_gen ht (hz.trans hr'))
  have hc : DifferentiableOn ℂ (column σ j) (closedBall 0 r) :=
    (column_diff j hK).mono (closedBall_subset_closedBall hR)
  rw [coeff, ← extract_eq hr l hc]
  calc
    _ = extract r l (fun z => ∫ t : ℝ in Ioi 0, (phaseWeight σ t * ordinary j t) * gen t z) := by
      apply extract_congr
      intro θ
      rw [hfun (hcir θ)]
      congr 1; ext t; ring
    _ = ∫ t : ℝ in Ioi 0, (phaseWeight σ t * ordinary j t) * ordinary l t :=
      extract_integral l hr hr' (hpM.mul (ordinary_measurable j))
        (weighted_integrable σ (ordinary_measurable j) (fun t ht => ordinary_norm ht j))
    _ = _ := by congr 1; ext t; unfold phaseWeight; ring

/-- Source estimate now stated directly for the physical weighted matrix
elements at every pair of indices. -/
theorem weighted_matrix_bound {σ K : ℝ} (hK : 1 + |σ| ≤ K) (l j : ℕ) :
    ‖∫ t : ℝ in Ioi 0, Complex.exp (-((1:ℂ)+I*σ)*t)*ordinary l t*ordinary j t‖ ≤
      (4*K*(radiusStep K)⁻¹^j)/(1+radiusStep K)^l := by
  rw [← coeff_eq_weighted_integral]
  exact coeff_bound hK l j

/-- At zero modulation the same family has the unit Kronecker Gram matrix
for the bilinear weighted integral. -/
theorem weighted_orthogonality (l j : ℕ) :
    (∫ t : ℝ in Ioi 0, Complex.exp (-(t:ℂ)) * ordinary l t * ordinary j t)
      = if l=j then 1 else 0 := by
  have h := coeff_eq_weighted_integral 0 l j
  simp only [ofReal_zero,mul_zero,add_zero,neg_mul,one_mul] at h
  rw [← h]
  have hc : column 0 j = fun z : ℂ => z^j := by ext z; simp [column,base,slope]
  rw [coeff,hc,iteratedDeriv_fun_pow_zero]
  split_ifs with hj
  · subst l; simp [Nat.factorial_ne_zero]
  · simp

/-- Real arguments give real Laguerre values. -/
theorem conj_ordinary (n : ℕ) (t : ℝ) : (starRingEnd ℂ) (ordinary n t) = ordinary n t := by
  open scoped ComplexConjugate in
  have h (k : ℕ) : conj ∘ iteratedDeriv k (gen t) ∘ conj = iteratedDeriv k (gen t) := by
    induction k with
    | zero =>
      ext z
      simp [gen, Function.comp_def, ← Complex.exp_conj]
    | succ k ih =>
      rw [iteratedDeriv_succ, ← deriv_conj_conj, ih]
  have hz := congrFun (h n) 0
  simpa [ordinary,Function.comp_def] using congrArg (fun a : ℂ => a / (n.factorial:ℂ)) hz

/-- The genuine Hermitian weighted Gram matrix equals the identity. -/
theorem hermitian_orthogonality (l j : ℕ) :
    (∫ t : ℝ in Ioi 0, Complex.exp (-(t:ℂ)) * (starRingEnd ℂ) (ordinary l t) * ordinary j t)
      = if l=j then 1 else 0 := by
  simp_rw [conj_ordinary]
  exact weighted_orthogonality l j

/-- Each weighted matrix integrand is integrable, uniformly in the sense
needed to commute any finite superposition with the integral. -/
theorem matrix_integrable (σ : ℝ) (l j : ℕ) :
    IntegrableOn (fun t : ℝ => Complex.exp (-((1:ℂ)+I*σ)*t) * ordinary l t * ordinary j t)
      (Ioi 0) := by
  let C := 2*(8:ℝ)^j
  have hc := (weighted_integrable σ (ordinary_measurable l) (fun t ht => ordinary_norm ht
      l)).const_mul C
  apply hc.mono'
  · apply Measurable.aestronglyMeasurable
    apply Measurable.mul _ (ordinary_measurable j)
    apply Measurable.mul _ (ordinary_measurable l)
    fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
    change ‖phaseWeight σ t * ordinary l t * ordinary j t‖ ≤ C * (‖phaseWeight σ t * ordinary l t‖
        * Real.exp (t/4))
    rw [norm_mul]
    have h := mul_le_mul_of_nonneg_left (ordinary_norm ht.le j) (norm_nonneg (phaseWeight σ t *
        ordinary l t))
    dsimp [C]
    exact h.trans_eq (by ring)

end U22V.Laguerre
