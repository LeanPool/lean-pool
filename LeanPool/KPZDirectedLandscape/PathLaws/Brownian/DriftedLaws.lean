/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.DriftedLawsAux
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Drifted laws -/

@[expose] public section

/-!
# Joint Brownian laws and polynomial envelopes

Providers for H `thm:ocy`'s Gaussian cancellation and R `B_poly`.
-/

open MeasureTheory ProbabilityTheory Set
open ENNReal NNReal

namespace PathLaws

universe u v

/-- Finite-dimensional Gaussian convolution is cancellable, also for singular
Gaussian vectors. H A.1 supplies independence, measurability of the queue
difference, and the law of the sum from Z `cor:Burke`. -/
theorem identDistrib_of_gaussian_add_provider
    {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ι : Type*} [Finite ι]
    (S V : Ω → (ι → ℝ)) (S' V' : Ω' → (ι → ℝ))
    (hS : HasGaussianLaw S P) (hSS' : IdentDistrib S S' P Q)
    (hV : AEMeasurable V P) (hV' : AEMeasurable V' Q)
    (hInd : IndepFun S V P) (hInd' : IndepFun S' V' Q)
    (hSum : IdentDistrib (fun ω => S ω + V ω) (fun ω => S' ω + V' ω) P Q) :
    IdentDistrib V V' P Q := by
  let : Fintype ι := Fintype.ofFinite ι
  refine ⟨hV, hV', Measure.ext_of_charFunDual (funext fun L => ?_)⟩
  -- Independence factors the characteristic function of each sum.
  have he := congrArg (fun μ => charFunDual μ L) hSum.map_eq
  rw [hInd.charFunDual_map_fun_add_eq_mul hS.aemeasurable hV,
    hInd'.charFunDual_map_fun_add_eq_mul hSS'.aemeasurable_snd hV',
    Pi.mul_apply, Pi.mul_apply, ← hSS'.map_eq] at he
  -- A Gaussian characteristic function is an exponential, even when singular.
  have hn : charFunDual (P.map S) L ≠ 0 := by
    rw [hS.charFunDual_map_eq L]
    exact Complex.exp_ne_zero _
  exact mul_left_cancel₀ hn he

/-- Gaussian cancellation upgrades to whole-line continuous paths through
finite evaluations. The H A.1 reduction supplies Brownian `S,S'` and
measurable `V,V'`; only the former must be Gaussian in advance. -/
theorem identDistrib_of_brownian_add_provider
    {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (S V : Ω → C(ℝ, ℝ)) (S' V' : Ω' → C(ℝ, ℝ)) (d m : ℝ)
    (hS : is_two_sided_brownian_with_drift S P d m)
    (hS' : is_two_sided_brownian_with_drift S' Q d m)
    (hV : AEMeasurable V P) (hV' : AEMeasurable V' Q)
    (hInd : IndepFun S V P) (hInd' : IndepFun S' V' Q)
    (hSum : IdentDistrib (fun ω => S ω + V ω) (fun ω => S' ω + V' ω) P Q) :
    IdentDistrib V V' P Q := by
  have hi := identDistrib_two_sided_brownian_with_drift_provider P Q S S' d m hS hS'
  refine ⟨hV, hV', ?_⟩
  -- Continuous paths are determined by their finite evaluations.
  apply eq_of_finset_eval_map_eq_on_dense _ _ Set.univ dense_univ
  intro F
  let e : C(ℝ, ℝ) → F → ℝ := fun w i => w i.1.1
  have hm : Measurable e := Measurable.of_eval fun i => ContinuousMap.measurable_eval _
  have hf := identDistrib_of_gaussian_add_provider P Q
    (fun ω => e (S ω)) (fun ω => e (V ω))
    (fun ω => e (S' ω)) (fun ω => e (V' ω))
    (is_two_sided_brownian_with_drift_finite_laws_provider P S d m hS (fun i : F => i.1.1)).1
    (hi.comp hm) (hm.comp_aemeasurable hV) (hm.comp_aemeasurable hV')
    (hInd.comp hm hm) (hInd'.comp hm hm) (hSum.comp hm)
  rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hV,
    AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hV']
  exact hf.map_eq

/-- The extended supremum defining R `B_poly`'s `M_θ` is measurable whenever the finite
family of continuous-path random elements is measurable. -/
theorem measurable_polynomialBrownianEnvelope_provider
    {Ω : Type u} [MeasurableSpace Ω]
    (θ : BrownianGrowthExponent) {n : ℕ}
    (B : Fin (n + 1) → Ω → C(ℝ, ℝ)) (hB : ∀ i, Measurable (B i)) :
    Measurable (fun ω => polynomialBrownianEnvelope θ (fun i => B i ω)) := by
  -- Each evaluation quotient is continuous on path space. Its supremum is
  -- lower semicontinuous, so no uncountable measurable-supremum claim is needed.
  have hm : Measurable (fun w : Fin (n + 1) → C(ℝ, ℝ) =>
      ⨆ i, ⨆ t : ℝ, ENNReal.ofReal (|w i t| / (1 + |t| ^ (θ : ℝ)))) := by
    apply LowerSemicontinuous.measurable
    apply lowerSemicontinuous_iSup
    intro i
    apply lowerSemicontinuous_iSup
    intro t
    apply Continuous.lowerSemicontinuous
    exact ENNReal.continuous_ofReal.comp
      (((continuous_eval_const t).comp (continuous_apply i)).abs.div_const _)
  exact (measurable_const.add hm).comp (Measurable.of_eval hB)

/-- The covariance calculation for two linear combinations of independent
Brownian inputs of equal diffusivity; H A.1's orthogonality step. -/
theorem brownian_linear_combination_covariance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B Y : Ω → C(ℝ, ℝ)} {dB dY b y : ℝ}
    (hB : is_two_sided_brownian_with_drift B P dB b)
    (hY : is_two_sided_brownian_with_drift Y P dY y) (hi : IndepFun B Y P)
    (a₁ a₂ c₁ c₂ s t : ℝ) :
    cov[fun ω => a₁ * B ω s + a₂ * Y ω s,
      fun ω => c₁ * B ω t + c₂ * Y ω t; P] =
      (a₁ * c₁ * dB + a₂ * c₂ * dY) * twoSidedBrownianCovariance s t := by
  obtain ⟨hgB, hmB, hcB⟩ :=
    (is_two_sided_brownian_with_drift_iff_gaussian_provider P B dB b hB.1).mp hB
  obtain ⟨hgY, hmY, hcY⟩ :=
    (is_two_sided_brownian_with_drift_iff_gaussian_provider P Y dY y hY.1).mp hY
  have hBB : cov[fun ω => B ω s, fun ω => B ω t; P] = dB * twoSidedBrownianCovariance s t := by
    simp only [covariance, (hmB s).2, (hmB t).2]; exact (hcB s t).2
  have hYY : cov[fun ω => Y ω s, fun ω => Y ω t; P] = dY * twoSidedBrownianCovariance s t := by
    simp only [covariance, (hmY s).2, (hmY t).2]; exact (hcY s t).2
  have hBY := (hi.comp (ContinuousMap.measurable_eval s) (ContinuousMap.measurable_eval
    t)).covariance_eq_zero
    (hgB.hasGaussianLaw_eval s).memLp_two (hgY.hasGaussianLaw_eval t).memLp_two
  have hYB := (hi.symm.comp (ContinuousMap.measurable_eval s) (ContinuousMap.measurable_eval
    t)).covariance_eq_zero
    (hgY.hasGaussianLaw_eval s).memLp_two (hgB.hasGaussianLaw_eval t).memLp_two
  change cov[fun ω => B ω s, fun ω => Y ω t; P] = 0 at hBY
  change cov[fun ω => Y ω s, fun ω => B ω t; P] = 0 at hYB
  change cov[a₁ • (fun ω => B ω s) + a₂ • (fun ω => Y ω s),
    c₁ • (fun ω => B ω t) + c₂ • (fun ω => Y ω t); P] = _
  rw [covariance_add_left ((hgB.hasGaussianLaw_eval s).memLp_two.const_smul a₁)
    ((hgY.hasGaussianLaw_eval s).memLp_two.const_smul a₂)
    (((hgB.hasGaussianLaw_eval t).memLp_two.const_smul c₁).add
      ((hgY.hasGaussianLaw_eval t).memLp_two.const_smul c₂)),
    covariance_add_right ((hgB.hasGaussianLaw_eval s).memLp_two.const_smul a₁)
      ((hgB.hasGaussianLaw_eval t).memLp_two.const_smul c₁)
      ((hgY.hasGaussianLaw_eval t).memLp_two.const_smul c₂),
    covariance_add_right ((hgY.hasGaussianLaw_eval s).memLp_two.const_smul a₂)
      ((hgB.hasGaussianLaw_eval t).memLp_two.const_smul c₁)
      ((hgY.hasGaussianLaw_eval t).memLp_two.const_smul c₂)]
  simp only [covariance_smul_left, covariance_smul_right, hBB, hYY, hBY, hYB, mul_zero, add_zero,
    zero_add]
  ring

/-- Linear combinations have the transported drift and diffusivity; the
Gaussian construction step of H A.1's sum/difference argument. -/
theorem brownian_linear_combination
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B Y : Ω → C(ℝ, ℝ)} {dB dY b y : ℝ}
    (hB : is_two_sided_brownian_with_drift B P dB b)
    (hY : is_two_sided_brownian_with_drift Y P dY y) (hi : IndepFun B Y P)
    (a c : ℝ) (hpos : 0 < a ^ 2 * dB + c ^ 2 * dY) :
    is_two_sided_brownian_with_drift (fun ω => a • B ω + c • Y ω) P
      (a ^ 2 * dB + c ^ 2 * dY) (a * b + c * y) := by
  obtain ⟨hgB, hmB, _⟩ :=
    (is_two_sided_brownian_with_drift_iff_gaussian_provider P B dB b hB.1).mp hB
  obtain ⟨hgY, hmY, _⟩ :=
    (is_two_sided_brownian_with_drift_iff_gaussian_provider P Y dY y hY.1).mp hY
  have hg := is_gaussian_process_path_linear_combination
    (is_gaussian_process_joint_of_independent_paths hgB hgY hi) a c
  have hm (t : ℝ) : (∫ ω, a * B ω t + c * Y ω t ∂P) = (a * b + c * y) * t := by
    rw [integral_add ((hmB t).1.const_mul _) ((hmY t).1.const_mul _),
      integral_const_mul, integral_const_mul, (hmB t).2, (hmY t).2]; ring
  apply (is_two_sided_brownian_with_drift_iff_gaussian_provider P _ _ _ hpos).mpr
  refine ⟨hg, fun t => ⟨(hg.hasGaussianLaw_eval t).integrable, hm t⟩, fun s t => ?_⟩
  refine ⟨((hg.hasGaussianLaw_eval s).memLp_two.sub (memLp_const _)).integrable_mul
    ((hg.hasGaussianLaw_eval t).memLp_two.sub (memLp_const _)), ?_⟩
  have hc := brownian_linear_combination_covariance hB hY hi a c a c s t
  simp only [covariance, hm] at hc
  change (∫ ω, (a * B ω s + c * Y ω s - (a * b + c * y) * s) *
    (a * B ω t + c * Y ω t - (a * b + c * y) * t) ∂P) = _
  simpa only [pow_two] using hc

/-- Orthogonal linear combinations of equal-diffusivity Gaussian inputs
are independent as path random elements; H A.1. -/
theorem brownian_orthogonal_combinations_independent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B Y : Ω → C(ℝ, ℝ)} {d b y : ℝ}
    (hB : is_two_sided_brownian_with_drift B P d b)
    (hY : is_two_sided_brownian_with_drift Y P d y) (hi : IndepFun B Y P)
    (a c r q : ℝ) (ho : a * r + c * q = 0) :
    IndepFun (fun ω => a • B ω + c • Y ω) (fun ω => r • B ω + q • Y ω) P := by
  classical
  have hgB := ((is_two_sided_brownian_with_drift_iff_gaussian_provider P B d b hB.1).mp hB).1
  have hgY := ((is_two_sided_brownian_with_drift_iff_gaussian_provider P Y d y hY.1).mp hY).1
  have hj := is_gaussian_process_joint_of_independent_paths hgB hgY hi
  have hleft := is_gaussian_process_path_linear_combination hj a c
  have hright := is_gaussian_process_path_linear_combination hj r q
  have hboth : IsGaussianProcess (Sum.elim (fun t ω => a * B ω t + c * Y ω t)
      (fun t ω => r * B ω t + q * Y ω t)) P := by
    apply hj.of_isGaussianProcess
    intro z
    let t := Sum.elim id id z
    let A := Sum.elim (fun _ : ℝ => a) (fun _ : ℝ => r) z
    let C := Sum.elim (fun _ : ℝ => c) (fun _ : ℝ => q) z
    refine ⟨{Sum.inl t, Sum.inr t},
      { toFun f := A * f ⟨Sum.inl t, by simp⟩ + C * f ⟨Sum.inr t, by simp⟩
        map_add' f g := by simp only [Pi.add_apply]; ring
        map_smul' k f := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }, ?_⟩
    intro ω; cases z <;> rfl
  apply independent_paths_of_evaluations
  exact hboth.indepFun_of_covariance_eq_zero hleft.aemeasurable hright.aemeasurable fun s t => by
    rw [brownian_linear_combination_covariance hB hY hi, ← add_mul, ho, zero_mul, zero_mul]

/-- Independent equal-diffusivity inputs have independent sum and difference.
In H A.1 take `S = B + Y`, `W = Y - B`; both have diffusivity `2d`. -/
theorem brownian_sum_sub_independent_provider
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B Y : Ω → C(ℝ, ℝ)) (d b y : ℝ)
    (hB : is_two_sided_brownian_with_drift B P d b)
    (hY : is_two_sided_brownian_with_drift Y P d y)
    (hInd : IndepFun B Y P) :
    is_two_sided_brownian_with_drift (fun ω => B ω + Y ω) P (2 * d) (b + y) ∧
      is_two_sided_brownian_with_drift (fun ω => Y ω - B ω) P (2 * d) (y - b) ∧
      IndepFun (fun ω => B ω + Y ω) (fun ω => Y ω - B ω) P := by
  have hs := brownian_linear_combination hB hY hInd 1 1 (by nlinarith only [hB.1])
  have hv := brownian_linear_combination hB hY hInd (-1) 1 (by nlinarith only [hB.1])
  have hi := brownian_orthogonal_combinations_independent hB hY hInd 1 1 (-1) 1 (by norm_num)
  simpa only [one_pow, neg_one_sq, one_mul, ← two_mul, one_smul,
    neg_one_mul, neg_one_smul, sub_eq_add_neg, add_comm] using And.intro hs (And.intro hv hi)

/-- The inverse sum/difference transform recovers independent outputs.
H A.1 supplies independent `S,V` with diffusivity two and their recovered
drifts, yielding the residual and departure Brownian laws. -/
theorem brownian_half_sub_half_add_independent_provider
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (S V : Ω → C(ℝ, ℝ)) (d s v : ℝ)
    (hS : is_two_sided_brownian_with_drift S P d s)
    (hV : is_two_sided_brownian_with_drift V P d v)
    (hInd : IndepFun S V P) :
    is_two_sided_brownian_with_drift
        (fun ω => (1 / 2 : ℝ) • (S ω - V ω)) P (d / 2) ((s - v) / 2) ∧
      is_two_sided_brownian_with_drift
        (fun ω => (1 / 2 : ℝ) • (S ω + V ω)) P (d / 2) ((s + v) / 2) ∧
      IndepFun (fun ω => (1 / 2 : ℝ) • (S ω - V ω))
        (fun ω => (1 / 2 : ℝ) • (S ω + V ω)) P := by
  have hs := brownian_linear_combination hS hV hInd (1/2) (-1/2) (by nlinarith only [hS.1])
  have hv := brownian_linear_combination hS hV hInd (1/2) (1/2) (by nlinarith only [hS.1])
  have hi := brownian_orthogonal_combinations_independent hS hV hInd (1/2) (-1/2) (1/2) (1/2) (by
    norm_num)
  have he (ω : Ω) : (1/2 : ℝ) • S ω + (-1/2 : ℝ) • V ω = (1/2 : ℝ) • (S ω - V ω) := by
    rw [smul_sub, sub_eq_add_neg, neg_div, neg_smul]
  have hd : (1/2 : ℝ) ^ 2 * d + (-1/2 : ℝ) ^ 2 * d = d / 2 := by ring
  have hd' : (1/2 : ℝ) ^ 2 * d + (1/2 : ℝ) ^ 2 * d = d / 2 := by ring
  have hm : (1/2 : ℝ) * s + (-1/2 : ℝ) * v = (s - v) / 2 := by ring
  have hm' : (1/2 : ℝ) * s + (1/2 : ℝ) * v = (s + v) / 2 := by ring
  simpa only [he, hd, hd', hm, hm', ← smul_add] using And.intro hs (And.intro hv hi)

/-- The dyadic Gaussian series in R `Mt_bdd` is summable and has a
Gaussian tail in its level parameter. -/
theorem dyadic_gaussian_series (r : ℝ) (hr : 1 < r) :
    Summable (fun k : ℕ => Real.exp (-(r ^ k) / 8)) ∧
      ∀ v : ℝ, 1 ≤ v →
        (∑' k : ℕ, ENNReal.ofReal (8 * Real.exp (-(v ^ 2) * r ^ k / 4))) ≤
          ENNReal.ofReal ((8 * ∑' k : ℕ, Real.exp (-(r ^ k) / 8)) * Real.exp (-(v ^ 2) / 8)) := by
  have hb (k : ℕ) : 1 + (k : ℝ) * (r - 1) ≤ r ^ k :=
    one_add_mul_sub_le_pow (by linarith only [hr]) k
  have hs : Summable (fun k : ℕ => Real.exp (-(r ^ k) / 8)) := by
    have hm := (Real.summable_exp_nat_mul_iff.mpr
      (show -(r - 1) / 8 < 0 by linarith only [hr])).mul_left (Real.exp (-1/8))
    apply hm.of_nonneg_of_le (fun _ => Real.exp_nonneg _)
    intro k
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hb k]
  refine ⟨hs, fun v hv => ?_⟩
  have hterm (k : ℕ) : 8 * Real.exp (-(v ^ 2) * r ^ k / 4) ≤
      (8 * Real.exp (-(v ^ 2) / 8)) * Real.exp (-(r ^ k) / 8) := by
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 8)
    apply Real.exp_le_exp.mpr
    have hk : 1 ≤ r ^ k := one_le_pow₀ hr.le
    have hv2 : 1 ≤ v ^ 2 := by nlinarith only [hv]
    nlinarith only [hk, hv2, mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hv2)]
  calc
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((8 * Real.exp (-(v ^ 2) / 8)) * Real.exp (-(r ^ k) / 8)) :=
      tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (hterm k)
    _ = ENNReal.ofReal ((8 * ∑' k : ℕ, Real.exp (-(r ^ k) / 8)) * Real.exp (-(v ^ 2) / 8)) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hs.mul_left _),
        _root_.tsum_mul_left]
      congr 1; ring

/-- The union bound on dyadic intervals in R `B_poly`, before the harmless
unit shift in the definition of the envelope is absorbed. -/
theorem polynomial_brownian_envelope_dyadic_tail
    (θ : BrownianGrowthExponent) (n : ℕ)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Fin (n + 1) → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) P) (v : ℝ) (hv : 1 ≤ v) :
    P {ω | ENNReal.ofReal (1 + v) < polynomialBrownianEnvelope θ (fun i => B i ω)} ≤
      ENNReal.ofReal ((n + 1 : ℝ) *
        (8 * ∑' k : ℕ, Real.exp (-((2 : ℝ) ^ (2 * (θ : ℝ) - 1)) ^ k / 8)) *
          Real.exp (-(v ^ 2) / 8)) := by
  let r := (2 : ℝ) ^ (2 * (θ : ℝ) - 1)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (by linarith only [θ.2.1])
  -- R `B_poly`: split each dyadic interval into its two Brownian half-lines.
  let Bp (i : Fin (n + 1)) (ω : Ω) : C(ℝ≥0, ℝ) :=
    ⟨fun t => B i ω t, (B i ω).continuous.comp NNReal.continuous_coe⟩
  let Bn (i : Fin (n + 1)) (ω : Ω) : C(ℝ≥0, ℝ) :=
    ⟨fun t => B i ω (-t), (B i ω).continuous.comp NNReal.continuous_coe.neg⟩
  let T (k : ℕ) : ℝ≥0 := 2 ^ (k + 1)
  let A (k : ℕ) : ℝ := v * ((2 : ℝ) ^ k) ^ (θ : ℝ)
  let E (i : Fin (n + 1)) (k : ℕ) : Set Ω :=
    {ω | A k ≤ pathAbsMax (T k) (Bp i ω)} ∪ {ω | A k ≤ pathAbsMax (T k) (Bn i ω)}
  have hA (k : ℕ) : 0 < A k := mul_pos (by linarith only [hv]) (Real.rpow_pos_of_pos (by positivity)
    _)
  have hexp (k : ℕ) : -(A k ^ 2) / (2 * (T k : ℝ)) = -(v ^ 2) * r ^ k / 4 := by
    have ht : (T k : ℝ) = 2 ^ (k + 1) := by simp only [T, NNReal.coe_pow, NNReal.coe_ofNat]
    have hp : (((2 : ℝ) ^ k) ^ (θ : ℝ)) ^ 2 = ((2 : ℝ) ^ (2 * (θ : ℝ))) ^ k := by
      rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ 2 ^ k),
        ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; push_cast; ring
    have hratio : r ^ k = ((2 : ℝ) ^ (2 * (θ : ℝ))) ^ k / (2 : ℝ) ^ k := by
      dsimp only [r]
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, div_pow]
    rw [ht, hratio]
    dsimp only [A]
    rw [mul_pow, hp, pow_succ]
    field_simp
    ring
  -- Reflection and Brownian scaling bound each dyadic maximum.
  have ht (i : Fin (n + 1)) (k : ℕ) : P (E i k) ≤
      ENNReal.ofReal (8 * Real.exp (-(v ^ 2) * r ^ k / 4)) := by
    have hp := brownian_abs_max_tail_le_provider P (Bp i) (hB i).1 (T k) (by dsimp [T]; positivity)
      (A k) (hA k)
    have hn := brownian_abs_max_tail_le_provider P (Bn i) (hB i).2.1 (T k)
      (by dsimp [T]; positivity) (A k) (hA k)
    rw [hexp] at hp hn
    calc
      _ ≤ P {ω | A k ≤ pathAbsMax (T k) (Bp i ω)} + P {ω | A k ≤ pathAbsMax (T k) (Bn i ω)}
        := measure_union_le _ _
      _ ≤ ENNReal.ofReal (4 * Real.exp (-(v ^ 2) * r ^ k / 4)) + ENNReal.ofReal (4 * Real.exp (-(v ^
        2) * r ^ k / 4)) := add_le_add hp hn
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  -- Cover a whole-line envelope exceedance by dyadic exceedances.
  have hcover : {ω | ENNReal.ofReal (1 + v) < polynomialBrownianEnvelope θ (fun i => B i ω)} ⊆ ⋃ i,
    ⋃ k, E i k := by
    intro ω hω
    by_contra hn
    have hnot : ∀ i k, ω ∉ E i k := by simpa only [mem_iUnion, not_exists] using hn
    have henv := polynomialBrownianEnvelope_le_of_dyadic θ (fun i => B i ω) v (by linarith only
      [hv])
      (fun i k t ht => by
        have hp : pathAbsMax (T k) (Bp i ω) < A k := lt_of_not_ge (fun h => hnot i k (Or.inl h))
        have hm : pathAbsMax (T k) (Bn i ω) < A k := lt_of_not_ge (fun h => hnot i k (Or.inr h))
        rcases le_total 0 t with h | h
        · have hu : (⟨t, h⟩ : ℝ≥0) ≤ T k := by
            change t ≤ (T k : ℝ)
            simpa only [T, NNReal.coe_pow, NNReal.coe_ofNat, abs_of_nonneg h] using ht
          exact ((pathAbsMax_le_iff_provider (T k) (Bp i ω) _).1 le_rfl ⟨t, h⟩ hu).trans hp.le
        · have hu : (⟨-t, neg_nonneg.mpr h⟩ : ℝ≥0) ≤ T k := by
            change -t ≤ (T k : ℝ)
            simpa only [T, NNReal.coe_pow, NNReal.coe_ofNat, abs_of_nonpos h] using ht
          have hh := ((pathAbsMax_le_iff_provider (T k) (Bn i ω) _).1 le_rfl ⟨-t, neg_nonneg.mpr h⟩
            hu).trans hm.le
          change |B i ω (- -t)| ≤ A k at hh
          simpa only [neg_neg] using hh)
    exact (not_lt_of_ge henv) hω
  -- The union bound sums over levels and scales; no independence is used.
  calc
    _ ≤ P (⋃ i, ⋃ k, E i k) := measure_mono hcover
    _ ≤ ∑' i, ∑' k, P (E i k) := (measure_iUnion_le _).trans (tsum_le_tsum fun _
      => measure_iUnion_le _)
    _ ≤ ∑' _i : Fin (n + 1), ENNReal.ofReal ((8 * ∑' k : ℕ, Real.exp (-(r ^ k) / 8)) * Real.exp (-(v
      ^ 2) / 8)) :=
      tsum_le_tsum fun i => (tsum_le_tsum (ht i)).trans ((dyadic_gaussian_series r
        hr).2 v hv)
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      push_cast
      ring

/-- R `Mt_bdd`: constants depend only on `θ,n`, before the probability space
and Brownian family are chosen. Independence is unnecessary for the union
bound. The same envelope controls all times and coordinates on one event. -/
theorem polynomial_brownian_envelope_tail_provider
    (θ : BrownianGrowthExponent) (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω]
        (P : Measure Ω) [IsProbabilityMeasure P]
        (B : Fin (n + 1) → Ω → C(ℝ, ℝ)),
        (∀ i, IsTwoSidedBrownianReal (B i) P) →
        AEMeasurable (fun ω => polynomialBrownianEnvelope θ (fun i => B i ω)) P ∧
        (∀ᵐ ω ∂P, polynomialBrownianEnvelope θ (fun i => B i ω) ≠ ∞) ∧
        ∀ u : ℝ, 1 ≤ u →
          P {ω | ENNReal.ofReal u < polynomialBrownianEnvelope θ (fun i => B i ω)} ≤
            ENNReal.ofReal (C * Real.exp (-c * u ^ 2)) := by
  let K := (n + 1 : ℝ) * (8 * ∑' k : ℕ, Real.exp (-((2 : ℝ) ^ (2 * (θ : ℝ) - 1)) ^ k / 8))
  have hK : 0 ≤ K := mul_nonneg (by positivity) (mul_nonneg (by norm_num)
    (_root_.tsum_nonneg fun _ => Real.exp_nonneg _))
  let C := K + Real.exp 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos hK (Real.exp_pos _)
  refine ⟨1/32, by norm_num, C, hC, fun Ω _ P _ B hB => ?_⟩
  have hm : AEMeasurable (fun ω => polynomialBrownianEnvelope θ (fun i => B i ω)) P :=
    (measurable_polynomialBrownianEnvelope_provider θ
      (fun i (w : Fin (n + 1) → C(ℝ, ℝ)) => w i) (fun i => measurable_pi_apply i)).comp_aemeasurable
      (AEMeasurable.of_eval fun i => (hB i).aemeasurable_and_zero_provider.1)
  have htail (u : ℝ) (hu : 1 ≤ u) :
      P {ω | ENNReal.ofReal u < polynomialBrownianEnvelope θ (fun i => B i ω)} ≤
        ENNReal.ofReal (C * Real.exp (-(1/32 : ℝ) * u ^ 2)) := by
    by_cases hu2 : 2 ≤ u
    · have ht := polynomial_brownian_envelope_dyadic_tail θ n P B hB (u/2) (by linarith only [hu2])
      have he : -((u/2) ^ 2) / 8 = -(1/32 : ℝ) * u ^ 2 := by ring
      rw [he] at ht
      exact (measure_mono (fun ω hω => lt_of_le_of_lt
        (ENNReal.ofReal_le_ofReal (by linarith only [hu2] : 1 + u/2 ≤ u)) hω)).trans
          (ht.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right (Real.exp_nonneg _)) (Real.exp_nonneg _))))
    · have hu' : u < 2 := lt_of_not_ge hu2
      have hlow : 1 ≤ Real.exp 1 * Real.exp (-(1/32 : ℝ) * u ^ 2) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        nlinarith only [hu, hu']
      have hreal : 1 ≤ C * Real.exp (-(1/32 : ℝ) * u ^ 2) := hlow.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK) (Real.exp_nonneg _))
      exact prob_le_one.trans (by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hreal)
  -- Letting the tail level tend to infinity excludes an infinite envelope.
  have hz : P {ω | polynomialBrownianEnvelope θ (fun i => B i ω) = ∞} = 0 := by
    have hb (k : ℕ) : P {ω | polynomialBrownianEnvelope θ (fun i => B i ω) = ∞} ≤
        ENNReal.ofReal (C * Real.exp (-(((k : ℝ) + 1) / 32))) := by
      have ht := htail ((k : ℝ) + 1) (by linarith only [Nat.cast_nonneg (α := ℝ) k])
      have hset : {ω | polynomialBrownianEnvelope θ (fun i => B i ω) = ∞} ⊆
          {ω | ENNReal.ofReal ((k : ℝ) + 1) < polynomialBrownianEnvelope θ (fun i => B i ω)} := by
        intro ω hω
        change polynomialBrownianEnvelope θ (fun i => B i ω) = ∞ at hω
        change ENNReal.ofReal ((k : ℝ) + 1) < _
        rw [hω]; exact ENNReal.ofReal_lt_top
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      refine (measure_mono hset).trans (ht.trans (ENNReal.ofReal_le_ofReal ?_))
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hk])) hC.le
    have ht : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1) / 32) Filter.atTop Filter.atTop :=
      ((tendsto_natCast_atTop_atTop : Filter.Tendsto (fun k : ℕ => (k : ℝ)) Filter.atTop
        Filter.atTop).atTop_add
        (tendsto_const_nhds (x := (1 : ℝ)))).atTop_div_const (by norm_num)
    have hl := (ENNReal.continuous_ofReal.tendsto (C * 0)).comp
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul C)
    have hzero : Filter.Tendsto (fun k : ℕ => ENNReal.ofReal (C * Real.exp (-(((k : ℝ) + 1) / 32))))
        Filter.atTop (nhds 0) := by simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero]
          using hl
    exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hzero
      (Filter.Eventually.of_forall hb)) bot_le
  refine ⟨hm, ?_, htail⟩
  simpa only [ae_iff, not_not] using hz

/-- R `B_poly`'s every-finite-order moments, with almost-sure finiteness kept
beside the real conversion and explicit integrability for each power. The
Brownian environment used by Z's analytic estimates supplies the premise. -/
theorem polynomial_brownian_envelope_moments_provider
    {Ω : Type u} [MeasurableSpace Ω]
    (θ : BrownianGrowthExponent) {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Fin (n + 1) → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) P) :
    (∀ᵐ ω ∂P, polynomialBrownianEnvelope θ (fun i => B i ω) ≠ ∞) ∧
      ∀ p : ℝ, 0 ≤ p → Integrable
        (fun ω => (polynomialBrownianEnvelope θ (fun i => B i ω)).toReal ^ p) P := by
  obtain ⟨c, hc, C, hC, ht⟩ := polynomial_brownian_envelope_tail_provider θ n
  obtain ⟨hm, hfin, htail⟩ := ht Ω P B hB
  let X := fun ω => (polynomialBrownianEnvelope θ (fun i => B i ω)).toReal
  have hX : AEMeasurable X P := hm.ennreal_toReal
  have hX0 (ω : Ω) : 0 ≤ X ω := ENNReal.toReal_nonneg
  let D := C + Real.exp c
  have hD : 0 < D := add_pos hC (Real.exp_pos _)
  have htall (t : ℝ) (ht : 0 < t) : P {ω | t < X ω} ≤ ENNReal.ofReal (D * Real.exp (-c * t ^ 2))
    := by
    by_cases ht1 : 1 ≤ t
    · have hset : {ω | t < X ω} ⊆ {ω | ENNReal.ofReal t < polynomialBrownianEnvelope θ (fun i => B i
      ω)} := by
        intro ω hω
        exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).2 hω).trans_le
          ENNReal.ofReal_toReal_le
      exact (measure_mono hset).trans ((htail t ht1).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.exp_nonneg _)) (Real.exp_nonneg
          _))))
    · have hlow : 1 ≤ Real.exp c * Real.exp (-c * t ^ 2) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        have : t < 1 := lt_of_not_ge ht1
        nlinarith only [hc, ht, this, mul_nonneg hc.le (show 0 ≤ 1 - t ^ 2 by nlinarith only [ht,
          this])]
      have hreal : 1 ≤ D * Real.exp (-c * t ^ 2) := hlow.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (Real.exp_nonneg _))
      exact prob_le_one.trans (by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hreal)
  refine ⟨hfin, fun p hp => ?_⟩
  rcases eq_or_lt_of_le hp with hzero | hpos
  · subst p; simpa only [Real.rpow_zero] using integrable_const (1 : ℝ)
  have hpmeas : AEMeasurable (fun ω => X ω ^ p) P := hX.pow_const p
  have hg : IntegrableOn (fun t : ℝ => D * Real.exp (-c * t ^ (2 / p))) (Ioi 0) := by
    have h := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2/p) (s := 0)
      (by norm_num) (div_pos (by norm_num) hpos) hc).const_mul D
    simpa only [IntegrableOn, Real.rpow_zero, one_mul] using h
  refine ⟨hpmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (hX0 ω) p)).2 ?_⟩
  -- R `B_poly`: integrate the tail of the power to obtain every finite moment.
  rw [lintegral_eq_lintegral_meas_lt P (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (hX0
    ω) p) hpmeas]
  apply lt_of_le_of_lt _ ((hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun t => mul_nonneg hD.le (Real.exp_nonneg _))).1 hg.2)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htpos : 0 < t := ht
  have hroot : 0 < t ^ p⁻¹ := Real.rpow_pos_of_pos htpos _
  have hset : {ω | t < X ω ^ p} ⊆ {ω | t ^ p⁻¹ < X ω} := by
    intro ω hω
    apply (Real.rpow_lt_rpow_iff hroot.le (hX0 ω) hpos).mp
    rwa [Real.rpow_inv_rpow htpos.le hpos.ne']
  have he : (t ^ p⁻¹) ^ 2 = t ^ (2 / p) := by
    rw [← Real.rpow_mul_natCast htpos.le]
    congr 1
    push_cast
    ring
  simpa only [he] using (measure_mono hset).trans (htall (t ^ p⁻¹) hroot)

/-- The directly consumable deconvolution conclusion in H A.1: from the law
of `D = (S+V)/2`, recover the Brownian law of `V`. The queue difference is
measurable in `W`, independent of `S`; the unit-diffusivity departure gives
`4dD-dS = 2 > 0`. No moment assumption on `V` is required. -/
theorem is_two_sided_brownian_with_drift_of_half_add_provider
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (S V : Ω → C(ℝ, ℝ)) (dS mS dD mD : ℝ)
    (hS : is_two_sided_brownian_with_drift S P dS mS)
    (hV : AEMeasurable V P) (hInd : IndepFun S V P)
    (hD : is_two_sided_brownian_with_drift
      (fun ω => (1 / 2 : ℝ) • (S ω + V ω)) P dD mD)
    (hd : 0 < 4 * dD - dS) :
    is_two_sided_brownian_with_drift V P (4 * dD - dS) (2 * mD - mS) := by
  let dV := 4 * dD - dS
  let mV := 2 * mD - mS
  let X := fun ω => (Real.sqrt dS)⁻¹ • (S ω - linearDriftPath mS)
  let V₀ := fun ω => affineBrownianPath (Real.sqrt dV) mV (X ω)
  -- The already supplied Brownian input supplies a reference law, so this
  -- argument does not require an unconditional Wiener-law existence theorem.
  have hV₀ : is_two_sided_brownian_with_drift V₀ P dV mV := by
    have h := is_two_sided_brownian_with_drift_affine_provider P X hS.2
      (Real.sqrt dV) mV (Real.sqrt_pos.2 hd).ne'
    have hsquare : Real.sqrt dV ^ 2 = dV := Real.sq_sqrt (show 0 ≤ dV from hd.le)
    rw [hsquare] at h
    exact h
  have hmS := (is_two_sided_brownian_with_drift_aemeasurable_zero_provider P S dS mS hS).1
  have hmV := (is_two_sided_brownian_with_drift_aemeasurable_zero_provider P V₀ dV mV hV₀).1
  have hSL : HasLaw S (P.map S) P := ⟨hmS, rfl⟩
  have hVL : HasLaw V₀ (P.map V₀) P := ⟨hmV, rfl⟩
  have hSf : IdentDistrib S (fun z : Ω × Ω => S z.1) P (P.prod P) :=
    hSL.identDistrib (hSL.comp measurePreserving_fst.hasLaw)
  have hVf : IdentDistrib V₀ (fun z : Ω × Ω => V₀ z.2) P (P.prod P) :=
    hVL.identDistrib (hVL.comp measurePreserving_snd.hasLaw)
  have hS' := brownian_drift_of_identDistrib hS hSf
  have hV' := brownian_drift_of_identDistrib hV₀ hVf
  have hi : IndepFun (fun z : Ω × Ω => S z.1) (fun z : Ω × Ω => V₀ z.2) (P.prod P) :=
    indepFun_prod₀ hmS hmV
  -- On the independent product, the half-sum has exactly the departure law.
  have hpos : 0 < (1/2 : ℝ) ^ 2 * dS + (1/2 : ℝ) ^ 2 * dV := by
    dsimp only [dV]; nlinarith only [hD.1]
  have hlin := brownian_linear_combination hS' hV' hi (1/2) (1/2) hpos
  have hdcalc : (1/2 : ℝ) ^ 2 * dS + (1/2 : ℝ) ^ 2 * dV = dD := by dsimp only [dV]; ring
  have hmcalc : (1/2 : ℝ) * mS + (1/2 : ℝ) * mV = mD := by dsimp only [mV]; ring
  have hD' : is_two_sided_brownian_with_drift
      (fun z : Ω × Ω => (1/2 : ℝ) • (S z.1 + V₀ z.2)) (P.prod P) dD mD := by
    simpa only [hdcalc, hmcalc, ← smul_add] using hlin
  have hhalf := identDistrib_two_sided_brownian_with_drift_provider P (P.prod P)
    _ _ dD mD hD hD'
  have htwo (w : C(ℝ, ℝ)) : (2 : ℝ) • ((1/2 : ℝ) • w) = w := by
    rw [smul_smul]; norm_num
  have hsum : IdentDistrib (fun ω => S ω + V ω)
      (fun z : Ω × Ω => S z.1 + V₀ z.2) P (P.prod P) := by
    have h := hhalf.comp (u := fun w : C(ℝ, ℝ) => (2 : ℝ) • w) (by fun_prop)
    simpa only [Function.comp_def, htwo] using h
  -- Cancel the nonvanishing finite Gaussian characteristic functions and
  -- upgrade from finite evaluations to the whole continuous-path law.
  have hid := identDistrib_of_brownian_add_provider P (P.prod P) S V _ _ dS mS
    hS hS' hV hVf.aemeasurable_snd hInd hi hsum
  exact brownian_drift_of_identDistrib hV' hid.symm

/-- An existing standard continuous Brownian law gives the unique law at
any positive diffusivity and drift by affine pushforward. This isolates
standard-law existence in H `thm:ocy`'s input-law construction. -/
theorem existsUnique_drifted_law_of_standard_law
    (P₀ : Measure C(ℝ, ℝ)) (h₀ : IsTwoSidedBrownianReal id P₀)
    (d m : ℝ) (hd : 0 < d) :
    ∃! P : Measure C(ℝ, ℝ),
      IsProbabilityMeasure P ∧ is_two_sided_brownian_with_drift id P d m := by
  have := h₀.1.isGaussianProcess.isProbabilityMeasure
  let f := affineBrownianPath (Real.sqrt d) m
  have hf : Measurable f := by
    change Measurable (fun w : C(ℝ, ℝ) => Real.sqrt d • w + linearDriftPath m)
    fun_prop
  have h := is_two_sided_brownian_with_drift_affine_provider P₀ id h₀
    (Real.sqrt d) m (Real.sqrt_pos.2 hd).ne'
  have hsquare : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd.le
  rw [hsquare] at h
  have hi : IdentDistrib f id P₀ (P₀.map f) :=
    ⟨hf.aemeasurable, aemeasurable_id, by rw [Measure.map_id]⟩
  have hnew := brownian_drift_of_identDistrib h hi
  refine ⟨P₀.map f, ⟨inferInstance, hnew⟩, fun Q hQ => ?_⟩
  exact two_sided_brownian_with_drift_law_unique d m Q (P₀.map f) hQ.2 hnew

end PathLaws
