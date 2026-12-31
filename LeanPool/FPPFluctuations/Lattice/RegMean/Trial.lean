/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.RegMean.Tail
import LeanPool.FPPFluctuations.Lattice.RegFlat
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry
import LeanPool.FPPFluctuations.Lattice.RegFlat.Support
import LeanPool.FPPFluctuations.Lattice.RegDouble.Chart
import LeanPool.FPPFluctuations.Lattice.PowTree.Strip
import LeanPool.FPPFluctuations.Lattice.PowTree.Tangent
import LeanPool.FPPFluctuations.Lattice.StripCompare
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Rounded strip trial

The rounded endpoint is within bounded tangent cost of the reference line.
The free-to-strip transfer controls the good event, and a prescribed strip
path controls the eighth moment used on the transfer exception.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem regMean_round_width {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : |t| ≤ 1) :
    |(round ((n : ℝ) * t) : ℝ)| ≤ 2 * n := by
  let y := round ((n : ℝ) * t)
  have he : |(y : ℝ) - n * t| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round _
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ ≤ |(y : ℝ) - n * t| + |(n : ℝ) * t| := by
      simpa only [sub_zero] using abs_sub_le (y : ℝ) (n * t) 0
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
      linarith only [he, hnR, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)]

private theorem regMean_round_charge (μ : PtNorm 1) (t : ℝ) (n : ℕ) :
    |regLinear μ t (deriv (slopeCost μ) t) 0 (vtx n (round ((n : ℝ) * t))) -
      n * slopeCost μ t| ≤ μ.val (pt2 0 1) / 2 := by
  let b := deriv (slopeCost μ) t
  let y := round ((n : ℝ) * t)
  have hround : |(y : ℝ) - n * t| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round _
  rw [show (0 : Vertex 1) = vtx 0 0 from rfl, regLinear_vtx]
  simp only [Int.cast_natCast, Int.cast_zero, sub_zero]
  change |(slopeCost μ t - b * t) * n + b * (y : ℝ) - n * slopeCost μ t| ≤ _
  rw [show (slopeCost μ t - b * t) * n + b * (y : ℝ) - n * slopeCost μ t =
    b * ((y : ℝ) - n * t) by ring, abs_mul, div_eq_mul_inv]
  exact mul_le_mul (powTree_abs_deriv_le μ t) (by simpa only [one_div] using hround)
    (abs_nonneg _) (apply_nonneg _ _)

private theorem regMean_trial_le {μ : PtNorm 1} {t b : ℝ} {n : ℕ} (hn : 2 ≤ n)
    (y : ℤ) (ω : Config 1) (hbot : regFlat μ t b 0 n 0 ω ≠ ⊥) :
    (regFlat μ t b 0 n 0 ω).toReal ≤
      (stripTime 0 n ω 0 (vtx n y)).toReal - regLinear μ t b 0 (vtx n y) := by
  have hn₀ : (0 : ℤ) ≤ n := Int.natCast_nonneg _
  have hn' : 2 ≤ |(n : ℤ) - 0| := by
    rw [sub_zero, abs_of_nonneg hn₀]
    exact_mod_cast hn
  have hle : regFlat μ t b 0 n 0 ω ≤ regStripCost μ t b 0 n 0 y ω := iInf_le _ y
  rw [regStripCost_eq_coe μ t b hn' 0 y ω, min_eq_left hn₀, max_eq_right hn₀,
    regForwardCharge, ite_eq_left hn₀, show vtx 0 0 = 0 from rfl] at hle
  exact (EReal.toReal_le_toReal hle hbot (EReal.coe_ne_top _)).trans_eq (EReal.toReal_coe _)

private theorem regMean_large_length (L R H g c : ℝ)
    (hL : 0 < L) (hg : 0 < g) (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 2 ≤ n →
      L * Real.log n ^ L + R ≤ c / 2 * (g * (n : ℝ) ^ (1 / 4 : ℝ)) ∧
      H * (n : ℝ) ^ (-(8 : ℝ)) ≤ c / 2 := by
  have hlog := (isLittleO_log_rpow_rpow_atTop L (by norm_num : (0 : ℝ) < 1 / 4)).def
    (show 0 < c * g / (4 * L) by positivity)
  have hgrow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually
    (eventually_ge_atTop (4 * R / (c * g)))
  have hdecay := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 8)).eventually
    (eventually_ge_atTop (2 * H / c))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually (hlog.and (hgrow.and hdecay)))
  refine ⟨N, fun n hn hn₂ => ?_⟩
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨h₁, h₂, h₃⟩ := hN n hn
  have hlog₀ : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog₀ _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at h₁
  have ha := mul_le_mul_of_nonneg_left h₁ hL.le
  have he : L * (c * g / (4 * L) * (n : ℝ) ^ (1 / 4 : ℝ)) =
      c * g * (n : ℝ) ^ (1 / 4 : ℝ) / 4 := by field_simp
  rw [he] at ha
  have hb := (div_le_iff₀ (mul_pos hc hg)).mp h₂
  have hd := (div_le_iff₀ hc).mp h₃
  refine ⟨by linarith only [ha, hb], ?_⟩
  have hp := Real.rpow_pos_of_pos (zero_lt_one.trans_le hnR) 8
  rw [Real.rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv]
  exact (div_le_iff₀ hp).mpr (by linarith only [hd])

private theorem regMean_exception_bound {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {X : Ω → ℝ} (hX : Measurable X) (hX₀ : ∀ ω, 0 ≤ X ω)
    {E : Set Ω} (hE : MeasurableSet E) {B H n : ℝ}
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hn : 0 < n)
    (h8 : (∫⁻ ω, ENNReal.ofReal (X ω ^ 8) ∂P) ≤ ENNReal.ofReal (B * n ^ 8))
    (hPE : P E ≤ ENNReal.ofReal (H * n ^ (-(8 : ℝ)))) :
    (∫⁻ ω in E, ENNReal.ofReal (X ω ^ 4) ∂P) ≤
      ENNReal.ofReal (B ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ)) := by
  refine (regMean_lintegral_pow_four_restrict_le P hX hX₀ hE).trans
    ((mul_le_mul' (ENNReal.rpow_le_rpow h8 (by norm_num))
      (ENNReal.rpow_le_rpow hPE (by norm_num))).trans_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ B * n ^ 8 by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ H * n ^ (-(8 : ℝ)) by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← Real.mul_rpow (by positivity : 0 ≤ B * n ^ 8)
    (by positivity : 0 ≤ H * n ^ (-(8 : ℝ)))]
  rw [Real.rpow_neg hn.le, ← Real.rpow_natCast]
  rw [show ((8 : ℕ) : ℝ) = 8 by norm_num]
  rw [show B * n ^ (8 : ℝ) * (H * (n ^ (8 : ℝ))⁻¹) = B * H by
    field_simp [Real.rpow_ne_zero _ hn.ne'],
    Real.mul_rpow hB hH]

/-- Fourth moment of the positive part and a negative trial with uniformly
positive probability. The hypotheses here are the instantiated prior and
scale estimates used by the final conditional theorem. -/
theorem regMean_origin_trial_bounds (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (hC1 : IsC1HolderOnCircle μ (1 / 2))
    (g c J : ℝ) (hg : 0 < g) (hc : 0 < c) (hJ : 0 < J) (N₀ : ℕ)
    (hgrowth : ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, 1 ≤ n →
      g * (n : ℝ) ^ (1 / 4 : ℝ) ≤ scaleR μ n t)
    (hprior : ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, N₀ ≤ n →
      (∀ u : ℝ, 1 ≤ u →
        P {ω | J * u ^ 2 * scaleR μ n t <
          |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
          ENNReal.ofReal (Real.exp (-u))) ∧
      ENNReal.ofReal c ≤
        P {ω | (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) <
          n * slopeCost μ t - c * scaleR μ n t}) :
    ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, N ≤ n →
        let X := fun ω => (regFlat μ t (deriv (slopeCost μ) t) 0 n 0 ω).toReal
        (∫⁻ ω, ENNReal.ofReal ((max 0 (X ω)) ^ 4) ∂P) ≤
          ENNReal.ofReal (B * scaleR μ n t ^ 4) ∧
        ENNReal.ofReal (c / 2) ≤ P {ω | X ω < -(c / 2 * scaleR μ n t)} := by
  have hW := assumptionW_of_atom_lt_half F hexp hatom
  have hS := strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨L, hL, hcmp⟩ := measure_stripTime_gt_passageTime_add_le_of_isC1HolderOnCircle
    F hW P hP μ hμ hS (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hC1 2 (by norm_num)
  obtain ⟨H, hH, hcmp⟩ := hcmp 8
  obtain ⟨A, D, hA, hD, hpath⟩ := powTree_strip_path_tail F hexp P hP
  obtain ⟨B₄, hB₄, hmoment₄⟩ := regMean_exists_lintegral_pow_le 1 1 zero_lt_one zero_lt_one 2 4
  obtain ⟨B₈, hB₈, hmoment₈⟩ := regMean_exists_lintegral_pow_le 1 1 zero_lt_one zero_lt_one 2 8
  let R := μ.val (pt2 0 1) / 2
  have hR : 0 ≤ R := div_nonneg (apply_nonneg _ _) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := regMean_large_length L R H g c hL hg hc
  let S := 4 * A + D + R
  have hS₀ : 0 < S := by dsimp [S]; positivity
  let K := (B₈ * S ^ 8) ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ)
  let B := B₄ * (J + c / 2) ^ 4 + K / g ^ 4
  refine ⟨B, by dsimp [B, K]; positivity, max 2 (max N₀ N₁), le_max_left .., ?_⟩
  intro t ht n hn
  have hn₂ : 2 ≤ n := (le_max_left ..).trans hn
  have hn₁ : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hn₀ := zero_lt_one.trans_le hnR
  let b := deriv (slopeCost μ) t
  let y := round ((n : ℝ) * t)
  let q := scaleR μ n t
  let X (ω : Config 1) := (regFlat μ t b 0 n 0 ω).toReal
  let d (ω : Config 1) := (stripTime 0 n ω 0 (vtx n y)).toReal
  let T (ω : Config 1) := (passageTime ω 0 (vtx n y) : ℝ)
  let ℓ := regLinear μ t b 0 (vtx n y)
  let f := (n : ℝ) * slopeCost μ t
  let err := L * Real.log n ^ L
  let E : Set (Config 1) := {ω |
    (passageTime ω 0 (vtx n y) : ℝ≥0∞) + ENNReal.ofReal err < stripTime 0 n ω 0 (vtx n y)}
  let W (ω : Config 1) := max 0 (d ω - ℓ)
  let U := Eᶜ.indicator (fun ω => max 0 (X ω))
  have hgq : g ≤ q := (le_mul_of_one_le_right hg.le (Real.one_le_rpow hnR (by norm_num))).trans
    (hgrowth t ht n hn₁)
  have hq := hg.trans_le hgq
  have hcharge : |ℓ - f| ≤ R := regMean_round_charge μ t n
  have hℓ : -R ≤ ℓ := by
    have hf : 0 ≤ f := mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
    linarith only [(abs_le.mp hcharge).1, hf]
  have hwidth := regMean_round_width hn₁ ht
  have herr : 0 ≤ err := by dsimp [err]; positivity
  have hsmall := hN₁ n ((le_max_right N₀ N₁).trans ((le_max_right 2 _).trans hn)) hn₂
  have herror : err + R ≤ c / 2 * q := hsmall.1.trans
    (mul_le_mul_of_nonneg_left (hgrowth t ht n hn₁) (by positivity))
  have hmX : Measurable X := (regFlat_measurable μ t b 0 n 0).ereal_toReal
  have hmd : Measurable d := (measurable_stripTime 0 n 0 (vtx n y)).ennreal_toReal
  have hmW : Measurable W := measurable_const.max (hmd.sub_const _)
  have hmE : MeasurableSet E :=
    measurableSet_lt ((measurable_passageTime 0 (vtx n y)).coe_nnreal_ennreal.add_const _)
      (measurable_stripTime 0 n 0 (vtx n y))
  have hpE : P E ≤ ENNReal.ofReal (H * (n : ℝ) ^ (-(8 : ℝ))) := by
    simpa only [Int.zero_add, show vtx 0 0 = 0 from rfl, err] using hcmp n hn₂ 0 0 y
      (by simpa only [Int.cast_zero, sub_zero] using hwidth)
  have hforward : 2 ≤ |(n : ℤ) - 0| := by
    rw [sub_zero, abs_of_nonneg (Int.natCast_nonneg n)]
    exact_mod_cast hn₂
  obtain ⟨_, ζ, _, _, hatt⟩ := regFlat_attained_integrable_of_atom_lt_half F hexp hatom P hP μ hμ
    t b (ht.trans (by norm_num)) (reg_deriv_supporting_slope μ (regDouble_chart_differentiable μ hC1
    t))
    0 n 0 hforward
  have htrial : ∀ᵐ ω ∂P, X ω ≤ d ω - ℓ := by
    filter_upwards [hatt] with ω hw
    exact regMean_trial_le hn₂ y ω hw.1.ne'
  have hgood (ω : Config 1) (hw : ω ∉ E) : d ω ≤ T ω + err := by
    have he : stripTime 0 n ω 0 (vtx n y) ≤
        (passageTime ω 0 (vtx n y) : ℝ≥0∞) + ENNReal.ofReal err := le_of_not_gt hw
    have hfin : (passageTime ω 0 (vtx n y) : ℝ≥0∞) + ENNReal.ofReal err ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.ofReal_ne_top⟩
    simpa only [d, T, ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      ENNReal.coe_toReal, ENNReal.toReal_ofReal herr] using ENNReal.toReal_mono hfin he
  have hpriorₙ := hprior t ht n ((le_max_left N₀ N₁).trans ((le_max_right 2 _).trans hn))
  have hUtail (j : ℕ) :
      P {ω | ((J + c / 2) * q) * ((j : ℝ) + 1) ^ 2 < U ω} ≤
        ENNReal.ofReal (1 * Real.exp (-1 * j)) := by
    let u : ℝ := j + 1
    have hu : 1 ≤ u := le_add_of_nonneg_left (Nat.cast_nonneg j)
    have hp : 0 ≤ (J + c / 2) * q * u ^ 2 := by positivity
    refine (measure_mono_ae ?_).trans ((hpriorₙ.1 u hu).trans ?_)
    · filter_upwards [htrial] with ω hω hcut
      change (J + c / 2) * q * u ^ 2 < U ω at hcut
      have hw : ω ∉ E := by
        intro he
        rw [show U ω = 0 from indicator_of_notMem (show ω ∉ Eᶜ from fun h => h he) _] at hcut
        exact (not_lt.mpr hp) hcut
      rw [show U ω = max 0 (X ω) from indicator_of_mem hw _] at hcut
      have hx := (lt_max_iff.mp hcut).resolve_left (not_lt.mpr hp)
      change J * u ^ 2 * q < |T ω - f|
      have he := (abs_le.mp hcharge).1
      have hu₂ := one_le_pow₀ (n := 2) hu
      have hcu := mul_le_mul_of_nonneg_left hu₂ (show 0 ≤ c / 2 * q by positivity)
      nlinarith only [hx, hω, hgood ω hw, herror, he, le_abs_self (T ω - f), hcu]
    · apply ENNReal.ofReal_le_ofReal
      rw [one_mul]
      exact Real.exp_le_exp.mpr (by dsimp [u]; linarith)
  have hWtail (j : ℕ) :
      P {ω | (S * n) * ((j : ℝ) + 1) ^ 2 < W ω} ≤
        ENNReal.ofReal (1 * Real.exp (-1 * j)) := by
    let u : ℝ := j + 1
    have hu : 1 ≤ u := le_add_of_nonneg_left (Nat.cast_nonneg j)
    refine (measure_mono ?_).trans ((hpath n hn₂ 0 0 y u hu).trans ?_)
    · intro ω hω
      change (S * n) * u ^ 2 < max 0 (d ω - ℓ) at hω
      have hx := (lt_max_iff.mp hω).resolve_left (not_lt.mpr (by positivity))
      simp only [Int.zero_add, Int.cast_zero, sub_zero]
      change A * (n + |(y : ℝ)| + 2) + D * u ^ 2 < d ω
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
      have hc₁ := mul_le_mul_of_nonneg_left (show (n : ℝ) + |(y : ℝ)| + 2 ≤ 4 * n by
        linarith only [hwidth, hn']) hA.le
      have hu₂ := one_le_pow₀ (n := 2) hu
      have hsu := mul_le_mul_of_nonneg_left hu₂ (show 0 ≤ 4 * A * n + R * n by positivity)
      have hd := mul_le_mul_of_nonneg_right hnR (show 0 ≤ D * u ^ 2 by positivity)
      have hR' := mul_le_mul_of_nonneg_left hnR hR
      dsimp [S] at hx
      nlinarith only [hx, hℓ, hc₁, hsu, hd, hR']
    · apply ENNReal.ofReal_le_ofReal
      rw [one_mul]
      exact Real.exp_le_exp.mpr (by dsimp [u]; linarith)
  have hmU : Measurable U := (measurable_const.max hmX).indicator hmE.compl
  have hU₀ (ω : Config 1) : 0 ≤ U ω := by
    by_cases hw : ω ∈ Eᶜ <;> simp [U, hw]
  have hU₄ := hmoment₄ P hmU hU₀ ((J + c / 2) * q) (by positivity) hUtail
  have hW₈ := hmoment₈ P hmW (fun _ => le_max_left _ _) (S * n) (by positivity) hWtail
  have hWE := regMean_exception_bound P hmW (fun _ => le_max_left _ _) hmE
    (show 0 ≤ B₈ * S ^ 8 by positivity) hH.le hn₀
    (hW₈.trans_eq (by rw [mul_pow, mul_assoc])) hpE
  constructor
  · have hsplit : (∫⁻ ω, ENNReal.ofReal ((max 0 (X ω)) ^ 4) ∂P) ≤
        (∫⁻ ω, ENNReal.ofReal (U ω ^ 4) ∂P) +
        (∫⁻ ω in E, ENNReal.ofReal (W ω ^ 4) ∂P) := by
      rw [← lintegral_indicator hmE, ← lintegral_add_left (hmU.pow_const 4).ennreal_ofReal]
      apply lintegral_mono_ae
      filter_upwards [htrial] with ω hv
      by_cases hw : ω ∈ E
      · rw [indicator_of_mem hw]
        exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_left _ _)
          (max_le_max_left 0 hv) 4)).trans le_add_self
      · rw [indicator_of_notMem hw, add_zero, show U ω = max 0 (X ω) from indicator_of_mem hw _]
    refine hsplit.trans ((add_le_add hU₄ hWE).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hq₄ := pow_le_pow_left₀ hg.le hgq 4
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hK' : K ≤ K / g ^ 4 * q ^ 4 := by
      have h := mul_le_mul_of_nonneg_left hq₄ (div_nonneg hK (pow_nonneg hg.le 4))
      rwa [div_mul_cancel₀ _ (pow_ne_zero _ hg.ne')] at h
    rw [mul_pow]
    dsimp [B]
    linarith only [hK']
  · let G : Set (Config 1) := {ω | T ω < f - c * q}
    let G' : Set (Config 1) := {ω | X ω < -(c / 2 * q)}
    have hsub : P G ≤ P G' + P E := by
      refine (measure_mono_ae ?_).trans (measure_union_le _ _)
      filter_upwards [htrial] with ω hw hwG
      by_cases he : ω ∈ E
      · exact Or.inr he
      · left
        change T ω < f - c * q at hwG
        change X ω < -(c / 2 * q)
        linarith only [hw, hwG, hgood ω he, herror, (abs_le.mp hcharge).1]
    have h := hpriorₙ.2.trans (hsub.trans (add_le_add_right (hpE.trans
      (ENNReal.ofReal_le_ofReal hsmall.2)) _))
    have ht : ENNReal.ofReal c = ENNReal.ofReal (c / 2) + ENNReal.ofReal (c / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    rw [ht] at h
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h

end FPPLattice
