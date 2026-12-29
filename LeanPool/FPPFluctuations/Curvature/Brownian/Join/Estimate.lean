/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Brownian.Join.Scales
import LeanPool.FPPFluctuations.Curvature.Brownian.Join.Tail
import LeanPool.FPPFluctuations.Curvature.Brownian.Join.Moments
import LeanPool.FPPFluctuations.Curvature.Brownian.Join.ProfileMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.Interval

/-! The layered and ordinary tilted profiles agree to the precision of h:join (pl:3064–3067). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem join_absorb_polynomial {c θ : ℝ} (hc : 0 < c) (hθ : 0 < θ) :
    ∃ n₀ : ℝ, ∀ n : ℝ, max 1 n₀ ≤ n →
      n ^ (2 : ℝ) * Real.exp (-(c * n ^ θ)) ≤ Real.exp (-(c / 2 * n ^ θ)) := by
  have hh : 0 < c / 2 := by positivity
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 / θ) (c / 2) hh).comp
    (tendsto_rpow_atTop hθ)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  refine ⟨n₀, fun n hn => ?_⟩
  have hnpos := zero_lt_one.trans_le ((le_max_left 1 n₀).trans hn)
  have he := (hn₀ n ((le_max_right 1 _).trans hn)).le
  change (n ^ θ) ^ (2 / θ) * Real.exp (-(c / 2) * n ^ θ) ≤ 1 at he
  rw [← Real.rpow_mul hnpos.le, show θ * (2 / θ) = 2 by field_simp, neg_mul] at he
  have hh' := mul_le_mul_of_nonneg_right he (Real.exp_nonneg (-(c / 2 * n ^ θ)))
  rw [mul_assoc, ← Real.exp_add, show -(c / 2 * n ^ θ) + -(c / 2 * n ^ θ) = -(c * n ^ θ) by ring,
    one_mul] at hh'
  exact hh'

/-- The statement assumed as `h_respTilt_slope_scales_of_useful` in
`layeredProfile_sub_linearExit_of_useful_of_inputs`. -/
private abbrev RespTiltSlopeScalesOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
        ∀ x : ℝ, |x| ≤ 1 → ∃ tq : ℝ,
          deriv (slopeCost μ) tq = respTilt μ k t x ∧
          (∀ t' : ℝ, deriv (slopeCost μ) t' = respTilt μ k t x → t' = tq) ∧
          |tq - t| ≤ C * scaleU μ ((k : ℝ) ^ 20) t ∧ |tq| ≤ 5 / 4 ∧
          (∀ s : ℝ, 1 ≤ s → s ≤ (k : ℝ) ^ 20 →
            c * scaleR μ s t ≤ scaleR μ s tq ∧ scaleR μ s tq ≤ C * scaleR μ s t) ∧
          (∀ s : ℝ, (k : ℝ) ^ 20 ≤ s →
            scaleR μ s tq ≤ C * Real.sqrt (s / (k : ℝ) ^ 20) * scaleR μ ((k : ℝ) ^ 20) t)

/-- The statement assumed as `h_layeredTime_sub_passageTime_le_of_useful` in
`layeredProfile_sub_linearExit_of_useful_of_inputs`. -/
private abbrev LayeredTimeSubPassageTimeLeOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (A : ℝ) (_hA : 1 ≤ A),
      ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
        ∀ i j : ℤ, i < j →
        ((j - i : ℤ) : ℝ) * (k : ℝ) ^ 19 ≤ A * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
        ∀ y w : ℤ, |((w - y : ℤ) : ℝ)| ≤ 2 * (((j - i : ℤ) : ℝ) * (k : ℝ) ^ 19) →
          (∀ ω, layeredTime (k ^ 19) i j ω y w < ⊤) ∧
          (∀ ω, ((passageTime ω (cutSite (k ^ 19) i y) (cutSite (k ^ 19) j w) : ℝ≥0) : ℝ≥0∞) ≤
            layeredTime (k ^ 19) i j ω y w) ∧
          P {ω | ((passageTime ω (cutSite (k ^ 19) i y) (cutSite (k ^ 19) j w) : ℝ≥0) : ℝ≥0∞) +
                ENNReal.ofReal (C * ((j - i : ℤ) : ℝ) * ((k : ℝ) ^ 19) ^ (1 / 64 : ℝ)) <
              layeredTime (k ^ 19) i j ω y w} ≤
            ENNReal.ofReal (C * Real.exp (-(c * ((k : ℝ) ^ 20) ^ θ)))

/-- The statement assumed as `h_profile_hits_of_useful` in
`layeredProfile_sub_linearExit_of_useful_of_inputs`. -/
private abbrev ProfileHitsOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N →
        ∀ s : ℝ, 1 ≤ s → s ≤ N → ∀ B : ℝ, 1 ≤ B →
        P {ω | ∃ (j : ℤ) (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j)),
            ((IsStripWalk 0 N π ∧ (walkCost ω π : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (vtx
            N j) =
                (regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω).toReal) ∨
              (2 ≤ N ∧ j = round ((N : ℝ) * t) ∧ IsStripWalk 0 N π ∧
                ((walkCost ω π : ℝ≥0) : ℝ≥0∞) = stripTime 0 N ω (vtx 0 0) (vtx N j)) ∨
              (j = round ((N : ℝ) * t) ∧ walkCost ω π = passageTime ω (vtx 0 0) (vtx N j))) ∧
            ∃ z ∈ π.support, s ≤ z.1 ∧ (z.1 : ℝ) ≤ min (2 * s) N ∧
              B * scaleW μ s t < |lineOffset t 0 z|} ≤
          ENNReal.ofReal (C * Real.exp (-(c * B ^ θ)))

/-- The statement assumed as `h_profile_flat_of_useful` in
`layeredProfile_sub_linearExit_of_useful_of_inputs`. -/
private abbrev ProfileFlatOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N →
        ∀ B : ℝ, 1 ≤ B →
        P {ω | B * scaleR μ N t < |(regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω).toReal|} ≤
          ENNReal.ofReal (C * Real.exp (-(c * B ^ θ)))

/-- The statement assumed as `h_tangent_secondDiff_scaleR_powers_of_useful` in
`layeredProfile_sub_linearExit_of_useful_of_inputs`. -/
private abbrev TangentSecondDiffScaleRPowersOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ p₀ p₁ β₀ β₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 1 / 10 ≤ β₀ ∧ β₀ ≤ β₁ ∧ β₁ < 1 / 2 ∧
        0 < c ∧ 0 < C ∧ 0 < u₀ ∧
        ∀ t : ℝ, |t| ≤ 5 / 4 →
          (∀ u : ℝ, 0 < u → u ≤ u₀ →
            0 < secondDiff μ t u ∧
            c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) u ∧
            regTangent μ t (deriv (slopeCost μ) t) u ≤ C * secondDiff μ t u ∧
            c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) (-u) ∧
            regTangent μ t (deriv (slopeCost μ) t) (-u) ≤ C * secondDiff μ t u ∧
            c * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u))) ≤
              secondDiff μ t u ∧
            secondDiff μ t u ≤
              C * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u)))) ∧
          (∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ →
            c * (v / u) ^ p₀ * secondDiff μ t u ≤ secondDiff μ t v ∧
            secondDiff μ t v ≤ C * (v / u) ^ p₁ * secondDiff μ t u) ∧
          (∀ r s : ℝ, 1 ≤ r → r ≤ s →
            c * (s / r) ^ β₀ * scaleR μ r t ≤ scaleR μ s t ∧
            scaleR μ s t ≤ C * (s / r) ^ β₁ * scaleR μ r t)

/-- The statement assumed as `h_exists_abs_deriv_slopeCost_le_of_useful` in
`layeredProfile_sub_linearExit_of_useful_of_inputs`. -/
private abbrev ExistsAbsDerivSlopeCostLeOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ),
      ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, |t| ≤ T →
        |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - κ

/-- The proof of `layeredProfile_sub_linearExit_of_useful_of_inputs`, stated with names for its
long hypotheses. -/
private theorem layeredProfile_sub_linearExit_of_useful_of_inputs_core
    (h_respTilt_slope_scales_of_useful : RespTiltSlopeScalesOfUsefulInput)
    (h_layeredTime_sub_passageTime_le_of_useful : LayeredTimeSubPassageTimeLeOfUsefulInput)
    (h_profile_hits_of_useful : ProfileHitsOfUsefulInput)
    (h_profile_flat_of_useful : ProfileFlatOfUsefulInput)
    (h_tangent_secondDiff_scaleR_powers_of_useful : TangentSecondDiffScaleRPowersOfUsefulInput)
    (h_exists_abs_deriv_slopeCost_le_of_useful : ExistsAbsDerivSlopeCostLeOfUsefulInput)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (ζ : ℝ) (hζ : 0 < ζ) (hζ' : ζ < 1 / 100) (B r : ℝ) (hB : 0 < B) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      let G := fun (ω : Config 1) (y : ℤ) =>
        |(layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal -
          (corLinearExit 0 ((m * k ^ 19 : ℕ) : ℤ) (respTilt μ k t x) y ω).toReal|
      let Y := ⌊((k : ℝ) ^ 20) ^ B⌋
      Integrable (fun ω => (⨆ y : Finset.Icc (-Y) Y, G ω y) ^ r) P ∧
      ∫ ω, (⨆ y : Finset.Icc (-Y) Y, G ω y) ^ r ∂P ≤
        C * (((k : ℝ) ^ 20) ^ (1 / 12 : ℝ)) ^ r := by
  obtain ⟨_, _, _, _, kTilt, htilt⟩ := h_respTilt_slope_scales_of_useful F hU P hP μ hμ
  obtain ⟨cR, CR, θR, hcR, hCR, hθR, kRepair, _, hrepair⟩ :=
    h_layeredTime_sub_passageTime_le_of_useful F hU P hP μ hμ 1 le_rfl
  obtain ⟨cH, CH, θH, hcH, hCH, hθH, hhits⟩ := h_profile_hits_of_useful F hU P hP μ hμ
  obtain ⟨cF, CF, θF, hcF, hCF, hθF, hflat⟩ := h_profile_flat_of_useful F hU P hP μ hμ
  obtain ⟨_, _, β₀, β₁, _, Cq, _, _, _, hβ₀, hβ, hb, _, hCq, _, hratio⟩ :=
    h_tangent_secondDiff_scaleR_powers_of_useful F hU P hP μ hμ
  obtain ⟨δ, hδ, minN, hW⟩ := join_scaleW_power_bound μ hCq hb (fun t ht N hN => by
    simpa only [div_one] using ((hratio t ht).2.2 1 N le_rfl hN).2)
  obtain ⟨κ, hκ, hgap⟩ := h_exists_abs_deriv_slopeCost_le_of_useful F hU P hP μ hμ (5 / 4)
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  obtain ⟨K, hK, hmom⟩ := join_profileGap_moments F hU P hP μ hμ hκ hgap
    (show 0 < 2 * r by positivity) hcF hCF hθF hflat
  let c := min cH cR
  let θ := min (δ * θH) θR
  have hc : 0 < c := lt_min hcH hcR
  have hθ : 0 < θ := lt_min (mul_pos hδ hθH) hθR
  obtain ⟨minAbs, hAbs⟩ := join_absorb_polynomial hc hθ
  let KM := K * 4 ^ (2 * r)
  let CE := CH + 17 * CR
  have hKM : 0 ≤ KM := by dsimp only [KM]; positivity
  have hCE : 0 ≤ CE := by dsimp only [CE]; positivity
  obtain ⟨minMom, hMom⟩ := join_integral_max_of_tail (d := 4 * r) P hB hrpos hKM hCE
    (show 0 < c / 2 by positivity) hθ
  have hpow : Tendsto (fun k : ℕ => (k : ℝ) ^ 20) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (20 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  obtain ⟨kMin, hkMin⟩ := eventually_atTop.mp
    (hpow.eventually (eventually_ge_atTop (max (max 1 minN) (max (max 1 minAbs) (max 1 minMom)))))
  let C := (4 * CR) ^ r + 3 * KM + 1
  refine ⟨C, by dsimp only [C]; positivity, max 2 (max kMin (max kTilt kRepair)), ?_⟩
  intro k hk t ht m hm hm' x hx
  let n := (k : ℝ) ^ 20
  let L := k ^ 19
  let N := m * L
  let A := CR * (m : ℝ) * ((k : ℝ) ^ 19) ^ (1 / 64 : ℝ)
  have hk₂ : 2 ≤ k := (le_max_left ..).trans hk
  have hk₀ := (le_max_right 2 _).trans hk
  have hkR : kRepair ≤ k := ((le_max_right kTilt kRepair).trans (le_max_right kMin _)).trans hk₀
  have hkT : kTilt ≤ k := ((le_max_left kTilt kRepair).trans (le_max_right kMin _)).trans hk₀
  have hn := hkMin k ((le_max_left kMin _).trans hk₀)
  have hnN₀ : max 1 minN ≤ n := (le_max_left _ _).trans hn
  have hnA₀ : max 1 minAbs ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hnM₀ : max 1 minMom ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn₁ : 1 ≤ n := (le_max_left 1 minN).trans hnN₀
  have hnpos := zero_lt_one.trans_le hn₁
  obtain ⟨hm₁, hlo, hhi, hA⟩ := join_layer_scales hζ hζ' hk₂ hm hm'
  have hL₂ : 2 ≤ L := by
    change 2 ≤ k ^ 19
    exact hk₂.trans (Nat.le_self_pow (by decide : 19 ≠ 0) k)
  have hL₁ : 1 ≤ L := by omega
  have hN₂ : 2 ≤ N := by
    calc
      2 ≤ L := hL₂
      _ = 1 * L := (one_mul L).symm
      _ ≤ N := Nat.mul_le_mul_right _ hm₁
  have hN₁ : 1 ≤ N := by omega
  have hNreal : (N : ℝ) = (m : ℝ) * (k : ℝ) ^ 19 := by simp only [N, L, Nat.cast_mul, Nat.cast_pow]
  have hNlo : n ≤ (N : ℝ) := hNreal ▸ hlo
  have hNhi : (N : ℝ) ≤ 4 * n ^ (2 : ℝ) := by
    rw [hNreal]
    exact hhi.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)) (by norm_num))
  obtain ⟨tq, hq, _, _, htq, _, _⟩ := htilt k hkT t ht x hx
  let q := deriv (slopeCost μ) tq
  let g (y : ℤ) (ω : Config 1) := |(layeredProfile L m q ω y).toReal -
    (corLinearExit 0 (N : ℤ) q y ω).toReal|
  have hA₀ : 0 ≤ A := by dsimp only [A]; positivity
  have hbad (y : ℤ) : P {ω | A < g y ω} ≤
      ENNReal.ofReal (CE * Real.exp (-(c / 2 * n ^ θ))) := by
    have hu := join_profileGap_tail hL₁ hm₁ F hU P hP μ hμ tq hκ (hgap tq htq) hN₂ htq
      (hW (N : ℝ) (hnN₀.trans hNlo) tq htq) hA₀
      (ENNReal.ofReal (CH * Real.exp (-(cH * ((N : ℝ) ^ δ) ^ θH))))
      (ENNReal.ofReal (CR * Real.exp (-(cR * n ^ θR))))
      (hhits tq htq N hN₁ N (by exact_mod_cast hN₁) le_rfl _ (Real.one_le_rpow (hn₁.trans hNlo)
      hδ.le))
      (fun j => ?_) y
    · refine hu.trans ?_
      have hlH : c * n ^ θ ≤ cH * ((N : ℝ) ^ δ) ^ θH := by
        rw [← Real.rpow_mul (Nat.cast_nonneg N)]
        exact mul_le_mul (min_le_left ..)
          ((Real.rpow_le_rpow_of_exponent_le hn₁ (min_le_left ..)).trans
            (Real.rpow_le_rpow hnpos.le hNlo (mul_nonneg hδ.le hθH.le))) (by positivity) hcH.le
      have hlR : c * n ^ θ ≤ cR * n ^ θR := mul_le_mul (min_le_right ..)
        (Real.rpow_le_rpow_of_exponent_le hn₁ (min_le_right ..)) (by positivity) hcR.le
      have hcard : (↑(4 * N + 1 : ℕ) : ℝ) ≤ 17 * n ^ (2 : ℝ) := by
        push_cast
        linarith only [hNhi, Real.one_le_rpow hn₁ (by norm_num : (0 : ℝ) ≤ 2)]
      have hH' : Real.exp (-(cH * ((N : ℝ) ^ δ) ^ θH)) ≤ Real.exp (-(c / 2 * n ^ θ)) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [hlH, mul_nonneg hc.le (Real.rpow_nonneg hnpos.le θ)]
      have hR' : Real.exp (-(cR * n ^ θR)) ≤ Real.exp (-(c * n ^ θ)) :=
        Real.exp_le_exp.mpr (neg_le_neg hlR)
      have hprod :
          (↑(4 * N + 1 : ℕ) : ℝ) * (CR * Real.exp (-(cR * n ^ θR))) ≤
            (17 * CR) * Real.exp (-(c / 2 * n ^ θ)) := by
        calc
          _ ≤ (17 * n ^ (2 : ℝ)) * (CR * Real.exp (-(c * n ^ θ))) :=
            mul_le_mul hcard (mul_le_mul_of_nonneg_left hR' hCR.le) (by positivity) (by positivity)
          _ = (17 * CR) * (n ^ (2 : ℝ) * Real.exp (-(c * n ^ θ))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hAbs n hnA₀) (by positivity)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add
      (by positivity)
        (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)]
      dsimp only [CE]
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hH' hCH.le) hprod
    · have hJ := Finset.mem_Icc.mp j.property
      have hj' : |((j : ℤ) : ℝ)| ≤ 2 * (N : ℝ) :=
        abs_le.mpr ⟨by exact_mod_cast hJ.1, by exact_mod_cast hJ.2⟩
      have hHi : ((↑m - 0 : ℤ) : ℝ) * (k : ℝ) ^ 19 ≤
          1 * (4 * n ^ (101 / 100 : ℝ)) := by
        simpa only [sub_zero, Int.cast_natCast, one_mul] using hhi
      have hj'' : |↑((j : ℤ) - 0)| ≤ 2 * (((↑m - 0 : ℤ) : ℝ) * (k : ℝ) ^ 19) := by
        simpa only [hNreal, sub_zero, Int.cast_natCast] using hj'
      have hh := (hrepair k hkR 0 m (by exact_mod_cast (show 0 < m by omega)) hHi 0 j hj'').2.2
      simpa only [A, n, L, sub_zero, Int.cast_natCast] using hh
  have hpowmom (y : ℤ) : Integrable (fun ω => g y ω ^ (2 * r)) P ∧
      ∫ ω, g y ω ^ (2 * r) ∂P ≤ KM * n ^ (4 * r) := by
    obtain ⟨hi, hle⟩ := hmom L m hL₁ hm₁ hN₂ tq htq y
    refine ⟨hi, hle.trans ?_⟩
    calc
      _ ≤ K * (4 * n ^ (2 : ℝ)) ^ (2 * r) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg N) hNhi (by positivity)) hK
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity), ← Real.rpow_mul hnpos.le, ←
        mul_assoc]
        congr 2
        ring
  obtain ⟨hi, he⟩ := hMom n hnM₀ A hA₀ g (join_measurable_profileGap hN₁ μ tq q)
    (fun _ _ => abs_nonneg _) hpowmom hbad
  rw [← hq]
  refine ⟨hi, he.trans ?_⟩
  have hA' : A ≤ (4 * CR) * n ^ (1 / 12 : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hA hCR.le
    dsimp only [A]
    nlinarith only [hh]
  have hp := Real.rpow_le_rpow hA₀ hA' hrpos.le
  rw [Real.mul_rpow (by positivity : 0 ≤ 4 * CR) (Real.rpow_nonneg hnpos.le _)] at hp
  have hnr : 1 ≤ (n ^ (1 / 12 : ℝ)) ^ r := Real.one_le_rpow
    (Real.one_le_rpow hn₁ (by norm_num)) hrpos.le
  dsimp only [C]
  nlinarith only [hp, mul_le_mul_of_nonneg_left hnr (show 0 ≤ 3 * KM + 1 by positivity)]

/-- Conditional form of h:join (pl:3064–3067). Terminal localization allows the pinned
repair to be applied across the whole strip. -/
theorem layeredProfile_sub_linearExit_of_useful_of_inputs
    (h_respTilt_slope_scales_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
        ∀ x : ℝ, |x| ≤ 1 → ∃ tq : ℝ,
          deriv (slopeCost μ) tq = respTilt μ k t x ∧
          (∀ t' : ℝ, deriv (slopeCost μ) t' = respTilt μ k t x → t' = tq) ∧
          |tq - t| ≤ C * scaleU μ ((k : ℝ) ^ 20) t ∧ |tq| ≤ 5 / 4 ∧
          (∀ s : ℝ, 1 ≤ s → s ≤ (k : ℝ) ^ 20 →
            c * scaleR μ s t ≤ scaleR μ s tq ∧ scaleR μ s tq ≤ C * scaleR μ s t) ∧
          (∀ s : ℝ, (k : ℝ) ^ 20 ≤ s →
            scaleR μ s tq ≤ C * Real.sqrt (s / (k : ℝ) ^ 20) * scaleR μ ((k : ℝ) ^ 20) t))
    (h_layeredTime_sub_passageTime_le_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (A : ℝ) (_hA : 1 ≤ A),
      ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
        ∀ i j : ℤ, i < j →
        ((j - i : ℤ) : ℝ) * (k : ℝ) ^ 19 ≤ A * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
        ∀ y w : ℤ, |((w - y : ℤ) : ℝ)| ≤ 2 * (((j - i : ℤ) : ℝ) * (k : ℝ) ^ 19) →
          (∀ ω, layeredTime (k ^ 19) i j ω y w < ⊤) ∧
          (∀ ω, ((passageTime ω (cutSite (k ^ 19) i y) (cutSite (k ^ 19) j w) : ℝ≥0) : ℝ≥0∞) ≤
            layeredTime (k ^ 19) i j ω y w) ∧
          P {ω | ((passageTime ω (cutSite (k ^ 19) i y) (cutSite (k ^ 19) j w) : ℝ≥0) : ℝ≥0∞) +
                ENNReal.ofReal (C * ((j - i : ℤ) : ℝ) * ((k : ℝ) ^ 19) ^ (1 / 64 : ℝ)) <
              layeredTime (k ^ 19) i j ω y w} ≤
            ENNReal.ofReal (C * Real.exp (-(c * ((k : ℝ) ^ 20) ^ θ))))
    (h_profile_hits_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N →
        ∀ s : ℝ, 1 ≤ s → s ≤ N → ∀ B : ℝ, 1 ≤ B →
        P {ω | ∃ (j : ℤ) (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j)),
            ((IsStripWalk 0 N π ∧ (walkCost ω π : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (vtx
            N j) =
                (regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω).toReal) ∨
              (2 ≤ N ∧ j = round ((N : ℝ) * t) ∧ IsStripWalk 0 N π ∧
                ((walkCost ω π : ℝ≥0) : ℝ≥0∞) = stripTime 0 N ω (vtx 0 0) (vtx N j)) ∨
              (j = round ((N : ℝ) * t) ∧ walkCost ω π = passageTime ω (vtx 0 0) (vtx N j))) ∧
            ∃ z ∈ π.support, s ≤ z.1 ∧ (z.1 : ℝ) ≤ min (2 * s) N ∧
              B * scaleW μ s t < |lineOffset t 0 z|} ≤
          ENNReal.ofReal (C * Real.exp (-(c * B ^ θ))))
    (h_profile_flat_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N →
        ∀ B : ℝ, 1 ≤ B →
        P {ω | B * scaleR μ N t < |(regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω).toReal|} ≤
          ENNReal.ofReal (C * Real.exp (-(c * B ^ θ))))
    (h_tangent_secondDiff_scaleR_powers_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ p₀ p₁ β₀ β₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 1 / 10 ≤ β₀ ∧ β₀ ≤ β₁ ∧ β₁ < 1 / 2 ∧
        0 < c ∧ 0 < C ∧ 0 < u₀ ∧
        ∀ t : ℝ, |t| ≤ 5 / 4 →
          (∀ u : ℝ, 0 < u → u ≤ u₀ →
            0 < secondDiff μ t u ∧
            c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) u ∧
            regTangent μ t (deriv (slopeCost μ) t) u ≤ C * secondDiff μ t u ∧
            c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) (-u) ∧
            regTangent μ t (deriv (slopeCost μ) t) (-u) ≤ C * secondDiff μ t u ∧
            c * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u))) ≤
              secondDiff μ t u ∧
            secondDiff μ t u ≤
              C * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u)))) ∧
          (∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ →
            c * (v / u) ^ p₀ * secondDiff μ t u ≤ secondDiff μ t v ∧
            secondDiff μ t v ≤ C * (v / u) ^ p₁ * secondDiff μ t u) ∧
          (∀ r s : ℝ, 1 ≤ r → r ≤ s →
            c * (s / r) ^ β₀ * scaleR μ r t ≤ scaleR μ s t ∧
            scaleR μ s t ≤ C * (s / r) ^ β₁ * scaleR μ r t))
    (h_exists_abs_deriv_slopeCost_le_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ),
      ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, |t| ≤ T →
        |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - κ)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (ζ : ℝ) (hζ : 0 < ζ) (hζ' : ζ < 1 / 100) (B r : ℝ) (hB : 0 < B) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      let G := fun (ω : Config 1) (y : ℤ) =>
        |(layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal -
          (corLinearExit 0 ((m * k ^ 19 : ℕ) : ℤ) (respTilt μ k t x) y ω).toReal|
      let Y := ⌊((k : ℝ) ^ 20) ^ B⌋
      Integrable (fun ω => (⨆ y : Finset.Icc (-Y) Y, G ω y) ^ r) P ∧
      ∫ ω, (⨆ y : Finset.Icc (-Y) Y, G ω y) ^ r ∂P ≤
        C * (((k : ℝ) ^ 20) ^ (1 / 12 : ℝ)) ^ r :=
  layeredProfile_sub_linearExit_of_useful_of_inputs_core h_respTilt_slope_scales_of_useful
    h_layeredTime_sub_passageTime_le_of_useful h_profile_hits_of_useful h_profile_flat_of_useful
    h_tangent_secondDiff_scaleR_powers_of_useful h_exists_abs_deriv_slopeCost_le_of_useful F hU P
    hP μ hμ ζ hζ hζ' B r hB hr

end FPPCurvature
