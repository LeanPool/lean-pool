/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Crossing
import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Estimates
import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Shape
import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Tails
import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Window
import LeanPool.FPPFluctuations.Curvature.Brownian.Tilts.Slope
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Curvature.Upper.Scales.Bounds
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Localization of the joining-column minimum (pl:3161–3181). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem loc_exp_mono {a c p θ u : ℝ} (ha : 0 ≤ a) (hc : a ≤ c) (hp : p ≤ θ)
    (hu : 1 ≤ u) : Real.exp (-(c * u ^ θ)) ≤ Real.exp (-(a * u ^ p)) :=
  Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul hc (Real.rpow_le_rpow_of_exponent_le hu hp)
    (Real.rpow_nonneg (zero_le_one.trans hu) _) (ha.trans hc)))

private theorem loc_rounded_endpoints (μ : PtNorm 1) (n : ℕ) (t s : ℝ)
    (hW : 1 ≤ scaleW μ n t) (hWs : 0 < scaleW μ s t)
    (hWsW : scaleW μ n t ≤ 2 * scaleW μ s t) :
    let origin := vtx 0 0
    let target (i : ℤ) := vtx n (round ((n : ℝ) * t) + i)
    let offset (i : ℤ) := (i : ℝ) + ((round ((n : ℝ) * t) : ℤ) - (n : ℝ) * t)
    let H (i : ℤ) := profileH μ t 0 s origin (target i)
    (∀ i, lineOffset t 0 (target i - origin) = offset i) ∧
      lineOffset t 0 origin = 0 ∧
      (∀ i, lineOffset t 0 (target i) = offset i) ∧
      (∀ i : ℤ, |offset i| ≤ |(i : ℝ)| + 1) ∧ (∀ i : ℤ, |(i : ℝ)| ≤ |offset i| + 1) ∧
      (∀ i, 1 ≤ H i) ∧ (∀ i, H i ≤ 4 * (2 + |(i : ℝ)| / scaleW μ n t)) := by
  intro origin target offset H
  let W := scaleW μ n t
  let Ws := scaleW μ s t
  have hW₀ : 0 < W := zero_lt_one.trans_le hW
  have hOffset (i : ℤ) : lineOffset t 0 (target i - origin) = offset i :=
    loc_lineOffset_round n t i
  have hOrigin : lineOffset t 0 origin = 0 := by
    change (↑(0 : ℤ) : ℝ) - 0 - t * ↑(0 : ℤ) = 0
    simp
  have hTarget (i : ℤ) : lineOffset t 0 (target i) = offset i := by
    rw [← hOffset, ← lineOffset_sub t 0, hOrigin, sub_zero]
  have hOffset_abs (i : ℤ) : |offset i| ≤ |(i : ℝ)| + 1 :=
    (abs_add_le ..).trans (add_le_add le_rfl (loc_round_error n t))
  have hOffset_rev (i : ℤ) : |(i : ℝ)| ≤ |offset i| + 1 := by
    have hh := abs_sub (offset i) (((round ((n : ℝ) * t) : ℤ) : ℝ) - (n : ℝ) * t)
    have he : offset i - (((round ((n : ℝ) * t) : ℤ) : ℝ) - (n : ℝ) * t) = i := by
      dsimp [offset]
      ring
    rw [he] at hh
    exact hh.trans (add_le_add le_rfl (loc_round_error n t))
  have hH_eq (i : ℤ) : H i = 2 + |offset i| / Ws := by
    unfold H profileH
    rw [hOrigin, hTarget, abs_zero, zero_add]
  have hH₀ (i : ℤ) : 1 ≤ H i := by rw [hH_eq]; linarith [div_nonneg (abs_nonneg (offset i)) hWs.le]
  have hH₁ (i : ℤ) : H i ≤ 4 * (2 + |(i : ℝ)| / W) := by
    have h₁ : |offset i| ≤ (|(i : ℝ)| / W + 1) * W := by
      rw [add_mul, div_mul_cancel₀ _ hW₀.ne', one_mul]
      exact (hOffset_abs i).trans (by linarith)
    have h₂ : 0 ≤ |(i : ℝ)| / W + 1 := by positivity
    have h₄ : |offset i| / Ws ≤ 2 * (|(i : ℝ)| / W + 1) := by
      apply (div_le_iff₀ hWs).2
      exact h₁.trans ((mul_le_mul_of_nonneg_left hWsW h₂).trans_eq (by ring))
    rw [hH_eq]
    linarith [div_nonneg (abs_nonneg (i : ℝ)) hW₀.le]
  exact ⟨hOffset, hOrigin, hTarget, hOffset_abs, hOffset_rev, hH₀, hH₁⟩

private theorem loc_scale_thresholds {bS bE bR p L γ CU β u : ℝ}
    (hbS : 0 < bS) (hbE : 0 < bE) (hbR : 0 < bR) (hp : 1 < p)
    (hγ : 0 < γ) (hβ : 0 < β) (hu : 0 < u) :
    ∃ A NU NQ : ℝ, 1 ≤ A ∧ 2 * L ≤ bS * bE * A ^ (p - 1) ∧
      (∀ s : ℝ, NU ≤ s → (A * CU) * s ^ (-γ) < u) ∧
      ∀ s : ℝ, NQ ≤ s → 1 ≤ (bS * bR) * s ^ β := by
  have htA : Tendsto (fun u : ℝ => (bS * bE) * u ^ (p - 1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hp)).const_mul_atTop (mul_pos hbS hbE)
  obtain ⟨A₁, hA₁⟩ := eventually_atTop.1 (htA.eventually_ge_atTop (2 * L))
  let A := max 1 A₁
  have htU : Tendsto (fun s : ℝ => (A * CU) * s ^ (-γ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hγ).const_mul (A * CU)
  obtain ⟨NU, hNU⟩ := eventually_atTop.1 (htU.eventually (gt_mem_nhds hu))
  have htQ : Tendsto (fun s : ℝ => (bS * bR) * s ^ β) atTop atTop :=
    (tendsto_rpow_atTop hβ).const_mul_atTop (mul_pos hbS hbR)
  obtain ⟨NQ, hNQ⟩ := eventually_atTop.1 (htQ.eventually_ge_atTop (1 : ℝ))
  exact ⟨A, NU, NQ, le_max_left _ _, hA₁ A (le_max_right _ _), hNU, hNQ⟩

private theorem loc_linear_from_offset {L A W y offset height : ℝ} (hL : 0 ≤ L)
    (hW : 1 ≤ W) (hA : 0 ≤ A) (hOffset : |y| ≤ |offset| + 1) (hheight : 0 ≤ height)
    (hlinear : A * W ≤ |offset| → 2 * L * (|offset| / W) ≤ height) :
    L * (|y| / W) - L * (A + 1) ≤ height / 2 := by
  have hW₀ : 0 < W := zero_lt_one.trans_le hW
  by_cases h : A + 1 ≤ |y| / W
  · have h₁ : |y| / W ≤ |offset| / W + 1 := by
      apply (div_le_iff₀ hW₀).2
      rw [add_mul, div_mul_cancel₀ _ hW₀.ne', one_mul]
      exact hOffset.trans (by linarith)
    have h₂ : A * W ≤ |offset| := (le_div_iff₀ hW₀).1 (by linarith)
    have h₃ := hlinear h₂
    have h₄ := mul_le_mul_of_nonneg_left h₁ hL
    have h₅ := mul_nonneg hL hA
    linarith
  · have h₁ := mul_le_mul_of_nonneg_left (le_of_not_ge h) hL
    linarith

private theorem loc_min_rates (a b c : ℝ) :
    min a (min b c) ≤ a ∧ min a (min b c) ≤ b ∧ min a (min b c) ≤ c :=
  ⟨min_le_left .., (min_le_right ..).trans (min_le_left ..),
    (min_le_right ..).trans (min_le_right ..)⟩

private theorem loc_center_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (K : Ω → ℝ)
    {C c b θ η : ℝ} (hC : 0 ≤ C) (hb : 0 < b) (hη : 0 < η) (hbc : b ≤ c) (hηθ : η ≤ θ)
    (htail : ∀ a : ℝ, 1 ≤ a → P {ω | a < |K ω|} ≤
      ENNReal.ofReal (C * Real.exp (-(c * a ^ θ)))) :
    ∀ u : ℝ, 0 ≤ u → P {ω | u < |K ω|} ≤
      ENNReal.ofReal ((max C 1 * Real.exp b) * Real.exp (-(b / (2 * (1 : ℝ) ^ η) * u ^ η))) := by
  have ht (a : ℝ) (ha : 1 ≤ a) (u : ℝ) (_hu : 0 ≤ u) (hor : 1 * a ≤ u ∨ 1 * a ≤ 0) :
      P {ω | u < |K ω|} ≤ ENNReal.ofReal (C * Real.exp (-(b * a ^ η))) := by
    have hau : a ≤ u := by rcases hor with h | h <;> linarith
    refine (measure_mono (fun _ hz => hau.trans_lt hz)).trans ((htail a ha).trans ?_)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (loc_exp_mono hb.le hbc hηθ ha) hC)
  intro u hu
  simpa only [Real.zero_rpow hη.ne', mul_zero, neg_zero, Real.exp_zero, mul_one] using
    loc_tail_split P hC hb hη zero_lt_one (R := 0) le_rfl ht u hu

private theorem loc_good_window_of_tails {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Measure Ω') [IsProbabilityMeasure ρ]
    (K : Ω → ℤ → ℝ) (Z : Ω → ℝ) (B : Ω' → ℤ → ℝ) (H : ℤ → ℝ) (W x : ℝ)
    {A CZ d a CK CB cK cZ cB θK θZ θB b η : ℝ}
    (hA : 0 ≤ A) (hCZ : 0 < CZ) (hd : 0 < d) (ha : 1 ≤ a) (hW : 0 < W) (hx : |x| ≤ 2)
    (hH₀ : ∀ i, 1 ≤ H i) (hH₁ : ∀ i, H i ≤ 4 * (2 + |(i : ℝ)| / W))
    (hZ₀ : ∀ ω, 0 ≤ Z ω) (hKm : Measurable fun ω => K ω 0) (hZm : Measurable Z)
    (hB₀ : ∀ z, B z 0 = 0)
    (hCK : 0 ≤ CK) (hCB : 0 ≤ CB) (hb : 0 ≤ b)
    (hbK : b ≤ cK) (hbZ : b ≤ cZ) (hbB : b ≤ cB)
    (hηK : η ≤ (1 / (CZ + 1)) * θK) (hηZ : η ≤ (1 / (CZ + 1)) * θZ) (hηB : η ≤ θB)
    (hKtail : ∀ v : ℝ, 1 ≤ v → P {ω | v < |K ω 0|} ≤
      ENNReal.ofReal (CK * Real.exp (-(cK * v ^ θK))))
    (hZtail : ∀ v : ℝ, 1 ≤ v → P {ω | v < Z ω} ≤ ENNReal.ofReal (CZ * Real.exp (-(cZ * v ^ θZ))))
    (E : Set Ω') (hEm : MeasurableSet E)
    (hEt : ρ E ≤ ENNReal.ofReal (CB * Real.exp (-(cB * a ^ θB))))
    (hEb : ∀ z, z ∉ E → ∀ i, |B z i| ≤ (a + |(i : ℝ)| / W + 1) ^ (3 / 4 : ℝ))
    (hLower : ∀ᵐ ω ∂P, ∀ i : ℤ,
      let D := d * (CZ * (1 + (4 : ℝ) ^ (1 / (CZ + 1)) / (1 / (CZ + 1))) ^ CZ)
      (D + 4) * (|(i : ℝ)| / W) - A - d * (CZ * (Z ω + Real.log (H i)) ^ CZ) ≤ K ω i) :
    let D := d * (CZ * (1 + (4 : ℝ) ^ (1 / (CZ + 1)) / (1 / (CZ + 1))) ^ CZ)
    let f := fun (z : Ω × Ω') (i : ℤ) => K z.1 i - x * ((i : ℝ) / W) + B z.2 i
    ∃ Bad : Set (Ω × Ω'), (P.prod ρ) Bad ≤
      ENNReal.ofReal ((CK + CZ + CB) * Real.exp (-(b * a ^ η))) ∧
      ∀ᵐ z ∂(P.prod ρ), z ∉ Bad → |f z 0| ≤ (A + 3 * D + 3) * a ∧
        ∀ i : ℤ, |(i : ℝ)| / W - (A + 3 * D + 3) * a ≤ f z i := by
  intro D f
  let δ := 1 / (CZ + 1)
  obtain ⟨Bad, hBad, hOutside⟩ := loc_window_good_event P ρ K Z B H W x
    hA (by norm_num : (0 : ℝ) < 4) hCZ hd ha hW hx hH₀ hH₁ hZ₀ hKm hZm E hEm hEb hLower
  have hpow : 1 ≤ a ^ δ := Real.one_le_rpow ha (by dsimp [δ]; positivity)
  have htk := hKtail (a ^ δ) hpow
  have htz := hZtail (a ^ δ) hpow
  rw [← Real.rpow_mul (zero_le_one.trans ha)] at htk htz
  have htk' := htk.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (loc_exp_mono hb hbK hηK ha) hCK))
  have htz' := htz.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (loc_exp_mono hb hbZ hηZ ha) hCZ.le))
  have htE' := hEt.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (loc_exp_mono hb hbB hηB ha) hCB))
  refine ⟨Bad, hBad.trans ((add_le_add (add_le_add htk' htz') htE').trans_eq ?_), ?_⟩
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  · filter_upwards [hOutside] with z hz hz'
    have hzero : f z 0 = K z.1 0 := by
      simp only [f, Int.cast_zero, zero_div, mul_zero, sub_zero, hB₀, add_zero]
    rw [hzero]
    exact hz hz'

/-- The statement assumed as `h_tangent_secondDiff_scaleR_powers_of_useful` in
`costField_localize_of_useful_of_inputs`. -/
private abbrev TangentSecondDiffScaleRPowersOfUsefulInput : Prop :=
    ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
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

/-- The statement assumed as `h_profileE_profileK_bounds_of_useful` in
`costField_localize_of_useful_of_inputs`. -/
private abbrev ProfileEProfileKBoundsOfUsefulInput : Prop :=
    ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ p₀ p₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 0 < c ∧ 0 < C ∧ 0 < u₀ ∧
          ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s →
            (∀ B : ℝ, 1 ≤ B → B * scaleU μ s t ≤ u₀ →
              c * B ^ p₀ * scaleR μ s t ≤ profileE μ t s B ∧
              profileE μ t s B ≤ C * B ^ p₁ * scaleR μ s t) ∧
            (∀ y : ℝ, 0 ≤ profileK μ t s y ∧
              profileK μ t s y ≤ C * (1 + |y| / scaleW μ s t) ^ p₁ * scaleR μ s t)

/-- The statement assumed as `h_profile_cost_window_of_useful` in
`costField_localize_of_useful_of_inputs`. -/
private abbrev ProfileCostWindowOfUsefulInput : Prop :=
    ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ uₛ : ℝ, 0 < uₛ ∧ ∀ ε : ℝ, 0 < ε →
          ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 2 ≤ s →
          ∀ a h : ℝ, ∃ Z : Config 1 → ℝ, Measurable Z ∧ (∀ ω, 1 ≤ Z ω) ∧
            (∀ v : ℝ, 1 ≤ v → P {ω | v < Z ω} ≤ ENNReal.ofReal (C * Real.exp (-(c * v ^ θ)))) ∧
            ∀ᵐ ω ∂P, ∀ x y : Vertex 1, a ≤ x.1 → (y.1 : ℝ) ≤ a + 8 * s →
              s ≤ ((y.1 - x.1 : ℤ) : ℝ) → ((y.1 - x.1 : ℤ) : ℝ) ≤ 4 * s →
              (1 - ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) -
                  C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t ≤
                (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ∧
              (|lineOffset t 0 (y - x)| ≤ uₛ * ((y.1 - x.1 : ℤ) : ℝ) →
                (stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
                  (1 + ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
                    C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t ∧
                (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
                  (1 + ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
                    C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t)

/-- The statement assumed as `h_profile_compact_of_useful` in
`costField_localize_of_useful_of_inputs`. -/
private abbrev ProfileCompactOfUsefulInput : Prop :=
    ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (B : ℝ),
        ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, 2 ≤ s →
          ∀ a : ℤ, ∀ h v : ℝ, 1 ≤ v →
          P {ω | ∃ x y : Vertex 1, x.1 = a ∧ y.1 = a + s ∧
              |lineOffset t h x| ≤ B * scaleW μ s t ∧ |lineOffset t h y| ≤ B * scaleW μ s t ∧
              v * scaleR μ s t <
                |(stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x)|
                +
                |(passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x)|} ≤
            ENNReal.ofReal (C * Real.exp (-(c * v ^ θ)))

/-- The statement assumed as `h_dualSlopeCost_hasDerivAt_of_useful` in
`costField_localize_of_useful_of_inputs`. -/
private abbrev DualSlopeCostHasDerivAtOfUsefulInput : Prop :=
    ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ p : ℝ, |p| < μ.val (pt2 0 1) → ∃ tp : ℝ,
          (∀ t : ℝ, deriv (slopeCost μ) t = p ↔ t = tp) ∧
          (∀ t : ℝ, slopeCost μ tp - p * tp ≤ slopeCost μ t - p * t) ∧
          dualSlopeCost μ p = slopeCost μ tp - p * tp ∧
          HasDerivAt (dualSlopeCost μ) (-tp) p

/-- The statement assumed as `h_exists_abs_deriv_slopeCost_le_of_useful` in
`costField_localize_of_useful_of_inputs`. -/
private abbrev ExistsAbsDerivSlopeCostLeOfUsefulInput : Prop :=
    ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ),
        ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, |t| ≤ T →
          |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - κ

/-- The conclusion of `costField_localize_of_useful_of_inputs`. -/
private abbrev CostFieldLocalizeOfUsefulOfInputsConclusion (P : Measure (Config 1))
    (μ : PtNorm 1) (C₁ c₁ θ₁ : ℝ) (r : ℝ) : Prop :=
    ∃ C c θ : ℝ, 0 < C ∧ 0 < c ∧ 0 < θ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ {Ω : Type} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
        (B : Ω → ℤ → ℝ), (∀ i, Measurable fun z => B z i) → (∀ z, B z 0 = 0) →
      (∀ w : ℝ, 1 ≤ w → ∀ v : ℝ, 1 ≤ v →
        ρ {z | ∃ i : ℤ, |(i : ℝ)| ≤ w * scaleW μ ((k : ℝ) ^ 20) t ∧ v * Real.sqrt w < |B z i|} ≤
          ENNReal.ofReal (C₁ * Real.exp (-(c₁ * v ^ θ₁)))) →
      ∀ x : ℝ, |x| ≤ 2 →
      let W := scaleW μ ((k : ℝ) ^ 20) t
      let V := fun (R : ℝ) (z : Config 1 × Ω) => ⨅ i : {i : ℤ // |(i : ℝ)| ≤ R * W},
        (costField μ (k ^ 20) t z.1 i - x * ((i : ℝ) / W) + B z.2 i)
      Integrable (fun ω => |costField μ (k ^ 20) t ω 0| ^ r) P ∧
      ∫ ω, |costField μ (k ^ 20) t ω 0| ^ r ∂P ≤ C ∧
      ∀ R : ℝ, 1 ≤ R →
        Integrable (fun z => |V R z| ^ r) (P.prod ρ) ∧ ∫ z, |V R z| ^ r ∂(P.prod ρ) ≤ C ∧
        ∀ R' : ℝ, R ≤ R' →
          ∫ z, |V R' z - V R z| ^ r ∂(P.prod ρ) ≤ C * Real.exp (-(c * R ^ θ)) ∧
          (P.prod ρ) {z | V R' z < V R z} ≤ ENNReal.ofReal (C * Real.exp (-(c * R ^ θ)))

private theorem costField_localize_of_useful_of_inputs_core_hQsQ (μ : PtNorm (1 : ℕ))
    (aux1 aux2 β aux3 bS aux4 uS : ℝ) (hβ : (1 / 10 : ℝ) ≤ β) (aux5 : β ≤ aux3)
    (aux6 : aux3 < (1 / 2 : ℝ)) (hbS : (0 : ℝ) < bS)
    (hS : ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → (∀ (u : ℝ), (0 : ℝ) < u → u ≤ uS → (0 : ℝ) < secondDiff μ
        t u ∧ bS * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) u ∧ regTangent μ t
        (deriv (slopeCost μ) t) u ≤ aux4 * secondDiff μ t u ∧ bS * secondDiff μ t u ≤ regTangent μ
        t (deriv (slopeCost μ) t) (-u) ∧ regTangent μ t (deriv (slopeCost μ) t) (-u) ≤ aux4 *
        secondDiff μ t u ∧ bS * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u)))
        ≤ secondDiff μ t u ∧ secondDiff μ t u ≤ aux4 * (u * (deriv (slopeCost μ) (t + u) - deriv
        (slopeCost μ) (t - u)))) ∧ (∀ (u v : ℝ), (0 : ℝ) < u → u ≤ v → v ≤ uS → bS * (v / u) ^
        aux1 * secondDiff μ t u ≤ secondDiff μ t v ∧ secondDiff μ t v ≤ aux4 * (v / u) ^ aux2 *
        secondDiff μ t u) ∧ ∀ (r s : ℝ), (1 : ℝ) ≤ r → r ≤ s → bS * (s / r) ^ β * scaleR μ r t ≤
        scaleR μ s t ∧ scaleR μ s t ≤ aux4 * (s / r) ^ aux3 * scaleR μ r t) :
    let d : ℝ := (1 : ℝ) / bS
    ∀ (NU : ℝ) (NQ : ℝ),
    let k₀ : ℕ := max (4 : ℕ) ⌈max NU NQ⌉₊
    ∀ (k : ℕ) (_hk : k₀ ≤ k) (t : ℝ) (_ht : |t| ≤ (1 : ℝ)),
    let n : ℕ := k ^ (20 : ℕ)
    let s : ℝ := (↑n : ℝ) / (2 : ℝ)
    let Q : ℝ := scaleR μ (↑n : ℝ) t
    let Qs : ℝ := scaleR μ s t
    ∀ (_hk4 : (4 : ℕ) ≤ k) (_hkn : k ≤ n) (_hn4 : (4 : ℕ) ≤ n) (_hn4r : (4 : ℝ) ≤ (↑n : ℝ))
      (_hs : (0 : ℝ) < s) (_hs₂ : (2 : ℝ) ≤ s) (_hsn : s ≤ (↑n : ℝ)) (_htn : |t| ≤ (5 / 4 : ℝ))
      (_hQs : (0 : ℝ) < Qs),
    Qs ≤ d * Q := by
  intro d NU NQ k₀ k hk t ht n s Q Qs hk4 hkn hn4 hn4r hs hs₂ hsn htn hQs
  have h := ((hS t htn).2.2 s n (by linarith) hsn).1
  have h₁ := Real.one_le_rpow ((le_div_iff₀ hs).2 (by simpa only [one_mul] using hsn))
    (by linarith only [hβ] : 0 ≤ β)
  change bS * ((n : ℝ) / s) ^ β * Qs ≤ Q at h
  have hh : bS * Qs ≤ Q := (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hbS.le h₁) hQs.le).trans h
  dsimp [d]
  rw [one_div_mul_eq_div]
  exact (le_div_iff₀ hbS).2 (by linarith [mul_comm bS Qs])

/-- The proof of `costField_localize_of_useful_of_inputs`, stated with names for its long
hypotheses and its conclusion. -/
private theorem costField_localize_of_useful_of_inputs_core
    (h_tangent_secondDiff_scaleR_powers_of_useful : TangentSecondDiffScaleRPowersOfUsefulInput)
    (h_profileE_profileK_bounds_of_useful : ProfileEProfileKBoundsOfUsefulInput)
    (h_profile_cost_window_of_useful : ProfileCostWindowOfUsefulInput)
    (h_profile_compact_of_useful : ProfileCompactOfUsefulInput)
    (h_dualSlopeCost_hasDerivAt_of_useful : DualSlopeCostHasDerivAtOfUsefulInput)
    (h_exists_abs_deriv_slopeCost_le_of_useful : ExistsAbsDerivSlopeCostLeOfUsefulInput)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (C₁ c₁ θ₁ : ℝ) (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (hθ₁ : 0 < θ₁) (r : ℝ) (hr : 1 ≤ r) :
    CostFieldLocalizeOfUsefulOfInputsConclusion P μ C₁ c₁ θ₁ r := by
  unfold CostFieldLocalizeOfUsefulOfInputsConclusion
  obtain ⟨_, _, β, _, bS, _, uS, _, _, hβ, _, _, hbS, _, huS, hS⟩ :=
    h_tangent_secondDiff_scaleR_powers_of_useful F hU P hP μ hμ
  obtain ⟨p, _, bE, _, uE, hp, _, hbE, _, huE, hE⟩ :=
    h_profileE_profileK_bounds_of_useful F hU P hP μ hμ
  obtain ⟨_, _, hcost⟩ := h_profile_cost_window_of_useful F hU P hP μ hμ
  obtain ⟨cZ, CZ, θZ, hcZ, hCZ, hθZ, hcost⟩ := hcost (1 / 2) (by norm_num)
  obtain ⟨cK, CK, θK, hcK, hCK, hθK, hcompact⟩ := h_profile_compact_of_useful F hU P hP μ hμ 1
  obtain ⟨κ, hκ, hslope⟩ := h_exists_abs_deriv_slopeCost_le_of_useful F hU P hP μ hμ 1
  obtain ⟨γ, CU, hγ, _, hUdecay⟩ :=
    scaleU_le_rpow_of_useful_of_inputs h_tangent_secondDiff_scaleR_powers_of_useful F hU P hP μ hμ
  obtain ⟨bR, _, hbR, _, hRough⟩ := scaleRA_rough_of_abs_le μ (5 / 4)
  obtain ⟨CB, hCB, hboundary⟩ := loc_boundary_envelope hC₁ hc₁ hθ₁
  let δ := 1 / (CZ + 1)
  let d := 1 / bS
  let D := d * (CZ * (1 + (4 : ℝ) ^ δ / δ) ^ CZ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let L := D + 4
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨A, NU, NQ, hA, hLA, hNU, hNQ⟩ := loc_scale_thresholds (L := L) (CU := CU) (β := β) hbS
    hbE hbR hp hγ (by linarith) (lt_min huS huE)
  let A₀ := L * (A + 1)
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
  let k₀ : ℕ := max 4 ⌈max NU NQ⌉₊
  let η := min (δ * θK) (min (δ * θZ) ((1 / 4 : ℝ) * θ₁))
  let b := min cK (min cZ (c₁ / 2))
  let C₀ := CK + CZ + CB
  let D₀ := A₀ + 3 * D + 3
  have hη : 0 < η := lt_min (mul_pos hδ hθK) (lt_min (mul_pos hδ hθZ) (by positivity))
  have hb : 0 < b := lt_min hcK (lt_min hcZ (by positivity))
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hD₀ : 0 < D₀ := by dsimp [D₀]; positivity
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  obtain ⟨CM, bM, hCM, hbM, hmins⟩ := loc_window_moments hC₀ hb hη hD₀ hr₀
  let b₀ := b / (2 * (1 : ℝ) ^ η)
  have hb₀ : 0 < b₀ := by dsimp [b₀]; positivity
  obtain ⟨M, hM, hmom⟩ := loc_moment_of_tail hb₀ hη hr₀
  let C := max CM (max CK 1 * Real.exp b * M)
  have hC : 0 < C := hCM.trans_le (le_max_left _ _)
  refine ⟨C, bM, η, hC, hbM, hη, k₀, ?_⟩
  intro k hk t ht Ω _ ρ _ B hBm hB₀ hBt x hx
  let n : ℕ := k ^ 20
  let s : ℝ := (n : ℝ) / 2
  let W := scaleW μ n t
  let Q := scaleR μ n t
  let Ws := scaleW μ s t
  let Qs := scaleR μ s t
  have hk4 : 4 ≤ k := (le_max_left _ _).trans hk
  have hkn : k ≤ n := Nat.le_self_pow (by decide : 20 ≠ 0) k
  have hn4 : 4 ≤ n := hk4.trans hkn
  have hn4r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hn2 : 2 ≤ n := by omega
  have hn : 0 < (n : ℝ) := by linarith
  have hn₁ : 1 ≤ (n : ℝ) := by linarith
  have hs : 0 < s := by dsimp [s]; positivity
  have hs₂ : 2 ≤ s := by dsimp [s]; linarith
  have hsn : s ≤ n := by dsimp [s]; linarith
  have htn : |t| ≤ 5 / 4 := ht.trans (by norm_num)
  have hnN : max NU NQ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 4 ⌈max NU NQ⌉₊).trans (hk.trans hkn))
  have hQ : 1 ≤ Q := by
    have h₀ := (hRough t htn 1 1 le_rfl zero_lt_one).1
    have h₁ : bR ≤ scaleR μ 1 t := by simpa only [scaleRA, one_pow, div_one, mul_one, one_mul] using
    h₀
    have h₂ := ((hS t htn).2.2 1 n le_rfl hn₁).1
    rw [div_one] at h₂
    exact (hNQ n ((le_max_right _ _).trans hnN)).trans
      ((by rw [mul_right_comm] : bS * bR * (n : ℝ) ^ β = bS * (n : ℝ) ^ β * bR) ▸
        ((mul_le_mul_of_nonneg_left h₁ (by positivity)).trans h₂))
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  have hQs : 0 < Qs := (FPPLattice.Provider.scaleR_spec μ hs t).1
  have hW : 1 ≤ W := by
    change 1 ≤ Q ^ 2
    exact one_le_pow₀ hQ
  have hW₀ : 0 < W := zero_lt_one.trans_le hW
  have hWs : 0 < Ws := scaleW_pos μ hs t
  have hWsW : W ≤ 2 * Ws := by
    have hsq := pow_le_pow_left₀ hQ₀.le (scaleR_le_sqrt_mul μ hs hsn t) 2
    have he : (n : ℝ) / s = 2 := by dsimp [s]; field_simp
    rw [he, mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    exact hsq
  have hQsQ : Qs ≤ d * Q := by
    exact costField_localize_of_useful_of_inputs_core_hQsQ μ _ _ β _ bS _ uS hβ ‹_› ‹_› hbS hS NU
      NQ k hk t ht hk4 hkn hn4 hn4r hs hs₂ hsn htn hQs
  have huv : A * scaleU μ n t ≤ min uS uE :=
    ((mul_le_mul_of_nonneg_left ((hUdecay t htn).2 _ hn₁) (zero_le_one.trans hA)).trans_eq
      (by rw [mul_assoc])).trans (hNU n ((le_max_left _ _).trans hnN)).le
  have hloc := (hS t htn).1 _ (mul_pos (zero_lt_one.trans_le hA) (scaleU_pos μ hn t))
    (huv.trans (min_le_left _ _))
  have hPowers := hE t htn n hn₁
  have hlinear := loc_profileK_linear μ hn hQ₀ (zero_lt_one.trans_le hA)
    (hPowers.1 A hA (huv.trans (min_le_right _ _))).1 hbS hloc.2.1 hloc.2.2.2.1
  obtain ⟨tp, htp, _, hdual, _⟩ := h_dualSlopeCost_hasDerivAt_of_useful F hU P hP μ hμ
    (deriv (slopeCost μ) t) (lt_of_le_of_lt (hslope t ht) (by linarith))
  rw [← (htp t).1 rfl] at hdual
  let origin := vtx 0 0
  let target (i : ℤ) := vtx n (round ((n : ℝ) * t) + i)
  let offset (i : ℤ) := (i : ℝ) + ((round ((n : ℝ) * t) : ℤ) - (n : ℝ) * t)
  let H (i : ℤ) := profileH μ t 0 s origin (target i)
  let K := costField μ n t
  obtain ⟨hOffset, hOrigin, hTarget, hOffset_abs, hOffset_rev, hH₀, hH₁⟩ :=
    loc_rounded_endpoints μ n t s hW hWs hWsW
  have hkShape (i : ℤ) : L * (|(i : ℝ)| / W) - A₀ ≤ profileK μ t n (offset i) / Q / 2 := by
    refine loc_linear_from_offset hL.le hW (zero_le_one.trans hA) (hOffset_rev i)
      (div_nonneg (hPowers.2 (offset i)).1 hQ₀.le) ?_
    intro h
    exact (mul_le_mul_of_nonneg_right hLA (div_nonneg (abs_nonneg _) hW₀.le)).trans (hlinear _ h)
  obtain ⟨Z, hZm, hZ₀, hZtail, hlo⟩ := hcost t htn s hs₂ 0 0
  have hLower : ∀ᵐ ω ∂P, ∀ i : ℤ, (D + 4) * (|(i : ℝ)| / W) - A₀ -
      d * (CZ * (Z ω + Real.log (H i)) ^ CZ) ≤ K ω i := by
    filter_upwards [hlo] with ω hω i
    have hl := (hω origin (target i) (by change (0 : ℝ) ≤ ↑(0 : ℤ); norm_num)
      (by change (↑(n : ℤ) : ℝ) ≤ (0 : ℝ) + 8 * s; push_cast; dsimp [s]; linarith)
      (by change s ≤ (↑((n : ℤ) - 0) : ℝ); simpa only [sub_zero, Int.cast_natCast] using hsn)
      (by change (↑((n : ℤ) - 0) : ℝ) ≤ 4 * s; push_cast; dsimp [s]; linarith)).1
    change (1 - 1 / 2) * profileK μ t (↑((n : ℤ) - 0) : ℝ) (lineOffset t 0 (target i - origin)) -
      CZ * (Z ω + Real.log (H i)) ^ CZ * Qs ≤ (passageTime ω origin (target i) : ℝ) - tangentLine
      μ t (deriv (slopeCost μ) t) (target i - origin) at hl
    rw [sub_zero, Int.cast_natCast, hOffset] at hl
    have hcst := loc_costField_tangent μ n t ω i hdual
    change K ω i = ((stripTime 0 n ω origin (target i)).toReal -
      tangentLine μ t (deriv (slopeCost μ) t) (target i - origin)) / Q at hcst
    have hp' := loc_strip_dominates n hn2 ω (round ((n : ℝ) * t) + i)
    have hm := div_le_div_of_nonneg_right (hl.trans (sub_le_sub_right hp' _)) hQ₀.le
    rw [← hcst, sub_div, mul_div_assoc] at hm
    have hmult : CZ * (Z ω + Real.log (H i)) ^ CZ * Qs / Q ≤
        d * (CZ * (Z ω + Real.log (H i)) ^ CZ) := by
      apply (div_le_iff₀ hQ₀).2
      have hp₀ : 0 ≤ CZ * (Z ω + Real.log (H i)) ^ CZ := mul_nonneg hCZ.le
        (Real.rpow_nonneg (add_nonneg (zero_le_one.trans (hZ₀ ω)) (Real.log_nonneg (hH₀ i))) _)
      exact (mul_le_mul_of_nonneg_left hQsQ hp₀).trans_eq (by ring)
    have hsh := hkShape i
    change L * (|(i : ℝ)| / W) - A₀ - d * (CZ * (Z ω + Real.log (H i)) ^ CZ) ≤ K ω i
    linarith only [hm, hmult, hsh]
  have hKtail (v : ℝ) (hv : 1 ≤ v) :
      P {ω | v < |K ω 0|} ≤ ENNReal.ofReal (CK * Real.exp (-(cK * v ^ θK))) := by
    refine (measure_mono ?_).trans (hcompact t htn n hn2 0 0 v hv)
    intro ω hω
    refine ⟨origin, target 0, rfl, by change (n : ℤ) = 0 + n; simp, ?_, ?_, ?_⟩
    · rw [hOrigin, abs_zero, one_mul]
      exact hW₀.le
    · rw [hTarget, one_mul]
      have h : |offset (0 : ℤ)| ≤ 1 := by
        simpa only [offset, Int.cast_zero, abs_zero, zero_add] using hOffset_abs (0 : ℤ)
      exact h.trans hW
    · change v < |costField μ n t ω 0| at hω
      rw [loc_costField_tangent μ n t ω 0 hdual, abs_div, abs_of_pos hQ₀, lt_div_iff₀ hQ₀] at hω
      exact hω.trans_le (le_add_of_nonneg_right (abs_nonneg _))
  obtain ⟨hηK, hηZ, hηB⟩ := loc_min_rates (δ * θK) (δ * θZ) ((1 / 4 : ℝ) * θ₁)
  have hbK : b ≤ cK := min_le_left _ _
  have hbZ : b ≤ cZ := (min_le_right _ _).trans (min_le_left _ _)
  have hbB : b ≤ c₁ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hδ₁ : δ ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have htcenter' := loc_center_tail P (fun ω => K ω 0) hCK.le hb hη hbK
    (hηK.trans (mul_le_of_le_one_left hθK.le hδ₁)) hKtail
  obtain ⟨hKi, hKb⟩ := hmom P (fun ω => K ω 0) (loc_measurable_costField μ n t 0) _
    (by positivity) htcenter'
  dsimp only
  have hcast : (k : ℝ) ^ 20 = (n : ℝ) := (Nat.cast_pow k 20).symm
  rw [hcast] at hBt ⊢
  refine ⟨hKi, hKb.trans (le_max_right _ _), ?_⟩
  let f := fun (z : Config 1 × Ω) (i : ℤ) => K z.1 i - x * ((i : ℝ) / W) + B z.2 i
  have hfm (i : ℤ) : Measurable fun z => f z i :=
    (((loc_measurable_costField μ n t i).comp measurable_fst).sub_const _).add
      ((hBm i).comp measurable_snd)
  have hgood (a : ℝ) (ha : 1 ≤ a) :
      ∃ E : Set (Config 1 × Ω), (P.prod ρ) E ≤ ENNReal.ofReal (C₀ * Real.exp (-(b * a ^ η))) ∧
        ∀ᵐ z ∂(P.prod ρ), z ∉ E → |f z 0| ≤ D₀ * a ∧ ∀ i : ℤ, |(i : ℝ)| / W - D₀ * a ≤ f z i := by
    obtain ⟨E, hEm, hEt, hEb⟩ := hboundary ρ B hBm W hW₀ hBt a ha
    exact loc_good_window_of_tails P ρ K Z B H W x hA₀ hCZ hd ha hW₀ hx hH₀ hH₁
      (fun ω => zero_le_one.trans (hZ₀ ω)) (loc_measurable_costField μ n t 0) hZm hB₀
      hCK.le hCB.le hb.le hbK hbZ hbB hηK hηZ hηB hKtail hZtail E hEm hEt hEb hLower
  let V := fun S : ℝ => fun z => ⨅ i : {i : ℤ // |(i : ℝ)| ≤ S * W}, f z i
  change ∀ R : ℝ, 1 ≤ R →
    Integrable (fun z => |V R z| ^ r) (P.prod ρ) ∧ ∫ z, |V R z| ^ r ∂(P.prod ρ) ≤ C ∧
    ∀ R' : ℝ, R ≤ R' → ∫ z, |V R' z - V R z| ^ r ∂(P.prod ρ) ≤ C * Real.exp (-(bM * R ^ η)) ∧
      (P.prod ρ) {z | V R' z < V R z} ≤ ENNReal.ofReal (C * Real.exp (-(bM * R ^ η)))
  intro R hR
  obtain ⟨hi, hI, hrest⟩ := hmins (P.prod ρ) f W hW₀ hfm hgood R hR
  refine ⟨hi, hI.trans (le_max_left _ _), fun R' hR' => ?_⟩
  obtain ⟨hΔ, hprob⟩ := hrest R' hR'
  have hbound := mul_le_mul_of_nonneg_right (le_max_left CM (max CK 1 * Real.exp b * M))
    (Real.exp_pos (-(bM * R ^ η))).le
  exact ⟨hΔ.trans hbound, hprob.trans (ENNReal.ofReal_le_ofReal hbound)⟩

/-- Localization for the almost-sure cost estimate and the published scale and compact-profile
inputs. The boundary process is independent and has the window tail of g:holder. -/
theorem costField_localize_of_useful_of_inputs
    (h_tangent_secondDiff_scaleR_powers_of_useful : ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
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
    (h_profileE_profileK_bounds_of_useful : ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ p₀ p₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 0 < c ∧ 0 < C ∧ 0 < u₀ ∧
          ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s →
            (∀ B : ℝ, 1 ≤ B → B * scaleU μ s t ≤ u₀ →
              c * B ^ p₀ * scaleR μ s t ≤ profileE μ t s B ∧
              profileE μ t s B ≤ C * B ^ p₁ * scaleR μ s t) ∧
            (∀ y : ℝ, 0 ≤ profileK μ t s y ∧
              profileK μ t s y ≤ C * (1 + |y| / scaleW μ s t) ^ p₁ * scaleR μ s t))
    (h_profile_cost_window_of_useful : ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ uₛ : ℝ, 0 < uₛ ∧ ∀ ε : ℝ, 0 < ε →
          ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 2 ≤ s →
          ∀ a h : ℝ, ∃ Z : Config 1 → ℝ, Measurable Z ∧ (∀ ω, 1 ≤ Z ω) ∧
            (∀ v : ℝ, 1 ≤ v → P {ω | v < Z ω} ≤ ENNReal.ofReal (C * Real.exp (-(c * v ^ θ)))) ∧
            ∀ᵐ ω ∂P, ∀ x y : Vertex 1, a ≤ x.1 → (y.1 : ℝ) ≤ a + 8 * s →
              s ≤ ((y.1 - x.1 : ℤ) : ℝ) → ((y.1 - x.1 : ℤ) : ℝ) ≤ 4 * s →
              (1 - ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) -
                  C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t ≤
                (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ∧
              (|lineOffset t 0 (y - x)| ≤ uₛ * ((y.1 - x.1 : ℤ) : ℝ) →
                (stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
                  (1 + ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
                    C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t ∧
                (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
                  (1 + ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
                    C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t))
    (h_profile_compact_of_useful : ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (B : ℝ),
        ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, 2 ≤ s →
          ∀ a : ℤ, ∀ h v : ℝ, 1 ≤ v →
          P {ω | ∃ x y : Vertex 1, x.1 = a ∧ y.1 = a + s ∧
              |lineOffset t h x| ≤ B * scaleW μ s t ∧ |lineOffset t h y| ≤ B * scaleW μ s t ∧
              v * scaleR μ s t <
                |(stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x)|
                +
                |(passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x)|} ≤
            ENNReal.ofReal (C * Real.exp (-(c * v ^ θ))))
    (h_dualSlopeCost_hasDerivAt_of_useful : ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ p : ℝ, |p| < μ.val (pt2 0 1) → ∃ tp : ℝ,
          (∀ t : ℝ, deriv (slopeCost μ) t = p ↔ t = tp) ∧
          (∀ t : ℝ, slopeCost μ tp - p * tp ≤ slopeCost μ t - p * t) ∧
          dualSlopeCost μ p = slopeCost μ tp - p * tp ∧
          HasDerivAt (dualSlopeCost μ) (-tp) p)
    (h_exists_abs_deriv_slopeCost_le_of_useful : ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ),
        ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, |t| ≤ T →
          |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - κ)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (C₁ c₁ θ₁ : ℝ) (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (hθ₁ : 0 < θ₁) (r : ℝ) (hr : 1 ≤ r) :
    ∃ C c θ : ℝ, 0 < C ∧ 0 < c ∧ 0 < θ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ {Ω : Type} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
        (B : Ω → ℤ → ℝ), (∀ i, Measurable fun z => B z i) → (∀ z, B z 0 = 0) →
      (∀ w : ℝ, 1 ≤ w → ∀ v : ℝ, 1 ≤ v →
        ρ {z | ∃ i : ℤ, |(i : ℝ)| ≤ w * scaleW μ ((k : ℝ) ^ 20) t ∧ v * Real.sqrt w < |B z i|} ≤
          ENNReal.ofReal (C₁ * Real.exp (-(c₁ * v ^ θ₁)))) →
      ∀ x : ℝ, |x| ≤ 2 →
      let W := scaleW μ ((k : ℝ) ^ 20) t
      let V := fun (R : ℝ) (z : Config 1 × Ω) => ⨅ i : {i : ℤ // |(i : ℝ)| ≤ R * W},
        (costField μ (k ^ 20) t z.1 i - x * ((i : ℝ) / W) + B z.2 i)
      Integrable (fun ω => |costField μ (k ^ 20) t ω 0| ^ r) P ∧
      ∫ ω, |costField μ (k ^ 20) t ω 0| ^ r ∂P ≤ C ∧
      ∀ R : ℝ, 1 ≤ R →
        Integrable (fun z => |V R z| ^ r) (P.prod ρ) ∧ ∫ z, |V R z| ^ r ∂(P.prod ρ) ≤ C ∧
        ∀ R' : ℝ, R ≤ R' →
          ∫ z, |V R' z - V R z| ^ r ∂(P.prod ρ) ≤ C * Real.exp (-(c * R ^ θ)) ∧
          (P.prod ρ) {z | V R' z < V R z} ≤ ENNReal.ofReal (C * Real.exp (-(c * R ^ θ))) :=
  costField_localize_of_useful_of_inputs_core h_tangent_secondDiff_scaleR_powers_of_useful
    h_profileE_profileK_bounds_of_useful h_profile_cost_window_of_useful
    h_profile_compact_of_useful h_dualSlopeCost_hasDerivAt_of_useful
    h_exists_abs_deriv_slopeCost_le_of_useful F hU P hP μ hμ C₁ c₁ θ₁ hC₁ hc₁ hθ₁ r hr

end FPPCurvature
