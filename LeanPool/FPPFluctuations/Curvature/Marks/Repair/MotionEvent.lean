/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Predicates
public import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Translate
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Whole
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.OptionMotion
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.OptionFamily
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.OptionPricing
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.OptionScales
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Sizes
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Asymptotic
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common event for the height and middle-piece estimates in all option fields. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- The statement assumed as `h_whole_holdsWOP` in `repair_motion_event_of_inputs`. -/
private abbrev WholeHoldsWOPInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (A₀ : ℝ) (_hA₀ : 0 < A₀) (ζ : ℝ) (_hζ : 0 < ζ)
    (_hζ' : ζ < 1 / 100),
    ∃ Cp Bp : ℝ, 0 < Cp ∧ 0 < Bp ∧
      HoldsWOP P (fun q : {q : ℕ × ℝ // 2 ≤ q.1 ∧ |q.2| ≤ 5 / 4} => q.val.1 ^ 20) fun q =>
        {ω | ∀ (a b : ℤ), 0 ≤ a → a < b →
          (b * (q.val.1 ^ 19) : ℝ) ≤ 2 * respLayers ζ q.val.1 * (q.val.1 ^ 19) →
          ∀ y : ℤ, |(y : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 3 →
          ∀ s₀ : ℝ, ((q.val.1 : ℝ) ^ 19) ≤ s₀ → s₀ ≤ (b - a) * (q.val.1 ^ 19) →
          ∀ (w : ℤ) (π : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
              (cutSite ((q.val.1 ^ 19)) b w)), IsLayeredWalk ((q.val.1 ^ 19)) a b π →
            (∀ (w' : ℤ) (π' : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
                (cutSite ((q.val.1 ^ 19)) b w')), IsLayeredWalk ((q.val.1 ^ 19)) a b π' →
              reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π ≤
                reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π' +
                  Real.log ((q.val.1 : ℝ) ^ 20) ^ A₀ * scaleR μ s₀ q.val.2) →
            (∀ i j : ℕ, i ≤ j → j ≤ π.length →
              (π.getVert i).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              (π.getVert j).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              s₀ ≤ ((π.getVert j).1 - (π.getVert i).1 : ℤ) →
                |lineOffset q.val.2 0 (π.getVert j - π.getVert i)| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleW μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2 ∧
                |segmentReduced μ q.val.2 ω π i j| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleR μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2) ∧
            (s₀ = (q.val.1 ^ 19) → ∀ c : ℤ, a ≤ c → c < b → ∀ x ∈ π.support,
              c * ((q.val.1 : ℤ) ^ 19) ≤ x.1 → x.1 ≤ (c + 1) * ((q.val.1 : ℤ) ^ 19) →
              |lineOffset q.val.2 0
                (x - cutSite ((q.val.1 ^ 19)) c (walkCutHeight ((q.val.1 ^ 19)) c π))|
              ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2) ∧
            (∀ x ∈ π.support,
              |lineOffset q.val.2 ((y : ℝ) - q.val.2 * (a * (q.val.1 ^ 19))) x| ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                  scaleW μ ((b - a) * (q.val.1 ^ 19)) q.val.2)}

/-- The statement assumed as `h_continuation_eq_iInf_layeredWalk` in
`repair_motion_event_of_inputs`. -/
private abbrev ContinuationEqIInfLayeredWalkInput : Prop :=
    ∀ (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (ω : Config 1) (c : ℕ) (_hc : c ≤ pr.m) (w : ℤ),
    continuation μ t L pr ω c w =
      ⨅ (y₁ : ℤ) (π : (latticeGraph 1).Walk (cutSite L c w) (cutSite L pr.m y₁))
        (_ : IsLayeredWalk L c pr.m π),
        ((kernelCost μ t ω π : ℝ) : EReal) + ((-((pr.q - deriv (slopeCost μ) t) * y₁) : ℝ) : EReal)

/-- The statement assumed as `h_respTilt_slope_scales_of_useful` in
`repair_motion_event_of_inputs`. -/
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

/-- The statement assumed as `h_scaleU_le_rpow_of_useful` in `repair_motion_event_of_inputs`. -/
private abbrev ScaleULeRpowOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 →
      scaleR μ 1 t ≤ C ∧ ∀ s : ℝ, 1 ≤ s → scaleU μ s t ≤ C * s ^ (-γ)

/-- The statement assumed as `h_scaleR_growth` in `repair_motion_event_of_inputs`. -/
private abbrev ScaleRGrowthInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The proof of `repair_motion_event_of_inputs`, stated with names for its long hypotheses. -/
private theorem repair_motion_event_of_inputs_core (h_whole_holdsWOP : WholeHoldsWOPInput)
    (h_continuation_eq_iInf_layeredWalk : ContinuationEqIInfLayeredWalkInput)
    (h_respTilt_slope_scales_of_useful : RespTiltSlopeScalesOfUsefulInput)
    (h_scaleU_le_rpow_of_useful : ScaleULeRpowOfUsefulInput) (h_scaleR_growth : ScaleRGrowthInput)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) (U : ℝ) (hU₀ : 0 ≤ U) :
    ∃ B : ℝ, 0 < B ∧ ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k ≥ k₀, ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      ∃ G : Set RSample, MeasurableSet G ∧
        sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧
        (respShift μ k t : ℝ) ≤ ((k : ℝ) ^ 20) ^ 2 ∧ ∀ ω ∈ G,
        ∀ i : ℕ, i < pr.m → ∀ (J : Cls) (κ : OptionKind), κ.IsExtAdmissible (k ^ 20) →
        ∀ W : OptionWalk (k ^ 19) (respShift μ k t) pr.m i κ, ∀ v m : ℝ,
          optionValue μ t (k ^ 19) (respShift μ k t) pr J (primaryField ω) (auxField ω) W = (v :
          EReal) →
          levelMin μ t (k ^ 19) pr J (repairOptionField (k ^ 19) t (respShift μ k t) i κ
            (primaryField ω) (auxField ω)) = (m : EReal) →
          v ≤ m + (pr.q - deriv (slopeCost μ) t) *
            (boolShift (respShift μ k t) κ.dispCut + boolShift (respShift μ k t) κ.dispNext : ℤ) +
              Real.log ((k : ℝ) ^ 20) ^ U * scaleR μ ((k : ℝ) ^ 19) t →
          (∀ z ∈ W.pre.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.mid.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.post.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.mid.support,
            |lineOffset t 0 (z - cutSite (k ^ 19) i (W.y₁ - boolShift (respShift μ k t) κ.dispCut))|
            +
                (respShift μ k t : ℝ) ≤ Real.log ((k : ℝ) ^ 20) ^ B * scaleW μ ((k : ℝ) ^ 19) t) :=
                by
  let ζ := h₀ / 100
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hζ' : ζ < 1 / 100 := by dsimp [ζ]; linarith
  obtain ⟨Cg, Bg, hCg, hBg, hWhole⟩ :=
    repair_whole_event_of_inputs h_whole_holdsWOP F hU P hP μ hμ (U + 1) (by linarith) ζ hζ hζ'
  obtain ⟨c, T, hc, hT, kTilt, hTilt⟩ := h_respTilt_slope_scales_of_useful F hU P hP μ hμ
  obtain ⟨_, K, _, hK, hScale⟩ := h_scaleU_le_rpow_of_useful F hU P hP μ hμ
  obtain ⟨_, _, hGrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  let B₀ := Bg + 1
  let C₀ := Cg * T ^ 2 + T + 1
  obtain ⟨kb, hbudget⟩ := repair_height_budget hCg (show 0 < K ^ 2 by positivity) hBg
  obtain ⟨kl, hLog⟩ := repair_eventually_pow_nat (p := 20) (by decide)
    ((Real.tendsto_log_atTop.eventually_ge_atTop (max 1 c⁻¹)).and
      (repair_eventually_mul_log_rpow_le (A := Bg) (B := B₀) (C := C₀) (by dsimp [B₀]; linarith)))
  refine ⟨B₀, by dsimp [B₀]; positivity, fun D hD => ?_⟩
  obtain ⟨C, hC, hG⟩ := hWhole D 4 48 hD (by norm_num) (by norm_num)
  refine ⟨C, hC, max 2 (max kTilt (max kb kl)), ?_⟩
  intro k hk t ht x hx pr hq hm hm' hheights
  let n : ℕ := k ^ 20
  let L : ℕ := k ^ 19
  let d := respShift μ k t
  let ℓ := Real.log ((k : ℝ) ^ 20)
  have hk₂ : 2 ≤ k := by omega
  have hk₁ : 1 ≤ k := by omega
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
  have hL : 1 ≤ L := one_le_pow₀ hk₁
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLn : (L : ℝ) ≤ n := by
    simp only [L, n, Nat.cast_pow]
    exact pow_le_pow_right₀ hkR (by decide)
  have hn : (1 : ℝ) ≤ n := hLR.trans hLn
  have hn' : 0 < (n : ℝ) := zero_lt_one.trans_le hn
  have hlog := hLog k (by omega)
  have hℓ : 1 ≤ ℓ := (le_max_left _ _).trans hlog.1
  have hcℓ : 1 ≤ ℓ * c := (inv_le_iff_one_le_mul₀ hc).mp ((le_max_right _ _).trans hlog.1)
  have hmpos : 1 ≤ pr.m := (repair_one_le_respLayers hk₁ ζ).trans hm
  obtain ⟨tq, htq, _, hdiff, htqChart, hComp, _⟩ := hTilt k (by omega) t ht x hx
  have hq' := hq.trans htq.symm
  have htChart := ht.trans (by norm_num : (1 : ℝ) ≤ 5 / 4)
  have hWlin (r : ℝ) (hr : 1 ≤ r) (s : ℝ) (hs : |s| ≤ 5 / 4) :
      scaleW μ r s ≤ K ^ 2 * r := by
    have hh := (hGrowth s hs 1 r le_rfl hr).2.1
    rw [div_one] at hh
    exact repair_scaleW_upper_linear (zero_le_one.trans hr) (Real.sSup_nonneg fun _ hn => hn.1.le)
      (hh.trans (mul_le_mul_of_nonneg_left (hScale s hs).1 (by positivity)))
  have hUn : scaleU μ n t * (L : ℝ) ≤ scaleW μ L t :=
    repair_layer_scaleU_le (zero_lt_one.trans_le hLR) hn'
      (Real.sSup_nonneg fun _ h => h.1.le) (hGrowth t htChart (L : ℝ) (n : ℝ) hLR hLn).2.1
  have hdiff' : |tq - t| * (L : ℝ) ≤ T * scaleW μ L t := by
    have hh : |tq - t| ≤ T * scaleU μ n t := by simpa only [n, Nat.cast_pow] using hdiff
    exact (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg L)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hUn hT.le)
  have hComp' := hComp (L : ℝ) hLR (by simpa only [n, Nat.cast_pow] using hLn)
  have hWtq : scaleW μ L tq ≤ T ^ 2 * scaleW μ L t := by
    unfold scaleW
    rw [← mul_pow]
    exact pow_le_pow_left₀ (FPPLattice.Provider.scaleR_spec μ (zero_lt_one.trans_le hLR) tq).1.le
      hComp'.2 2
  have hslack : ℓ ^ U * scaleR μ L t ≤ ℓ ^ (U + 1) * scaleR μ L tq := by
    have hQ : 0 ≤ scaleR μ L t := Real.sSup_nonneg fun _ h => h.1.le
    have hh := (le_mul_of_one_le_left hQ hcℓ).trans (show (ℓ * c) * scaleR μ L t ≤
      ℓ * scaleR μ L tq from by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hComp'.1 (by
      positivity))
    rw [Real.rpow_add (zero_lt_one.trans_le hℓ), Real.rpow_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have hd : (d : ℝ) ≤ scaleW μ L t := by
    simpa only [d, L, Nat.cast_pow] using repair_respShift_le μ k t
  have hdn := (hd.trans (hWlin L hLR t htChart)).trans (mul_le_mul_of_nonneg_left hLn (sq_nonneg _))
  have hlen : (pr.m : ℝ) * L ≤ 4 * (n : ℝ) ^ (5 / 4 : ℝ) := by
    simpa only [n, L, Nat.cast_pow] using repair_duration_le hk₁ hζ.le
      (hζ'.le.trans (by norm_num : (1 / 100 : ℝ) ≤ 1 / 4)) hm'
  have hmR : (1 : ℝ) ≤ pr.m := by exact_mod_cast hmpos
  have hfull := (hWlin ((pr.m : ℝ) * L) (one_le_mul_of_one_le_of_one_le hmR hLR) tq htqChart).trans
    (mul_le_mul_of_nonneg_left hlen (sq_nonneg _))
  have hwidth := (repair_width_comparison (W := scaleW μ L t) (B := Cg)
    (a := ℓ ^ Bg) (sq_nonneg _) hT.le (Real.one_le_rpow hℓ hBg.le) hdiff' hWtq hCg.le).trans
    (mul_le_mul_of_nonneg_right hlog.2 (sq_nonneg (scaleR μ L t)))
  have hmn : pr.m ≤ 2 * n := hm'.le.trans (Nat.mul_le_mul_left _ (repair_respLayers_le hk₁ hζ'.le))
  let S := repairOptionIndices n pr.m
  have hcard : (S.card : ℝ) ≤ 48 * ((k : ℝ) ^ 20) ^ (4 : ℝ) := by
    rw [show ((k : ℝ) ^ 20) ^ (4 : ℝ) = ((k : ℝ) ^ 20) ^ (4 : ℕ) by
      simpa only [Nat.cast_ofNat] using Real.rpow_natCast ((k : ℝ) ^ 20) 4]
    simpa only [n, Nat.cast_pow] using repair_card_optionIndices (by
      exact hk₁.trans (Nat.le_self_pow (by decide) _)) hmn
  obtain ⟨G, hGmeas, hGtail, hVisits⟩ := hG k hk₂ tq htqChart S hcard
    (fun j ω => repairOptionField L t d j.1 j.2 (primaryField ω) (auxField ω))
    (fun j _ => repair_measurePreserving_optionField hP L t d j.1 j.2)
  have hdN : (d : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h₁ : 0 ≤ Cg * ℓ ^ Bg * (K ^ 2 * (4 * (n : ℝ) ^ (5 / 4 : ℝ))) := by positivity
    have h₂ : 0 ≤ K ^ 2 * (n : ℝ) ^ (5 / 4 : ℝ) := by positivity
    have h₃ : 0 ≤ (5 / 4 : ℝ) * (4 * (n : ℝ) ^ (5 / 4 : ℝ)) := by positivity
    have hh' : Cg * ℓ ^ Bg * (K ^ 2 * (4 * (n : ℝ) ^ (5 / 4 : ℝ))) +
        K ^ 2 * (n : ℝ) ^ (5 / 4 : ℝ) + (5 / 4 : ℝ) * (4 * (n : ℝ) ^ (5 / 4 : ℝ)) + K ^ 2 * n ≤
          (n : ℝ) ^ 2 := by simpa only [n, ℓ, Nat.cast_pow] using hbudget k (by omega)
    linarith only [hdn, h₁, h₂, h₃, hh']
  refine ⟨G, hGmeas, hGtail, by simpa only [d, n, Nat.cast_pow] using hdN, ?_⟩
  intro ω hω i hi J κ hκ W v m hv hm'field hnear
  have hy := repair_option_start_mem hv
  have hStart : |(W.y₀ : ℝ)| ≤ K ^ 2 * (n : ℝ) ^ (5 / 4 : ℝ) := calc
    _ ≤ (n : ℝ) ^ (h₀ / 20000) * scaleW μ n t := by
      simpa only [n, Nat.cast_pow] using hheights J W.y₀ hy
    _ ≤ (n : ℝ) ^ (h₀ / 20000) * (K ^ 2 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (hWlin n hn t htChart) (by positivity)
    _ = K ^ 2 * (n : ℝ) ^ (h₀ / 20000 + 1) := by
      rw [Real.rpow_add_one hn'.ne']
      ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (sq_nonneg _)
  let Bfull := Cg * ℓ ^ Bg * scaleW μ ((pr.m : ℝ) * L) tq
  have hBudget : Bfull + |(W.y₀ : ℝ)| + |tq| * ((pr.m : ℝ) * L) + d ≤ (n : ℝ) ^ 2 := calc
    _ ≤ Cg * ℓ ^ Bg * (K ^ 2 * (4 * (n : ℝ) ^ (5 / 4 : ℝ))) +
      K ^ 2 * (n : ℝ) ^ (5 / 4 : ℝ) + (5 / 4 : ℝ) * (4 * (n : ℝ) ^ (5 / 4 : ℝ)) + K ^ 2 * n :=
      add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hfull (by positivity)) hStart)
        (mul_le_mul htqChart hlen (by positivity) (by norm_num))) hdn
    _ ≤ _ := by simpa only [ℓ, n, Nat.cast_pow] using hbudget k (by omega)
  have hStart' : |(W.y₀ : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 := by
    have hnon : 0 ≤ Bfull := by dsimp only [Bfull, scaleW]; positivity
    have hterm : 0 ≤ |tq| * ((pr.m : ℝ) * L) := by positivity
    have hh := show |(W.y₀ : ℝ)| ≤ (n : ℝ) ^ 2 by
      linarith only [hBudget, hnon, hterm, Nat.cast_nonneg (α := ℝ) d]
    exact hh.trans (by simpa only [n, Nat.cast_pow] using pow_le_pow_right₀ hn (by decide : 2 ≤ 3))
  have hmem : (i, κ) ∈ S := repair_mem_optionIndices hi hκ
  let R := Cg * ℓ ^ Bg * scaleW μ L tq
  have hmove := repair_optionWalk_motion_of_visits (tq := tq) (R := R) (B := Bfull)
    (H := (n : ℝ) ^ 2) hL hi hκ hv hq' hm'field hnear
    (fun y => h_continuation_eq_iInf_layeredWalk μ t L pr _ 0 (Nat.zero_le _) y) ?_ hBudget
  · obtain ⟨hpre, hmid, hpost, hmot⟩ := hmove
    refine ⟨?_, ?_, ?_, fun z hz => ?_⟩
    · simpa only [n, Nat.cast_pow] using hpre
    · simpa only [n, Nat.cast_pow] using hmid
    · simpa only [n, Nat.cast_pow] using hpost
    · have h := (add_le_add (hmot z hz) hd).trans hwidth
      simpa only [L, d, ℓ, Nat.cast_pow] using h
  · intro w π hπ hp
    have hbound : (pr.m : ℤ) ≤ 2 * (respLayers ζ k : ℤ) := by exact_mod_cast hm'.le
    have hh := hVisits ω hω (i, κ) hmem 0 pr.m le_rfl (by omega) hbound W.y₀ hStart' w π hπ
      (fun v ρ hρ => (hp v ρ hρ).trans (add_le_add_right
        (by simpa only [ℓ, L, Nat.cast_pow] using hslack) _))
    refine ⟨fun z hz h₁ h₂ => ?_, fun z hz => ?_⟩
    · simpa only [R, ℓ, L, Nat.cast_pow] using hh.1 i (Int.natCast_nonneg _) (by omega) z hz h₁ h₂
    · simpa only [Bfull, ℓ, L, Nat.cast_pow, Int.cast_natCast, Int.cast_zero, zero_mul, mul_zero,
        sub_zero] using hh.2 z hz

/-- On one event, every option with a given tolerance above its translated minimum has
bounded heights and controlled transverse motion in the middle layer. -/
theorem repair_motion_event_of_inputs
    (h_whole_holdsWOP : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (A₀ : ℝ) (_hA₀ : 0 < A₀) (ζ : ℝ) (_hζ : 0 < ζ)
    (_hζ' : ζ < 1 / 100),
    ∃ Cp Bp : ℝ, 0 < Cp ∧ 0 < Bp ∧
      HoldsWOP P (fun q : {q : ℕ × ℝ // 2 ≤ q.1 ∧ |q.2| ≤ 5 / 4} => q.val.1 ^ 20) fun q =>
        {ω | ∀ (a b : ℤ), 0 ≤ a → a < b →
          (b * (q.val.1 ^ 19) : ℝ) ≤ 2 * respLayers ζ q.val.1 * (q.val.1 ^ 19) →
          ∀ y : ℤ, |(y : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 3 →
          ∀ s₀ : ℝ, ((q.val.1 : ℝ) ^ 19) ≤ s₀ → s₀ ≤ (b - a) * (q.val.1 ^ 19) →
          ∀ (w : ℤ) (π : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
              (cutSite ((q.val.1 ^ 19)) b w)), IsLayeredWalk ((q.val.1 ^ 19)) a b π →
            (∀ (w' : ℤ) (π' : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
                (cutSite ((q.val.1 ^ 19)) b w')), IsLayeredWalk ((q.val.1 ^ 19)) a b π' →
              reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π ≤
                reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π' +
                  Real.log ((q.val.1 : ℝ) ^ 20) ^ A₀ * scaleR μ s₀ q.val.2) →
            (∀ i j : ℕ, i ≤ j → j ≤ π.length →
              (π.getVert i).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              (π.getVert j).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              s₀ ≤ ((π.getVert j).1 - (π.getVert i).1 : ℤ) →
                |lineOffset q.val.2 0 (π.getVert j - π.getVert i)| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleW μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2 ∧
                |segmentReduced μ q.val.2 ω π i j| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleR μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2) ∧
            (s₀ = (q.val.1 ^ 19) → ∀ c : ℤ, a ≤ c → c < b → ∀ x ∈ π.support,
              c * ((q.val.1 : ℤ) ^ 19) ≤ x.1 → x.1 ≤ (c + 1) * ((q.val.1 : ℤ) ^ 19) →
              |lineOffset q.val.2 0
                (x - cutSite ((q.val.1 ^ 19)) c (walkCutHeight ((q.val.1 ^ 19)) c π))|
              ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2) ∧
            (∀ x ∈ π.support,
              |lineOffset q.val.2 ((y : ℝ) - q.val.2 * (a * (q.val.1 ^ 19))) x| ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                  scaleW μ ((b - a) * (q.val.1 ^ 19)) q.val.2)})
    (h_continuation_eq_iInf_layeredWalk : ∀ (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (ω : Config 1) (c : ℕ) (_hc : c ≤ pr.m) (w : ℤ),
    continuation μ t L pr ω c w =
      ⨅ (y₁ : ℤ) (π : (latticeGraph 1).Walk (cutSite L c w) (cutSite L pr.m y₁))
        (_ : IsLayeredWalk L c pr.m π),
        ((kernelCost μ t ω π : ℝ) : EReal) + ((-((pr.q - deriv (slopeCost μ) t) * y₁) : ℝ) : EReal))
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
    (h_scaleU_le_rpow_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 →
      scaleR μ 1 t ≤ C ∧ ∀ s : ℝ, 1 ≤ s → scaleU μ s t ≤ C * s ^ (-γ))
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (h₀ : ℝ) (hh₀ : 0 < h₀)
    (hh₀' : h₀ < 1 / 10000) (U : ℝ) (hU₀ : 0 ≤ U) :
    ∃ B : ℝ, 0 < B ∧ ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k ≥ k₀, ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      ∃ G : Set RSample, MeasurableSet G ∧
        sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧
        (respShift μ k t : ℝ) ≤ ((k : ℝ) ^ 20) ^ 2 ∧ ∀ ω ∈ G,
        ∀ i : ℕ, i < pr.m → ∀ (J : Cls) (κ : OptionKind), κ.IsExtAdmissible (k ^ 20) →
        ∀ W : OptionWalk (k ^ 19) (respShift μ k t) pr.m i κ, ∀ v m : ℝ,
          optionValue μ t (k ^ 19) (respShift μ k t) pr J (primaryField ω) (auxField ω) W = (v :
          EReal) →
          levelMin μ t (k ^ 19) pr J (repairOptionField (k ^ 19) t (respShift μ k t) i κ
            (primaryField ω) (auxField ω)) = (m : EReal) →
          v ≤ m + (pr.q - deriv (slopeCost μ) t) *
            (boolShift (respShift μ k t) κ.dispCut + boolShift (respShift μ k t) κ.dispNext : ℤ) +
              Real.log ((k : ℝ) ^ 20) ^ U * scaleR μ ((k : ℝ) ^ 19) t →
          (∀ z ∈ W.pre.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.mid.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.post.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.mid.support,
            |lineOffset t 0 (z - cutSite (k ^ 19) i (W.y₁ - boolShift (respShift μ k t) κ.dispCut))|
            +
                (respShift μ k t : ℝ) ≤ Real.log ((k : ℝ) ^ 20) ^ B * scaleW μ ((k : ℝ) ^ 19) t) :=
  repair_motion_event_of_inputs_core h_whole_holdsWOP h_continuation_eq_iInf_layeredWalk
    h_respTilt_slope_scales_of_useful h_scaleU_le_rpow_of_useful h_scaleR_growth F hU P hP μ hμ h₀
    hh₀ hh₀' U hU₀

end FPPCurvature
