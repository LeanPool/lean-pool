/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.Ends
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.Input
import LeanPool.FPPFluctuations.Curvature.Marks.Good.Scales
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Finw08
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Sizes
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Wop
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The simultaneous option floor and layer-end events at the common polylogarithmic slack. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Enlarging both parameters enlarges the slack once the logarithm is at least one. -/
theorem typA_log_slack_le {n C C' A A' : ℝ} (hn : 1 ≤ Real.log n)
    (hC : C ≤ C') (hA : A ≤ A') (hC' : 0 ≤ C') :
    C * Real.log n ^ A ≤ C' * Real.log n ^ A' :=
  mul_le_mul hC (Real.rpow_le_rpow_of_exponent_le hn hA)
    (Real.rpow_nonneg (zero_le_one.trans hn) _) hC'

/-- The two estimates hold together at any sufficiently large common polylogarithmic slack. -/
theorem typA_option_and_ends (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) :
    ∃ Cmin Bmin : ℝ, 1 ≤ Cmin ∧ 0 < Bmin ∧
      ∀ Cpl Bpl : ℝ, Cmin ≤ Cpl → Bmin ≤ Bpl →
      ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k ≥ k₀, ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      let L := k ^ 19
      let n : ℝ := (k : ℝ) ^ 20
      let d := respShift μ k t
      let ρ := Cpl * Real.log n ^ Bpl
      (d : ℝ) ≤ n ^ 3 / 2 →
      ∃ G : Set RSample, MeasurableSet G ∧ sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * n ^ (-100 : ℝ)) ∧
        ∀ ω ∈ G, ∀ o ∈ siteSet h₀ (k ^ 20) L d pr.m,
          OptionFloor μ t L d pr o (ρ * scaleR μ L t) ω ∧
          LayerEndsAt μ t L (n ^ 4) (ρ * scaleR μ L t) (ρ * scaleW μ L t) (primaryField ω) ∧
          ∀ κ : OptionKind, κ.IsAdmissible (siteCell d o.2) →
            LayerEndsAt μ t L (n ^ 4) (ρ * scaleR μ L t) (ρ * scaleW μ L t)
              (κ.field L t d o.1 (primaryField ω) (auxField ω)) := by
  obtain ⟨Bf, _, hf⟩ := optionMin_near_levelMin F hU P hP μ hμ h₀ hh₀ hh₀'
  obtain ⟨Ce, Be, _, hBe, he⟩ := typA_layerEnds_joint F hU P hP μ hμ
  obtain ⟨Cf, hCf, kf, hf⟩ := hf 100 (by norm_num)
  obtain ⟨Cend, hCend, he⟩ := he 100 (by norm_num)
  refine ⟨max 1 Ce, max Be Bf, le_max_left .., hBe.trans_le (le_max_left ..), ?_⟩
  intro Cpl Bpl hCpl hBpl
  refine ⟨Cf + Cend, add_pos hCf hCend, 3 + kf, ?_⟩
  intro k hk t ht x hx pr hq hm₁ hm₂ hgrp hgrpW hgrpSep hprice hprice₀
  dsimp only
  intro hd
  let L := k ^ 19
  let n : ℝ := (k : ℝ) ^ 20
  let d := respShift μ k t
  let ρ := Cpl * Real.log n ^ Bpl
  have hk₁ : 1 ≤ k := by omega
  have hk₂ : 2 ≤ k := by omega
  have hk₃ : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
  have hn : 0 < n := by dsimp [n]; positivity
  have hlog : 1 ≤ Real.log n := by
    apply (Real.le_log_iff_exp_le hn).mpr
    exact (Real.exp_one_lt_d9.le).trans <| (by norm_num : (2.7182818286 : ℝ) ≤ 3) |>.trans
      (hk₃.trans (by
        dsimp [n]
        conv_lhs => rw [← pow_one (k : ℝ)]
        exact pow_le_pow_right₀ (by linarith only [hk₃]) (by decide)))
  have hL : 0 < (L : ℝ) := by dsimp [L]; positivity
  have hCpl₀ : 0 ≤ Cpl := zero_le_one.trans ((le_max_left ..).trans hCpl)
  have hfρ : Real.log n ^ Bf * scaleR μ L t ≤ ρ * scaleR μ L t := by
    apply mul_le_mul_of_nonneg_right _ (FPPLattice.Provider.scaleR_spec μ hL t).1.le
    simpa only [one_mul] using typA_log_slack_le hlog ((le_max_left ..).trans hCpl)
      ((le_max_right ..).trans hBpl) hCpl₀
  have heρ : Ce * Real.log n ^ Be ≤ ρ :=
    typA_log_slack_le hlog ((le_max_right ..).trans hCpl) ((le_max_left ..).trans hBpl) hCpl₀
  have heQ := mul_le_mul_of_nonneg_right heρ (FPPLattice.Provider.scaleR_spec μ hL t).1.le
  have heW := mul_le_mul_of_nonneg_right heρ (scaleW_pos μ hL t).le
  obtain ⟨G, hG, hGp, hF⟩ := hf k (by omega) t ht x hx pr hq hm₁ hm₂ hgrp hgrpW hgrpSep hprice
    hprice₀
  have hmlo : 1 ≤ pr.m := (repair_one_le_respLayers hk₁ _).trans hm₁
  have hmhi : pr.m ≤ 2 * k ^ 20 :=
    hm₂.le.trans (Nat.mul_le_mul_left 2 (repair_respLayers_le hk₁ (by linarith)))
  obtain ⟨H, hH, hHp, hE⟩ := he k t hk₂ ht pr.m hmlo hmhi d
  obtain ⟨hGH, hGHp⟩ := repair_measurableWitness_inter (by positivity) (by positivity) hG hH hGp hHp
  refine ⟨G ∩ H, hGH, ?_, ?_⟩
  · rw [add_mul]
    exact hGHp
  · intro ω hω o ho
    have hi := (good_site_bounds ho).1
    have hExt (κ : OptionKind) (hκ : κ.IsAdmissible (siteCell d o.2)) :=
      typA_optionKind_ext_of_site ho (by simpa only [n, Nat.cast_pow] using hd) hκ
    obtain ⟨hOrd, hMod⟩ := hE ω hω.2
    refine ⟨typA_optionFloor_of_near μ t L d pr o _ _ hfρ ω ?_,
      typA_layerEnds_mono hOrd heQ heW, ?_⟩
    · intro J κ hκ
      simpa only [L, Nat.cast_pow] using hF ω hω.1 o.1 hi J κ (hExt κ hκ)
    · exact fun κ hκ => typA_layerEnds_mono (hMod o.1 hi κ (hExt κ hκ)) heQ heW

end FPPCurvature
