/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Tails
import LeanPool.FPPFluctuations.Curvature.Profile.Rough.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Rough.Crossings
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Curvature.Lower.Angle.Finw08
import LeanPool.FPPFluctuations.Lattice.PowPinMonge
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! Uniform Hölder estimates for the ordinary exit profile on a grid. -/

public section

open MeasureTheory ProbabilityTheory Set Filter CurvatureVariance CurvatureVariance.Infra.FPP
  FPPLattice
open scoped NNReal ENNReal

namespace FPPCurvature

theorem bm_integrable_costField (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (n : ℕ) (hn : 2 ≤ n) (t : ℝ) (i : ℤ) :
    Integrable (fun ω => costField μ n t ω i) P := by
  obtain ⟨a, ha, hmoment⟩ := hU.exp_moment
  have hi := pow_integrable_stripTime_toReal F (integrable_coe_of_exp ha hmoment) P hP hn
    0 (round ((n : ℝ) * t) + i)
  unfold costField
  exact ((hi.sub (integrable_const _)).sub (integrable_const _)).div_const _

theorem bm_measurable_profileProcess (μ : PtNorm 1) (k m : ℕ) (t x : ℝ)
    (hm : 1 ≤ m * k ^ 19) (i : ℤ) :
    Measurable (fun ω => profileProcess μ k m t x ω i) := by
  unfold profileProcess
  simp_rw [corLinearExit_eq_regFlat_add μ t _ (m * k ^ 19) hm]
  exact (((regFlat_measurable μ t _ 0 _ i).add_const _).ereal_toReal.sub
    ((regFlat_measurable μ t _ 0 _ 0).add_const _).ereal_toReal).div_const _

theorem bm_exit_holder_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c A θ : ℝ, 0 < c ∧ 0 < A ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 2 ≤ N →
      ∀ a w : ℝ, 0 < w → ∀ v : ℝ, 1 ≤ v →
      P {ω | ∃ i j : ℤ, (i : ℝ) ∈ Icc a (a + w) ∧ (j : ℝ) ∈ Icc a (a + w) ∧
        v * w ^ (1 / 4 : ℝ) * |(i : ℝ) - j| ^ (1 / 4 : ℝ) <
        |(corLinearExit 0 N (deriv (slopeCost μ) t) i ω).toReal -
          (corLinearExit 0 N (deriv (slopeCost μ) t) j ω).toReal|}
        ≤ ENNReal.ofReal (A * Real.exp (-(c * v ^ θ))) := by
  obtain ⟨c, A, θ, hc, hA, hθ, hh⟩ :=
    profile_holder_of_useful F hU P hP μ hμ (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨κ, hκ, hgap⟩ := exists_abs_deriv_slopeCost_le_of_useful F hU P hP μ hμ (5 / 4)
  refine ⟨c, A, θ, hc, hA, hθ, fun t ht N hN a w hw v hv => ?_⟩
  let p := deriv (slopeCost μ) t
  have he (i : ℤ) : ∀ᵐ ω ∂P,
      (corLinearExit 0 N p i ω).toReal = (regFlat μ t p 0 N i ω).toReal +
        N * (slopeCost μ t - p * t) := by
    filter_upwards [rough_regFlat_ae_attained F hU P hP μ hμ t p κ hκ (hgap t ht) N hN i]
      with ω ⟨hb, ha, _⟩
    rw [corLinearExit_eq_regFlat_add μ t p N (by omega),
      EReal.toReal_add ha.ne hb.ne' (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_coe]
  refine (measure_mono_ae ?_).trans (hh t ht N (by omega) a w hw v hv).2
  filter_upwards [ae_all_iff.mpr he] with ω hω hbad
  obtain ⟨i, j, hi, hj, h⟩ := hbad
  change _ < |(corLinearExit 0 N p i ω).toReal - (corLinearExit 0 N p j ω).toReal| at h
  have hne : (i : ℝ) ≠ j := by
    intro heq
    have hij : i = j := by exact_mod_cast heq
    subst j
    rw [sub_self, abs_zero, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), mul_zero] at h
    simp only [sub_self, abs_zero, lt_self_iff_false] at h
  refine ⟨(i : ℝ), hi, (j : ℝ), hj, hne, ?_⟩
  rw [linInterp_intCast, linInterp_intCast,
    show (1 : ℝ) / 2 - 1 / 4 = 1 / 4 by norm_num]
  simpa only [hω i, hω j, add_sub_add_right_eq_sub] using h

/-- An integrable upper bound for increments of a finite collection of pairs, provided
the increments of all pairs in their common window satisfy the Hölder tail. -/
theorem bm_profile_rounding_moment {c A θ : ℝ} (hc : 0 < c) (hA : 0 < A) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → ℤ → ℝ)
      (_hB : ∀ i, Measurable fun ω => B ω i) (I : Type) [Finite I] [Nonempty I]
      (u y : I → ℤ) {a w d : ℝ} (_hw : 0 < w) (_hd : 0 < d)
      (_hu : ∀ i, (u i : ℝ) ∈ Icc a (a + w)) (_hy : ∀ i, (y i : ℝ) ∈ Icc a (a + w))
      (_huy : ∀ i, |(u i : ℝ) - y i| ≤ d),
      (∀ v : ℝ, 1 ≤ v →
        P {ω | ∃ i j : ℤ, (i : ℝ) ∈ Icc a (a + w) ∧ (j : ℝ) ∈ Icc a (a + w) ∧
          v * w ^ (1 / 4 : ℝ) * |(i : ℝ) - j| ^ (1 / 4 : ℝ) < |B ω i - B ω j|} ≤
          ENNReal.ofReal (A * Real.exp (-(c * v ^ θ)))) →
      ∃ D : Ω → ℝ, Integrable D P ∧ (∀ ω i, |B ω (u i) - B ω (y i)| ≤ D ω) ∧
        ∫ ω, D ω ∂P ≤ C * w ^ (1 / 4 : ℝ) * d ^ (1 / 4 : ℝ) := by
  classical
  obtain ⟨M, hM, hmom⟩ := loc_moment_of_tail hc hθ zero_lt_one
  let A' := max A (Real.exp c)
  have hA' : 0 ≤ A' := le_max_of_le_left hA.le
  refine ⟨A' * M + 1, by positivity, ?_⟩
  intro Ω _ P _ B hB I _ _ u y a w d hw hd hu hy huy htail
  let L := w ^ (1 / 4 : ℝ) * d ^ (1 / 4 : ℝ)
  have hL : 0 < L := by dsimp [L]; positivity
  let g (ω : Ω) := ⨆ i : I, |B ω (u i) - B ω (y i)|
  have hg (ω : Ω) (i : I) : |B ω (u i) - B ω (y i)| ≤ g ω :=
    le_ciSup (Finite.bddAbove_range (fun j => |B ω (u j) - B ω (y j)|)) i
  have hg₀ (ω : Ω) : 0 ≤ g ω := (abs_nonneg _).trans (hg ω (Classical.arbitrary I))
  have hgM : Measurable g := Measurable.iSup fun i => continuous_abs.measurable.comp ((hB (u i)).sub
  (hB (y i)))
  let f (ω : Ω) := g ω / L
  have hf₀ (ω : Ω) : 0 ≤ f ω := div_nonneg (hg₀ ω) hL.le
  have htail' (v : ℝ) (hv : 0 ≤ v) :
      P {ω | v < |f ω|} ≤ ENNReal.ofReal (A' * Real.exp (-(c * v ^ θ))) := by
    by_cases h : 1 ≤ v
    · refine (measure_mono ?_).trans ((htail v h).trans (ENNReal.ofReal_le_ofReal ?_))
      · intro ω hω
        change v < |f ω| at hω
        rw [abs_of_nonneg (hf₀ ω), show f ω = g ω / L by rfl, lt_div_iff₀ hL] at hω
        have hω' : v * L < ⨆ i : I, |B ω (u i) - B ω (y i)| := hω
        obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup hω'
        refine ⟨u i, y i, hu i, hy i, lt_of_le_of_lt ?_ hi⟩
        rw [show v * L = v * w ^ (1 / 4 : ℝ) * d ^ (1 / 4 : ℝ) by dsimp [L]; ring]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (huy i) (by norm_num))
          (by positivity)
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
    · calc
        _ ≤ P univ := measure_mono (subset_univ _)
        _ = ENNReal.ofReal 1 := by rw [measure_univ, ENNReal.ofReal_one]
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          calc
            1 ≤ Real.exp c * Real.exp (-(c * v ^ θ)) := by
              rw [← Real.exp_add, ← Real.exp_zero]
              apply Real.exp_le_exp.mpr
              have hh := Real.rpow_le_one hv (le_of_not_ge h) hθ.le
              nlinarith only [mul_le_mul_of_nonneg_left hh hc.le]
            _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
  obtain ⟨hi, hI⟩ := hmom P f (hgM.div_const _) A' hA' htail'
  have he (ω : Ω) : |f ω| ^ (1 : ℝ) = f ω := by rw [Real.rpow_one, abs_of_nonneg (hf₀ ω)]
  simp only [he] at hi hI
  refine ⟨g, ?_, hg, ?_⟩
  · have hh := hi.const_mul L
    convert hh using 1
    funext ω
    dsimp [f]
    field_simp
  · have hh : (∫ ω, g ω ∂P) = L * ∫ ω, f ω ∂P := by
      rw [← integral_const_mul]
      apply integral_congr_ae (ae_of_all _ fun ω => ?_)
      dsimp [f]
      field_simp
    rw [hh]
    have hb := mul_le_mul_of_nonneg_left (hI.trans (le_add_of_nonneg_right zero_le_one)) hL.le
    simpa only [L, mul_assoc, mul_comm, mul_left_comm] using hb

end FPPCurvature
