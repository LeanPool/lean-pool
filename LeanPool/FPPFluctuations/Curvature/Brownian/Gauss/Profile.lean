/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Brownian.Join.Finw08
import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Tails
import LeanPool.FPPFluctuations.Curvature.Profile.Rough.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Rough.Crossings
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Curvature.Lower.Angle.Finw08

/-! Uniform moment bounds for collapsing the remaining span of sites (pl:3134–3136). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal

/-- The Hölder estimate, integrated over the maximum increment from a common site. -/
theorem gauss_exit_span_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 2 ≤ N →
      ∀ a : ℤ, ∀ w : ℝ, 0 < w → ∀ {j : ℕ} [NeZero j], ∀ z : Fin j → ℤ,
      (∀ i, (z i : ℝ) ∈ Icc (a : ℝ) ((a : ℝ) + w)) →
      let G (ω : Config 1) (y : ℤ) := (corLinearExit 0 N (deriv (slopeCost μ) t) y ω).toReal
      ∃ D : Config 1 → ℝ, Integrable D P ∧ (∀ ω i, |G ω (z i) - G ω a| ≤ D ω) ∧
        ∫ ω, D ω ∂P ≤ B * Real.sqrt w := by
  obtain ⟨c, C, θ, hc, hC, hθ, hhold⟩ :=
    profile_holder_of_useful F hU P hP μ hμ (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨κ, hκ, hgap⟩ := exists_abs_deriv_slopeCost_le_of_useful F hU P hP μ hμ (5 / 4)
  obtain ⟨M, hM, hmom⟩ := loc_moment_of_tail hc hθ zero_lt_one
  let A := max C (Real.exp c)
  have hA : 0 < A := hC.trans_le (le_max_left _ _)
  refine ⟨A * M + 1, by positivity, ?_⟩
  intro t ht N hN a w hw j _ z hz
  dsimp only
  let q := deriv (slopeCost μ) t
  let G (ω : Config 1) (y : ℤ) := (corLinearExit 0 N q y ω).toReal
  let D (ω : Config 1) := ⨆ i : Fin j, |G ω (z i) - G ω a|
  have hD (ω : Config 1) (i : Fin j) : |G ω (z i) - G ω a| ≤ D ω :=
    le_ciSup (Finite.bddAbove_range (fun l : Fin j => |G ω (z l) - G ω a|)) i
  have hD₀ (ω : Config 1) : 0 ≤ D ω := (abs_nonneg _).trans (hD ω (Classical.arbitrary (Fin j)))
  have hG (y : ℤ) : Measurable (G · y) := by
    simp only [G, corLinearExit_eq_regFlat_add μ t q N (by omega)]
    exact ((regFlat_measurable μ t q 0 N y).add_const _).ereal_toReal
  have he (y : ℤ) : ∀ᵐ ω ∂P, G ω y = (regFlat μ t q 0 N y ω).toReal +
      N * (slopeCost μ t - q * t) := by
    filter_upwards [rough_regFlat_ae_attained F hU P hP μ hμ t q κ hκ (hgap t ht) N hN y]
      with ω ⟨hb, ha, _⟩
    dsimp only [G]
    rw [corLinearExit_eq_regFlat_add μ t q N (by omega),
      EReal.toReal_add ha.ne hb.ne' (EReal.coe_ne_top _) (EReal.coe_ne_bot _), EReal.toReal_coe]
  let L := Real.sqrt w
  have hL : 0 < L := Real.sqrt_pos_of_pos hw
  let Z (ω : Config 1) := D ω / L
  have hZ (ω : Config 1) : 0 ≤ Z ω := div_nonneg (hD₀ ω) hL.le
  have hZM : Measurable Z :=
    (Measurable.iSup fun i => continuous_abs.measurable.comp ((hG (z i)).sub (hG a))).div_const _
  have htail (v : ℝ) (hv : 0 ≤ v) :
      P {ω | v < |Z ω|} ≤ ENNReal.ofReal (A * Real.exp (-(c * v ^ θ))) := by
    by_cases h : 1 ≤ v
    · refine (measure_mono_ae ?_).trans ((hhold t ht N (by omega) a w hw v h).2.trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))))
      filter_upwards [ae_all_iff.mpr he] with ω hω hbad
      change v < |Z ω| at hbad
      rw [abs_of_nonneg (hZ ω), show Z ω = D ω / L by rfl, lt_div_iff₀ hL] at hbad
      have hh : ∃ i : Fin j, v * L < |G ω (z i) - G ω a| := by
        by_contra hn
        push Not at hn
        exact (not_lt_of_ge (ciSup_le hn)) hbad
      obtain ⟨i, hi⟩ := hh
      have hdist : |(z i : ℝ) - a| ≤ w := by
        rw [abs_of_nonneg (sub_nonneg.mpr (hz i).1)]
        exact sub_le_iff_le_add.mpr (by linarith only [(hz i).2])
      have hne : (z i : ℝ) ≠ a := by
        intro hh
        have hcast : z i = a := by exact_mod_cast hh
        rw [hcast, sub_self, abs_zero] at hi
        exact (not_lt_of_ge (mul_nonneg hv hL.le)) hi
      refine ⟨(z i : ℝ), hz i, (a : ℝ), ⟨le_rfl, le_add_of_nonneg_right hw.le⟩, hne, ?_⟩
      rw [linInterp_intCast, linInterp_intCast, show (1 : ℝ) / 2 - 1 / 4 = 1 / 4 by norm_num]
      have hp : v * w ^ (1 / 4 : ℝ) * |(z i : ℝ) - a| ^ (1 / 4 : ℝ) ≤ v * L := by
        calc
          _ ≤ v * w ^ (1 / 4 : ℝ) * w ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hdist (by norm_num))
              (by positivity)
          _ = v * L := by
            rw [mul_assoc, ← Real.rpow_add hw, show (1 / 4 + 1 / 4 : ℝ) = 1 / 2 by norm_num,
              ← Real.sqrt_eq_rpow]
      rw [hω (z i), hω a, add_sub_add_right_eq_sub] at hi
      exact hp.trans_lt hi
    · calc
        P {ω | v < |Z ω|} ≤ P univ := measure_mono (subset_univ _)
        _ = ENNReal.ofReal 1 := by rw [measure_univ, ENNReal.ofReal_one]
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          calc
            1 ≤ Real.exp (c + -(c * v ^ θ)) := by
              have hp := Real.rpow_le_one hv (le_of_not_ge h) hθ.le
              exact Real.one_le_exp (by nlinarith only [hc, hp])
            _ = Real.exp c * Real.exp (-(c * v ^ θ)) := Real.exp_add _ _
            _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  obtain ⟨hI, hb⟩ := hmom P Z hZM A hA.le htail
  simp only [Real.rpow_one, abs_of_nonneg (hZ _)] at hI hb
  have hscale : (fun ω => L * Z ω) = D := by
    funext ω
    dsimp [Z]
    field_simp
  refine ⟨D, hscale ▸ hI.const_mul L, hD, ?_⟩
  rw [← hscale, integral_const_mul]
  calc
    _ ≤ L * (A * M) := mul_le_mul_of_nonneg_left hb hL.le
    _ ≤ (A * M + 1) * L := by nlinarith only [hL]

/-- On a polynomial window, the join estimate gives one integrable bound for all sitewise errors. -/
theorem gauss_join_bound_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (ζ : ℝ) (hζ : 0 < ζ) (hζ' : ζ < 1 / 100) :
    ∃ B : ℝ, 0 < B ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      let U (ω : Config 1) (y : ℤ) := (layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal
      let V (ω : Config 1) (y : ℤ) :=
        (corLinearExit 0 ((m * k ^ 19 : ℕ) : ℤ) (respTilt μ k t x) y ω).toReal
      ∃ J : Config 1 → ℝ, Integrable J P ∧
        (∀ y : ℤ, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (2 : ℝ) → ∀ ω, |U ω y - V ω y| ≤ J ω) ∧
        ∫ ω, J ω ∂P ≤ B * ((k : ℝ) ^ 20) ^ (1 / 12 : ℝ) := by
  obtain ⟨B, hB, k₀, h⟩ := layeredProfile_sub_linearExit_of_useful F hU P hP μ hμ ζ hζ hζ'
    2 1 (by norm_num) le_rfl
  refine ⟨B, hB, k₀, fun k hk t ht m hm hm' x hx => ?_⟩
  dsimp only
  let n := (k : ℝ) ^ 20
  let Y : ℤ := ⌊n ^ (2 : ℝ)⌋
  let g (ω : Config 1) (y : ℤ) :=
    |(layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal -
      (corLinearExit 0 ((m * k ^ 19 : ℕ) : ℤ) (respTilt μ k t x) y ω).toReal|
  let J (ω : Config 1) := ⨆ y : ↥(Finset.Icc (-Y) Y), g ω y
  have hj : Integrable J P ∧ ∫ ω, J ω ∂P ≤ B * n ^ (1 / 12 : ℝ) := by
    simpa only [Real.rpow_one, n, J, Y, g] using h k hk t ht m hm hm' x hx
  refine ⟨J, hj.1, ?_, hj.2⟩
  intro y hy ω
  have hy₀ : |y| ≤ Y := Int.le_floor.mpr (by simpa only [Int.cast_abs, n] using hy)
  exact le_ciSup (Finite.bddAbove_range (fun a : ↥(Finset.Icc (-Y) Y) => g ω a))
    ⟨y, Finset.mem_Icc.mpr (abs_le.mp hy₀)⟩

end FPPCurvature
