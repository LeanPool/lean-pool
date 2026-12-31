/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Match.Coupling
import LeanPool.FPPFluctuations.Curvature.Brownian.Match.Mean
import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Tails
import LeanPool.FPPFluctuations.Curvature.Contact.Basic.Classical
import LeanPool.FPPFluctuations.Curvature.Lower.Angle.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Radius
import LeanPool.FPPFluctuations.Curvature.Profile.Root.Geometry
import LeanPool.FPPFluctuations.Curvature.Profile.Rough.Crossings
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.MeasureTheory.Order.Lattice

/-! Second moments for the exceptional part of the one-column comparison. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal

namespace FPPCurvature

private theorem match_sq_moment_of_abs_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf : Measurable f)
    {D L M : ℝ}
    (hi : Integrable (fun ω => g ω ^ 2) P) (hM : ∫ ω, g ω ^ 2 ∂P ≤ M)
    (hfg : ∀ᵐ ω ∂P, |f ω| ≤ L * (D + |g ω|)) :
    Integrable (fun ω => f ω ^ 2) P ∧ ∫ ω, f ω ^ 2 ∂P ≤ 2 * (D ^ 2 + M) * L ^ 2 := by
  let G (ω : Ω) := (2 * L ^ 2) * (D ^ 2 + g ω ^ 2)
  have hGi : Integrable G P := ((integrable_const _).add hi).const_mul _
  have hle : ∀ᵐ ω ∂P, f ω ^ 2 ≤ G ω := by
    filter_upwards [hfg] with ω hw
    have hh := pow_le_pow_left₀ (abs_nonneg _) hw 2
    rw [sq_abs, mul_pow] at hh
    have hsq : (D + |g ω|)^2 ≤ 2 * (D ^ 2 + g ω ^ 2) := by
      have hh := sq_nonneg (D - |g ω|)
      rw [sub_sq, sq_abs] at hh
      rw [add_sq, sq_abs]
      linarith only [hh]
    refine hh.trans ((mul_le_mul_of_nonneg_left hsq (sq_nonneg L)).trans_eq ?_)
    dsimp only [G]
    ring
  have hfi : Integrable (fun ω => f ω ^ 2) P := hGi.mono'
    (hf.pow_const 2).aestronglyMeasurable (hle.mono fun _ hw => by
      rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨hfi, (integral_mono_ae hfi hGi hle).trans ?_⟩
  simp only [G, integral_const_mul, integral_add (integrable_const (D ^ 2)) hi,
    integral_const, probReal_univ, one_smul]
  calc
    _ ≤ (2 * L ^ 2) * (D ^ 2 + M) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hM _) (by positivity)
    _ = _ := by ring

private theorem match_center_strip_sq_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      let f := fun ω => (stripTime 0 n ω (vtx 0 0) (vtx n 0)).toReal
      Integrable (fun ω => f ω ^ 2) P ∧ ∫ ω, f ω ^ 2 ∂P ≤ C * (n : ℝ)^2 := by
  obtain ⟨U, u, hUpos, hu, htrail⟩ := measure_walkCost_gt_le_of_useful F hU
  obtain ⟨M, hM, hmom⟩ := loc_moment_of_tail hu zero_lt_one (by norm_num : (0 : ℝ) < 2)
  refine ⟨2 * ((2 * U)^2 + U * M), by positivity, fun n hn => ?_⟩
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnz : (0 : ℤ) + 2 ≤ (n : ℤ) := by exact_mod_cast hn
  obtain ⟨π, hπ, hpath, hlen⟩ := exists_isStripWalk_isPath_length_le hnz
    (show InStrip 0 n (vtx 0 0) from ⟨le_rfl, Int.natCast_nonneg _⟩)
    (show InStrip 0 n (vtx n 0) from ⟨Int.natCast_nonneg _, le_rfl⟩)
  have hπlen : (π.length : ℝ) ≤ 2 * n := by
    have he : l1Norm (vtx n 0 - vtx 0 0) = n := by
      simp only [l1Norm, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Fin.sum_univ_one, vtx,
        sub_zero, Int.natAbs_natCast, Int.natAbs_zero, add_zero]
    rw [he] at hlen
    exact_mod_cast (show π.length ≤ 2 * n by omega)
  let g (ω : Config 1) := max 0 ((walkCost ω π : ℝ) / n - 2 * U)
  have hgm : Measurable g :=
    measurable_const.max (((measurable_walkCost_real π).div_const _).sub_const _)
  have hg (ω : Config 1) : 0 ≤ g ω := le_max_left _ _
  have htail (v : ℝ) (hv : 0 ≤ v) :
      P {ω | v < |g ω|} ≤ ENNReal.ofReal (U * Real.exp (-(u * v ^ (1 : ℝ)))) := by
    refine (measure_mono (t := {ω | U * π.length + (v * n) < (walkCost ω π : ℝ)}) ?_).trans ?_
    · intro ω hw
      change v < |g ω| at hw
      rw [abs_of_nonneg (hg ω)] at hw
      change v < max 0 ((walkCost ω π : ℝ) / n - 2 * U) at hw
      rw [lt_max_iff] at hw
      have hh := (lt_div_iff₀ (by positivity : 0 < (n : ℝ))).mp
        (lt_sub_iff_add_lt.mp (hw.resolve_left (not_lt_of_ge hv)))
      exact lt_of_le_of_lt (by nlinarith only [mul_le_mul_of_nonneg_left hπlen hUpos.le]) hh
    · refine (htrail P hP π hpath.isTrail (v * n) (by positivity)).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hUpos.le))
      rw [Real.rpow_one]
      have h := mul_le_mul_of_nonneg_left (show 1 ≤ (n : ℝ) by linarith only [hnR]) hv
      nlinarith only [mul_le_mul_of_nonneg_left h hu.le,
        mul_nonneg hu.le (Nat.cast_nonneg (α := ℝ) π.length)]
  obtain ⟨hgi, hgb⟩ := hmom P g hgm U hUpos.le htail
  simp only [Real.rpow_two, sq_abs] at hgi hgb
  refine match_sq_moment_of_abs_le P (measurable_stripTime 0 n _ _).ennreal_toReal
    (D := 2 * U) (L := n) hgi hgb (ae_of_all _ fun ω => ?_)
  rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg (hg ω)]
  have hs := ENNReal.toReal_mono ENNReal.coe_ne_top (stripTime_le_walkCost 0 n ω π hπ)
  rw [ENNReal.coe_toReal] at hs
  have hh : (walkCost ω π : ℝ) / n ≤ 2 * U + g ω := by
    have hl := le_max_right 0 ((walkCost ω π : ℝ) / n - 2 * U)
    linarith only [show (walkCost ω π : ℝ) / n - 2 * U ≤ g ω from hl]
  rw [mul_comm (n : ℝ)]
  exact hs.trans ((div_le_iff₀ (by positivity : 0 < (n : ℝ))).mp hh)

private theorem match_exit_sq_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 2 ≤ s → ∀ t : ℝ, |t| ≤ 5 / 4 →
      let q := deriv (slopeCost μ) t
      Integrable (fun ω => (corLinearExit 0 s q 0 ω).toReal ^ 2) P ∧
        ∫ ω, (corLinearExit 0 s q 0 ω).toReal ^ 2 ∂P ≤ C * (s : ℝ)^2 := by
  obtain ⟨C, hC, hmom⟩ := match_regFlat_moments_of_useful F hU P hP μ hμ 2 (by norm_num)
  obtain ⟨D, hD, hscale⟩ := profileCost_scaleR_one_upper μ
  obtain ⟨κ, hκ, htilt⟩ := exists_abs_deriv_slopeCost_le_of_useful F hU P hP μ hμ (5 / 4)
  let V := |slopeCost μ 0| + (5 / 2) * μ.val (pt2 0 1)
  refine ⟨2 * (V ^ 2 + C * D ^ 2), by positivity, fun s hs t ht => ?_⟩
  let q := deriv (slopeCost μ) t
  let g (ω : Config 1) := (regFlat μ t q 0 s 0 ω).toReal
  let R := (s : ℝ)
  have hR : 0 < R := by change 0 < (s : ℝ); exact_mod_cast (show 0 < s by omega)
  have hR₁ : 1 ≤ R := by change 1 ≤ (s : ℝ); exact_mod_cast (show 1 ≤ s by omega)
  have hQ : 0 ≤ scaleR μ R t := (FPPLattice.Provider.scaleR_spec μ hR t).1.le
  have hu : scaleR μ R t ≤ D * R := by
    have hh := scaleR_le_sqrt_mul μ zero_lt_one hR₁ t
    rw [div_one] at hh
    refine hh.trans ((mul_le_mul_of_nonneg_left (hscale t ht) (Real.sqrt_nonneg R)).trans ?_)
    rw [mul_comm (Real.sqrt R)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr hR₁)) hD.le
  have hg := hmom t ht s (by omega)
  change Integrable (fun ω => |g ω| ^ (2 : ℝ)) P ∧ _ at hg
  simp only [Real.rpow_two, sq_abs] at hg
  have he : (fun ω => (g ω / R)^2) = fun ω => (R^2)⁻¹ * g ω ^ 2 := by
    funext ω
    rw [div_pow, div_eq_inv_mul]
  have hi : Integrable (fun ω => (g ω / R)^2) P := by rw [he]; exact hg.1.const_mul _
  have hI : ∫ ω, (g ω / R)^2 ∂P ≤ C * D ^ 2 := by
    rw [he, integral_const_mul, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    exact hg.2.trans (by
      have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQ hu 2) hC.le
      rw [mul_pow, ← mul_assoc] at he
      exact he)
  refine match_sq_moment_of_abs_le P (match_measurable_exit s q 0) (D := V) hi hI ?_
  filter_upwards [rough_regFlat_ae_attained F hU P hP μ hμ t q κ hκ (htilt t ht) s hs 0]
    with ω ⟨hbot, htop, _⟩
  rw [corLinearExit_eq_regFlat_add μ t q s (by omega),
    EReal.toReal_add htop.ne hbot.ne' (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
    EReal.toReal_coe]
  have hc' := profileRoot_abs_unit_charge_le μ t ht
  have hc : |slopeCost μ t - q * t| ≤ V := by
    change |slopeCost μ t * (↑((1 : ℤ) - 0) : ℝ) +
      q * ((↑((0 : ℤ) - 0) : ℝ) - t * ↑((1 : ℤ) - 0))| ≤ V at hc'
    simpa only [sub_zero, Int.cast_one, Int.cast_zero, mul_one, zero_sub, mul_neg,
      ← sub_eq_add_neg] using hc'
  rw [abs_div, abs_of_pos hR, mul_add, mul_div_cancel₀ _ hR.ne']
  change |g ω + R * (slopeCost μ t - q * t)| ≤ _
  exact (abs_add_le ..).trans (by
    rw [abs_mul, abs_of_pos hR]
    linarith only [mul_le_mul_of_nonneg_left hc hR.le])

/-- Polynomial second moment of the gap on the common strip configuration. -/
theorem match_joined_gap_sq_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n N : ℕ, 2 ≤ n → 2 ≤ N → ∀ t : ℝ, |t| ≤ 5 / 4 →
      let q := deriv (slopeCost μ) t
      let g := fun ω => (⨅ y : ℤ, matchJoinedAt n N q (matchStripPair n ω) y) -
        (corLinearExit 0 (n + N : ℕ) q 0 ω).toReal
      (∀ᵐ ω ∂P, 0 ≤ g ω) ∧ Measurable g ∧
      Integrable (fun ω => g ω ^ 2) P ∧ ∫ ω, g ω ^ 2 ∂P ≤ C * ((n + N : ℕ) : ℝ)^2 := by
  obtain ⟨C₁, hC₁, hExit⟩ := match_exit_sq_of_useful F hU P hP μ hμ
  obtain ⟨C₂, hC₂, hStrip⟩ := match_center_strip_sq_of_useful F hU P hP
  obtain ⟨κ, hκ, htilt⟩ := exists_abs_deriv_slopeCost_le_of_useful F hU P hP μ hμ (5 / 4)
  refine ⟨3 * (2 * C₁ + C₂), by positivity, fun n N hn hN t ht => ?_⟩
  let q := deriv (slopeCost μ) t
  let S := n + N
  let X (ω : Config 1) := (corLinearExit 0 S q 0 ω).toReal
  let Y (ω : Config 1) := (corLinearExit 0 N q 0 (matchStripPair n ω).2).toReal
  let Z (ω : Config 1) := (stripTime 0 n ω (vtx 0 0) (vtx n 0)).toReal
  let J (ω : Config 1) := ⨅ y : ℤ, matchJoinedAt n N q (matchStripPair n ω) y
  let g (ω : Config 1) := J ω - X ω
  have hX := hExit S (by dsimp [S]; omega) t ht
  have hY₀ := hExit N hN t ht
  have hZ := hStrip n hn
  have htr := IsIIDWeights.measurePreserving_translate hP (vtx n 0)
  have hYi : Integrable (fun ω => Y ω ^ 2) P := htr.integrable_comp_of_integrable hY₀.1
  have hYI : ∫ ω, Y ω ^ 2 ∂P ≤ C₁ * (N : ℝ)^2 := by
    have h := identDistrib_comp_translate htr ((match_measurable_exit N q 0).pow_const (2 : ℕ))
    exact h.integral_eq.le.trans hY₀.2
  have hJ : Measurable J := Measurable.iInf fun y => ((measurable_stripTime 0 n (vtx 0 0) (vtx n
    y)).ennreal_toReal.sub_const _).add
      ((match_measurable_exit N q y).comp htr.measurable)
  have hgm : Measurable g := hJ.sub (match_measurable_exit S q 0)
  have hlow := match_joined_ae_lower_of_useful F hU P hP μ hμ t q κ hκ (htilt t ht) n N hn hN
  have hdom : ∀ᵐ ω ∂P, 0 ≤ g ω ∧ g ω ^ 2 ≤ 3 * (X ω ^ 2 + Y ω ^ 2 + Z ω ^ 2) := by
    filter_upwards [hlow] with ω hω
    have hg₀ : 0 ≤ g ω := sub_nonneg.mpr (le_ciInf hω)
    have hB : BddBelow (range (matchJoinedAt n N q (matchStripPair n ω))) :=
      ⟨X ω, by rintro _ ⟨y, rfl⟩; exact hω y⟩
    have hJ₀ : J ω ≤ Z ω + Y ω := by
      refine (show J ω ≤ matchJoinedAt n N q (matchStripPair n ω) 0 from ciInf_le hB 0).trans_eq ?_
      change Z ω - q * ((0 : ℤ) : ℝ) + Y ω = _
      rw [Int.cast_zero, mul_zero, sub_zero]
    have hg : g ω ≤ Z ω + Y ω - X ω := sub_le_sub_right hJ₀ _
    refine ⟨hg₀, (pow_le_pow_left₀ hg₀ hg 2).trans ?_⟩
    nlinarith only [sq_nonneg (X ω + Y ω), sq_nonneg (X ω + Z ω), sq_nonneg (Y ω - Z ω)]
  have hDi : Integrable (fun ω => 3 * (X ω ^ 2 + Y ω ^ 2 + Z ω ^ 2)) P :=
    ((hX.1.add hYi).add hZ.1).const_mul _
  have hgi : Integrable (fun ω => g ω ^ 2) P := hDi.mono' (hgm.pow_const _).aestronglyMeasurable
    (hdom.mono fun ω hω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω.2)
  refine ⟨hdom.mono fun _ h => h.1, hgm, hgi, (integral_mono_ae hgi hDi (hdom.mono fun _ h =>
    h.2)).trans ?_⟩
  have hXi : Integrable (fun ω => X ω ^ 2) P := hX.1
  have hZi : Integrable (fun ω => Z ω ^ 2) P := hZ.1
  have hIxy : (∫ ω, X ω ^ 2 + Y ω ^ 2 ∂P) =
      (∫ ω, X ω ^ 2 ∂P) + ∫ ω, Y ω ^ 2 ∂P := integral_add hXi hYi
  have hIxyz : (∫ ω, X ω ^ 2 + Y ω ^ 2 + Z ω ^ 2 ∂P) =
      (∫ ω, X ω ^ 2 + Y ω ^ 2 ∂P) + ∫ ω, Z ω ^ 2 ∂P := integral_add (hXi.add hYi) hZi
  rw [integral_const_mul, hIxyz, hIxy]
  rw [mul_assoc (3 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hnS : (n : ℝ) ≤ S := by change (n : ℝ) ≤ ((n + N : ℕ) : ℝ); exact_mod_cast (Nat.le_add_right
    n N)
  have hNS : (N : ℝ) ≤ S := by change (N : ℝ) ≤ ((n + N : ℕ) : ℝ); exact_mod_cast (Nat.le_add_left
    N n)
  have h₁ := hYI.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hNS _) hC₁.le)
  have h₂ := hZ.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnS _) hC₂.le)
  have hh := hX.2
  change (∫ ω, X ω ^ 2 ∂P) ≤ C₁ * (S : ℝ)^2 at hh
  linarith only [hh, h₁, h₂]

end FPPCurvature
