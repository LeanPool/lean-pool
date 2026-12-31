/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Symm
import LeanPool.FPPFluctuations.Curvature.Upper.Scales.Bounds
import LeanPool.FPPFluctuations.Curvature.Upper.Scales.Reciprocal
import LeanPool.FPPFluctuations.Lattice.C1.ComplexNorm
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.ScRegDet.Holder
import LeanPool.FPPFluctuations.Lattice.ScRegDet.Power
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.Symm
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shape regularity under usefulness

The scale product estimate gives the second-difference bound and circle regularity
of pl:1223–1227 and pl:1258–1265. The same regularity gives the vertical derivative
gap of pl:1270–1276.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem smooth_rpow_le_scaleR (μ : PtNorm 1) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 3) {c : ℝ} (hc : 0 < c)
    (hproduct : ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, |t| ≤ 1 →
      c * n ≤ scaleR μ n t * envelopeB μ ρ 1 n t ^ 3) :
    ∃ a : ℝ, 0 < a ∧ ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, |t| ≤ 1 →
      a * (n : ℝ) ^ ((1 - 3 * ρ) / (4 - 6 * ρ)) ≤ scaleR μ n t := by
  obtain ⟨c₁, C, hc₁, hC, hEnvelope⟩ :=
    envelopeB_bounds_of_abs_le μ hρ (by linarith only [hρ']) 1
  let d : ℝ := 4 - 6 * ρ
  have hd : 0 < d := by dsimp [d]; linarith only [hρ']
  have hcC : 0 < c / C ^ 3 := div_pos hc (pow_pos hC _)
  refine ⟨(c / C ^ 3) ^ d⁻¹, Real.rpow_pos_of_pos hcC _, ?_⟩
  intro n hn t ht
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn₁
  have hR : 0 < scaleR μ n t := by
    rw [← scaleRA_one]
    exact (scaleRA_spec μ zero_lt_one hn₀ t).1
  obtain ⟨hlower, _, hupper⟩ := hEnvelope t ht 1 n le_rfl hn₁
  have hB : 0 ≤ envelopeB μ ρ 1 n t :=
    (mul_nonneg (mul_nonneg hc₁.le (sq_nonneg (1 : ℝ)))
      (Real.rpow_nonneg hn₀.le ρ)).trans hlower
  have hcubed : envelopeB μ ρ 1 n t ^ 3 ≤ (C * (n : ℝ) ^ ρ *
      scaleR μ n t ^ (1 - 2 * ρ)) ^ 3 :=
    pow_le_pow_left₀ hB hupper _
  have hpow : c * n ≤ (C ^ 3 * (n : ℝ) ^ (3 * ρ)) * scaleR μ n t ^ d := by
    calc
      _ ≤ scaleR μ n t * envelopeB μ ρ 1 n t ^ 3 :=
        hproduct n hn t ht
      _ ≤ scaleR μ n t * (C * (n : ℝ) ^ ρ * scaleR μ n t ^ (1 - 2 * ρ)) ^ 3 :=
        mul_le_mul_of_nonneg_left hcubed hR.le
      _ = _ := by
        rw [mul_pow, mul_pow]
        rw [show ((n : ℝ) ^ ρ) ^ 3 = (n : ℝ) ^ (3 * ρ) by
          rw [mul_comm (3 : ℝ) ρ]
          simpa only [Nat.cast_ofNat] using (Real.rpow_mul_natCast hn₀.le ρ 3).symm]
        rw [show (scaleR μ n t ^ (1 - 2 * ρ)) ^ 3 =
            scaleR μ n t ^ ((1 - 2 * ρ) * 3) by
          simpa only [Nat.cast_ofNat] using (Real.rpow_mul_natCast hR.le (1 - 2 * ρ) 3).symm]
        rw [← mul_assoc, mul_comm (scaleR μ n t), mul_assoc,
          mul_comm (scaleR μ n t) (scaleR μ n t ^ ((1 - 2 * ρ) * 3)),
          ← Real.rpow_add_one hR.ne', show (1 - 2 * ρ) * 3 + 1 = d by dsimp [d]; ring]
  have hscaled : c / C ^ 3 * (n : ℝ) ^ (1 - 3 * ρ) ≤ scaleR μ n t ^ d := by
    calc
      _ = (c * (n : ℝ)) / (C ^ 3 * (n : ℝ) ^ (3 * ρ)) := by
        rw [Real.rpow_sub hn₀, Real.rpow_one, div_mul_div_comm]
      _ ≤ _ := (div_le_iff₀ (mul_pos (pow_pos hC 3) (Real.rpow_pos_of_pos hn₀ _))).2
        (hpow.trans_eq (mul_comm _ _))
  have hroot := (Real.rpow_inv_le_iff_of_pos
    (mul_nonneg hcC.le (Real.rpow_nonneg hn₀.le _)) hR.le hd).2 hscaled
  rwa [Real.mul_rpow hcC.le (Real.rpow_nonneg hn₀.le _), ← Real.rpow_mul hn₀.le,
    ← div_eq_mul_inv] at hroot

private theorem smooth_rpow_le_scaleR_of_reciprocal (μ : PtNorm 1)
    (hswap : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 b a))
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b)))
    {ρ β a : ℝ} (hρ : 0 < ρ) (ha : 0 < a)
    (hlower : ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, |t| ≤ 1 → a * (n : ℝ) ^ β ≤ scaleR μ n t) :
    ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, |t| ≤ 2 →
      b * (n : ℝ) ^ β ≤ scaleR μ n t := by
  obtain ⟨K, hK, hrecip⟩ := envelopeB_reciprocal μ hswap hrefl hρ 2
  have hKpos := zero_lt_one.trans_le hK
  refine ⟨a / K, div_pos ha hKpos, fun n hn t ht => ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases ht₁ : |t| ≤ 1
  · exact (mul_le_mul_of_nonneg_right
      (div_le_self ha.le hK) (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans (hlower n hn t ht₁)
  · have hinv : |1 / t| ≤ 1 := by
      rw [abs_div, abs_one]
      exact (div_le_one (zero_lt_one.trans (lt_of_not_ge ht₁))).2 (le_of_not_ge ht₁)
    have hcompare := (hrecip t (by linarith only [lt_of_not_ge ht₁]) ht 1 n zero_lt_one hn').2.1
    rw [scaleRA_one, scaleRA_one] at hcompare
    calc
      a / K * (n : ℝ) ^ β = (a * (n : ℝ) ^ β) / K := div_mul_eq_mul_div _ _ _
      _ ≤ scaleR μ n t := (div_le_iff₀ hKpos).2
        ((hlower n hn (1 / t) hinv).trans (hcompare.trans_eq (mul_comm _ _)))

private theorem smooth_differentiableAt_slopeCost (μ : PtNorm 1) {α : ℝ}
    (hcircle : IsC1HolderOnCircle μ α) (t : ℝ) : DifferentiableAt ℝ (slopeCost μ) t := by
  let z : ℝ → ℂ := fun u => 1 + (u : ℂ) * Complex.I
  have hz : z t ≠ 0 := by
    intro heq
    have hre := congrArg Complex.re heq
    simp [z, Complex.add_re, Complex.mul_re] at hre
  have hd : DifferentiableAt ℝ z t := by
    exact (differentiableAt_const (1 : ℂ)).add (Complex.ofRealCLM.differentiableAt.mul_const _)
  have heq : latticeComplexNorm μ ∘ z = slopeCost μ := by
    funext u
    simp [z, latticeComplexNorm, latticeComplexToPt_apply, slopeCost,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  have hdiff := ((isC1HolderOnCircle_iff_complex μ α).1 hcircle).1 (z t) hz
  have hcomp := hdiff.comp t hd
  rwa [heq] at hcomp

/-- (u:smoothness) (pl:1223–1226) and the circle regularity sentence, given (u:forces). -/
theorem secondDiff_le_rpow_and_isC1HolderOnCircle_of_inputs
    (h_le_mul_scaleR_mul_envelopeB_pow_three :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F], UsefulLaw F →
        ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
          ∀ μ : PtNorm 1, IsTimeConstant P μ →
            ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 3 →
              ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, |t| ≤ 1 →
                (n : ℝ) ≤ C * scaleR μ n t * envelopeB μ ρ 1 n t ^ 3)
    (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ε : ℝ) (hε : 0 < ε)
    (hε' : ε < 1 / 2) :
    (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
      secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε)) ∧
    IsC1HolderOnCircle μ (1 / 2 - ε) ∧
    (∀ t : ℝ, DifferentiableAt ℝ (slopeCost μ) t) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε) := by
  let ρ : ℝ := 2 * ε / 3
  have hρ : 0 < ρ := by dsimp [ρ]; linarith only [hε]
  have hρ' : ρ < 1 / 3 := by dsimp [ρ]; linarith only [hε']
  let d : ℝ := 4 - 6 * ρ
  have hd : 0 < d := by dsimp [d]; linarith only [hρ']
  let β : ℝ := (1 - 3 * ρ) / d
  have hβ : 0 ≤ β := div_nonneg (by linarith only [hρ']) hd.le
  have hβ' : β < 1 / 2 := (div_lt_iff₀ hd).2 (by dsimp [d]; linarith only [hρ'])
  have hβd : β * d = 1 - 3 * ρ := div_mul_cancel₀ _ hd.ne'
  have hexponent : (1 - β) / (1 - 2 * β) = 3 / 2 - ε := by
    calc
      _ = ((1 - β) * d) / ((1 - 2 * β) * d) := (mul_div_mul_right _ _ hd.ne').symm
      _ = (3 - 3 * ρ) / 2 := by
        rw [show (1 - β) * d = 3 - 3 * ρ by linarith only [hβd, show d = 4 - 6 * ρ by rfl],
          show (1 - 2 * β) * d = 2 by linarith only [hβd, show d = 4 - 6 * ρ by rfl]]
      _ = _ := by dsimp [ρ]; ring
  obtain ⟨K, hK, hforce⟩ := h_le_mul_scaleR_mul_envelopeB_pow_three F hF P hP μ hμ ρ hρ hρ'
  have hproduct (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : |t| ≤ 1) :
      K⁻¹ * (n : ℝ) ≤ scaleR μ n t * envelopeB μ ρ 1 n t ^ 3 := by
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ hK).2
    simpa only [mul_assoc, mul_comm K] using hforce n hn t ht
  obtain ⟨a, ha, hlower⟩ := smooth_rpow_le_scaleR μ hρ hρ' (inv_pos.mpr hK) hproduct
  have hswap := timeConstant_swap F P hP μ hμ
  have hrefl := timeConstant_refl F P hP μ hμ
  obtain ⟨b, hb, hlower'⟩ := smooth_rpow_le_scaleR_of_reciprocal μ hswap hrefl hρ ha hlower
  obtain ⟨C, hC, hbound⟩ := secondDiff_le_rpow_of_scaleR_ge_rpow μ hβ hβ' hb 1 hlower'
  rw [hexponent] at hbound
  have he : 1 < (3 : ℝ) / 2 - ε := by linarith only [hε']
  have he' : (3 : ℝ) / 2 - ε ≤ 2 := by linarith only [hε]
  have halpha : (3 : ℝ) / 2 - ε - 1 = 1 / 2 - ε := by ring
  have hcircle := isC1HolderOnCircle_of_secondDiff_le_rpow μ hswap hrefl he he' hbound
  rw [halpha] at hcircle
  obtain ⟨D, hD, hholder⟩ := abs_deriv_slopeCost_sub_le_of_secondDiff_le_rpow μ he hbound
  rw [halpha] at hholder
  have hsub : Icc (-1 : ℝ) 1 ⊆ Icc (-2 : ℝ) 2 :=
    Icc_subset_Icc (by norm_num) (by norm_num)
  exact ⟨⟨C, hC, fun t ht => hbound t (ht.trans (by norm_num))⟩, hcircle,
    smooth_differentiableAt_slopeCost μ hcircle,
    D, hD, fun s hs t ht => hholder s (hsub hs) t (hsub ht)⟩

private theorem smooth_deriv_slopeCost_neg (μ : PtNorm 1)
    (heven : ∀ t, slopeCost μ (-t) = slopeCost μ t)
    (hd : ∀ t, DifferentiableAt ℝ (slopeCost μ) t) (t : ℝ) :
    deriv (slopeCost μ) (-t) = -deriv (slopeCost μ) t := by
  have h := (hd (-t)).hasDerivAt.comp t ((hasDerivAt_id t).neg)
  have heq : (fun u => slopeCost μ (-u)) = slopeCost μ := funext heven
  change HasDerivAt (fun u => slopeCost μ (-u)) _ t at h
  rw [heq] at h
  linarith only [h.deriv]

private theorem smooth_slopeCost_one_lt_twice_vertical (μ : PtNorm 1)
    (haxis : slopeCost μ 0 = μ.val (pt2 0 1))
    (hd : DifferentiableAt ℝ (slopeCost μ) 0) (hdzero : deriv (slopeCost μ) 0 = 0) :
    slopeCost μ 1 < 2 * μ.val (pt2 0 1) := by
  let m := μ.val (pt2 0 1)
  have hm : 0 < m := by
    refine lt_of_le_of_ne (apply_nonneg μ.val _) (Ne.symm ?_)
    intro hz
    have hzcoord := congrArg (fun x : Pt 1 => x.snd 0) (μ.property _ hz)
    exact one_ne_zero (show (1 : ℝ) = 0 from hzcoord)
  have hle := le_abs_self (slopeCost μ 1 - slopeCost μ 0) |>.trans (abs_slopeCost_sub_le μ 1 0)
  rw [sub_zero, abs_one, mul_one, haxis] at hle
  by_contra! h
  have heq : slopeCost μ 1 = 2 * m := by dsimp [m]; linarith only [hle, h]
  -- Equality would make the affine minorant of slope m touch g at zero.
  have hmin : IsLocalMin (fun u => slopeCost μ u - m * u) 0 := by
    filter_upwards [eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)] with u hu
    have hb := (le_abs_self (slopeCost μ 1 - slopeCost μ u)).trans (abs_slopeCost_sub_le μ 1 u)
    rw [abs_of_pos (sub_pos.mpr hu), heq] at hb
    change slopeCost μ 0 - m * 0 ≤ slopeCost μ u - m * u
    linarith only [hb, haxis]
  have htangent := hmin.hasDerivAt_eq_zero (hd.hasDerivAt.sub ((hasDerivAt_id (0 : ℝ)).const_mul m))
  linarith only [htangent, hdzero, hm]

private theorem smooth_deriv_slopeCost_one (μ : PtNorm 1)
    (hinv : ∀ {t : ℝ}, t ≠ 0 → slopeCost μ t = |t| * slopeCost μ (1 / |t|))
    (hd : DifferentiableAt ℝ (slopeCost μ) 1) :
    deriv (slopeCost μ) 1 = slopeCost μ 1 / 2 := by
  have hi : HasDerivAt (fun t : ℝ => t⁻¹) (-1) 1 := by
    simpa only [one_pow, inv_one] using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
  have hdinv : HasDerivAt (slopeCost μ) (deriv (slopeCost μ) 1) ((1 : ℝ)⁻¹) := by
    simpa only [inv_one] using hd.hasDerivAt
  have hc := hdinv.comp (1 : ℝ) hi
  have hp := (hasDerivAt_id (1 : ℝ)).mul hc
  have heq : slopeCost μ =ᶠ[𝓝 (1 : ℝ)] fun t => t * slopeCost μ t⁻¹ := by
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    simpa only [abs_of_pos ht, one_div] using hinv ht.ne'
  have hderiv := (hp.congr_of_eventuallyEq heq).deriv
  simp only [id_eq, Function.comp_apply, inv_one, mul_one, one_mul, mul_neg] at hderiv
  linarith only [hderiv]

/-- (u:vert) (pl:1270–1276), given (u:forces). -/
theorem exists_abs_deriv_slopeCost_le_vertical_of_inputs
    (h_le_mul_scaleR_mul_envelopeB_pow_three :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F], UsefulLaw F →
        ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
          ∀ μ : PtNorm 1, IsTimeConstant P μ →
            ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 3 →
              ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, |t| ≤ 1 →
                (n : ℝ) ≤ C * scaleR μ n t * envelopeB μ ρ 1 n t ^ 3)
    (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, |t| ≤ 1 →
      DifferentiableAt ℝ (slopeCost μ) t ∧
      |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - 4 * κ := by
  obtain ⟨_, _, hd, _⟩ := secondDiff_le_rpow_and_isC1HolderOnCircle_of_inputs
    h_le_mul_scaleR_mul_envelopeB_pow_three F hF P hP μ hμ (1 / 4) (by norm_num) (by norm_num)
  have hodd := smooth_deriv_slopeCost_neg μ (slopeCost_neg F P hP μ hμ) hd
  have hzero : deriv (slopeCost μ) 0 = 0 := by
    have h := hodd 0
    rw [neg_zero] at h
    linarith only [h]
  have haxis : slopeCost μ 0 = μ.val (pt2 0 1) := timeConstant_swap F P hP μ hμ 1 0
  have hstrict := smooth_slopeCost_one_lt_twice_vertical μ haxis (hd 0) hzero
  have hone := smooth_deriv_slopeCost_one μ
    (fun {_} ht => slopeCost_eq_abs_mul_slopeCost_inv F P hP μ hμ ht) (hd 1)
  have hmono : Monotone (deriv (slopeCost μ)) :=
    fun s t hst => (slopeCost_convexOn μ).monotoneOn_deriv (fun u _ => hd u)
      (mem_univ s) (mem_univ t) hst
  refine ⟨(μ.val (pt2 0 1) - slopeCost μ 1 / 2) / 4, by linarith only [hstrict], ?_⟩
  intro t ht
  refine ⟨hd t, ?_⟩
  have ⟨hleft, hright⟩ := abs_le.mp ht
  have hl := hmono hleft
  have hr := hmono hright
  rw [hodd 1] at hl
  have habs := abs_le.mpr ⟨hl, hr⟩
  linarith only [habs, hone]

end FPPCurvature
