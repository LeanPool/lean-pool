/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Asymptotic
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Replace
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import Mathlib.Tactic.Linarith

/-! Polylogarithmic cost bounds for the original layer crossings used in the cutoff repair. -/

public section

open Filter

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Absorb the local interval-test error and the tangent remainder into one logarithmic power. -/
theorem strict_layer_budget {A B Cε C p : ℝ} (hA : 0 ≤ A)
    (hCε : 0 ≤ Cε) (hC : 0 ≤ C) (hp : 0 ≤ p) :
    ∃ B' : ℝ, 0 < B' ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ u : ℝ,
      0 ≤ u → u ≤ Real.log ((k : ℝ) ^ 20) ^ A →
      (1 + (1 / 2 : ℝ)) * C * (1 + u) ^ p +
        Cε * (Real.log ((k : ℝ) ^ 20) ^ B + Real.log 3 + Real.log (2 + u)) ^ Cε ≤
          Real.log ((k : ℝ) ^ 20) ^ B' := by
  let M := max A B
  let P := max (A * p) (M * Cε)
  let K := (1 + (1 / 2 : ℝ)) * C * (2 : ℝ) ^ p + Cε * (6 : ℝ) ^ Cε
  have hP : 0 ≤ P := (mul_nonneg hA hp).trans (le_max_left _ _)
  refine ⟨P + 1, by linarith only [hP], ?_⟩
  apply repair_eventually_pow_nat (p := 20) (by decide)
    (f := fun n => ∀ u : ℝ, 0 ≤ u → u ≤ Real.log n ^ A →
      (1 + (1 / 2 : ℝ)) * C * (1 + u) ^ p +
        Cε * (Real.log n ^ B + Real.log 3 + Real.log (2 + u)) ^ Cε ≤ Real.log n ^ (P + 1))
  filter_upwards [repair_eventually_mul_log_rpow_le (A := P) (B := P + 1) (C := K)
    (by linarith), Real.tendsto_log_atTop.eventually_ge_atTop 1] with n hn hlog u hu hu'
  let a := Real.log n
  have ha : 1 ≤ a := hlog
  have ha₀ : 0 ≤ a := zero_le_one.trans ha
  have hA' : 1 ≤ a ^ A := Real.one_le_rpow ha hA
  have hM : 1 ≤ a ^ M := Real.one_le_rpow ha (hA.trans (le_max_left _ _))
  have hAM := Real.rpow_le_rpow_of_exponent_le ha (le_max_left A B)
  have hBM := Real.rpow_le_rpow_of_exponent_le ha (le_max_right A B)
  have hlog3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  have hlogu := Real.log_le_sub_one_of_pos (show 0 < 2 + u by linarith only [hu])
  have hg : 1 + u ≤ 2 * a ^ A := by linarith only [hu', hA']
  have hh : a ^ B + Real.log 3 + Real.log (2 + u) ≤ 6 * a ^ M := by
    linarith only [hlog3, hlogu, hu', hAM, hBM, hM]
  have hbase : 0 ≤ a ^ B + Real.log 3 + Real.log (2 + u) := by
    exact add_nonneg (add_nonneg (Real.rpow_nonneg ha₀ _)
      (Real.log_nonneg (by norm_num))) (Real.log_nonneg (by linarith only [hu]))
  have hG := Real.rpow_le_rpow (by linarith only [hu] : 0 ≤ 1 + u) hg hp
  have hH := Real.rpow_le_rpow hbase hh hCε
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg ha₀ _),
    ← Real.rpow_mul ha₀] at hG
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) (Real.rpow_nonneg ha₀ _),
    ← Real.rpow_mul ha₀] at hH
  have hGP := hG.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ha (le_max_left (A * p) (M * Cε))) (by positivity))
  have hHP := hH.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ha (le_max_right (A * p) (M * Cε))) (by positivity))
  refine (add_le_add (mul_le_mul_of_nonneg_left hGP (by positivity))
    (mul_le_mul_of_nonneg_left hHP hCε)).trans ?_
  have hnorm : (1 + (1 / 2 : ℝ)) * C * (2 ^ p * a ^ P) + Cε * (6 ^ Cε * a ^ P) =
      K * a ^ P := by dsimp [K]; ring
  rw [hnorm]
  exact hn

/-- The layer bound for crossings controlled by the local interval test centered at their
entrance. Both the old crossing and its rerouted replacement use this estimate. -/
theorem strict_layerKernel_bounds {μ : PtNorm 1} {t : ℝ} {L : ℕ} {i y w : ℤ}
    {ω : Config 1} {c₁ uStar Cε Z C p M A : ℝ}
    (hL : (0 : ℝ) < L) (hQ : 0 ≤ scaleR μ L t)
    (htests : IntervalTests μ t ((y : ℝ) - t * (i * L)) L i (i + 1) c₁ uStar (1 / 2) Cε Z ω)
    (hshape : |(w : ℝ) - y - t * L| ≤ uStar * L)
    (hnear : |(w : ℝ) - y - t * L| ≤ A * scaleW μ L t)
    (hK : 0 ≤ profileK μ t L ((w : ℝ) - y - t * L) ∧
      profileK μ t L ((w : ℝ) - y - t * L) ≤
        C * (1 + |(w : ℝ) - y - t * L| / scaleW μ L t) ^ p * scaleR μ L t)
    (hprice : kernelPrice μ t (vtx L (w - y)) =
      tangentLine μ t (deriv (slopeCost μ) t) (vtx L (w - y)))
    (hbudget : ∀ u : ℝ, 0 ≤ u → u ≤ A →
      (1 + (1 / 2 : ℝ)) * C * (1 + u) ^ p +
        Cε * (Z + Real.log 3 + Real.log (2 + u)) ^ Cε ≤ M)
    (hC : 0 ≤ C) :
    ((-(M * scaleR μ L t) : ℝ) : EReal) ≤ layerKernel μ t L i ω y w ∧
      layerKernel μ t L i ω y w ≤ ((M * scaleR μ L t : ℝ) : EReal) := by
  let u := |(w : ℝ) - y - t * L| / scaleW μ L t
  have hW := scaleW_pos μ hL t
  have hu : 0 ≤ u := div_nonneg (abs_nonneg _) hW.le
  have huA : u ≤ A := (div_le_iff₀ hW).mpr hnear
  have hb := mul_le_mul_of_nonneg_right (hbudget u hu huA) hQ
  rw [add_mul] at hb
  obtain ⟨hl, hh⟩ := repair_crossing_bounds_of_tests hL (by norm_num : (1 / 2 : ℝ) ≤ 1)
    htests hshape hK.1 hprice
  change _ ≤ layerKernel μ t L i ω y w at hl
  change layerKernel μ t L i ω y w ≤ _ at hh
  have hnon : 0 ≤ (1 + (1 / 2 : ℝ)) * C * (1 + u) ^ p * scaleR μ L t := by positivity
  refine ⟨(EReal.coe_le_coe_iff.mpr ?_).trans hl, hh.trans (EReal.coe_le_coe_iff.mpr ?_)⟩
  · linarith only [hb, hnon]
  · have hk := mul_le_mul_of_nonneg_left hK.2 (by norm_num : 0 ≤ 1 + (1 / 2 : ℝ))
    linarith only [hk, hb, show (1 + (1 / 2 : ℝ)) * (C * (1 + u) ^ p * scaleR μ L t) =
      (1 + (1 / 2 : ℝ)) * C * (1 + u) ^ p * scaleR μ L t by ring]

/-- Power decay of the transverse slope scale beats every logarithmic radius at length
`k¹⁹` when the logarithm is taken at length `k²⁰`. -/
theorem strict_layer_radius_le_length_mul (μ : PtNorm 1) (A : ℝ)
    {γ C c : ℝ} (hγ : 0 < γ) (hC : 0 < C) (hc : 0 < c)
    (hU : ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s → scaleU μ s t ≤ C * s ^ (-γ)) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ t : ℝ, |t| ≤ 1 →
      Real.log ((k : ℝ) ^ 20) ^ A * scaleW μ ((k : ℝ) ^ 19) t ≤ c * (k : ℝ) ^ 19 := by
  let a := 19 * γ / 20
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨k₀, hk₀⟩ := repair_eventually_pow_nat (p := 20) (by decide)
    (repair_eventually_log_rpow_le A ha (div_pos hc hC))
  refine ⟨max 1 k₀, fun k hk t ht => ?_⟩
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast ((le_max_left 1 k₀).trans hk)
  have hkP : (0 : ℝ) < k := zero_lt_one.trans_le hk₁
  have hL : (1 : ℝ) ≤ (k : ℝ) ^ 19 := one_le_pow₀ hk₁
  have hLn : (0 : ℝ) < (k : ℝ) ^ 19 := zero_lt_one.trans_le hL
  have hlog := hk₀ k ((le_max_right 1 k₀).trans hk)
  have hpow20 : (((k : ℝ) ^ 20) ^ a) = (k : ℝ) ^ (19 * γ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hkP.le]
    congr 1
    norm_num
    dsimp [a]
    ring
  rw [hpow20] at hlog
  have hs := hU t ht _ hL
  change scaleW μ ((k : ℝ) ^ 19) t / (k : ℝ) ^ 19 ≤ _ at hs
  have hs' := (div_le_iff₀ hLn).mp hs
  have hpow : (((k : ℝ) ^ 19) ^ (-γ)) = (k : ℝ) ^ (-(19 * γ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hkP.le]
    congr 1
    ring
  rw [hpow] at hs'
  have hresult := mul_le_mul hlog hs' (scaleW_pos μ hLn t).le (by positivity)
  refine hresult.trans_eq ?_
  calc
    _ = ((c / C) * C) * ((k : ℝ) ^ (19 * γ) * (k : ℝ) ^ (-(19 * γ))) * (k : ℝ) ^ 19 := by ring
    _ = _ := by
      rw [← Real.rpow_add hkP, add_neg_cancel, Real.rpow_zero, mul_one, div_mul_cancel₀ _ hC.ne']

end FPPCurvature
