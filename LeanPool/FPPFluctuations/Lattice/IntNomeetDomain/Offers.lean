/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntNomeetDomain.Minima
import LeanPool.FPPFluctuations.Lattice.IntNomeetDomain.Geometry
import LeanPool.FPPFluctuations.Lattice.PowPinCore.LowerTail
import LeanPool.FPPFluctuations.Lattice.Convex.Basic

/-! Lower bounds on individual offers and the effect of deleting starts
whose costs exceed a common competitor. -/

public section

open MeasureTheory ProbabilityTheory Set Filter CurvatureVariance CurvatureVariance.Infra.FPP
open scoped ENNReal NNReal Topology

namespace FPPLattice

theorem int_nomeet_famMin_mono_domain (N : ℤ) (ω : Config 1)
    {D D' : Finset ℤ} (hsub : D ⊆ D') (G H : ℤ → ℝ) :
    famMin N ω D' G H ≤ famMin N ω D G H := by
  refine le_iInf fun i => le_iInf fun hi => ?_
  exact iInf_le_of_le i (iInf_le _ (hsub hi))

private theorem int_nomeet_le_famMin_of_outer {N : ℕ} (hN : 2 ≤ N) (ω : Config 1)
    (D D' : Finset ℤ) (G H : ℤ → ℝ) (L : ℝ) (Z : EReal)
    (hZ : Z ≤ famMin N ω D G H) (hL : Z ≤ (L : EReal))
    (houter : ∀ i ∈ D', i ∉ D → ∀ j,
      L ≤ G i + (stripTime 0 N ω (vtx 0 i) (vtx N j)).toReal + H j) :
    Z ≤ famMin N ω D' G H := by
  refine le_iInf fun i => le_iInf fun hi => le_iInf fun j => ?_
  by_cases hd : i ∈ D
  · exact hZ.trans (iInf_le_of_le i (iInf_le_of_le hd (iInf_le _ j)))
  · refine hL.trans ?_
    simpa only [EReal.coe_add, int_nomeet_stripTime_coe hN] using
      EReal.coe_le_coe_iff.mpr (houter i hi hd j)

theorem int_nomeet_min_eq_of_outer {N : ℕ} (hN : 2 ≤ N) (ω : Config 1)
    {D D' : Finset ℤ} (hsub : D ⊆ D') (G₁ G₂ H : ℤ → ℝ) (L : ℝ)
    (hL : min (famMin N ω D G₁ H) (famMin N ω D G₂ H) ≤ (L : EReal))
    (houter : ∀ i ∈ D', i ∉ D → ∀ j,
      L ≤ G₁ i + (stripTime 0 N ω (vtx 0 i) (vtx N j)).toReal + H j ∧
      L ≤ G₂ i + (stripTime 0 N ω (vtx 0 i) (vtx N j)).toReal + H j) :
    min (famMin N ω D' G₁ H) (famMin N ω D' G₂ H) =
      min (famMin N ω D G₁ H) (famMin N ω D G₂ H) := by
  apply le_antisymm (min_le_min (int_nomeet_famMin_mono_domain N ω hsub _ _)
    (int_nomeet_famMin_mono_domain N ω hsub _ _))
  exact le_min
    (int_nomeet_le_famMin_of_outer hN ω D D' _ _ L _ (min_le_left _ _) hL
      (fun i hi hn j => (houter i hi hn j).1))
    (int_nomeet_le_famMin_of_outer hN ω D D' _ _ L _ (min_le_right _ _) hL
      (fun i hi hn j => (houter i hi hn j).2))

theorem int_nomeet_reduced_cost_coercive (μ : PtNorm 1) {t β κ : ℝ}
    (ht : |t| ≤ 1) (hb : |β| ≤ μ.val (pt2 0 1) - 4 * κ)
    (hκ : 0 < κ) {N : ℝ} (hN : 0 ≤ N) (z : ℝ) :
    4 * κ * |z| - (2 * μ.val (pt2 1 0) + 2 * μ.val (pt2 0 1)) * N ≤
      μ.val (pt2 N z) - N * slopeCost μ t - β * (z - t * N) := by
  have hnorm := pow_timeConstant_pt2_lower μ N z
  rw [abs_of_nonneg hN] at hnorm
  have hs : slopeCost μ t ≤ μ.val (pt2 1 0) + μ.val (pt2 0 1) := by
    have hh := (le_abs_self (slopeCost μ t - slopeCost μ 0)).trans
      (abs_slopeCost_sub_le μ t 0)
    rw [sub_zero] at hh
    change slopeCost μ t - μ.val (pt2 1 0) ≤ _ at hh
    linarith only [hh, mul_le_of_le_one_right (apply_nonneg μ.val (pt2 0 1)) ht]
  have hb' : |β| ≤ μ.val (pt2 0 1) := by linarith only [hb, hκ]
  have hβ : β * (z - t * N) ≤ |β| * |z| + μ.val (pt2 0 1) * N := calc
    _ ≤ |β * (z - t * N)| := le_abs_self _
    _ ≤ |β| * (|z| + |t * N|) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le z 0 (t * N)) (abs_nonneg _)
    _ ≤ _ := by
      rw [mul_add, abs_mul t, abs_of_nonneg hN]
      rw [← mul_assoc |β|]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (abs_nonneg β) ht).trans hb') hN)
  linarith only [hnorm, mul_le_mul_of_nonneg_right hs hN, hβ,
    mul_le_mul_of_nonneg_right hb (abs_nonneg z)]

theorem int_nomeet_perturbation_mul_le {n : ℕ+} {i : ℤ} {T : ℝ}
    (hi : |(i : ℝ)| ≤ T * (n : ℕ)) (hT : 0 ≤ T) :
    |intNomeetPerturbation n * (i : ℝ)| ≤ T := by
  let s : ℝ := (n : ℕ)
  have hs : 1 ≤ s := by change (1 : ℝ) ≤ (n : ℕ); exact_mod_cast n.pos
  have hs' := zero_lt_one.trans_le hs
  rw [abs_mul, abs_of_nonneg (by unfold intNomeetPerturbation; positivity)]
  change (s ^ 4)⁻¹ * |(i : ℝ)| ≤ T
  rw [inv_mul_eq_div]
  refine (div_le_iff₀ (by positivity)).mpr (hi.trans ?_)
  exact mul_le_mul_of_nonneg_left (by
    calc s = s * 1 := (mul_one _).symm
         _ ≤ s * s ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hs) hs'.le
         _ = s ^ 4 := by ring) hT

theorem int_nomeet_lag_abs_le {q δ c : ℝ} (hq : 0 ≤ q) (hδ : δ ≤ 1)
    (hc : c ∈ intNomeetLagWindow q δ) : |c| ≤ 3 * q := by
  apply abs_le.mpr
  have h := mul_le_mul_of_nonneg_right hδ hq
  exact ⟨by linarith only [h, hc.1], by linarith only [h, hc.2]⟩

theorem int_nomeet_cutoff_card_real (A : ℕ) :
    ((Finset.Icc (-(A : ℤ)) (A : ℤ)).card : ℝ) = 2 * (A : ℝ) + 1 := by
  rw [Int.card_Icc]
  have he : (A : ℤ) + 1 - -(A : ℤ) = ((2 * A + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [he, Int.toNat_natCast]
  push_cast
  ring

end FPPLattice
