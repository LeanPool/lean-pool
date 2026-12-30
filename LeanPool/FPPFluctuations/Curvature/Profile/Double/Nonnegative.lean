/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanPool.FPPFluctuations.Curvature.Profile.Double.Greedy
import LeanPool.FPPFluctuations.Lattice.StripCompare.Boxes
import LeanPool.FPPFluctuations.Lattice.StripCompare.LocalTests
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry
import LeanPool.FPPFluctuations.Lattice.RegFlat.Support
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.StrongLaw

/-!
# Nonnegativity of the mean flat crossing cost

Concatenate the greedy crossings and compare their total cost with the
free cost. The strong law and the supporting slope give the lower bound
in pl:2271–2273. The proof adapts Lattice/RegFlatMean.lean.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice CurvatureVariance.Infra.FPP

private def double_flat_count (j : ℕ) : ℕ := (j + 1) ^ 2

private theorem double_flat_count_pos (j : ℕ) : 1 ≤ double_flat_count j := by
  exact one_le_pow₀ (by omega : 1 ≤ j + 1)

private theorem double_flat_count_tendsto : Tendsto double_flat_count atTop atTop := by
  apply tendsto_atTop_mono (f := fun j : ℕ => j) _ tendsto_id
  intro j
  dsimp [double_flat_count]
  nlinarith

-- Square-indexed boxes give an exponential bound in the subsequence index.
private theorem double_flat_ae_box (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ ω ∂P, ∀ M : ℕ, ∀ᶠ j in atTop,
      ∀ z : Vertex 1, ‖point z - point 0‖ ≤ (M : ℝ) * double_flat_count j →
        |(passageTime ω 0 z : ℝ) - μ.val (point z - point 0)| ≤
          K * ((M + 1 : ℝ) * double_flat_count j) ^ (3 / 4 : ℝ) := by
  obtain ⟨K, hK, htest⟩ :=
    measure_exists_abs_passageTime_sub_timeConstant_gt_of_mem_finset_le F hW
  refine ⟨K, hK, ae_all_iff.mpr fun M => ?_⟩
  let S (j : ℕ) := stripCompareBox 0 (M * double_flat_count j)
  let E (j : ℕ) := {ω | ∃ x ∈ S j, ∃ y ∈ S j,
    K * (max (double_flat_count j : ℝ) ‖point y - point x‖) ^ (3 / 4 : ℝ) <
      |(passageTime ω x y : ℝ) - μ.val (point y - point x)|}
  let g (j : ℕ) := (2 * (M : ℝ) + 1) ^ 4 * ((j : ℝ) + 1) ^ 8 * Real.exp (-(j : ℝ) - 1)
  have hg (j : ℕ) : 0 ≤ g j := by dsimp [g]; positivity
  have hs : Summable g := by
    refine (((summable_nat_add_iff 1).2
      (Real.summable_pow_mul_exp_neg_nat_mul 8 zero_lt_one)).mul_left
        ( (2 * (M : ℝ) + 1) ^ 4 )).congr fun j => ?_
    dsimp [g]
    push_cast
    rw [mul_assoc, show -1 * ((j : ℝ) + 1) = -(j : ℝ) - 1 by ring]
  have hE (j : ℕ) : P (E j) ≤ ENNReal.ofReal (g j) := by
    have hk : (1 : ℝ) ≤ double_flat_count j := by exact_mod_cast double_flat_count_pos j
    refine (htest P hP μ hμ _ hk (S j)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hcard : ((S j).card : ℝ) ≤ (2 * (M : ℝ) * double_flat_count j + 1) ^ 2 := by
      rw [mul_assoc]
      exact_mod_cast stripCompare_card_box_le (0 : Vertex 1) (M * double_flat_count j)
    have hcard' : ((S j).card : ℝ) ≤
        ((2 * (M : ℝ) + 1) * ((j : ℝ) + 1) ^ 2) ^ 2 := by
      apply hcard.trans
      apply pow_le_pow_left₀ (by positivity)
      have hk' : (double_flat_count j : ℝ) = ((j : ℝ) + 1) ^ 2 := by
        simp [double_flat_count]
      rw [← hk']
      nlinarith only [hk]
    rw [show (double_flat_count j : ℝ) = ((j : ℝ) + 1) ^ 2 by simp [double_flat_count],
      Real.sqrt_sq (by positivity)]
    calc
      _ ≤ (((2 * (M : ℝ) + 1) * ((j : ℝ) + 1) ^ 2) ^ 2) ^ 2 *
          Real.exp (-((j : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcard' _) (by positivity)
      _ = g j := by dsimp [g]; rw [show -((j : ℝ) + 1) = -(j : ℝ) - 1 by ring]; ring
  have hfin : (∑' j, P (E j)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    exact (tsum_le_tsum hE).trans_eq (ENNReal.ofReal_tsum_of_nonneg hg hs).symm
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  filter_upwards [hω] with j hj z hz
  have h0 : (0 : Vertex 1) ∈ S j :=
    stripCompare_mem_box (by rw [sub_self, norm_zero]; positivity)
  have hz' : z ∈ S j := stripCompare_mem_box (by simpa only [Nat.cast_mul] using hz)
  have htest' : |(passageTime ω 0 z : ℝ) - μ.val (point z - point 0)| ≤
      K * (max (double_flat_count j : ℝ) ‖point z - point 0‖) ^ (3 / 4 : ℝ) :=
    le_of_not_gt fun h => hj ⟨0, h0, z, hz', h⟩
  have hk₀ : (0 : ℝ) ≤ double_flat_count j := by positivity
  have hm₀ : (0 : ℝ) ≤ M := by positivity
  have hmax : max (double_flat_count j : ℝ) ‖point z - point 0‖ ≤
      ((M : ℝ) + 1) * double_flat_count j :=
    max_le (by nlinarith only [mul_nonneg hm₀ hk₀])
      (hz.trans (by linarith only [hk₀]))
  exact htest'.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (le_trans hk₀ (le_max_left _ _)) hmax (by norm_num)) hK.le)

theorem double_flat_origin_nonneg (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t b κ : ℝ) (hκ : 0 < κ) (hgap : |b| ≤
        μ.val (pt2 0 1) -
      κ)
    (hb : ∀ u : ℝ, slopeCost μ t + b * (u - t) ≤ slopeCost μ u)
    (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ ∫ ω, (regFlat μ t b 0 n 0 ω).toReal ∂P := by
  obtain ⟨Y, _, hY, hinc⟩ :=
    double_exists_greedy_strip_crossings F hW P hP μ hμ t b κ hκ hgap n hn
  dsimp only at hinc
  let inc (j : ℕ) (ω : Config 1) :=
    ((regStripCost μ t b ((n : ℤ) * j) ((n : ℤ) * (j + 1))
      (Y j ω) (Y (j + 1) ω) ω).toReal, Y (j + 1) ω - Y j ω)
  rcases hinc with ⟨hI, hL, hflat, hint, hcompare⟩
  let X (j : ℕ) (ω : Config 1) : ℝ := (inc j ω).1
  let Z (j : ℕ) (ω : Config 1) : ℝ := (inc j ω).2
  have hmx : Measurable (Prod.fst : ℝ × ℤ → ℝ) := measurable_fst
  have hmz : Measurable (fun p : ℝ × ℤ => (p.2 : ℝ)) := (measurable_of_countable (fun z : ℤ =>
    (z : ℝ))).comp measurable_snd
  have hX := strong_law_ae X (hint 0).1
    (fun _ _ hij => (hI.comp (fun _ => Prod.fst) (fun _ => hmx)).indepFun hij)
    (fun j => (hL j).comp hmx)
  have hZ := strong_law_ae Z (hint 0).2
    (fun _ _ hij => (hI.comp (fun _ p => (p.2 : ℝ)) (fun _ => hmz)).indepFun hij)
    (fun j => (hL j).comp hmz)
  have hsum (ω : Config 1) (k : ℕ) : ∑ j ∈ Finset.range k, Z j ω = (Y k ω : ℝ) := by
    induction k with
    | zero => simp [hY]
    | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        change (Y k ω : ℝ) + ((Y (k + 1) ω - Y k ω : ℤ) : ℝ) = _
        push_cast
        ring
  obtain ⟨K, hK, hbox⟩ := double_flat_ae_box F hW
    P hP μ hμ
  rw [← (hflat 0).integral_eq]
  have hae : ∀ᵐ ω ∂P, 0 ≤ ∫ η, X 0 η ∂P := by
    filter_upwards [hX, hZ, hbox, hcompare] with ω hx hz hB hcmp
    have hz' : Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * (Y k ω : ℝ)) atTop
        (𝓝 (∫ η, Z 0 η ∂P)) := by simpa only [smul_eq_mul, hsum] using hz
    obtain ⟨M, hM⟩ := exists_nat_gt ((n : ℝ) + |∫ η, Z 0 η ∂P| + 1)
    have hmajor : ∀ᶠ j in atTop, |(double_flat_count j : ℝ)⁻¹ * (Y (double_flat_count j) ω : ℝ)| <
        (M : ℝ) - n := (hz'.comp double_flat_count_tendsto).abs.eventually
      (gt_mem_nhds (by linarith only [hM]))
    have hlim : Tendsto (fun j : ℕ => -(K * (M + 1 : ℝ) ^ (3 / 4 : ℝ)) *
        (double_flat_count j : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using ((tendsto_rpow_neg_atTop (by norm_num : (0 :
        ℝ) < 1 / 4)).comp
        (tendsto_natCast_atTop_atTop.comp double_flat_count_tendsto)).const_mul
          (-(K * (M + 1 : ℝ) ^ (3 / 4 : ℝ)))
    apply le_of_tendsto_of_tendsto hlim ((hx.comp double_flat_count_tendsto))
    filter_upwards [hmajor, hB M] with j hj hboxj
    let k := double_flat_count j
    let z := vtx ((n : ℤ) * k) (Y k ω)
    have hk : 1 ≤ k := double_flat_count_pos j
    have hk₀ : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hYbound : |(Y k ω : ℝ)| ≤ ((M : ℝ) - n) * k := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hk₀.le), ← div_eq_inv_mul] at hj
      exact ((div_lt_iff₀ hk₀).mp hj).le
    have hd : ‖point z - point 0‖ ≤ (M : ℝ) * k := by
      have hh := reg_vtx_norm_sub_le 0 ((n : ℤ) * k) 0 (Y k ω)
      simp only [Int.cast_mul, Int.cast_natCast, Int.cast_zero, sub_zero, abs_of_nonneg
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hk₀.le)] at hh
      exact hh.trans (by linarith only [hYbound])
    have hfree := (neg_abs_le ((passageTime ω 0 z : ℝ) - μ.val (point z - point 0))).trans'
      (neg_le_neg (hboxj z hd))
    change -(K * ((M + 1 : ℝ) * k) ^ (3 / 4 : ℝ)) ≤
      (passageTime ω 0 z : ℝ) - μ.val (point z - point 0) at hfree
    have hlin := regLinear_le_timeConstant μ t b hb 0 ((n : ℤ) * k) 0 (Y k ω)
    have hs : -(K * ((M + 1 : ℝ) * k) ^ (3 / 4 : ℝ)) ≤ ∑ j ∈ Finset.range k, X j ω :=
      (show _ ≤ (passageTime ω 0 z : ℝ) - regLinear μ t b 0 z by
        change regLinear μ t b 0 z ≤ μ.val (point z - point 0) at hlin
        linarith only [hfree, hlin]).trans (hcmp k hk).2
    change -(K * (M + 1 : ℝ) ^ (3 / 4 : ℝ)) * (k : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, X j ω
    have hpow : (k : ℝ) ^ (3 / 4 : ℝ) * (k : ℝ)⁻¹ = (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hk₀]
      congr 1
      norm_num
    calc
      _ = (k : ℝ)⁻¹ * -(K * ((M + 1 : ℝ) * k) ^ (3 / 4 : ℝ)) := by
        rw [Real.mul_rpow (by positivity) hk₀.le, ← hpow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hk₀.le)
  exact hae.exists.choose_spec

end FPPCurvature
