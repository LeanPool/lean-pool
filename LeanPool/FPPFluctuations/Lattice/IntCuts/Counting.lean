/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntCuts.Defs
public import LeanPool.FPPFluctuations.Lattice.IntSparseCount
import Mathlib.Tactic.Linarith

/-! Counting eligible pieces from bounds on variation and deficits. -/

public section

namespace FPPLattice

open CurvatureVariance
open scoped NNReal BigOperators

private theorem intCut_floor_dist_le (x y : ℝ) :
    ((⌊y⌋ - ⌊x⌋ : ℤ).natAbs : ℝ) ≤ |y - x| + 1 := by
  have hcast : ((⌊y⌋ - ⌊x⌋ : ℤ).natAbs : ℝ) = |((⌊y⌋ - ⌊x⌋ : ℤ) : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [hcast, Int.cast_sub]
  have hx := Int.floor_le x
  have hx' := Int.lt_floor_add_one x
  have hy := Int.floor_le y
  have hy' := Int.lt_floor_add_one y
  have ha := le_abs_self (y - x)
  have ha' := neg_le_abs (y - x)
  exact abs_le.mpr ⟨by linarith only [hx, hy', ha'], by linarith only [hx', hy, ha]⟩

theorem intCut_count_of_deficits (μ : PtNorm 1) (t b q w : ℝ) (hw : 0 < w) (hq : 0 < q)
    {N k : ℕ} (W : IntCutWalks N k) (ω : Config 1)
    (c C D : ℝ) (hc : 0 < c) (hC : 0 < C) (hD : 0 < D)
    (Z : Fin k → ℤ → ℝ) (hZ : ∀ j i, 0 ≤ Z j i)
    (hcost : ∑ j : Fin k,
      ((walkCost ω (W.piece j) : ℝ) -
        scLinear μ t b (vtx ((j.val : ℤ) * N + N) (W.height j.succ) -
          vtx ((j.val : ℤ) * N) (W.height j.castSucc))) / q ≤ D * k)
    (hsparse : ∑ j : Fin k, Z j ⌊intSpace t w hw ((j.val : ℤ) * N) (W.height j.castSucc)⌋ ≤
      C * k + (c / 2) * intVariation (fun i => ⌊intSpace t w hw ((i.val : ℤ) * N) (W.height i)⌋))
    (hlower : ∀ j : Fin k,
      c * |intSpace t w hw ((j.val : ℤ) * N + N) (W.height j.succ) -
        intSpace t w hw ((j.val : ℤ) * N) (W.height j.castSucc)| -
        Z j ⌊intSpace t w hw ((j.val : ℤ) * N) (W.height j.castSucc)⌋ - 1 ≤
      ((walkCost ω (W.piece j) : ℝ) -
        scLinear μ t b (vtx ((j.val : ℤ) * N + N) (W.height j.succ) -
          vtx ((j.val : ℤ) * N) (W.height j.castSucc))) / q) :
    let B := (D + C + c / 2 + 1) / (c / 2)
    let M := 2 * (B + C + (c / 2) * (B + 1) + 1)
    k ≤ 2 * (intEligibleCuts μ t b q w M hw W ω).card := by
  classical
  intro B M
  let X (i : Fin (k + 1)) := intSpace t w hw ((i.val : ℤ) * N) (W.height i)
  let d (j : Fin k) := |X j.succ - X j.castSucc|
  let z (j : Fin k) := Z j ⌊X j.castSucc⌋
  let r (j : Fin k) := ((walkCost ω (W.piece j) : ℝ) -
      scLinear μ t b (vtx ((j.val : ℤ) * N + N) (W.height j.succ) -
        vtx ((j.val : ℤ) * N) (W.height j.castSucc))) / q
  have ha (j : Fin k) : (j.succ.val : ℤ) * N = (j.val : ℤ) * N + N := by
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hv : (intVariation (fun i => ⌊X i⌋) : ℝ) ≤ (∑ j, d j) + k := by
    unfold intVariation
    push_cast
    calc
      _ ≤ ∑ j : Fin k, (d j + 1) := Finset.sum_le_sum fun j _ => intCut_floor_dist_le _ _
      _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]
  have hl (j : Fin k) : c * d j - z j - 1 ≤ r j := by
    simpa only [d, X, ha, z, r, Fin.val_castSucc] using hlower j
  have hsum : c * (∑ j, d j) - (∑ j, z j) - k ≤ D * k := by
    refine le_trans ?_ hcost
    simpa only [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_fin, mul_one] using Finset.sum_le_sum (fun j (_ : j ∈
        Finset.univ) => hl j)
  have hzsum : (∑ j, z j) ≤ C * k + (c / 2) * ((∑ j, d j) + k) :=
    hsparse.trans (add_le_add_right (mul_le_mul_of_nonneg_left hv (show 0 ≤ c / 2 by positivity)) _)
  have hdsum : (∑ j, d j) ≤ B * k := by
    have hh : (c / 2) * (∑ j, d j) ≤ (D + C + c / 2 + 1) * k := by
      linarith only [hsum, hzsum]
    dsimp only [B]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < c / 2), mul_comm]
    exact hh
  have hsum' : (∑ j : Fin k, (d j + z j + 1)) ≤ M / 2 * k := by
    have hm := mul_le_mul_of_nonneg_left hdsum (show 0 ≤ c / 2 by positivity)
    simp only [M, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith only [hm, hdsum, hzsum]
  let E := intEligibleCuts μ t b q w M hw W ω
  have helig (j : Fin k) (hj : d j + z j + 1 ≤ M) : j ∈ E := by
    have hz0 : 0 ≤ z j := hZ _ _
    have hd0 : 0 ≤ d j := abs_nonneg _
    have hdj : d j ≤ M := by linarith only [hj, hz0]
    have hrj : -M ≤ r j := by
      have hh := mul_nonneg hc.le hd0
      linarith only [hj, hl j, hh, hd0]
    have hh := (le_div_iff₀ hq).1 hrj
    unfold E intEligibleCuts
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · simpa only [d, X, ha, Fin.val_castSucc, vtx] using hdj
    · simpa only [r, vtx, neg_mul] using hh
  have hbad : (Eᶜ.card : ℝ) * M ≤ M / 2 * k := calc
    _ = ∑ _j ∈ Eᶜ, M := by simp [nsmul_eq_mul]
    _ ≤ ∑ j ∈ Eᶜ, (d j + z j + 1) := Finset.sum_le_sum fun j hj =>
      (lt_of_not_ge fun h => (Finset.mem_compl.mp hj) (helig j h)).le
    _ ≤ ∑ j : Fin k, (d j + z j + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
        add_nonneg (add_nonneg (abs_nonneg _) (hZ _ _)) zero_le_one
    _ ≤ _ := hsum'
  have hM : 0 < M := by dsimp [M, B]; positivity
  have hcard : (Eᶜ.card : ℝ) ≤ (k : ℝ) / 2 := by
    apply le_of_mul_le_mul_right _ hM
    convert hbad using 1
    ring
  have hcard' : 2 * Eᶜ.card ≤ k := by
    exact_mod_cast (show (2 : ℝ) * Eᶜ.card ≤ k by linarith only [hcard])
  have he := Finset.card_compl_add_card E
  rw [Fintype.card_fin] at he
  change k ≤ 2 * E.card
  omega

end FPPLattice
