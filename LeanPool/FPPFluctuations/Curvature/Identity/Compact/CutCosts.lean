/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite cut costs and deterministic approximation by layered walks. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph
open scoped ENNReal

private theorem compact_layeredTime_ne_top {L : ℕ} (hL : 2 ≤ L) {i j : ℤ} (hij : i < j)
    (ω : Config 1) (y w : ℤ) : layeredTime L i j ω y w ≠ ⊤ := by
  let m := (j - i).toNat
  have hm : 0 < m := by omega
  have he : j = i + m := by omega
  rw [he]
  clear_value m
  clear he hij j
  induction m generalizing w with
  | zero => omega
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc]
    have hs (i : ℤ) (y w : ℤ) : layeredTime L i (i + 1) ω y w ≠ ⊤ := by
      rw [layeredTime_succ (by omega)]
      have he : (i + 1) * (L : ℤ) = i * L + L := by ring
      have hw : i * (L : ℤ) + 2 ≤ (i + 1) * L := by omega
      apply (stripTime_lt_top hw ω ?_ ?_).ne
      · change i * (L : ℤ) ≤ i * L ∧ i * (L : ℤ) ≤ (i + 1) * L
        exact ⟨le_rfl, by omega⟩
      · change i * (L : ℤ) ≤ (i + 1) * L ∧ (i + 1) * (L : ℤ) ≤ (i + 1) * L
        exact ⟨by omega, le_rfl⟩
    by_cases hz : m = 0
    · simpa only [hz, Nat.cast_zero, add_zero] using hs i y w
    · rw [layeredTime_eq_iInf_add (by omega) (by omega : i < i + (m : ℤ)) (by omega)]
      have hfinite : layeredTime L i (i + (m : ℤ)) ω y 0 +
          layeredTime L (i + (m : ℤ)) (i + (m : ℤ) + 1) ω 0 w < ⊤ :=
        (ENNReal.add_lt_top).mpr ⟨lt_top_iff_ne_top.mpr (ih 0 (by omega)),
          lt_top_iff_ne_top.mpr (hs _ 0 w)⟩
      exact ((iInf_le _ 0).trans_lt hfinite).ne

/-- For distinct ordered cuts of width at least two the reduced cost is real. -/
theorem compact_cutReduced_eq_real {L : ℕ} (hL : 2 ≤ L) {i j : ℤ} (hij : i < j)
    (μ : PtNorm 1) (t : ℝ) (ω : Config 1) (y w : ℤ) :
    cutReduced μ t L ω i j y w =
      (((layeredTime L i j ω y w).toReal -
        tangentLine μ t (deriv (slopeCost μ) t) (cutSite L j w - cutSite L i y) : ℝ) : EReal) := by
  rw [cutReduced, ← EReal.coe_ennreal_toReal (compact_layeredTime_ne_top hL hij ω y w),
    EReal.coe_sub]

/-- A layered walk bounds the cut minimum from above. -/
theorem compact_cutReduced_le_walk {L : ℕ} {i j y w : ℤ}
    (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    (π : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w))
    (hπ : IsLayeredWalk L i j π) :
    cutReduced μ t L ω i j y w ≤ (reducedCost μ t (deriv (slopeCost μ) t) ω π : EReal) := by
  rw [reducedCost, EReal.coe_sub, ← EReal.coe_nnreal_eq_coe_real, cutReduced]
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (layeredTime_le_walkCost ω hπ)) le_rfl

/-- The cut cost admits a layered competitor within any strictly positive tolerance. -/
theorem compact_exists_walk_lt_cutReduced_add {L : ℕ} {i j y w : ℤ}
    (μ : PtNorm 1) (t : ℝ) (ω : Config 1) {S b : ℝ}
    (hS : cutReduced μ t L ω i j y w = (S : EReal)) (hb : 0 < b) :
    ∃ π : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w), IsLayeredWalk L i j π ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω π < S + b := by
  let τ := tangentLine μ t (deriv (slopeCost μ) t) (cutSite L j w - cutSite L i y)
  have he : ((layeredTime L i j ω y w : ℝ≥0∞) : EReal) = ((S + τ : ℝ) : EReal) := by
    change (layeredTime L i j ω y w : EReal) - (τ : EReal) = _ at hS
    rw [EReal.coe_add, ← hS, EReal.sub_add_cancel]
  have hnon : 0 ≤ S + τ := EReal.coe_nonneg.mp (he ▸ EReal.coe_ennreal_nonneg _)
  have hlt : layeredTime L i j ω y w < ENNReal.ofReal (S + b + τ) := by
    rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, he, EReal.coe_ennreal_ofReal,
      max_eq_left (by linarith : 0 ≤ S + b + τ), EReal.coe_lt_coe_iff]
    linarith
  obtain ⟨π, hπ⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hp, hltπ⟩ := iInf_lt_iff.mp hπ
  rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_nnreal_eq_coe_real,
    EReal.coe_ennreal_ofReal,
    max_eq_left (by linarith : 0 ≤ S + b + τ), EReal.coe_lt_coe_iff] at hltπ
  refine ⟨π, hp, ?_⟩
  change (walkCost ω π : ℝ) - τ < S + b
  linarith

end FPPCurvature
