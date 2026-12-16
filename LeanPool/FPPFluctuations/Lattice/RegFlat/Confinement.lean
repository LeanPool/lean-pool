/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import Mathlib.Data.Set.Finite.Lemmas

/-!
# A prescribed competitor and confinement of optimizers

The same-height crossing gives the upper bound. Together with a coercive
lower bound this confines every minimizer to a finite interval.
-/

public section

open MeasureTheory CurvatureVariance Set
open scoped NNReal ENNReal

namespace FPPLattice

/-- The prescribed same-height crossing bounds the reduced cost above. -/
theorem reg_measure_stripCost_same_height_gt (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun w : ℝ≥0 => Real.exp (β * w)) F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t b : ℝ) (a a' x : ℤ) (ha : 2 ≤ |a' - a|) :
    ∃ B A δ : ℝ, 0 ≤ B ∧ 0 < A ∧ 0 < δ ∧
      ∀ u : ℝ, 0 ≤ u → P {ω | ((B + u : ℝ) : EReal) < regStripCost μ t b a a' x x ω} ≤
        ENNReal.ofReal (A * Real.exp (-δ * u)) := by
  obtain ⟨p, hp, hpath, _⟩ := exists_isStripWalk_isPath_length_le (reg_strip_width_ge_two ha)
    (reg_vtx_mem_strip_left a a' x) (reg_vtx_mem_strip_right a a' x)
  obtain ⟨A, δ, hA, hδ, htail⟩ := measure_walkCost_gt_le F hexp
  let c := regForwardCharge μ t b a a' x x
  let B := A * p.length + |c|
  refine ⟨B, A, δ, by dsimp [B]; positivity, hA, hδ, fun u hu => ?_⟩
  refine ((measure_mono ?_).trans (htail P hP p hpath.isTrail u hu)).trans ?_
  · intro ω hω
    change ((B + u : ℝ) : EReal) < regStripCost μ t b a a' x x ω at hω
    rw [regStripCost_eq_coe μ t b ha, EReal.coe_lt_coe_iff] at hω
    have hstrip := ENNReal.toReal_mono ENNReal.coe_ne_top
      (stripTime_le_walkCost _ _ ω p hp)
    rw [ENNReal.coe_toReal] at hstrip
    have hc := neg_le_abs c
    change B + u < _ - c at hω
    change A * p.length + u < (walkCost ω p : ℝ)
    dsimp [B] at hω
    linarith only [hω, hstrip, hc]
  · apply ENNReal.ofReal_le_ofReal
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA.le
    nlinarith only [mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) p.length)]

private theorem reg_height_sublevel_bounded (x : ℤ) {c R : ℝ} (hc : 0 < c) :
    {y : ℤ | c * |(y : ℝ) - x| ≤ R}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (R / c)
  apply (Set.finite_Icc (a := x - (N : ℤ)) (b := x + (N : ℤ))).subset
  intro y hy
  have hh : |(y : ℝ) - x| < (N : ℝ) := by
    refine (le_div_iff₀ hc).mpr ?_ |>.trans_lt hN
    rw [mul_comm]
    exact hy
  obtain ⟨hl, hr⟩ := abs_lt.mp hh
  refine ⟨?_, ?_⟩
  · exact_mod_cast (show (x : ℝ) - (N : ℝ) ≤ y by linarith only [hl])
  · exact_mod_cast (show (y : ℝ) ≤ x + (N : ℝ) by linarith only [hr])

/-- A coercive lower bound and a single finite competitor give an attained minimum. -/
theorem regFlat_attains_on_coercive (μ : PtNorm 1) (t b : ℝ) (a a' x : ℤ) (ω : Config 1)
    {c R : ℝ} (hc : 0 < c)
    (hl : ∀ y : ℤ, ((c * |(y : ℝ) - x| - R : ℝ) : EReal) ≤
      regStripCost μ t b a a' x y ω)
    (hu : regStripCost μ t b a a' x x ω ≤ (R : EReal)) :
    ∃ y : ℤ, regFlat μ t b a a' x ω = regStripCost μ t b a a' x y ω := by
  let f (y : ℤ) := regStripCost μ t b a a' x y ω
  let S := {y : ℤ | f y ≤ f x}
  have hS : S.Finite := (reg_height_sublevel_bounded x (R := 2 * R) hc).subset (by
    intro y hy
    have hy' : f y ≤ f x := hy
    have h := EReal.coe_le_coe_iff.mp ((hl y).trans (hy'.trans hu))
    change c * |(y : ℝ) - x| ≤ 2 * R
    linarith only [h])
  obtain ⟨y, hy, hmin⟩ := Set.exists_min_image S f hS ⟨x, show f x ≤ f x from le_rfl⟩
  refine ⟨y, le_antisymm (iInf_le _ y) (le_iInf fun z => ?_)⟩
  by_cases hz : z ∈ S
  · exact hmin z hz
  · exact (show f y ≤ f x from hy).trans (le_of_not_ge hz)

/-- Bounds on the value and on every optimizer on the same good event. -/
theorem regFlat_bounds_on_coercive (μ : PtNorm 1) (t b : ℝ) (a a' x : ℤ) (ω : Config 1)
    {c R : ℝ} (hc : 0 < c)
    (hl : ∀ y : ℤ, ((c * |(y : ℝ) - x| - R : ℝ) : EReal) ≤
      regStripCost μ t b a a' x y ω)
    (hu : regStripCost μ t b a a' x x ω ≤ (R : EReal)) :
    (⊥ < regFlat μ t b a a' x ω ∧ regFlat μ t b a a' x ω < ⊤) ∧
    |(regFlat μ t b a a' x ω).toReal| ≤ R ∧
    ∀ y : ℤ, regFlat μ t b a a' x ω = regStripCost μ t b a a' x y ω →
      |(y : ℝ) - x| ≤ 2 * R / c := by
  have hlo : ((-R : ℝ) : EReal) ≤ regFlat μ t b a a' x ω := by
    refine le_iInf fun y => le_trans (EReal.coe_le_coe_iff.mpr ?_) (hl y)
    linarith only [mul_nonneg hc.le (abs_nonneg ((y : ℝ) - x))]
  have hhi : regFlat μ t b a a' x ω ≤ (R : EReal) := (iInf_le _ x).trans hu
  have hbot : ⊥ < regFlat μ t b a a' x ω := EReal.bot_lt_coe _ |>.trans_le hlo
  have htop : regFlat μ t b a a' x ω < ⊤ := hhi.trans_lt (EReal.coe_lt_top _)
  have heq := EReal.coe_toReal htop.ne hbot.ne'
  refine ⟨⟨hbot, htop⟩, abs_le.mpr ⟨?_, ?_⟩, fun y hy => ?_⟩
  · exact EReal.coe_le_coe_iff.mp (heq ▸ hlo)
  · exact EReal.coe_le_coe_iff.mp (heq ▸ hhi)
  · have h := EReal.coe_le_coe_iff.mp ((hl y).trans (hy ▸ hhi))
    apply (le_div_iff₀ hc).mpr
    rw [mul_comm]
    linarith only [h]

end FPPLattice
