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
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Concatenation of attained consecutive strip crossings and comparison with
the larger flat minimum and the unrestricted passage time (regularity.tex,
lines 192 and 331–334). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open CurvatureVariance.Infra.FPP SimpleGraph
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem regGreedy_linear_add (μ : PtNorm 1) (t b : ℝ)
    (a c d x y z : ℤ) :
    regLinear μ t b (vtx a x) (vtx c y) + regLinear μ t b (vtx c y) (vtx d z) =
      regLinear μ t b (vtx a x) (vtx d z) := by
  simp only [regLinear_vtx]
  ring

private theorem regGreedy_stripWalk_mono {a b a' b' : ℤ} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (h : IsStripWalk a b p) (ha : a' ≤ a) (hb : b ≤ b') :
    IsStripWalk a' b' p := fun d hd => stripEdgeSet_mono ha hb (h d hd)

private theorem regGreedy_attained_reduced_cost (μ : PtNorm 1) (t b : ℝ)
    {a c x y : ℤ} (ha : a + 2 ≤ c) (ω : Config 1)
    (p : (latticeGraph 1).Walk (vtx a x) (vtx c y))
    (hcost : (walkCost ω p : ℝ≥0∞) = stripTime a c ω (vtx a x) (vtx c y)) :
    (regStripCost μ t b a c x y ω).toReal =
      (walkCost ω p : ℝ) - regLinear μ t b (vtx a x) (vtx c y) := by
  have hac : a ≤ c := by omega
  have hw : 2 ≤ |c - a| := by rw [abs_of_nonneg (sub_nonneg.mpr hac)]; omega
  rw [regStripCost_eq_coe μ t b hw, EReal.toReal_coe, min_eq_left hac, max_eq_right hac,
    ← hcost, ENNReal.coe_toReal]
  simp only [regForwardCharge, ite_eq_left hac]

private theorem regGreedy_exists_concatenated_walk (μ : PtNorm 1) (t b : ℝ)
    (a y : ℕ → ℤ) (ha : ∀ j, a j + 2 ≤ a (j + 1)) (ω : Config 1)
    (hwalk : ∀ j, ∃ p : (latticeGraph 1).Walk (vtx (a j) (y j)) (vtx (a (j + 1)) (y (j + 1))),
      IsStripWalk (a j) (a (j + 1)) p ∧
        (walkCost ω p : ℝ≥0∞) = stripTime (a j) (a (j + 1)) ω
          (vtx (a j) (y j)) (vtx (a (j + 1)) (y (j + 1)))) (k : ℕ) :
    ∃ p : (latticeGraph 1).Walk (vtx (a 0) (y 0)) (vtx (a k) (y k)),
      IsStripWalk (a 0) (a k) p ∧
        (walkCost ω p : ℝ) - regLinear μ t b (vtx (a 0) (y 0)) (vtx (a k) (y k)) =
          ∑ j ∈ Finset.range k, (regStripCost μ t b (a j) (a (j + 1)) (y j) (y (j + 1)) ω).toReal
            := by
  have hmono : Monotone a := monotone_nat_of_le_succ (fun j => by have := ha j; omega)
  induction k with
  | zero =>
    refine ⟨Walk.nil, fun _ hd => by simp at hd, ?_⟩
    simp [walkCost, regLinear_vtx]
  | succ k ih =>
    obtain ⟨p, hp, hpCost⟩ := ih
    obtain ⟨q, hq, hqCost⟩ := hwalk k
    have H := regGreedy_attained_reduced_cost μ t b (ha k) ω q hqCost
    refine ⟨p.append q, (regGreedy_stripWalk_mono hp le_rfl (hmono (Nat.le_succ k))).append
      (regGreedy_stripWalk_mono hq (hmono (Nat.zero_le k)) le_rfl), ?_⟩
    rw [walkCost_append, NNReal.coe_add, Finset.sum_range_succ, ← hpCost, H,
      ← regGreedy_linear_add μ t b (a 0) (a k) (a (k + 1)) (y 0) (y k) (y (k + 1))]
    ring

private theorem regGreedy_flat_le_walk (μ : PtNorm 1) (t b : ℝ)
    {a c x y : ℤ} (ha : a ≤ c) (ω : Config 1)
    (p : (latticeGraph 1).Walk (vtx a x) (vtx c y)) (hp : IsStripWalk a c p)
    (hbot : ⊥ < regFlat μ t b a c x ω) :
    (regFlat μ t b a c x ω).toReal ≤
      (walkCost ω p : ℝ) - regLinear μ t b (vtx a x) (vtx c y) := by
  have h : regFlat μ t b a c x ω ≤
      (((walkCost ω p : ℝ) - regLinear μ t b (vtx a x) (vtx c y)) : EReal) := by
    refine (iInf_le (fun z => regStripCost μ t b a c x z ω) y).trans ?_
    simp only [regStripCost, min_eq_left ha, max_eq_right ha, ite_eq_left ha]
    rw [← EReal.coe_nnreal_eq_coe_real]
    exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (stripTime_le_walkCost a c ω p hp)) le_rfl
  have ht := h.trans_lt (EReal.coe_lt_top _)
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal ht.ne hbot.ne']
  exact h

theorem regGreedy_walk_comparisons (μ : PtNorm 1) (t b : ℝ)
    (a y : ℕ → ℤ) (ha : ∀ j, a j + 2 ≤ a (j + 1)) (ω : Config 1)
    (hwalk : ∀ j, ∃ p : (latticeGraph 1).Walk (vtx (a j) (y j)) (vtx (a (j + 1)) (y (j + 1))),
      IsStripWalk (a j) (a (j + 1)) p ∧
        (walkCost ω p : ℝ≥0∞) = stripTime (a j) (a (j + 1)) ω
          (vtx (a j) (y j)) (vtx (a (j + 1)) (y (j + 1))))
    (k : ℕ) (hbot : ⊥ < regFlat μ t b (a 0) (a k) (y 0) ω) :
    (regFlat μ t b (a 0) (a k) (y 0) ω).toReal ≤
      ∑ j ∈ Finset.range k, (regStripCost μ t b (a j) (a (j + 1)) (y j) (y (j + 1)) ω).toReal ∧
    (passageTime ω (vtx (a 0) (y 0)) (vtx (a k) (y k)) : ℝ) -
        regLinear μ t b (vtx (a 0) (y 0)) (vtx (a k) (y k)) ≤
      ∑ j ∈ Finset.range k, (regStripCost μ t b (a j) (a (j + 1)) (y j) (y (j + 1)) ω).toReal := by
  obtain ⟨p, hp, hc⟩ := regGreedy_exists_concatenated_walk μ t b a y ha ω hwalk k
  have hmono : Monotone a := monotone_nat_of_le_succ (fun j => by have := ha j; omega)
  rw [← hc]
  exact ⟨regGreedy_flat_le_walk μ t b (hmono (Nat.zero_le k)) ω p hp hbot,
    sub_le_sub_right (NNReal.coe_le_coe.mpr (passageTime_le_walkCost ω p)) _⟩

end FPPLattice
