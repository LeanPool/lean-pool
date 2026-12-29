/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Probability.HasLaw
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Interpolation
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.RoadPeriodCost
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.WalkCost
import LeanPool.FPPFluctuations.AhlbergHoffman.R413.Chunk.Corner

/-! # Whole-occurrence costs and the literal fractional period cost -/

@[expose] public noncomputable section

open Set
open scoped BigOperators NNReal

namespace AhlbergHoffman.Strict.Roads

/-- Sum of edge weights between two integer occurrence indices. -/
def occurrenceCost (ω : Config) (p : ParametrizedWalk) (a b : ℤ) : ℝ :=
  ∑ k ∈ Finset.Ico a b, (ω ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩ : ℝ)

theorem occurrenceOverlap_of_mem_Ico {a b k : ℤ} (hk : k ∈ Finset.Ico a b) :
    occurrenceOverlap (a : ℝ) b k = 1 := by
  have h1 : (a : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
  have h2 : (k : ℝ) + 1 ≤ b := by exact_mod_cast (Finset.mem_Ico.mp hk).2
  unfold occurrenceOverlap
  rw [min_eq_right h2, max_eq_right h1]
  norm_num

theorem sum_overlap_int (w : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    (∑ k ∈ Finset.Icc a b, occurrenceOverlap (a : ℝ) b k * w k) =
      ∑ k ∈ Finset.Ico a b, w k := by
  classical
  have he : Finset.Icc a b = insert b (Finset.Ico a b) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [he, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
  have hbb : occurrenceOverlap (a : ℝ) b b = 0 := by
    have hh : (a : ℝ) ≤ b := by exact_mod_cast hab
    unfold occurrenceOverlap
    rw [min_eq_left (by linarith), max_eq_right hh, sub_self, max_self]
  rw [hbb, zero_mul, zero_add]
  apply Finset.sum_congr rfl
  intro k hk
  rw [occurrenceOverlap_of_mem_Ico hk, one_mul]

theorem roadPeriodCost_eq_occurrenceCost (ω : Config) (p : ParametrizedWalk) (i a b : ℤ)
    (ha : cutParameter p i = a) (hb : cutParameter p (i + 1) = b) (hab : a ≤ b) :
    roadPeriodCost ω p i = occurrenceCost ω p a b := by
  change (∑ k ∈ Finset.Icc ⌊cutParameter p i⌋ ⌈cutParameter p (i + 1)⌉,
    occurrenceOverlap (cutParameter p i) (cutParameter p (i + 1)) k *
      (ω ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩ : ℝ)) = _
  rw [ha, hb, Int.floor_intCast, Int.ceil_intCast]
  exact sum_overlap_int _ hab

theorem walkCost_eq_sum_getVert (ω : Config) {u v : ℤ × ℤ} (π : grid.Walk u v) :
    (walkCost ω π : ℝ) = ∑ j : Fin π.length,
      (ω ⟨s(π.getVert j, π.getVert (j + 1)), π.adj_getVert_succ j.isLt⟩ : ℝ) := by
  calc
    _ = ∑ j : Fin π.length, (ω (R413.toEdge (π.getVert j) (π.getVert (j + 1))) : ℝ) := by
      exact (R413.walkCost_eq_sum ω π).trans (Fin.sum_univ_eq_sum_range _ _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [R413.toEdge_dart (π.adj_getVert_succ j.isLt)]

end AhlbergHoffman.Strict.Roads
