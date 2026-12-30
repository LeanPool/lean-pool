/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.RegLocal.Geometry
import LeanPool.FPPFluctuations.Lattice.Planar.Adjacency
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! # First stopping vertex of a lattice walk

The cut uses the first longitudinal or transverse exit, the first negative
cost threshold, or the end of the walk (regularity.tex, lines 292–298).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open CurvatureVariance.Infra.FPP SimpleGraph
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

/-- Longitudinal displacement of a piece. -/
@[expose] def regStopDx (x y : Vertex 1) : ℝ := (y.1 : ℝ) - (x.1 : ℝ)

theorem regStop_dx_add (x y z : Vertex 1) :
    regStopDx x z = regStopDx x y + regStopDx y z := by
  unfold regStopDx
  ring

/-- The reduced cost of a walk before dividing by the scale. -/
@[expose] noncomputable def regStopCost (μ : PtNorm 1) (t b : ℝ) (ω : Config 1)
    {x y : Vertex 1} (p : (latticeGraph 1).Walk x y) : ℝ :=
  (walkCost ω p : ℝ) - regLinear μ t b x y

theorem regStop_cost_append (μ : PtNorm 1) (t b : ℝ) (ω : Config 1)
    {x y z : Vertex 1} (p : (latticeGraph 1).Walk x y) (q : (latticeGraph 1).Walk y z) :
    regStopCost μ t b ω (p.append q) = regStopCost μ t b ω p + regStopCost μ t b ω q := by
  simp only [regStopCost, walkCost_append, NNReal.coe_add, regLocal_linear_add μ t b x y z]
  ring

theorem regStop_cost_copy (μ : PtNorm 1) (t b : ℝ) (ω : Config 1)
    {x y x' y' : Vertex 1} (p : (latticeGraph 1).Walk x y) (hx : x = x') (hy : y = y') :
    regStopCost μ t b ω (p.copy hx hy) = regStopCost μ t b ω p := by
  subst x' y'
  simp only [Walk.copy_rfl_rfl]

theorem regStop_cost_nil (μ : PtNorm 1) (t b : ℝ) (ω : Config 1) (x : Vertex 1) :
    regStopCost μ t b ω (Walk.nil : (latticeGraph 1).Walk x x) = 0 := by
  simp only [regStopCost, walkCost, Walk.darts_nil, List.map_nil, List.sum_nil,
    NNReal.coe_zero, regLocal_linear_eq, regTransverse, sub_self, mul_zero,
    add_zero]

/-- Transverse and backward exits carry the higher witness threshold. -/
@[expose] def regStopSide (t W D : ℝ) (m : ℕ) (x y : Vertex 1) : Prop :=
  D * W ≤ |regTransverse t x y| ∨ regStopDx x y = -(m : ℝ)

private theorem regStop_adj_bounds {t : ℝ} (ht : |t| ≤ 1) {x y : Vertex 1}
    (h : (latticeGraph 1).Adj x y) :
    |regStopDx x y| ≤ 1 ∧ |regTransverse t x y| ≤ 2 := by
  have ha := (latticeGraph_adj_iff x y).mp h
  have h₁ : |x.1 - y.1| ≤ 1 := by have := abs_nonneg (vtxY x - vtxY y); omega
  have h₂ : |vtxY x - vtxY y| ≤ 1 := by have := abs_nonneg (x.1 - y.1); omega
  have hb₁ : |regStopDx x y| ≤ 1 := by
    unfold regStopDx
    rw [abs_sub_comm, ← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast h₁
  have hb₂ : |(y.2 0 : ℝ) - (x.2 0 : ℝ)| ≤ 1 := by
    rw [abs_sub_comm, ← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast h₂
  refine ⟨hb₁, ?_⟩
  have he : |t * regStopDx x y| ≤ 1 := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul ht hb₁ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  change |(y.2 0 : ℝ) - (x.2 0 : ℝ) - t * regStopDx x y| ≤ 2
  exact (abs_sub _ _).trans (by linarith only [hb₂, he])

/-- The fixed constant used to bound the decrease of reduced cost on one edge. -/
@[expose] noncomputable def regStopEdgeBound (μ : PtNorm 1) : ℝ :=
  slopeCost μ 0 + 3 * μ.val (pt2 0 1)

theorem regStop_edgeBound_nonneg (μ : PtNorm 1) : 0 ≤ regStopEdgeBound μ := by
  have hg : 0 ≤ slopeCost μ 0 := apply_nonneg _ _
  have hv : 0 ≤ μ.val (pt2 0 1) := apply_nonneg _ _
  unfold regStopEdgeBound
  linarith only [hg, hv]

private theorem regStop_linear_edge_le (μ : PtNorm 1) {t b : ℝ} (ht : |t| ≤ 1)
    (hb : |b| ≤ μ.val (pt2 0 1)) {x y : Vertex 1} (h : (latticeGraph 1).Adj x y) :
    regLinear μ t b x y ≤ regStopEdgeBound μ := by
  obtain ⟨h₁, h₂⟩ := regStop_adj_bounds ht h
  have hL : 0 ≤ μ.val (pt2 0 1) := apply_nonneg _ _
  have hg : 0 ≤ slopeCost μ t := apply_nonneg _ _
  have hg₁ := (le_abs_self (slopeCost μ t - slopeCost μ 0)).trans
    (abs_slopeCost_sub_le μ t 0)
  rw [sub_zero] at hg₁
  have hg₂ := mul_le_mul_of_nonneg_left ht hL
  rw [mul_one] at hg₂
  rw [regLocal_linear_eq]
  change slopeCost μ t * regStopDx x y + b * regTransverse t x y ≤ _
  have htime := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₁) hg
  rw [mul_one] at htime
  have htrans : b * regTransverse t x y ≤ μ.val (pt2 0 1) * 2 := (le_abs_self (b * regTransverse t x
    y)).trans (by
    rw [abs_mul]
    exact mul_le_mul hb h₂ (abs_nonneg _) hL)
  unfold regStopEdgeBound
  linarith only [hg₁, hg₂, htime, htrans]

private theorem regStop_take_cost_step (μ : PtNorm 1) {t b : ℝ} (ht : |t| ≤ 1)
    (hb : |b| ≤ μ.val (pt2 0 1)) (ω : Config 1) {x y : Vertex 1}
    (p : (latticeGraph 1).Walk x y) {i : ℕ} (hi : i < p.length) :
    regStopCost μ t b ω (p.take i) - regStopEdgeBound μ ≤
      regStopCost μ t b ω (p.take (i + 1)) := by
  have hadj := p.adj_getVert_succ hi
  rw [Walk.take_add_eq, regStop_cost_copy, regStop_cost_append]
  have hw : 0 ≤ (walkCost ω ((p.drop i).take 1) : ℝ) := NNReal.coe_nonneg _
  have heq : (p.drop i).getVert 1 = p.getVert (i + 1) := Walk.drop_getVert p i 1
  have hlin := regStop_linear_edge_le μ ht hb hadj
  rw [← heq] at hlin
  unfold regStopCost at *
  linarith only [hw, hlin]

private theorem regStop_dx_step_bound {x y z : Vertex 1} {m : ℕ}
    (hp : |regStopDx x y| < m) (hs : |regStopDx y z| ≤ 1) :
    |regStopDx x z| ≤ m := by
  have hp' : |y.1 - x.1| < (m : ℤ) := by
    rw [regStopDx, ← Int.cast_sub, ← Int.cast_abs, ← Int.cast_natCast] at hp
    exact_mod_cast hp
  have hs' : |z.1 - y.1| ≤ (1 : ℤ) := by
    rw [regStopDx, ← Int.cast_sub, ← Int.cast_abs] at hs
    exact_mod_cast hs
  have hsum : z.1 - x.1 = (y.1 - x.1) + (z.1 - y.1) := by omega
  have h : |z.1 - x.1| ≤ (m : ℤ) := by
    rw [hsum]
    exact (abs_add_le ..).trans (by omega)
  rw [regStopDx, ← Int.cast_sub, ← Int.cast_abs, ← Int.cast_natCast]
  exact_mod_cast h

/-- A nonempty cut has controlled displacement and loss, and satisfies a stopping test
if there is a remaining part of the walk. -/
theorem regStop_first_cut (μ : PtNorm 1) {t b : ℝ} (ht : |t| ≤ 1)
    (hb : |b| ≤ μ.val (pt2 0 1)) (ω : Config 1) {m : ℕ} (hm : 0 < m)
    {D W A : ℝ} (hD : 0 < D) (hW : 2 ≤ W) (hA : 0 < A)
    (hEdge : regStopEdgeBound μ ≤ A) {x y : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (hp : 0 < p.length) :
    ∃ i : ℕ, 0 < i ∧ i ≤ p.length ∧
      |regStopDx x (p.getVert i)| ≤ m ∧
      |regTransverse t x (p.getVert i)| ≤ (D + 1) * W ∧
      -2 * A ≤ regStopCost μ t b ω (p.take i) ∧
      (i < p.length → regStopDx x (p.getVert i) = m ∨
        regStopSide t W D m x (p.getVert i) ∨ regStopCost μ t b ω (p.take i) ≤ -A) := by
  classical
  let hit (i : ℕ) :=
    (m : ℝ) ≤ |regStopDx x (p.getVert i)| ∨ D * W ≤ |regTransverse t x (p.getVert i)| ∨
      regStopCost μ t b ω (p.take i) ≤ -A ∨ i = p.length
  have hex : ∃ i, i ≤ p.length ∧ hit i := ⟨p.length, le_rfl, Or.inr (Or.inr (Or.inr rfl))⟩
  let i := Nat.find hex
  have hi : i ≤ p.length ∧ hit i := Nat.find_spec hex
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hDW : 0 < D * W := mul_pos hD (by linarith only [hW])
  have hi₀ : 0 < i := by
    by_contra! h
    have hz : i = 0 := by omega
    have hhit := hi.2
    rw [hz] at hhit
    have hn : regStopCost μ t b ω (p.take 0) = 0 := by
      rw [Walk.take_zero, regStop_cost_copy, regStop_cost_nil]
    rcases hhit with hdx | htr | hcost | hlen
    · simp only [Walk.getVert_zero, regStopDx, sub_self, abs_zero] at hdx
      exact hmR.not_ge hdx
    · simp only [Walk.getVert_zero, regTransverse, sub_self, mul_zero, abs_zero] at htr
      exact hDW.not_ge htr
    · rw [hn] at hcost
      linarith only [hA, hcost]
    · omega
  let j := i - 1
  have hj : j < i := by dsimp [j]; omega
  have hji : j + 1 = i := by dsimp [j]; omega
  have hpre : ¬hit j := fun hj' => Nat.find_min hex hj ⟨hj.le.trans hi.1, hj'⟩
  have hdx : |regStopDx x (p.getVert j)| < m :=
    lt_of_not_ge fun h => hpre (Or.inl h)
  have htr : |regTransverse t x (p.getVert j)| < D * W :=
    lt_of_not_ge fun h => hpre (Or.inr (Or.inl h))
  have hc : -A < regStopCost μ t b ω (p.take j) :=
    lt_of_not_ge fun h => hpre (Or.inr (Or.inr (Or.inl h)))
  have hjlen := hj.trans_le hi.1
  obtain ⟨hstep₁, hstep₂⟩ := regStop_adj_bounds ht (p.adj_getVert_succ hjlen)
  have hstep₃ := regStop_take_cost_step μ ht hb ω p hjlen
  rw [hji] at hstep₁ hstep₂ hstep₃
  have hlong := regStop_dx_step_bound hdx hstep₁
  refine ⟨i, hi₀, hi.1, hlong, ?_, by linarith only [hstep₃, hc, hEdge], fun hl => ?_⟩
  · rw [regLocal_transverse_add t x (p.getVert j) (p.getVert i), add_mul, one_mul]
    exact (abs_add_le ..).trans (by linarith only [htr, hstep₂, hW])
  · rcases hi.2 with hexit | htrans | hcheap | hlast
    · rcases abs_choice (regStopDx x (p.getVert i)) with he | he
      · exact Or.inl (by linarith only [he, hexit, hlong])
      · exact Or.inr (Or.inl (Or.inr (by linarith only [he, hexit, hlong])))
    · exact Or.inr (Or.inl (Or.inl htrans))
    · exact Or.inr (Or.inr hcheap)
    · exact (hl.ne hlast).elim

end FPPLattice
