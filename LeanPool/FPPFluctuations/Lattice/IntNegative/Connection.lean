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
public import LeanPool.FPPFluctuations.Lattice.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.MeasureTheory.Measure.Real
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.FKG
import LeanPool.FPPFluctuations.Lattice.Planar.Adjacency
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! Probability estimates for joining rounded passages in the unrestricted lattice metric. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

private theorem int_negative_vtx_add (a i b j : ℤ) :
    vtx a i + vtx b j = vtx (a + b) (i + j) := rfl

/-- Rounding after adding displacements costs at most one unit in the second coordinate. -/
theorem int_negative_round_add_bound (x y : ℝ) :
    |round (x + y) - (round x + round y)| ≤ 1 := by
  have hx := abs_sub_round x
  have hy := abs_sub_round y
  have hxy := abs_sub_round (x + y)
  have hreal : |((round (x + y) - (round x + round y) : ℤ) : ℝ)| ≤ 3 / 2 := by
    push_cast
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp hx).1, (abs_le.mp hx).2,
      (abs_le.mp hy).1, (abs_le.mp hy).2, (abs_le.mp hxy).1, (abs_le.mp hxy).2]
  let d := round (x + y) - (round x + round y)
  change |(d : ℝ)| ≤ 3 / 2 at hreal
  change |d| ≤ 1
  by_contra! h
  have hd : (2 : ℤ) ≤ |d| := by omega
  have hd' : (2 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast hd
  linarith only [hreal, hd']

private theorem int_negative_vertical_walk (m u v : ℤ) (h : |v - u| ≤ 1) :
    ∃ p : (latticeGraph 1).Walk (vtx m u) (vtx m v), p.IsTrail ∧ p.length ≤ 1 := by
  by_cases huv : u = v
  · subst v
    exact ⟨.nil, SimpleGraph.Walk.IsTrail.nil, Nat.zero_le _⟩
  have ha : (latticeGraph 1).Adj (vtx m u) (vtx m v) := by
    rw [FPPLattice.latticeGraph_adj_iff]
    change |m - m| + |u - v| = 1
    rw [sub_self, abs_zero, zero_add, abs_sub_comm]
    have hn : |v - u| ≠ 0 := fun hz => huv (sub_eq_zero.mp (abs_eq_zero.mp hz)).symm
    have hp := abs_nonneg (v - u)
    omega
  exact ⟨ha.toWalk, ha.isPath_toWalk.isTrail, ha.length_toWalk.le⟩

private theorem int_negative_passageTime_mono {ω ξ : Config 1} (h : ξ ≤ ω) (x y : Vertex 1) :
    passageTime ξ x y ≤ passageTime ω x y := by
  have hw (p : (latticeGraph 1).Walk x y) : walkCost ξ p ≤ walkCost ω p := by
    induction p with
    | nil => exact le_rfl
    | cons _ _ ih =>
      rw [walkCost_cons, walkCost_cons]
      exact add_le_add (h _) ih
  have : Nonempty ((latticeGraph 1).Walk x y) := nonempty_walk x y
  exact le_ciInf fun p => (passageTime_le_walkCost ξ p).trans (hw p)

private theorem int_negative_passageTime_triangle_real (ω : Config 1) (x y z : Vertex 1) :
    (passageTime ω x z : ℝ) ≤ (passageTime ω x y : ℝ) + (passageTime ω y z : ℝ) := by
  exact_mod_cast passageTime_triangle ω x y z

/-- An adjustment of at most one vertical edge has a uniform cost quantile. -/
theorem int_negative_vertical_cost_quantile (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ m u v : ℤ, |v - u| ≤ 1 →
      P.real {ω | B < (passageTime ω (vtx m u) (vtx m v) : ℝ)} ≤ δ := by
  obtain ⟨C, c, hC, hc, htail⟩ := measure_walkCost_gt_le F hexp
  have hlim : Tendsto (fun s : ℝ => C * Real.exp (-(c * s))) atTop (nhds 0) := by
    have h := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc))
    simpa only [mul_zero, Function.comp_apply, id_eq] using h.const_mul C
  obtain ⟨s, hs₀, hsδ⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hlim.eventually_lt_const hδ)).exists
  refine ⟨C + s, by linarith only [hC, hs₀], fun m u v huv => ?_⟩
  obtain ⟨p, hp, hp₁⟩ := int_negative_vertical_walk m u v huv
  rw [← ENNReal.ofReal_le_ofReal_iff hδ.le, ofReal_measureReal]
  refine (measure_mono ?_).trans ((htail P hP p hp s hs₀).trans (ENNReal.ofReal_le_ofReal ?_))
  · intro ω hω
    have hlen : (p.length : ℝ) ≤ 1 := by exact_mod_cast hp₁
    have hthreshold : C * p.length + s ≤ C + s := by
      have hcl := mul_le_mul_of_nonneg_left hlen hC.le
      rw [mul_one] at hcl
      linarith only [hcl]
    exact (hthreshold.trans_lt hω).trans_le (NNReal.coe_le_coe.mpr (passageTime_le_walkCost ω p))
  · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le) hsδ.le
    exact neg_le_neg (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg _)) hc.le)

/-- Translate a passage along the rounded line and absorb the endpoint correction. -/
theorem int_negative_rounded_passage (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (B δ : ℝ)
    (hedge : ∀ m u v : ℤ, |v - u| ≤ 1 →
      P.real {ω | B < (passageTime ω (vtx m u) (vtx m v) : ℝ)} ≤ δ)
    (a m : ℕ) (t A : ℝ) :
    P.real {ω | (passageTime ω 0 (vtx m (round ((m : ℝ) * t))) : ℝ) ≤ A} - δ ≤
      P.real {ω | (passageTime ω (vtx a (round ((a : ℝ) * t)))
        (vtx (a + m : ℕ) (round (((a + m : ℕ) : ℝ) * t))) : ℝ) ≤ A + B} := by
  let u := round ((a : ℝ) * t)
  let v := round ((m : ℝ) * t)
  let w := round (((a + m : ℕ) : ℝ) * t)
  let x := vtx a u
  let y := vtx (a + m : ℕ) (u + v)
  let z := vtx (a + m : ℕ) w
  let G := {ω | (passageTime ω x y : ℝ) ≤ A}
  let E := {ω | B < (passageTime ω y z : ℝ)}
  have hxy : vtx m v + x = y := by
    dsimp [x, y]
    rw [add_comm, int_negative_vtx_add]
  have hG : P.real G = P.real {ω | (passageTime ω 0 (vtx m v) : ℝ) ≤ A} := by
    have hd := identDistrib_passageTime_add (IsIIDWeights.measurePreserving_translate hP x) 0 (vtx
      m v)
    rw [zero_add, hxy] at hd
    exact congrArg ENNReal.toReal (hd.measure_mem_eq
      (measurableSet_le measurable_coe_nnreal_real measurable_const :
        MeasurableSet {q : ℝ≥0 | (q : ℝ) ≤ A}))
  have hW : |w - (u + v)| ≤ 1 := by
    dsimp [w, u, v]
    rw [Nat.cast_add, add_mul]
    exact int_negative_round_add_bound _ _
  have hE : P.real E ≤ δ := hedge _ _ _ hW
  have hEm : MeasurableSet E := measurableSet_lt measurable_const (measurable_passageTime_real y z)
  have hsub : G \ E ⊆ {ω | (passageTime ω x z : ℝ) ≤ A + B} :=
    fun ω hω => (int_negative_passageTime_triangle_real ω x y z).trans
      (add_le_add hω.1 (le_of_not_gt hω.2))
  have hinter : P.real (G ∩ E) ≤ P.real E := measureReal_mono inter_subset_right
  have hsplit := measureReal_sdiff_add_inter (μ := P) (s := G) hEm
  rw [← hG]
  exact (show P.real G - δ ≤ P.real (G \ E) by linarith only [hsplit, hinter, hE]).trans
    (measureReal_mono hsub)

/-- Harris correlation and the triangle inequality combine two upper passage-time bounds. -/
theorem int_negative_mul_le_passageTime_bound (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (x y z : Vertex 1) (A B : ℝ) :
    P.real {ω | (passageTime ω x y : ℝ) ≤ A} *
      P.real {ω | (passageTime ω y z : ℝ) ≤ B} ≤
        P.real {ω | (passageTime ω x z : ℝ) ≤ A + B} := by
  let E := {ω | (passageTime ω x y : ℝ) ≤ A}
  let G := {ω | (passageTime ω y z : ℝ) ≤ B}
  have hE : IsLowerSet E := fun ξ ω h hω =>
    (NNReal.coe_le_coe.mpr (int_negative_passageTime_mono h x y)).trans hω
  have hG : IsLowerSet G := fun ξ ω h hω =>
    (NNReal.coe_le_coe.mpr (int_negative_passageTime_mono h y z)).trans hω
  have hfkg := measure_mul_measure_le_measure_inter_of_isLowerSet hP hE hG
    (measurableSet_le (measurable_passageTime_real x y) measurable_const)
    (measurableSet_le (measurable_passageTime_real y z) measurable_const)
  have hprod : P.real E * P.real G ≤ P.real (E ∩ G) := by
    rw [Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (measure_ne_top P _) hfkg
  exact hprod.trans (measureReal_mono fun ω hω =>
    (int_negative_passageTime_triangle_real ω x y z).trans (add_le_add hω.1 hω.2))

end FPPLattice
