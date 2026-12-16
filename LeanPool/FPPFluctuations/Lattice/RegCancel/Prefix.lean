/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import LeanPool.FPPFluctuations.Lattice.RegPaths
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.WalkCost
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! First-hit costs and their decomposition into prefix and suffix. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open CurvatureVariance.Infra.FPP SimpleGraph
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

/-- Cost through the first hit of i, or through the end if the walk never hits i. -/
@[expose] noncomputable def regPrefixCost (μ : PtNorm 1) (t b : ℝ) (i : ℤ)
    (ω : Config 1) {u v : Vertex 1} (w : (latticeGraph 1).Walk u v) : ℝ :=
  ((w.darts.takeWhile (fun e => e.fst.1 != i)).map
    (fun e => (ω ⟨e.edge, e.edge_mem⟩ : ℝ) - regLinear μ t b e.fst e.snd)).sum

theorem regCancel_linear_add (μ : PtNorm 1) (t b : ℝ) (x y z : Vertex 1) :
    regLinear μ t b x y + regLinear μ t b y z = regLinear μ t b x z := by
  simp only [regLinear, scLinear, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
  ring

theorem regCancel_prefixCost_cons (μ : PtNorm 1) (t b : ℝ) (i : ℤ) (ω : Config 1)
    {u v z : Vertex 1} (h : (latticeGraph 1).Adj u v) (w : (latticeGraph 1).Walk v z) :
    regPrefixCost μ t b i ω (.cons h w) =
      if u.1 = i then 0 else
        (ω ⟨s(u, v), h⟩ : ℝ) - regLinear μ t b u v +
          regPrefixCost μ t b i ω w := by
  unfold regPrefixCost
  rw [Walk.darts_cons]
  by_cases hu : u.1 = i <;> simp [hu, Dart.edge_mk]

private theorem regCancel_fixed_prefix_measurable (μ : PtNorm 1) (t b : ℝ) (i : ℤ)
    {u v : Vertex 1} (w : (latticeGraph 1).Walk u v) :
    Measurable (fun ω => regPrefixCost μ t b i ω w) := by
  induction w with
  | nil => exact measurable_const
  | @cons a d z h w ih =>
    simp only [regCancel_prefixCost_cons]
    split
    · exact measurable_const
    · exact (((measurable_pi_apply (⟨s(a, d), h⟩ : Edge 1)).coe_nnreal_real).sub_const _).add ih

theorem regCancel_prefixCost_measurable (μ : PtNorm 1) (t b : ℝ) (i : ℤ)
    {u v : Vertex 1} (γ : Config 1 → (latticeGraph 1).Walk u v)
    (hγ : ∀ w, MeasurableSet {ω | γ ω = w}) :
    Measurable (fun ω => regPrefixCost μ t b i ω (γ ω)) := by
  intro s hs
  rw [show (fun ω => regPrefixCost μ t b i ω (γ ω)) ⁻¹' s =
      ⋃ w, {ω | γ ω = w} ∩ (fun ω => regPrefixCost μ t b i ω w) ⁻¹' s by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨γ ω, rfl, h⟩, fun ⟨w, he, h⟩ => he.symm ▸ h⟩]
  exact MeasurableSet.iUnion fun w => (hγ w).inter (regCancel_fixed_prefix_measurable μ t b i w hs)

/-- Splitting at a first hit realizes the first-hit cost as a reduced walk cost. -/
theorem regCancel_exists_prefix (μ : PtNorm 1) (t b : ℝ) (i : ℤ) (ω : Config 1)
    {u v x : Vertex 1} (w : (latticeGraph 1).Walk u v)
    (hx : regFirstHit i w = some x) :
    ∃ (p : (latticeGraph 1).Walk u x) (q : (latticeGraph 1).Walk x v),
      p.append q = w ∧
        regPrefixCost μ t b i ω w = (walkCost ω p : ℝ) - regLinear μ t b u x := by
  induction w with
  | @nil u =>
    by_cases hu : u.1 = i
    · have hux : u = x := by simpa [regFirstHit, Walk.support, hu] using hx
      subst x
      exact ⟨.nil, .nil, rfl, by simp [regPrefixCost, walkCost, regLinear, scLinear]⟩
    · simp [regFirstHit, Walk.support, hu] at hx
  | @cons u z v h w ih =>
    by_cases hu : u.1 = i
    · have hux : u = x := by simpa [regFirstHit, Walk.support, hu] using hx
      subst x
      exact ⟨.nil, .cons h w, rfl, by
        simp [regCancel_prefixCost_cons, hu, walkCost, regLinear, scLinear]⟩
    · have hx' : regFirstHit i w = some x := by
        simpa [regFirstHit, Walk.support, hu] using hx
      obtain ⟨p, q, heq, hp⟩ := ih hx'
      refine ⟨.cons h p, q, by simp only [Walk.cons_append, heq], ?_⟩
      rw [regCancel_prefixCost_cons, ite_eq_right hu, hp, walkCost_cons, NNReal.coe_add,
        ← regCancel_linear_add μ t b u z x]
      ring

end FPPLattice
