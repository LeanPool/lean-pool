/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.RegCancel.Prefix
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPFluctuations.Lattice.RegLow.Geometry

/-! A segment between successive first hits realizes the difference of the prefix costs. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance CurvatureVariance.Infra.FPP
open SimpleGraph
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem regCancel_firstHit_append {u v z x : Vertex 1} {i : ℤ}
    (p : (latticeGraph 1).Walk u v) (q : (latticeGraph 1).Walk v z)
    (hx : regFirstHit i p = some x) :
    regFirstHit i (p.append q) = some x := by
  induction p with
  | @nil u =>
    by_cases hu : u.1 = i
    · cases q <;> simpa [regFirstHit, Walk.support, hu] using hx
    · simp [regFirstHit, Walk.support, hu] at hx
  | @cons u a v h p ih =>
    by_cases hu : u.1 = i
    · simpa [regFirstHit, Walk.support, hu] using hx
    · have hp : regFirstHit i p = some x := by
        simpa [regFirstHit, Walk.support, hu] using hx
      simpa [regFirstHit, Walk.support, hu] using ih q hp

private theorem regCancel_prefixCost_append {u v z x : Vertex 1} {i : ℤ}
    (μ : PtNorm 1) (t b : ℝ) (ω : Config 1)
    (p : (latticeGraph 1).Walk u v) (q : (latticeGraph 1).Walk v z)
    (hx : regFirstHit i p = some x) :
    regPrefixCost μ t b i ω (p.append q) = regPrefixCost μ t b i ω p := by
  induction p with
  | @nil u =>
    have hu : u.1 = i := by
      by_contra h
      simp [regFirstHit, Walk.support, h] at hx
    cases q <;> simp [regPrefixCost, Walk.darts, hu]
  | @cons u a v h p ih =>
    by_cases hu : u.1 = i
    · simp only [Walk.cons_append, regCancel_prefixCost_cons, ite_eq_left hu]
    · have hp : regFirstHit i p = some x := by
        simpa [regFirstHit, Walk.support, hu] using hx
      simp only [Walk.cons_append, regCancel_prefixCost_cons, ite_eq_right hu, ih q hp]

private theorem regCancel_cost_middle_eq {u v x y : Vertex 1} {ω : Config 1}
    (p : (latticeGraph 1).Walk u x) (r : (latticeGraph 1).Walk x y)
    (q : (latticeGraph 1).Walk y v)
    (hopt : walkCost ω ((p.append r).append q) = passageTime ω u v) :
    walkCost ω r = passageTime ω x y := by
  apply le_antisymm _ (passageTime_le_walkCost ω r)
  apply le_of_not_gt
  intro h
  obtain ⟨r', hr'⟩ := (show ∃ r', (walkCost ω r' : ℝ) < walkCost ω r from
    (regLow_exists_walkCost_lt_iff ω x y _).mpr (by exact_mod_cast h))
  have hle := passageTime_le_walkCost ω ((p.append r').append q)
  rw [← hopt, walkCost_append, walkCost_append, walkCost_append, walkCost_append] at hle
  have hh : (walkCost ω p : ℝ) + walkCost ω r + walkCost ω q ≤
      (walkCost ω p : ℝ) + walkCost ω r' + walkCost ω q := by exact_mod_cast hle
  linarith only [hh, hr']

/-- Two first hits in increasing column order occur in traversal order and their
reduced geodesic cost is the difference of the corresponding prefix costs. -/
theorem regCancel_firstHit_segment (μ : PtNorm 1) (t b : ℝ)
    {u v : Vertex 1} {i j x y : ℤ} {ω : Config 1}
    (w : (latticeGraph 1).Walk u v) (hopt : walkCost ω w = passageTime ω u v)
    (hui : u.1 ≤ i) (hij : i ≤ j)
    (hx : regFirstHit i w = some (vtx i x)) (hy : regFirstHit j w = some (vtx j y)) :
    (∃ k l : ℕ, k ≤ l ∧ l ≤ w.length ∧
      w.getVert k = vtx i x ∧ w.getVert l = vtx j y) ∧
    regPrefixCost μ t b j ω w - regPrefixCost μ t b i ω w =
      (passageTime ω (vtx i x) (vtx j y) : ℝ) - regLinear μ t b (vtx i x) (vtx j y) := by
  obtain ⟨p', q, hpq, hcost⟩ := regCancel_exists_prefix μ t b j ω w hy
  obtain ⟨x', hx'⟩ := regFirstHit_exists p' hui hij
  have heq : some (vtx i x') = some (vtx i x) :=
    (hpq ▸ regCancel_firstHit_append p' q hx').symm.trans hx
  have hv : vtx i x' = vtx i x := Option.some.inj heq
  rw [hv] at hx'
  obtain ⟨p, r, hpr, hcost'⟩ := regCancel_exists_prefix μ t b i ω p' hx'
  have hicost := (regCancel_prefixCost_append μ t b ω p' q hx').trans hcost'
  rw [hpq] at hicost
  have hw : (p.append r).append q = w := by rw [hpr, hpq]
  have hclip := regCancel_cost_middle_eq p r q (hw ▸ hopt)
  constructor
  · rw [← hw]
    refine ⟨p.length, (p.append r).length, by simp, by simp, ?_, ?_⟩
    · rw [Walk.getVert_append', ite_eq_left (by simp), Walk.getVert_append, ite_eq_right (lt_irrefl
    _)]
      simp
    · rw [Walk.getVert_append, ite_eq_right (lt_irrefl _)]
      simp
  · rw [hcost, hicost, ← hpr, walkCost_append, NNReal.coe_add, hclip,
      ← regCancel_linear_add μ t b u (vtx i x) (vtx j y)]
    ring

/-- A chord close to the forward direction in the unit sphere has bounded slope. -/
theorem regCancel_slope_le_two {t : ℝ} (ht : |t| ≤ 1) {z : Pt 1}
    (hz : 0 < ‖z‖) (hU : ‖pt2 1 t‖ ≤ 2)
    (hdir : ‖‖z‖⁻¹ • z - ‖pt2 1 t‖⁻¹ • pt2 1 t‖ ≤ 1 / 8) :
    |z.snd 0| ≤ 2 * z.fst := by
  let s := ‖pt2 1 t‖⁻¹
  have hs : (1 / 2 : ℝ) ≤ s := by
    have hpos : 0 < ‖pt2 1 t‖ :=
      zero_lt_one.trans_le (by simpa only [show (pt2 1 t).fst = 1 from rfl, abs_one] using
        stripCompare_abs_fst_le_norm (pt2 1 t))
    simpa only [s, one_div] using one_div_le_one_div_of_le hpos hU
  have hf := (stripCompare_abs_fst_le_norm _).trans hdir
  have hg := (stripCompare_abs_snd_le_norm _).trans hdir
  change |‖z‖⁻¹ * z.fst - s * 1| ≤ _ at hf
  change |‖z‖⁻¹ * z.snd 0 - s * t| ≤ _ at hg
  have ha : s - 1 / 8 ≤ ‖z‖⁻¹ * z.fst := by
    linarith only [(abs_le.mp hf).1]
  have hb : ‖z‖⁻¹ * |z.snd 0| ≤ s + 1 / 8 := by
    have hh := abs_add_le (‖z‖⁻¹ * z.snd 0 - s * t) (s * t)
    rw [sub_add_cancel, abs_mul (‖z‖⁻¹), abs_mul s,
      abs_of_nonneg (inv_nonneg.mpr hz.le), abs_of_nonneg (by linarith : 0 ≤ s)] at hh
    linarith only [hh, hg, mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ s)]
  apply le_of_mul_le_mul_left _ (inv_pos.mpr hz)
  rw [mul_left_comm]
  linarith only [ha, hb, hs]

end FPPLattice
