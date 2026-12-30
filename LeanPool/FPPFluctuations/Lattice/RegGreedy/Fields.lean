/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Probability.IdentDistrib
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Percolation.Lattice
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime

/-! A consecutive strip is read in coordinates relative to the starting vertex.
Its translated restriction has the reference strip law for each fixed height. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open CurvatureVariance.Infra.FPP
open CurvatureVariance.Infra.Percolation (latticeShift)
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem regGreedy_vtx_add (a x c y : ℤ) :
    vtx a x + vtx c y = vtx (a + c) (x + y) := by
  rfl

theorem regGreedy_shift_mem (a n x : ℤ) (e : stripEdgeSet 0 n) :
    (latticeShift (vtx a x)).mapEdgeSet e.val ∈ stripEdgeSet a (n + a) := by
  rcases e.property with ⟨hb, hf⟩
  change _ ∧ _
  simp only [coe_latticeShift_mapEdgeSet]
  constructor
  · intro z hz
    obtain ⟨u, hu, rfl⟩ := Sym2.mem_map.mp hz
    have H := hb u hu
    change a ≤ u.1 + a ∧ u.1 + a ≤ n + a
    omega
  · rintro ⟨c, hc, h⟩
    apply hf
    refine ⟨c - a, ?_, ?_⟩
    · rcases hc with hc | hc
      · exact Or.inl (sub_eq_zero.mpr hc)
      · apply Or.inr
        change c - a = n
        change c = n + a at hc
        omega
    · intro u hu
      have hh := h (u + vtx a x) (Sym2.mem_map.mpr ⟨u, hu, rfl⟩)
      change u.1 + a = c at hh
      omega

/-- Translate weights of a strip with faces at a and n + a back to the reference strip. -/
def regGreedyRead (a n x : ℤ) (f : stripEdgeSet a (n + a) → ℝ≥0)
    (e : stripEdgeSet 0 n) : ℝ≥0 :=
  f ⟨(latticeShift (vtx a x)).mapEdgeSet e.val, regGreedy_shift_mem a n x e⟩

theorem regGreedyRead_measurable (a n x : ℤ) : Measurable (regGreedyRead a n x) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

theorem regGreedy_restrict_measurable (a b : ℤ) : Measurable (stripRestrict a b) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

theorem regGreedyRead_restrict (a n x : ℤ) (ω : Config 1) :
    regGreedyRead a n x (stripRestrict a (n + a) ω) =
      stripRestrict 0 n (translate (vtx a x) ω) := rfl

theorem regGreedyRead_identDistrib (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F) (a n x : ℤ) :
    IdentDistrib (regGreedyRead a n x ∘ stripRestrict a (n + a)) (stripRestrict 0 n) P P :=
  identDistrib_comp_translate (IsIIDWeights.measurePreserving_translate hP (vtx a x))
    (regGreedy_restrict_measurable 0 n)

/-- Extend a reference strip field by zero off the strip to evaluate passage times. -/
noncomputable def regGreedyExtend (n : ℤ) (f : stripEdgeSet 0 n → ℝ≥0) : Config 1 := by
  classical
  exact fun e => if he : e ∈ stripEdgeSet 0 n then f ⟨e, he⟩ else 0

theorem regGreedyExtend_measurable (n : ℤ) : Measurable (regGreedyExtend n) := by
  classical
  refine measurable_pi_iff.mpr fun e => ?_
  by_cases h : e ∈ stripEdgeSet 0 n
  · simpa only [regGreedyExtend, dite_eq_left h] using (measurable_pi_apply (⟨e, h⟩ : stripEdgeSet
    0 n))
  · simpa only [regGreedyExtend, dite_eq_right h] using (measurable_const (a := (0 : ℝ≥0)))

theorem regGreedy_cost_extend_restrict (μ : PtNorm 1) (t b : ℝ) {n : ℤ} (hn : 0 ≤ n)
    (y : ℤ) (ω : Config 1) :
    regStripCost μ t b 0 n 0 y (regGreedyExtend n (stripRestrict 0 n ω)) =
      regStripCost μ t b 0 n 0 y ω := by
  classical
  simp only [regStripCost, min_eq_left hn, max_eq_right hn]
  rw [stripTime_congr (ω' := ω) (fun e he => by
    simp only [regGreedyExtend, dite_eq_left he, stripRestrict])]

theorem regGreedy_flat_extend_restrict (μ : PtNorm 1) (t b : ℝ) {n : ℤ} (hn : 0 ≤ n)
    (ω : Config 1) :
    regFlat μ t b 0 n 0 (regGreedyExtend n (stripRestrict 0 n ω)) =
      regFlat μ t b 0 n 0 ω := by
  simp only [regFlat, regGreedy_cost_extend_restrict μ t b hn]

theorem regGreedy_cost_translate (μ : PtNorm 1) (t b : ℝ) (a : ℤ) {n : ℤ} (hn : 0 ≤ n)
    (x y : ℤ) (ω : Config 1) :
    regStripCost μ t b 0 n 0 y (translate (vtx a x) ω) =
      regStripCost μ t b a (n + a) x (x + y) ω := by
  have ha : a ≤ n + a := by omega
  have hlin : regLinear μ t b (vtx 0 0) (vtx n y) =
      regLinear μ t b (vtx a x) (vtx (n + a) (x + y)) := by
    simp only [regLinear_vtx, Int.cast_add, Int.cast_zero]
    ring
  simp only [regStripCost, min_eq_left hn, max_eq_right hn, min_eq_left ha, max_eq_right ha,
    ite_eq_left hn, ite_eq_left ha, stripTime_translate, regGreedy_vtx_add, zero_add, hlin,
    show (vtx a x).1 = a from rfl, add_comm y x]

end FPPLattice
