/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.PowCopy.Defs
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! The separated-switch event is measurable in the lag and the original field. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

/-- The switch uses a countable union over its actual starts, terminal, walk and switch index. -/
theorem powSave_measurableSet_switch (n : ℕ) (sep : ℝ) (I J : Finset ℤ) (g₁ g₂ f : ℤ → ℝ) :
    MeasurableSet {z : ℝ × Config 1 | PowSwitch n sep z.2 I J g₁ g₂ f z.1} := by
  classical
  have hd (x y : Vertex 1) : Measurable (fun z : ℝ × Config 1 => stripTime 0 n z.2 x y) :=
    (measurable_stripTime 0 n x y).comp measurable_snd
  have hlag : Measurable (fun z : ℝ × Config 1 => (z.1 : EReal)) := measurable_fst.coe_real_ereal
  have hA (I : Finset ℤ) (g : ℤ → ℝ) (x : Vertex 1) :
      Measurable (fun z : ℝ × Config 1 => famArrival n z.2 I g x) := by
    unfold famArrival
    exact Measurable.iInf fun i : ℤ => Measurable.iInf_Prop (i ∈ I) <|
      (hd (vtx 0 i) x).coe_ereal_ennreal.const_add _
  have hU (I : Finset ℤ) (g : ℤ → ℝ) : Measurable (fun z : ℝ × Config 1 => famMin n z.2 I g f) := by
    unfold famMin
    exact Measurable.iInf fun i : ℤ => Measurable.iInf_Prop (i ∈ I) <| Measurable.iInf fun j : ℤ =>
      ((hd (vtx 0 i) (vtx n j)).coe_ereal_ennreal.const_add (g i : EReal)).add_const (f j : EReal)
  unfold PowSwitch
  dsimp only
  rw [ofPred_and, ofPred_and]
  refine (measurableSet_lt ((hU I g₁).add_const _) ((hU J g₂).add hlag)).inter
    ((measurableSet_lt ((hU J g₂).add hlag) ((hU I g₁).add_const _)).inter ?_)
  simp only [ofPred_exists]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun y =>
    MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun r => ?_
  by_cases h : i ∈ I ∧ j ∈ J ∧ sep ≤ (j : ℝ) - i ∧ r < q.length ∧ IsStripWalk 0 n q ∧ q.IsPath
  · obtain ⟨hi, hj, hsep, hr, hq, hp⟩ := h
    simp only [hi, hj, hsep, hr, hq, hp, true_and, ofPred_and]
    have hc : Measurable (fun z : ℝ × Config 1 => (walkCost z.2 q : ℝ≥0∞)) :=
      (measurable_walkCost q).coe_nnreal_ennreal.comp measurable_snd
    have hreal : Measurable (fun z : ℝ × Config 1 => ((g₂ j + (walkCost z.2 q : ℝ) + f y : ℝ) :
      EReal)) :=
      (((measurable_walkCost_real q).comp measurable_snd).const_add (g₂ j) |>.add_const (f
        y)).coe_real_ereal
    refine (measurableSet_eq_fun hc (hd (vtx 0 j) (vtx n y))).inter
      ((measurableSet_le hreal ((hU J g₂).add_const _)).inter ?_)
    have hfam : MeasurableSet {z : ℝ × Config 1 | ∀ w ∈ q.support, famArrival n z.2 J g₂ w =
        (stripTime 0 n z.2 (vtx 0 j) w : EReal) + ↑(g₂ j)} := by
      rw [ofPred_forall]
      refine MeasurableSet.iInter fun w => ?_
      by_cases hw : w ∈ q.support
      · simp only [hw, true_implies]
        exact measurableSet_eq_fun (hA J g₂ w) ((hd (vtx 0 j) w).coe_ereal_ennreal.add_const _)
      · simp only [hw, false_implies, ofPred_true, MeasurableSet.univ]
    have hpre : MeasurableSet {z : ℝ × Config 1 | ∀ k ≤ r,
        PowStrictSecond n I J g₁ g₂ z.1 z.2 (q.getVert k)} := by
      rw [ofPred_forall]
      refine MeasurableSet.iInter fun k => ?_
      by_cases hk : k ≤ r
      · simp only [hk, true_implies, PowStrictSecond]
        exact measurableSet_lt ((hA J g₂ _).add hlag) (hA I g₁ _)
      · simp only [hk, false_implies, ofPred_true, MeasurableSet.univ]
    have hpost : MeasurableSet {z : ℝ × Config 1 | ∀ k, r < k → k ≤ q.length →
        PowStrictFirst n I J g₁ g₂ z.1 z.2 (q.getVert k)} := by
      rw [ofPred_forall]
      refine MeasurableSet.iInter fun k => ?_
      by_cases hk : r < k ∧ k ≤ q.length
      · simp only [hk.1, hk.2, true_implies, PowStrictFirst]
        exact measurableSet_lt (hA I g₁ _) ((hA J g₂ _).add hlag)
      · simp only [← and_imp, hk, false_implies, ofPred_true, MeasurableSet.univ]
    exact hfam.inter (hpre.inter (hpost.inter
      (measurableSet_eq_fun (hA I g₁ _) ((hd (vtx 0 i) _).coe_ereal_ennreal.add_const _))))
  · convert MeasurableSet.empty (α := ℝ × Config 1) using 1
    ext z
    simp only [mem_ofPred_eq, notMem_empty, iff_false]
    exact fun hh => h ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2.1⟩

end FPPLattice
