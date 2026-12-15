/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Stability.Compare.Defs
public import LeanPool.FPPFluctuations.Curvature.Stability.Box.Defs
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.IntLocalEvent
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Api
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Locality, finiteness, and inclusion of the transverse boxes used for comparison. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph MeasureTheory Set
open scoped NNReal ENNReal

theorem compare_lineOffset_sub_center (t h h' : ℝ) (x : Vertex 1) :
    lineOffset t h x - (h' - h) = lineOffset t h' x := by
  unfold lineOffset
  ring

theorem compare_lineOffset_sub_vertex (t h : ℝ) (x y : Vertex 1) :
    lineOffset t h y - lineOffset t h x = lineOffset t 0 (y - x) := by
  simp only [lineOffset, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
  ring

theorem compare_bandBox_finite (t h : ℝ) (a : ℤ) (s : ℕ) (w : ℝ) :
    (bandBox t h a s w).Finite := by
  have heq : bandBox t h a s w = intWindowEdgeSet a (a + s) t 1 w h zero_lt_one := by
    ext e
    change (e ∈ stripEdgeSet a (a + s) ∧ ∀ x ∈ (e : Sym2 (Vertex 1)),
      |(x.2 0 : ℝ) - h - t * x.1| ≤ w) ↔
      (e ∈ stripEdgeSet a (a + s) ∧ ∀ x ∈ (e : Sym2 (Vertex 1)),
        |((x.2 0 : ℝ) - t * x.1) / 1 - h| ≤ w)
    simp only [div_one]
    simp_rw [show ∀ x : Vertex 1, (x.2 0 : ℝ) - h - t * x.1 =
      (x.2 0 : ℝ) - t * x.1 - h from fun x => by ring]
  rw [heq]
  exact intWindowEdgeSet_finite a (a + s) t 1 w h zero_lt_one

theorem compare_bandBox_subset {t h h' w w' : ℝ} {a a' : ℤ} {s s' : ℕ}
    (ha : a ≤ a') (hb : a' + s' ≤ a + s) (hw : |h' - h| + w' ≤ w) :
    bandBox t h' a' s' w' ⊆ bandBox t h a s w := by
  intro e he
  refine ⟨stripEdgeSet_mono ha hb he.1, fun x hx => ?_⟩
  have heq : lineOffset t h x = lineOffset t h' x + (h' - h) := by
    linarith only [compare_lineOffset_sub_center t h h' x]
  rw [heq]
  calc
    _ ≤ |lineOffset t h' x| + |h' - h| := abs_add_le ..
    _ ≤ w' + |h' - h| := add_le_add_left (he.2 x hx) _
    _ ≤ w := by rwa [add_comm]

theorem compare_bandBox_disjoint_of_columns {t h h' w w' : ℝ} {a a' : ℤ} {s s' : ℕ}
    (hcol : a + s ≤ a') : Disjoint (bandBox t h a s w) (bandBox t h' a' s' w') := by
  refine Set.disjoint_left.mpr fun e he he' => he.1.2 ⟨a + s, Or.inr rfl, fun x hx => ?_⟩
  exact le_antisymm (he.1.1 x hx).2 (hcol.trans (he'.1.1 x hx).1)

theorem compare_bandBox_disjoint_of_centers {t h h' w w' : ℝ} {a a' : ℤ} {s s' : ℕ}
    (hsep : w + w' < |h' - h|) : Disjoint (bandBox t h a s w) (bandBox t h' a' s' w') := by
  refine Set.disjoint_left.mpr ?_
  rintro ⟨e, he⟩ h₁ h₂
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hx₁ := h₁.2 x (Sym2.mem_mk_left x y)
    have hx₂ := h₂.2 x (Sym2.mem_mk_left x y)
    have heq : h' - h = lineOffset t h x - lineOffset t h' x := by
      linarith only [compare_lineOffset_sub_center t h h' x]
    exact hsep.not_ge (heq ▸ (abs_sub _ _).trans (add_le_add hx₁ hx₂))

theorem compare_walk_darts_mem_bandBox {t h w : ℝ} {a : ℤ} {s : ℕ} {x y : Vertex 1}
    {π : (latticeGraph 1).Walk x y} (hstrip : IsStripWalk a (a + s) π)
    (hwidth : ∀ z ∈ π.support, |lineOffset t h z| ≤ w) :
    ∀ d ∈ π.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ bandBox t h a s w := by
  intro d hd
  refine ⟨hstrip d hd, fun z hz => hwidth z ?_⟩
  exact Walk.mem_support_of_mem_edges (List.mem_map_of_mem hd) hz

theorem compare_bandCrossing_isStripWalk {a : ℤ} {s : ℕ} {x y : Vertex 1}
    {π : (latticeGraph 1).Walk x y} (hs₀ : 0 < s) (hπ : IsBandCrossing a s π) :
    IsStripWalk a (a + s) π := by
  obtain ⟨_, hx, hy, hs⟩ := hπ
  intro d hd
  have hz (z : Vertex 1) (hz : z ∈ d.edge) : z ∈ π.support :=
    Walk.mem_support_of_mem_edges (List.mem_map_of_mem hd) hz
  refine ⟨fun z hz' => ?_, ?_⟩
  · rcases hs z (hz z hz') with h | rfl | rfl <;> omega
  · rintro ⟨c, hc, he⟩
    have hc' : c = a ∨ c = a + s := hc
    have hends (z : Vertex 1) (hm : z ∈ d.edge) : z = x ∨ z = y := by
      rcases hs z (hz z hm) with h | h | h
      · have := he z hm
        omega
      · exact Or.inl h
      · exact Or.inr h
    have hcol := (he d.fst (Sym2.mem_mk_left _ _)).trans
      (he d.snd (Sym2.mem_mk_right _ _)).symm
    rcases hends d.fst (Sym2.mem_mk_left _ _) with h₁ | h₁ <;>
      rcases hends d.snd (Sym2.mem_mk_right _ _) with h₂ | h₂
    · exact d.adj.ne (h₁.trans h₂.symm)
    · rw [h₁, h₂] at hcol
      omega
    · rw [h₁, h₂] at hcol
      omega
    · exact d.adj.ne (h₁.trans h₂.symm)

theorem compare_boxEvent_measurable (μ : PtNorm 1) (t h : ℝ)
    (Adm : (x y : Vertex 1) → (latticeGraph 1).Walk x y → Prop)
    (B L : ℝ) (l : ℕ) (a : ℤ) (s : ℕ) :
    MeasurableSet (boxEvent μ t h Adm B L l a s) := by
  simp only [boxEvent, Set.ofPred_forall, Set.ofPred_exists, Set.ofPred_and]
  refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun y =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun π => (MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter ((MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun _ => MeasurableSet.const _).inter ?_))
  exact measurableSet_le ((Infra.FPP.measurable_walkCost_real π).sub_const _) measurable_const

theorem compare_boxEvent_isLowerSet (μ : PtNorm 1) (t h : ℝ)
    (Adm : (x y : Vertex 1) → (latticeGraph 1).Walk x y → Prop)
    (B L : ℝ) (l : ℕ) (a : ℤ) (s : ℕ) :
    IsLowerSet (boxEvent μ t h Adm B L l a s) := by
  intro ω' ω hle hω x y hx hy hx' hy'
  obtain ⟨π, hAdm, hstrip, hw, hcost⟩ := hω x y hx hy hx' hy'
  exact ⟨π, hAdm, hstrip, hw,
    (sub_le_sub_right (NNReal.coe_le_coe.mpr (walkCost_mono hle π)) _).trans hcost⟩

theorem compare_boxEvent_congr (μ : PtNorm 1) (t h : ℝ)
    (Adm : (x y : Vertex 1) → (latticeGraph 1).Walk x y → Prop)
    (B L : ℝ) (l : ℕ) (a : ℤ) (s : ℕ) {ω ω' : Config 1}
    (he : ∀ e ∈ bandBox t h a s (L * scaleW μ l t), ω e = ω' e) :
    ω ∈ boxEvent μ t h Adm B L l a s ↔ ω' ∈ boxEvent μ t h Adm B L l a s := by
  have forward (η η' : Config 1)
      (hwts : ∀ e ∈ bandBox t h a s (L * scaleW μ l t), η e = η' e)
      (hη : η ∈ boxEvent μ t h Adm B L l a s) : η' ∈ boxEvent μ t h Adm B L l a s := by
    intro x y hx hy hx' hy'
    obtain ⟨π, hp, hs, hw, hc⟩ := hη x y hx hy hx' hy'
    have hcost : walkCost η π = walkCost η' π := by
      apply Infra.FPP.walkCost_congr η π
      intro e he
      obtain ⟨d, hd, de⟩ := List.mem_map.mp he
      have hh := compare_walk_darts_mem_bandBox hs hw d hd
      exact hwts e ((Subtype.ext de : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e) ▸ hh)
    exact ⟨π, hp, hs, hw, by simpa only [reducedCost, hcost] using hc⟩
  exact ⟨forward ω ω' he, forward ω' ω fun e hem => (he e hem).symm⟩

end FPPCurvature
