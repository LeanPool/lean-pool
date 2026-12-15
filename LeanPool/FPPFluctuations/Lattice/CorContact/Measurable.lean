/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorContact.Defs
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! Joint measurability and the two orders of integration for the contact count. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

theorem measurable_corExit (k N : ℤ) (f : ℤ → ℝ) (x : Vertex 1) :
    Measurable (fun ω : Config 1 => corExit k N f ω x) :=
  Measurable.iInf fun j : ℤ =>
    (measurable_corTimeIn (corStripEdges k 0 N) x (corVtx k N j)).coe_ereal_ennreal.add
      measurable_const

theorem measurableSet_corContact (k N : ℤ) (S T : Finset ℤ) (G H f : ℤ → ℝ)
    (p : Vertex 1) :
    MeasurableSet {v : ℝ × (ℝ × Config 1) | corContact k N S T G H f v.1 v.2.1 v.2.2 p} := by
  have hd (x y : Vertex 1) :
      Measurable (fun z : ℝ × (ℝ × Config 1) => (corTime k 0 N z.2.2 x y : EReal)) :=
    (measurable_corTimeIn (corStripEdges k 0 N) x y).coe_ereal_ennreal.comp
      (measurable_snd.comp measurable_snd)
  have hA (I : Set ℤ) (g : ℤ → ℝ) (l : ℝ × (ℝ × Config 1) → ℝ) (hl : Measurable l) (x : Vertex 1) :
      Measurable (fun z : ℝ × (ℝ × Config 1) => corArrival k N I g (l z) z.2.2 x) :=
    Measurable.iInf fun i : I =>
      (measurable_const.add hl).coe_real_ereal.add (hd (corVtx k 0 i) x)
  have h₁ := hA (↑S) G (fun _ => 0) measurable_const
  have h₂ := hA (↑T) H (fun z => z.2.1) (measurable_fst.comp measurable_snd)
  have hD (x : Vertex 1) :
      Measurable (fun z : ℝ × (ℝ × Config 1) => corArrivalMin k N (↑S) (↑T) G H z.2.1 z.2.2 x) :=
    (h₁ x).min (h₂ x)
  have hcost (x : Vertex 1) :
      Measurable (fun z : ℝ × (ℝ × Config 1) =>
        corArrivalMin k N (↑S) (↑T) G H z.2.1 z.2.2 x + corExit k N f z.2.2 x) :=
    (hD x).add ((measurable_corExit k N f x).comp (measurable_snd.comp measurable_snd))
  have hbest : Measurable (fun z : ℝ × (ℝ × Config 1) => corBest k N (↑S) (↑T) G H f z.2.1 z.2.2) :=
    Measurable.iInf fun x : {x : Vertex 1 // corInStrip k 0 N x} => hcost x
  have hh : Measurable (fun z : ℝ × (ℝ × Config 1) => (z.1 : EReal)) :=
    measurable_fst.coe_real_ereal
  simp only [corContact, Set.ofPred_and]
  refine MeasurableSet.inter (measurable_const.setOf)
    ((measurableSet_le (hcost p) (hbest.add hh)).inter ?_)
  have hw (x y : Vertex 1) :
      MeasurableSet {z : ℝ × (ℝ × Config 1) |
        corInStrip k 0 N x ∧ corInStrip k 0 N y ∧
        (corTime k 0 N z.2.2 p x : EReal) ≤ (z.1 : EReal) ∧
        (corTime k 0 N z.2.2 p y : EReal) ≤ (z.1 : EReal) ∧
        corArrival k N (↑S) G 0 z.2.2 x < corArrival k N (↑T) H z.2.1 z.2.2 x ∧
        corArrival k N (↑T) H z.2.1 z.2.2 y < corArrival k N (↑S) G 0 z.2.2 y} :=
    measurable_const.setOf.inter (measurable_const.setOf.inter
      ((measurableSet_le (hd p x) hh).inter ((measurableSet_le (hd p y) hh).inter
        ((measurableSet_lt (h₁ x) (h₂ x)).inter (measurableSet_lt (h₂ y) (h₁ y))))))
  have hUnion := MeasurableSet.iUnion (fun x => MeasurableSet.iUnion (hw x))
  simp only [← Set.ofPred_exists] at hUnion
  exact hUnion

theorem corContactMass_mono (P : Measure (Config 1)) (k N : ℤ) (S T : Finset ℤ)
    (G H f : ℤ → ℝ) : Monotone (corContactMass P k N S T G H f) := by
  intro h h' hh
  refine lintegral_mono fun c => tsum_le_tsum fun p => measure_mono ?_
  rintro ω ⟨hp, hcost, x, y, hx, hy, hxD, hyD, hxA, hyA⟩
  have he := EReal.coe_le_coe_iff.mpr hh
  exact ⟨hp, hcost.trans (add_le_add_right he _), x, y, hx, hy,
    hxD.trans he, hyD.trans he, hxA, hyA⟩

private theorem cor_measurableSet_contact_slice (k N : ℤ) (S T : Finset ℤ)
    (G H f : ℤ → ℝ) (h : ℝ) (p : Vertex 1) :
    MeasurableSet {z : ℝ × Config 1 | corContact k N S T G H f h z.1 z.2 p} :=
  measurable_prodMk_left (measurableSet_corContact k N S T G H f p)

private noncomputable def corContactCount (k N : ℤ) (S T : Finset ℤ)
    (G H f : ℤ → ℝ) (h : ℝ) (z : ℝ × Config 1) : ℝ≥0∞ :=
  ∑' p : Vertex 1, ({z : ℝ × Config 1 | corContact k N S T G H f h z.1 z.2 p}).indicator
    (fun _ => 1) z

theorem corContactMass_eq_lintegral (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (k N : ℤ) (S T : Finset ℤ) (G H f : ℤ → ℝ) (h : ℝ) :
    corContactMass P k N S T G H f h =
      ∫⁻ ω, ∑' p : Vertex 1, volume {c : ℝ | corContact k N S T G H f h c ω p} ∂P := by
  have hm := cor_measurableSet_contact_slice k N S T G H f h
  have hM : Measurable (corContactCount k N S T G H f h) :=
    Measurable.tsum fun p => measurable_const.indicator (hm p)
  calc
    _ = ∫⁻ c, ∫⁻ ω, corContactCount k N S T G H f h (c, ω) ∂P := by
      apply lintegral_congr
      intro c
      have hω (p : Vertex 1) :
          MeasurableSet {ω | corContact k N S T G H f h c ω p} :=
        measurable_prodMk_left (hm p)
      symm
      change (∫⁻ ω, ∑' p : Vertex 1, ({ω | corContact k N S T G H f h c ω p} :
        Set (Config 1)).indicator (fun _ => 1) ω ∂P) = _
      rw [lintegral_tsum (fun p => (measurable_const.indicator (hω p)).aemeasurable)]
      exact tsum_congr fun p => (lintegral_indicator_const (hω p) 1).trans (one_mul _)
    _ = ∫⁻ ω, (∫⁻ c : ℝ, corContactCount k N S T G H f h (c, ω)) ∂P :=
      lintegral_lintegral_swap hM.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro ω
      have hc (p : Vertex 1) :
          MeasurableSet {c : ℝ | corContact k N S T G H f h c ω p} :=
        measurable_prodMk_right (hm p)
      change (∫⁻ c, ∑' p : Vertex 1, ({c : ℝ | corContact k N S T G H f h c ω p} :
        Set ℝ).indicator (fun _ => 1) c) = _
      rw [lintegral_tsum (fun p => (measurable_const.indicator (hc p)).aemeasurable)]
      exact tsum_congr fun p => (lintegral_indicator_const (hc p) 1).trans (one_mul _)

end FPPLattice
