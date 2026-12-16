/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Assignment
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.LayerBands
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Midpoints
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Windows

/-! The two fields agree on the pieces interchanged between a band and a window (pl:4885–4894). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice Set

private theorem splice_changeRegion_kind {t r W D : ℝ} {o : Vertex 1} {c : RCoord}
    (hc : c ∈ changeRegion t r W D o) : c.1 = WeightKind.primary := by
  simp only [changeRegion, mem_union, primarySlab, mem_ofPred_eq] at hc
  rcases hc with ((h | h) | h) | h <;> exact h.1

private theorem splice_notMem_changeRegion {t r W D : ℝ} {o a : Vertex 1}
    (c : Bool × RCoord) (hc : c.2.1 = WeightKind.secondary) :
    c ∉ pairRegion (changeRegion t r W D o) a := by
  rintro (⟨_, h⟩ | ⟨_, h⟩)
  · exact WeightKind.noConfusion (hc.symm.trans (splice_changeRegion_kind h))
  · have hh : ((coordShift a).symm c.2).1 = WeightKind.primary := splice_changeRegion_kind h
    change c.2.1 = WeightKind.primary at hh
    exact WeightKind.noConfusion (hc.symm.trans hh)

private theorem splice_assignment_congr_secondary {C H : Set RCoord} {a : Vertex 1}
    (e f : Bool) (z z' ζ : PairSample)
    (hz : ∀ c : Bool × RCoord, c.2.1 = WeightKind.secondary → z' c = z c)
    (x : Edge 1) :
    secondaryField (assignment C a e f (completion H a z' ζ)) x =
      secondaryField (assignment C a e f (completion H a z ζ)) x := by
  have hr (c : Bool × RCoord) (hc : c.2.1 = WeightKind.secondary) :
      completion H a z' ζ c = completion H a z ζ c := by
    change refill (pairRegion H a) z' ζ c = refill (pairRegion H a) z ζ c
    by_cases h : c ∈ pairRegion H a
    · simp only [refill_apply_of_mem _ _ h]
    · simp only [refill_apply_of_notMem _ _ h, hz c hc]
  change (if e = f then completion H a z' ζ else regionSwap C a (completion H a z' ζ))
      (e, (WeightKind.secondary, x)) =
    (if e = f then completion H a z ζ else regionSwap C a (completion H a z ζ))
      (e, (WeightKind.secondary, x))
  split
  · exact hr _ rfl
  · apply hr
    change (regionSwapFun C a (e, (WeightKind.secondary, x))).2.1 = WeightKind.secondary
    unfold regionSwapFun
    split
    · rfl
    · split <;> rfl

/-- The primary and secondary weights on an aligned edge in the annulus agree with the
original sample. The layer bounds exclude all four row supports. -/
theorem splice_annulus_weights (t r W h D : ℝ) (L d : ℕ) {s : ℕ}
    (hL : (L : ℝ) ≠ 0) (hrs : r = 2 * s * L)
    (o ō : Site) (e f : Bool) (z z' ζ : PairSample) (box : Fin 4 → Set (Vertex 1))
    (hchange : ∀ c, c ∉ pairRegion (changeRegion t r W D (siteVertex L d o))
      (siteShift L d o ō) → z' c = z c) :
    let a := siteShift L d o ō
    let C := scaledBox t r W 1 D (siteVertex L d o)
    let H := scaledBox t r W h D (siteVertex L d o)
    let ω := assignment C a e f (completion H a z' ζ)
    let oe := pairSite o ō e
    let of := pairSite o ō f
    (∀ i : Fin 4, ∀ x ∈ edgesWithin L (box i),
      x ∈ layerBand L (rowCut L r oe i) (rowCut L r oe i + rowLayers L r i)) →
    (∀ x : Edge 1, (∀ i, x ∉ edgesWithin L (box i)) →
      primaryField ω x = primaryField (assignment C a e f (completion H a z ζ)) x) →
    ∀ x : Edge 1,
      (f, (WeightKind.primary, x)) ∈ pairRegion C a →
      (f, (WeightKind.primary, x)) ∉ pairRegion H a →
      let y := edgeShift (siteShift L d of oe) x
      scaledCut L r oe (-1 / 2) ≤ layerOf L y →
      layerOf L y < scaledCut L r oe (1 / 2) →
      primaryField ω y = primaryField (sampleOf f z) x ∧
        secondaryField ω y = secondaryField (sampleOf f z) x := by
  dsimp only
  intro hbox hprimary x hC hH
  let a := siteShift L d o ō
  let C := scaledBox t r W 1 D (siteVertex L d o)
  let H := scaledBox t r W h D (siteVertex L d o)
  let oe := pairSite o ō e
  let of := pairSite o ō f
  let y := edgeShift (siteShift L d of oe) x
  intro hlo hhi
  have hS := upper_siteShift_between L d o ō e f
  have hkind (B : Set RCoord) (j j' : WeightKind)
      (hB : ∀ c c' : RCoord, c.2 = c'.2 → (c ∈ B ↔ c' ∈ B)) :
      (f, (j, x)) ∈ pairRegion B a ↔ (f, (j', x)) ∈ pairRegion B a := by
    cases f
    · simpa only [pairRegion, mem_ofPred_eq, Bool.false_eq_true, and_true, false_and,
        or_false, true_and] using hB (j, x) (j', x) rfl
    · simpa only [pairRegion, mem_ofPred_eq, Bool.true_eq_false, false_and,
        false_or, true_and] using hB ((coordShift a).symm (j, x)) ((coordShift a).symm (j', x)) rfl
  have hC₂ : (f, (WeightKind.secondary, x)) ∈ pairRegion C a :=
    (hkind C .primary .secondary (fun c c' he => by simp only [C, scaledBox, mem_ofPred_eq, he])).mp
    hC
  have hH₂ : (f, (WeightKind.secondary, x)) ∉ pairRegion H a :=
    fun hh => hH ((hkind H .primary .secondary
      (fun c c' he => by simp only [H, scaledBox, mem_ofPred_eq, he])).mpr hh)
  have read (j : WeightKind) (hCj : (f, (j, x)) ∈ pairRegion C a)
      (hHj : (f, (j, x)) ∉ pairRegion H a) :
      assignment C a e f (completion H a z ζ) (j, y) = sampleOf f z (j, x) := by
    rw [show (j, y) = coordShift ((if e then a else 0) - (if f then a else 0)) (j, x) by
      change (j, edgeShift (siteShift L d of oe) x) = _
      rw [show siteShift L d of oe = _ from hS]
      rfl]
    exact upper_assignment_inside_translate a e f z ζ (j, x) hCj hHj
  constructor
  · refine (hprimary y (fun i hi => ?_)).trans (read .primary hC hH)
    exact upper_middle_not_rowBand s oe hL hrs y hlo hhi i (hbox i y hi)
  · exact (splice_assignment_congr_secondary e f z z' ζ
      (fun c hc => hchange c (splice_notMem_changeRegion c hc)) y).trans (read .secondary hC₂ hH₂)

end FPPCurvature
