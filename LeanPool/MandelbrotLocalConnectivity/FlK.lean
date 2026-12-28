/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SfM
public import LeanPool.MandelbrotLocalConnectivity.ArcFromA
public import LeanPool.MandelbrotLocalConnectivity.ArcCntB
public import LeanPool.MandelbrotLocalConnectivity.CoreAD
public import LeanPool.MandelbrotLocalConnectivity.CaraC
public import LeanPool.MandelbrotLocalConnectivity.PlaneRestB
public import LeanPool.MandelbrotLocalConnectivity.QuadMapC
public import LeanPool.MandelbrotLocalConnectivity.UzD

/-!
# From an embedded rectangle to a class with a canonical rectangle

* `canonical'`: `CanonProof.canonicalComplete`, with all its hypotheses proved.
* `arc_of_rect`: a rectangle of width `W`, embedded in a disk with holes, that joins two different
  holes, gives a class `b : Arc P h` with `W ≤ b.wid`, and all its vertical lines are in this
  class.
* `rect_of_wide`: a class with `2 < b.wid` has a canonical rectangle, `Rect b' (b.wid - 2) Φ`, for
  an equivalent `b'`.
-/

public section

open Set Filter Topology Complex Metric Function MeasureTheory

namespace MLC.Fl
open MLC.CanonProof MLC.Funnel MLC.CoverFacts MLC.Surf

theorem canonical' : CanonicalComplete 53 :=
  by
  have h1 := Unif.riemannMapping Uz.planeUnif schoenflies
  exact
    canonicalComplete h1 QuadMap.quadMap Uz.planeUnif (CoreA.coreArea (extRiemann h1))
      (ArcFrom.arcCount Sf.arcBound_all ArcCnt.punctRank
        (PlaneRest.collapseFact h1 (Cara.caratheodory schoenflies)))

section
variable {p : ℕ} [NeZero p] {U : Set ℂ} {K : ZMod p → Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}

/-- the system of all ends -/
lemma exists_sys (H : Holes U K)
    (hA : ∀ i, Height.AnnularCover U (⋃ i, K i) (K i) (h i) (P i)) :
    ∃ h₀ P₀, Sys (U \ ⋃ i, K i) (allF U K) (allP P P₀) (allh h h₀) :=
  by
  have h1 := Unif.riemannMapping Uz.planeUnif schoenflies
  obtain ⟨h₀, P₀, O⟩ := outerCoverExists Uz.planeUnif h1 U p K H
  exact ⟨h₀, P₀, sys H (extRiemann h1) hA O⟩

end

end MLC.Fl
