/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.StageE
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.Plane
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Spectrum.Correct
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Spectrum.Expected
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.ProductDefs

/-! # Albums of labels and the step from stage D to stage E -/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.C11

section

variable {C : Sheet} [C.Tensor] [C.Length] [C.Ranked]

/-- A family of labels on the word objects of `W`, one for each finite nonempty index type. -/
structure Album (W : C.Ob) where
  /-- The label on endomorphisms of the word object over `I`, with values in `SVal I`. -/
  spec (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Label (W.word I).End (SVal I)

variable [C.Ab] [C.Linear KB] {W : C.Ob} {β : Beta}

/-- Every label of the album is correct for the word operators and the plane. -/
def Album.Correct (j : Album W) (w : Plane β W) (P : WordOps W) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I],
    Spectrum.Correct P w (j.spec I)

/-- Validity of an album: correct and tagged spectra, a grade law and the expected moments. -/
structure Album.Valid (j : Album W) (w : Plane β W) (P : WordOps W)
    (L : Label W.End GVal) : Prop where
  correct : j.Correct w P
  tagged (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Spectrum.Tagged L (j.spec I)
  grade : GradeLaw (β:ℝ)⁻¹ L.law id
  expected (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Spectrum.Expected β (j.spec I).law

end

/-- Task class producing frames from a valid album when `β` is the reciprocal of a positive integer.
-/
class DToE : Prop where
  exists_frames {C : Sheet} [C.Ab] [C.Tensor] [C.Biexact] [C.Rectangle] [C.PureRects]
      [C.Length] [C.ProductLength] [C.Complete] [C.Linear KB] [C.Compatible KB]
      {a : ℕ} {β : Beta} (ha : 0 < a) (hb : (β:ℝ) = (a:ℝ)⁻¹)
      {W : C.Ob} {w : Plane β W} {P : WordOps W} {L : Label W.End GVal}
      {j : Album W} (hw : w.Valid) (hP : P.Rich w.words) (hj : j.Valid w P L)
      {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (hc : Fintype.card I = 4*a) :
    ∃ e : StageE W a I, e.Valid w.words P

end OAI.NumberTheory.BSD.RADCOM.C11
