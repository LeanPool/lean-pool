/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Moment.Main
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.DToE
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Frames.Proof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Moment.MomentPf
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Spectrum.Shear.Main
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Stage C to Stage E

Main Gram assembly: independent single-word spectra suffice,
using the moment comparison for each, then DToE (the part not
requiring sample data).
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open Sheet

/-- Task class for passing from stage C to stage E: producing frames from single-word spectra via
moment comparison. -/
class CToE : Prop where
  exists_frames {u : Ultrafilter ℕ} {C D : Sheet}
      [C.Ab] [C.Tensor] [C.Rectangle] [C.Biexact] [C.PureRects]
      [C.Length] [C.ProductLength] [C.Complete] [C.Linear KB] [C.Compatible KB]
      [D.Ab] [D.Tensor] [D.Rectangle] [D.Biexact] [D.PureRects]
      [D.Length] [D.ProductLength] [D.Complete] [D.Linear KB] [D.Compatible KB]
      [D.Linear ℂ] [D.Compatible ℂ] [D.Tower KB ℂ]
      {F : (UP u (fun _ => C)).Map D} [F.Total] [F.PP] [F.Sym]
      [F.IsEquiv] [F.LengthPreserving] [F.Linear KB]
      {β : Beta} {S : Finset TBin} [Nonempty S] {s : ℕ → Sample C β}
      {w : Step F β} {L : Label w.l.tgt.End GVal}
      (hu : (u : Filter ℕ) ≤ Filter.atTop) (hs : Sample.ValidSeq u S s)
      (hw : w.Valid s) (hl : GradeStep S s w L)
      {A p Q} (hq : OpStep S s w L A p Q)
      {a : ℕ} (ha : 0 < a) (hb : (β : ℝ) = (a : ℝ)⁻¹)
      {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (hc : Fintype.card I = 4*a) :
    ∃ e : StageE w.l.tgt a I, e.Valid w.cen.words Q

instance cToE : CToE where
  exists_frames hu hs hw hl _ _ _ hq _ ha hb _ _ _ _ hc := by
    choose J ht hcorr hshear using
      Spectrum.Theorem.exists_label hw.cen hw.unc.toLaw hl.coupled hq.rich
    refine DToE.exists_frames ha hb hw.cen hq.rich (j := ⟨J⟩)
      ⟨hcorr, ht, hl.coupled.grade.gradeLaw, fun i => ?_⟩ hc
    exact MomentTheorem.expected hu hs hw hl hq (ht i) (hcorr i) (hshear i)

end OAI.NumberTheory.BSD.RADCOM.C11
