/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Coord.BandFrame
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Coord.Frames
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.Det
import all LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Coord.Frames -- access our choice of frame
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.WidthBasic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Coord.FrameAPI
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Coord.FrameProof

/-! # Consequences of `FrameAPI` -/

public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open AG Filter

namespace Curve

variable (E : Curve) {A : HMat ℕ} {s : Finset ℕ}
variable (h : A.Width s) (hp : A.PosDefOn s)

include h hp

theorem frame_good :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ D in divFilter,
      (E.frame A D).Good E (E.dLine D A) s.card C D :=
  FrameAPI.ok E h hp

theorem frame_for :
    ∀ᶠ D in divFilter, (E.frame A D).frame.For (E.dLine D A) := by
  obtain ⟨_,_,H⟩ := E.frame_good h hp
  exact H.mono fun _ hd => hd.toFor

theorem frame_over :
    ∀ᶠ D in divFilter, (E.frame A D).frame.Over iField := by
  obtain ⟨_,_,H⟩ := E.frame_good h hp
  exact H.mono fun _ hd => hd.toOver

theorem frame_loss_good {p} (hgood : E.Good p) :
    ∀ᶠ D in divFilter, ∀ v : Abs (some p),
      (E.frame A D).frame.Loss v (E.dLine D A) 1 := by
  obtain ⟨_,_,H⟩ := E.frame_good h hp
  exact H.mono fun _ hd => hd.loss_good hgood

end Curve
end OAI.NumberTheory.BSD.RADCOM
