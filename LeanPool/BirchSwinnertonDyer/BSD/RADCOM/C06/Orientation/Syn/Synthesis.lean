/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Orientation.Theory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Orientation.PDClosure
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Word
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Core
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Orientation.Syn.Palette
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Orientation.Syn.Compose
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Orientation.Syn.Tests
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Orientation.ClosureProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Proof.Laws
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.WordFamily
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Word.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Core.Consequences

/-!
# The palette contains all unit labels between any two colors

We have all labels from M to M, and the label 1 from E to M.
Use reversal and composition.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Ori

open Sheet Pen Syn
open scoped Quaternion

public instance synthesisTheory :
    SynthesisTheory where
  tests := fun _ => fun _ => fun anchors => by
    obtain ⟨a,h⟩ := live_page anchors
    refine Syn.tests h fun c d q hq => ?_
    have src (b : Color) : Has a b .M 1 := by
      cases b with
      | E => exact ⟨a.pick .E, by simp, h.val_x⟩
      | M => exact has_mm h norm_one
    have tgt : Has a .M d 1 := by
      simpa using has_rev h norm_one (src d)
    have half : Has a c .M q := by
      simpa using has_mul h hq norm_one (has_mm h hq) (src c)
    simpa using has_mul h norm_one hq tgt half

end OAI.NumberTheory.BSD.RADCOM.Ori
