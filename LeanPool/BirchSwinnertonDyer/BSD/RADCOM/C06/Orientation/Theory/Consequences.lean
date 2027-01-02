/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Frame.Raw
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Tagged
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Split.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Saturation.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.FullScale
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Ren.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Orientation.Face
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Orientation.Theory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Orientation.AlignProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Orientation.Syn.Synthesis

/-! # Consequences of `AlignTheory`, `SynthesisTheory` -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Ori
open Sheet
open scoped Quaternion

instance orientation : Orientation where
  tests := fun T => fun C => fun seed => SynthesisTheory.tests T C (AlignTheory.anchors T C seed)

end OAI.NumberTheory.BSD.RADCOM.Ori
