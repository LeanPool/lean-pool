/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.FrameBridge.Output
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.FrameBridge.Extraction
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Frames.Theorem
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.FrameBridge.Gap
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.FrameBridge.Zoom
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.FrameBridge.Sharp
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.EI.GradedProof

/-!
# The frame extraction
-/

universe u

namespace OAI.NumberTheory.BSD.RADCOM.FrameBridge

public instance extraction_provided : Extraction.{u} :=
  FrameBridge.extraction.{u} Frames.frames.{u, max 1 u, 0}

end OAI.NumberTheory.BSD.RADCOM.FrameBridge
