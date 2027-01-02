/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Builder.WhiskeringTask
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Builder.WhiskerExist
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Builder.WhiskerTensor

/-!
# Whiskering service
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

instance whiskering_available : Whiskering.Available where
  hasExtension h r := by
    obtain ⟨l⟩ := h.exists_lift
    exact l.hasExtension r

end OAI.NumberTheory.BSD.RADCOM.Builder
