/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Law.Tools
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Energy.EIContinuity
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Geom.WidthBasic

/-! # Proofs of the two-law tools -/

namespace OAI.NumberTheory.BSD.RADCOM.C05.Law

public instance tools : Tools where
  width_nonneg b x s := b.width_nonneg x s
  opt h k := h.continuous_opt_sq k

end OAI.NumberTheory.BSD.RADCOM.C05.Law
