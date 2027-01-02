/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.CohDefs
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.Saturation

/-!
# Degree axioms on bundles
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

/-- The `hi` value of the degree structure of `A`. -/
abbrev hi (W : Coh) (A : W.C.Ob) := (W.D A).hi
/-- The `lo` value of the degree structure of `A`. -/
abbrev lo (W : Coh) (A : W.C.Ob) := (W.D A).lo

namespace Bundle
variable {W : Coh} {A : W.C.Ob}

theorem law (h : W.Bundle A) : (W.D A).Law where
  sup := Reg.sup
  inf := Reg.inf
  bot := h.reg_bot
  deg_bot := h.deg_bot
  supermod := W.supermod

variable [W.Metric]

theorem good (h : W.Bundle A) : (W.D A).Good where
  toLaw := h.law
  closed := Metric.closed h
  bdd := Metric.bdd h
  host := ⟨_, fun _ hx => (show W.Reg A _ from hx).le⟩

theorem fullOn (h : W.Bundle A) : (W.D A).FullOn (W.η.ob A).full where
  toGood := h.good
  top := h.reg_full
  le hx := (show W.Reg A _ from hx).le

end Bundle
end OAI.NumberTheory.BSD.RADCOM.Coh
