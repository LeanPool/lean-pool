/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Carpet.Make.Envelope
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Carpet.Make.Slice
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.CallLower
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.Law
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Carpet.Simulate.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Envelope.Exists
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Abel.Proof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.FreeProvider

/-!
# Realization theorem

Envelope gives a strict metric realization, generically generated, with all
bundles as slices (`Realization.via_envelope`). This implies trimmed and
dense. Assuming the input has the upper tensor law, apply to slices to
obtain the upper law in the realization. Combine with the unconditional
lower call bound.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet

open Sheet

instance realizationService :
    RealizationTheory where
  realize hp := by
    obtain ⟨W, strict, metric, free, R, g, sp⟩ := Realization.via_envelope hp
    refine ⟨W, strict, metric, R.dense sp hp, R.trimmed g, free, ?_, R, g, sp⟩
    exact fun hu => ⟨fun hx hy =>
      SLaw.call_ext fun t => (R.upper sp hu hx hy t).antisymm (Coh.call_lower hx hy t)⟩

end OAI.NumberTheory.BSD.RADCOM.Carpet
