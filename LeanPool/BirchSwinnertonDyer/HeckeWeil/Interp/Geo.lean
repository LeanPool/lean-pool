/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.HeckeWeil.Interp.Common
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Arith

/-!
# Common geometry type
-/

@[expose] public section

namespace OAI.NumberTheory.HeckeWeil.Interp

open AR

/-- Arithmetic geometry using all degree-one primes. -/
abbrev Geo (K : Type) [Field K] [NumberField K] := Arith.{1} (ponWt K)

end OAI.NumberTheory.HeckeWeil.Interp
