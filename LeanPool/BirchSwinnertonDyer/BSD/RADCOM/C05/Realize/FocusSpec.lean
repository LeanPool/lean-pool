/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Realize.Reel

/-! # Focusing specification -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Realize

/-- Elementary node geometry (input to production). -/
class FocusSpec : Prop where
  node {k : Kinds} {r F} (hf : (k.coord r).Node F) :
    (k.coord r).Point F ∨ (∃ c x, Tangent k r F c x)
  point {k : Kinds} {r F} (hf : (k.coord r).Point F) (A) :
    (k.coord r).cap F A = (k.coord r).cap F (k.coord r).I
  cap {k : Kinds} {r F c x} (hx : Tangent k r F c x)
      {A} (ha : (k.coord r).Valid true A) :
    (k.coord r).cap F A = (k.coord r).cap F (k.coord r).I * max (A.quad x) 0

end OAI.NumberTheory.BSD.RADCOM.C05.Realize
