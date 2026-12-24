/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import Mathlib.SetTheory.Ordinal.Principal

/-! # Additively indecomposable -/

@[expose] public section

namespace AEC
section

universe u


/-- An ordinal is additively indecomposable when it is principal for addition.
The paper uses this for the ordinals `δ` in Lemmas 3.8 and 3.10. -/
class AdditivelyIndecomposable (δ : _root_.Ordinal.{u}) : Prop where
  principal : _root_.Ordinal.IsPrincipal (· + ·) δ

end
end AEC
