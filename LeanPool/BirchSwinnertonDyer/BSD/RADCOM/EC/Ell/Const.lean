/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Space
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.AG.Const
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Basis

/-! All regular functions are constant on the curve. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open AG.Space

instance (E : Curve) (A : Type) [CommRing A] : (E.X A).ProperConnected where
  base_const := by
    intro B _ φ s hs R x y
    obtain ⟨a,h⟩ := E.reg_scalar B hs
    change s = _ at h
    subst s
    rfl

end OAI.NumberTheory.BSD.RADCOM.Curve
