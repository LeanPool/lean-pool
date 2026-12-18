/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import Mathlib.Data.ZMod.Defs

/-! # Variable Rounded Graph Coordinates -/

@[expose] public section
namespace OAI

section

namespace Erdos3.FreimanModel

/-- Moduli for the rounded graph, with `N` at `none` and `M i` at `some i`. -/
def variableRoundedGraphModuli {I : Type*} (N : ℕ) (M : I → ℕ) : Option I → ℕ
  | none => N
  | some i => M i

/-- Combine the base and rounded graph coordinates into a cyclic product indexed by `Option I`. -/
def variableRoundedGraphCoordinateEquiv {I : Type*} (N : ℕ) (M : I → ℕ) :
    (ZMod N × (∀ i, ZMod (M i))) ≃+ (∀ i : Option I, ZMod (variableRoundedGraphModuli N M i)) where
  toFun x i := match i with
    | none => x.1
    | some j => x.2 j
  invFun x := (x none, fun i => x (some i))
  left_inv x := rfl
  right_inv x := by funext i; cases i <;> rfl
  map_add' x y := by funext i; cases i <;> rfl

theorem variableRoundedGraphModuli_neZero {I : Type*} (N : ℕ) (M : I → ℕ) [NeZero N] [∀ i,
    NeZero (M i)] :
    ∀ i : Option I, NeZero (variableRoundedGraphModuli N M i) := by
  intro i
  cases i <;> dsimp [variableRoundedGraphModuli] <;> infer_instance

end Erdos3.FreimanModel

end

end OAI
