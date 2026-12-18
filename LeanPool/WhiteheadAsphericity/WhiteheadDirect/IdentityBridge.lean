/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Howie
public import LeanPool.WhiteheadAsphericity.IdentitySystem.Main

/-!
# Coefficient injectivity for Whitehead's argument

Both projects use the same free product, projection to the variables and
quotient by the normal closure. The exponent in the presentation library
is written multiplicatively. The identity matrix case suffices here.
-/

@[expose] public section

open CyclicTowers.Presentation
namespace WhiteheadDirect

theorem identity_exponent {G : Type*} [Group G] {m : ℕ}
    (w : Equation G (Fin m)) (j : Fin m) :
    IdentitySystem.exponent w j = (exponent j w).toAdd := rfl

theorem identity_coefficientMap {G : Type*} [Group G] {m : ℕ}
    (w : Fin m → Equation G (Fin m)) :
    IdentitySystem.coefficientMap w = solutionMap w := rfl

/-- Every coefficient group satisfies the identity matrix case. -/
theorem identityInjectivity (G : Type*) [Group G] : IdentityInjectivity G := by
  intro m _ w hw
  rw [← identity_coefficientMap]
  apply IdentitySystem.identity_injective
  intro i j
  rw [identity_exponent]
  exact congrArg Multiplicative.toAdd (hw i j)

/-- No assumption on general nonsingular systems is needed. -/
theorem coefficients : Coefficients := coefficients_of_all identityInjectivity

end WhiteheadDirect
