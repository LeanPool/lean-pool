/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.Assembly
public import LeanPool.WhiteheadAsphericity.IdentitySystem.CyclePhase
public import LeanPool.WhiteheadAsphericity.IdentitySystem.MixerRelations
public import LeanPool.WhiteheadAsphericity.IdentitySystem.OperatorShift
public import LeanPool.WhiteheadAsphericity.IdentitySystem.Solution

/-!
# Group equations with identity exponent matrix

The analytic estimate uses a common tuple for all rows, chosen after the
boundary rotations. The group-theoretic reduction is independent of that choice.
-/
@[expose] public section

namespace IdentitySystem
open OAI.KervaireFixed Diagrams

universe u
variable {G : Type u} [Group G] {m : ℕ}

namespace Diagrams

/-- All but one trivial face products force the last one to be trivial. -/
theorem boundary_of_identity (rows : Fin m → Row G m)
    (hw : ∀ i j, exponent (rows i).word j = if i = j then 1 else 0) :
    Boundary rows := by
  classical
  intro D V _ _ C hc hp p ht
  let : Nonempty D := ⟨p⟩
  apply C.trivialAt_of_cyclePhase_bound hc hp hw p ht
  intro γ hγ
  obtain ⟨X, hX⟩ := C.fixed_darts hw γ hγ
  refine ⟨fixedDim (C.bandProduct hw X γ), hX, ?_⟩
  exact phase_weightedShift_le C.ribbon.σ C.ribbon.θ γ C.ribbon.coeff (C.dartMixer hw X)
    C.ribbon.involutive hγ (C.dartMixer_unitary hw X) (C.dartMixer_star hw X)
    (C.mixer_shift hw X) (C.mixer_corner hw X) (C.mixer_diag hw X)

end Diagrams

/-- The coefficient group embeds in the quotient by the given relations. -/
theorem identity_injective (w : Fin m → Word G m)
    (hw : ∀ i j, exponent (w i) j = if i = j then 1 else 0) :
    Function.Injective (coefficientMap w) :=
  target_of_closed_boundary boundary_of_identity w hw

/-- The identity-matrix theorem, including the empty system. -/
theorem identity_target (w : Fin m → Word G m) : target w :=
  identity_injective w

/-- All equations have a common solution in one overgroup, with the
images of the free generators as the values of the variables. -/
theorem identity_solvable (w : Fin m → Word G m)
    (hw : ∀ i j, exponent (w i) j = if i = j then 1 else 0) :
    ∃ (H : Type u) (_ : Group H) (ι : G →* H) (x : Fin m → H),
      Function.Injective ι ∧ ∀ i, Monoid.Coprod.lift ι (FreeGroup.lift x) (w i) = 1 :=
  solution_of_injective w (identity_injective w hw)

end IdentitySystem
