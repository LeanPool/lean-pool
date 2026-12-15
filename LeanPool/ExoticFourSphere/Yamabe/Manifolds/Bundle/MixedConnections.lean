/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.Connection
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.MixedSections

/-!
# Mixed Sobolev regularity of connection families
-/

namespace ExoticFourSphere

@[expose] public section
noncomputable section
namespace Yamabe.Manifolds.Bundle

variable {X T : Type*} [TopologicalSpace X] [Space X] [TopologicalSpace T] [Space T]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]

/-- Mixed Sobolev regularity within a subset of the *parameter* space,
expressed by regularity of the potential in a local gauge. -/
def MixedConnectionWithin (P : Bundle X G) (n : ℕ∞) (m : ℕ) (A : T → Connection X G)
    (t : Set T) (p : T) (x : X) : Prop :=
  ((tangentBundle X).hom 1).MixedSectionWithin n m (fun q ↦ P.potential (P.frame x) (A q)) t p x

/-- Abbreviation for `P.MixedConnectionWithin n m A Set.univ p x`. -/
abbrev MixedConnection (P : Bundle X G) (n : ℕ∞) (m : ℕ) (A : T → Connection X G) (p : T)
    (x : X) : Prop :=
  P.MixedConnectionWithin n m A Set.univ p x

/-- Sobolev connection. -/
def SobolevConnection (P : Bundle X G) (m : ℕ) (A : Connection X G) : Prop :=
  ∀ x, P.MixedConnection ⊤ m (fun _ : ℝ ↦ A) 0 x

end Yamabe.Manifolds.Bundle

end

end

end ExoticFourSphere
