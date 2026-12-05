/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.Connection

/-!
# Smooth families of connections: definitions

Parameters in an arbitrary smooth space; fixed bundle.
-/

namespace ExoticFourSphere

@[expose] public section
noncomputable section
namespace Yamabe.Manifolds.Bundle

variable {X T : Type*} [TopologicalSpace X] [Space X] [TopologicalSpace T] [Space T]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]

/-- Joint regularity within a subset `s` of the *spatial* domain. -/
def ConnectionFamilyWithin (P : Bundle X G) (n : ℕ∞) (A : T → Connection X G) (s : Set X)
    (p : T) (x : X) : Prop :=
  (((tangentBundle X).hom 1).pull Prod.snd).SmoothSectionWithin n
    (fun z : T × X ↦ P.potentialWithin (P.frame x) (A z.1) s z.2) (Prod.snd ⁻¹' s) (p, x)

/-- Abbreviation for `P.ConnectionFamilyWithin n A Set.univ p x`. -/
abbrev ConnectionFamilyAt (P : Bundle X G) (n : ℕ∞) (A : T → Connection X G) (p : T) (x : X)
  : Prop :=
  P.ConnectionFamilyWithin n A Set.univ p x

/-- The connection family on condition `∀ p, ∀ x ∈ s, P.ConnectionFamilyWithin n A s p x`. -/
def ConnectionFamilyOn (P : Bundle X G) (n : ℕ∞) (A : T → Connection X G) (s : Set X) : Prop :=
  ∀ p, ∀ x ∈ s, P.ConnectionFamilyWithin n A s p x

/-- The connection family condition `∀ p x, P.ConnectionFamilyAt n A p x`. -/
def ConnectionFamily (P : Bundle X G) (n : ℕ∞) (A : T → Connection X G) : Prop :=
  ∀ p x, P.ConnectionFamilyAt n A p x

end Yamabe.Manifolds.Bundle

end

end

end ExoticFourSphere
