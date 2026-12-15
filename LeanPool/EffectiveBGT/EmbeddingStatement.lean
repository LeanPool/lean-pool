/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.ExplicitExponents
public import LeanPool.EffectiveBGT.Definitions

/-! # Embedding statement in the approximate-group development -/

@[expose] public section
namespace BGT
open Local

/-- An isomorphism of the induced local multiplication tables. -/
def GlobalCopy {G : Type} (L : Local G) (V : Set G) : Prop :=
  ∃ (H : Type) (_ : Group H) (f : G → H), Set.InjOn f V ∧
    f L.e = 1 ∧ (∀ x ∈ V, f (L.inv x) = (f x)⁻¹) ∧
    ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, L.mul x y z ↔ f x * f y = f z

/-- An effective variant of Breuillard–Green–Tao, Theorem 2.13, with Gupta's
identity-containing covers. The embedding includes the fourth power of the resulting set. -/
def Theorem213 : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    ∀ (G : Type) (L : Local G) (A : Finset G), L.Approximate K A →
      ∃ B : Finset G, L.Approximate ((2 : ℝ) ^ (k ^ explicitEmbeddingCoverExponent)) B ∧
        (B : Set G) ⊆ L.power A 4 ∧ L.power B 4 ⊆ L.power A 4 ∧
        A.card ≤ 2 ^ (k ^ explicitEmbeddingVolumeExponent) * B.card ∧ GlobalCopy L (L.power B 4)

end BGT
