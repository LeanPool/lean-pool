/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Modified by Lean Pool contributors in December 2026.
module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.GroupTheory.HNNExtension

/-! # Permutation representation of an HNN extension -/

namespace LNB2501C273.HnnEmbed

universe u

/-- Represent the base group faithfully by permutations so the stable letter
conjugates the action of each element of `A` to the action of its image in `B`. -/
public theorem exists_hnn_embedding {H : Type u} [Group H]
    (A B : Subgroup H) (φ : A ≃* B) :
    ∃ (Ω : Type u) (ρ : H →* Equiv.Perm Ω) (τ : Equiv.Perm Ω),
      Function.Injective ρ ∧ ∀ a : A, τ * ρ a * τ⁻¹ = ρ (φ a) := by
  let Extension := HNNExtension H A B φ
  let base : H →* Extension := HNNExtension.of
  let letter : Extension := HNNExtension.t
  let regular := MulAction.toPermHom Extension Extension
  have injective_regular : Function.Injective regular := MulAction.toPerm_injective
  refine ⟨Extension, regular.comp base, regular letter,
    injective_regular.comp (HNNExtension.of_injective (φ := φ)), ?_⟩
  intro a
  change regular letter * regular (base a) * (regular letter)⁻¹ = regular (base (φ a))
  simpa only [map_mul, map_inv] using congrArg regular (HNNExtension.equiv_eq_conj (φ := φ) a).symm

end LNB2501C273.HnnEmbed
