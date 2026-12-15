/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.NovakProducts

/-!
# The Novák–Terasaka pair

Novák's subspace and its image under the adjacent-integer involution are
countably compact Tychonoff subspaces of βℕ. They intersect precisely in the
principal points, and their product is not pseudocompact. The two factors are
homeomorphic; this construction does not require another space study.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Filter Topology
namespace TopologyByExample.NovakSpace
open NovakAccumulation NovakInvolution

/-- The second factor of the Novák–Terasaka pair, as a subset of βℕ. -/
def conjugate : Set (Ultrafilter ℕ) := extension '' underlying

/-- The involution identifies Novák's space with the second factor. -/
def conjugateHomeomorph : Carrier ≃ₜ conjugate := homeomorph.image underlying

/-- The second factor is countably compact. -/
theorem isCountablyCompact_conjugate : IsCountablyCompact conjugate :=
  isCountablyCompact_underlying.image continuous_extension

/-- The second factor is a countably compact space. -/
instance : CountablyCompactSpace conjugate :=
  isCountablyCompact_iff_countablyCompactSpace.mp isCountablyCompact_conjugate

/-- The factors intersect precisely in the principal ultrafilters. -/
theorem underlying_inter_conjugate : underlying ∩ conjugate = principals := by
  ext p
  constructor
  · rintro ⟨hp, q, hq, hqp⟩
    rcases hp with hp | hp
    · exact hp
    rcases hq with hq | hq
    · exact hqp ▸ (extension_mem_principals_iff q).mpr hq
    · exact False.elim (disjoint_left.mp selected_disjoint_image hp ⟨q, hq, hqp⟩)
  · intro hp
    exact ⟨Or.inl hp,
      extension p, Or.inl ((extension_mem_principals_iff p).mpr hp), extension_involutive p⟩

/-- The product of the pair is homeomorphic to Novák's square. -/
def pairHomeomorph : (Carrier × Carrier) ≃ₜ (Carrier × conjugate) :=
  (Homeomorph.refl Carrier).prodCongr conjugateHomeomorph

/-- The product of the Novák–Terasaka pair is not pseudocompact. -/
theorem not_pseudocompactSpace_pair : ¬PseudocompactSpace (Carrier × conjugate) := by
  intro h
  let := h
  exact not_pseudocompactSpace_square
    (PseudocompactSpace.of_surjective pairHomeomorph.symm.continuous
      pairHomeomorph.symm.surjective)

/-- The product of the Novák–Terasaka pair is not countably compact. -/
theorem not_countablyCompactSpace_pair : ¬CountablyCompactSpace (Carrier × conjugate) := by
  intro h
  let := h
  exact not_pseudocompactSpace_pair inferInstance

/-- There are countably compact Tychonoff subspaces of βℕ meeting precisely in ℕ
whose product is not countably compact. -/
theorem exists_countablyCompact_pair :
    ∃ X₀ X₁ : Set (Ultrafilter ℕ), IsCountablyCompact X₀ ∧ IsCountablyCompact X₁ ∧
      T35Space X₀ ∧ T35Space X₁ ∧ X₀ ∩ X₁ = principals ∧
      ¬CountablyCompactSpace (X₀ × X₁) :=
  ⟨underlying, conjugate, isCountablyCompact_underlying, isCountablyCompact_conjugate,
    inferInstance, inferInstance, underlying_inter_conjugate, not_countablyCompactSpace_pair⟩

end TopologyByExample.NovakSpace
