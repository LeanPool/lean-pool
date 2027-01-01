/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CanonI
public import LeanPool.MandelbrotLocalConnectivity.NcN

/-!
# The marking of a disk with flowers by the plane of the polynomial

`Mrk K U C Θ` (`AL-blueprint-A.md`, B2; `AL-blueprint-B.md`, T11): `U` is a disk with the flowers
`C j` as holes, `Θ` a homeomorphism of `U` onto the plane that takes `C j` to the union of the
petals at the cusp `a j`.
-/

@[expose] public section

open Set Filter Topology Complex

namespace MLC.Nc
open MLC.CanonProof

/-- `U` a disk with the flowers as holes, `Θ` its marking by the plane of the polynomial -/
structure Mrk {p q : ℕ} [NeZero p] (K : Pt p q → Set ℂ) (U : Set ℂ) (C : ZMod p → Set ℂ)
    (Θ : ℂ → ℂ) : Prop where
  holes : Holes U C
  cont : ContinuousOn Θ U
  inj : InjOn Θ U
  opn : ∀ O ⊆ U, IsOpen O → IsOpen (Θ '' O)
  /-- each ray is in one piece in `U` -/
  sur : Θ '' U = univ
  img : ∀ j, Θ '' C j = ⋃ i ∈ {i : Pt p q | fl i = j}, K i

namespace Mrk
variable {p q : ℕ} [NeZero p] {K : Pt p q → Set ℂ} {U : Set ℂ} {C : ZMod p → Set ℂ}
  {Θ : ℂ → ℂ} (M : Mrk K U C Θ)
include M

/-- the inverse of the marking -/
theorem exists_inv :
    ∃ Λ : ℂ → ℂ, Continuous Λ ∧ (∀ w, Λ w ∈ U ∧ Θ (Λ w) = w) ∧ ∀ u ∈ U, Λ (Θ u) = u :=
  by
  have h1 : ∀ w, w ∈ Θ '' U := fun w => by rw [M.sur]; trivial
  choose Λ h2 h3 using h1
  have h4 : ∀ u ∈ U, Λ (Θ u) = u := fun u hu => M.inj (h2 _) hu (h3 _)
  refine ⟨Λ, continuous_def.2 fun O hO => ?_, fun w => ⟨h2 w, h3 w⟩, h4⟩
  have : Λ ⁻¹' O = Θ '' (U ∩ O) := by
    ext w
    refine ⟨fun h => ⟨Λ w, ⟨h2 w, h⟩, h3 w⟩, ?_⟩
    rintro ⟨u, ⟨h5, h6⟩, rfl⟩
    rw [mem_preimage, h4 u h5]
    exact h6
  rw [this]; exact M.opn _ inter_subset_left (M.holes.open'.inter hO)

lemma mem_of {u : ℂ} (hu : u ∈ U) {i : Pt p q} (h : Θ u ∈ K i) : u ∈ C (fl i) := by
  have : Θ u ∈ Θ '' C (fl i) := by rw [M.img]; exact mem_iUnion₂.2 ⟨i, rfl, h⟩
  obtain ⟨v, h1, h2⟩ := this
  exact M.inj (M.holes.sub _ h1) hu h2 ▸ h1

lemma petal {u : ℂ} {j : ZMod p} (hu : u ∈ C j) : ∃ i, fl i = j ∧ Θ u ∈ K i := by
  have : Θ u ∈ Θ '' C j := mem_image_of_mem _ hu
  rw [M.img] at this
  obtain ⟨i, h1, h2⟩ := mem_iUnion₂.1 this
  exact ⟨i, h1, h2⟩

lemma off {u : ℂ} (hu : u ∈ U \ ⋃ i, C i) (i : Pt p q) : Θ u ∉ K i := fun h =>
  hu.2 (mem_iUnion.2 ⟨_, M.mem_of hu.1 h⟩)
end Mrk
end MLC.Nc
