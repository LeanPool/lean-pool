/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.FlagFree

/-! A finite generating set closed under commutators gives an
elementary induction on the size of its image in successive quotients. -/

@[expose] public noncomputable section
namespace BGT.Layers
open scoped commutatorElement
open Finset Subgroup

variable {W H : Type} [Group W] [Group H] {S T : Finset W} {i r n : ℕ} {x : W}

open Classical in
/-- A finite commutator-stable generating alphabet with a prescribed bound on nilpotency class. -/
structure Alphabet (S : Finset W) (r : ℕ) : Prop where
  unit : 1 ∈ S
  gen : span S = ⊤
  stable : Stable S S
  top : upperCentralSeries W r = ⊤

open Classical in
theorem Stable.image [DecidableEq H] (st : Stable S T) (f : W →* H) :
    Stable (S.image f) (T.image f) := by
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  rw [← map_commutatorElement]
  exact mem_image_of_mem _ (st a ha b hb)

open Classical in
theorem span_image [DecidableEq H] (f : W →* H) (S : Finset W) :
    span (S.image f) = (span S).map f := by
  rw [span, span, coe_image, MonoidHom.map_closure]

open Classical in
theorem central_normal {I : Subgroup W} (le : I ≤ center W) : I.Normal := by
  constructor
  intro x hx y
  rw [mem_center_iff.mp (le hx) y, mul_inv_cancel_right]
  exact hx

open Classical in
theorem image_lt [DecidableEq H] (f : W →* H) (h : 1 ∈ S) (hx : x ∈ S)
    (ne : x ≠ 1) (ker : f x = 1) : (S.image f).card < S.card := by
  apply lt_of_le_of_ne card_image_le
  intro e
  exact ne (card_image_iff.mp e hx h (ker.trans (map_one f).symm))

namespace Alphabet
variable (a : Alphabet S r)
include a

open Classical in
theorem quotient (I : Subgroup W) [I.Normal] [DecidableEq (W ⧸ I)] :
    Alphabet (S.image (QuotientGroup.mk' I)) r := by
  let f := QuotientGroup.mk' I
  let : Group.IsNilpotent W := ⟨r, a.top⟩
  refine ⟨mem_image.mpr ⟨_, a.unit, map_one f⟩,?_, a.stable.image _,?_⟩
  · rw [span_image, a.gen, map_top_of_surjective _ (QuotientGroup.mk'_surjective I)]
  exact upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr
    ((Group.nilpotencyClass_quotient_le I).trans
        (upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp a.top))

open Classical in
theorem central_letter (st : Stable S T) (hx : x ∈ T) (ne : x ≠ 1) :
    ∃ z ∈ T, z ≠ 1 ∧ z ∈ center W := by
  have move (i : ℕ) (u : x ∈ upperCentralSeries W i) :
      ∃ z ∈ T, z ≠ 1 ∧ z ∈ center W := by
    induction i generalizing x with
    | zero => exact (ne u).elim
    | succ i ih =>
      by_cases h : ∀ s ∈ S, ⁅s, x⁆ = 1
      · refine ⟨x, hx, ne,?_⟩
        rw [← upperCentralSeries_one]
        apply generators a.gen
        intro s hs
        rw [← commutatorElement_inv, h s hs, inv_one]
        exact one_mem _
      push Not at h
      obtain ⟨s, hs, n⟩ := h
      have l := mem_upperCentralSeries_succ_iff.mp u s
      exact ih (st _ hs _ hx) n (by rw [← commutatorElement_inv]; exact inv_mem l)
  exact move r (by rw [a.top]; trivial)

open Classical in
theorem all_one (h : ∀ z ∈ S, z = 1) (x : W) : x = 1 := by
  have b : span S ≤ ⊥ := (Subgroup.closure_le _).mpr (fun y hy => mem_bot.mpr (h y hy))
  rw [a.gen] at b
  exact mem_bot.mp (b (mem_top x))

end Alphabet
end BGT.Layers
