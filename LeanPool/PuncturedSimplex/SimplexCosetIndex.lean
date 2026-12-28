/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexCosetMasks
import Mathlib.Data.Finset.Prod

/-! Counting fixed-coordinate cosets as sets of words, and the words themselves. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh.Farthest
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
variable {I : Type*} [Fintype I] {g : I → V} {q : ℕ}

/-- All translates of y by codewords in the original coordinate system. -/
def coset (g : I → V) (y : I → ZMod 2) : Set (I → ZMod 2) :=
  {w | ∃ a : Form V, ∀ i, w i = y i + a (g i)}

open Classical in
/-- Words whose distance to every codeword is at least q. -/
def words (g : I → V) (q : ℕ) : Finset (I → ZMod 2) :=
  univ.filter (reaches g q)

/-- Distinct cosets represented by those words. -/
def cosets (g : I → V) (q : ℕ) : Finset (Set (I → ZMod 2)) :=
  (words g q).image (coset g)

omit [Fintype V] [Fintype I] in
theorem encode_add (g : I → V) (F : Finset V) (a b : Form V) (i : I) :
    encode g F (a + b) i = encode g F a i + b (g i) := by
  simp only [encode, LinearMap.add_apply]
  split
  · rfl
  · exact add_right_comm _ _ _

omit [Fintype V] [Fintype I] in
theorem encoded_coset (g : I → V) (F : Finset V) (a : Form V) :
    coset g (encode g F a) = Set.range (encode g F) := by
  ext w
  constructor
  · rintro ⟨b, h⟩
    exact ⟨a + b, funext fun i => (encode_add g F a b i).trans (h i).symm⟩
  · rintro ⟨b, rfl⟩
    refine ⟨a + b, fun i => ?_⟩
    rw [← encode_add, ← add_assoc, add_own, zero_add]

/-- If the farthest words have the two-flip description, each admissible
mask gives one coset, and every word in that coset is at the boundary. -/
theorem cosets_eq (g : I → V) {q : ℕ}
    (rule : ∀ y, reaches g q y ↔ opposite g y ∨ boundaryFlips g y) :
    cosets g q = (masks g).image (fun F => Set.range (encode g F)) := by
  classical
  ext s
  constructor
  · intro hs
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hs
    obtain ⟨F, hf, a, rfl⟩ := word_to_mask ((rule y).mp (mem_filter.mp hy).2)
    exact mem_image.mpr ⟨F, hf, (encoded_coset g F a).symm⟩
  · intro hs
    obtain ⟨F, hf, rfl⟩ := mem_image.mp hs
    exact mem_image.mpr ⟨encode g F 0, mem_filter.mpr
      ⟨mem_univ _, (rule _).mpr (mask_to_word hf 0)⟩, encoded_coset g F 0⟩

theorem cosets_card (pg : projective g)
    (len : 2 * q + (missing g).card + 1 = Fintype.card I) (wide : 4 ≤ q)
    (rule : ∀ y, reaches g q y ↔ opposite g y ∨ boundaryFlips g y) :
    (cosets g q).card = (masks g).card := by
  rw [cosets_eq g rule]
  apply card_image_iff.mpr
  intro F hf G hg same
  change Set.range (encode g F) = Set.range (encode g G) at same
  have mem : encode g F 0 ∈ Set.range (encode g G) := same ▸ Set.mem_range_self _
  obtain ⟨b, h⟩ := mem
  exact (masks_unique pg len wide hf hg h.symm).1

theorem words_card (pg : projective g)
    (len : 2 * q + (missing g).card + 1 = Fintype.card I) (wide : 4 ≤ q)
    (rule : ∀ y, reaches g q y ↔ opposite g y ∨ boundaryFlips g y) :
    (words g q).card = Fintype.card V * (masks g).card := by
  classical
  let _ := allForms (V := V)
  have e : ((univ : Finset (Form V)) ×ˢ masks g).card = (words g q).card := by
    refine card_bij (fun p _ => encode g p.2 p.1) ?_ ?_ ?_
    · intro p hp
      exact mem_filter.mpr ⟨mem_univ _, (rule _).mpr (mask_to_word (mem_product.mp hp).2 _)⟩
    · intro p hp w hw eq
      obtain ⟨e, f⟩ := masks_unique pg len wide (mem_product.mp hp).2 (mem_product.mp hw).2 eq
      exact Prod.ext f e
    · intro y hy
      obtain ⟨F, hf, a, h⟩ := word_to_mask ((rule _).mp (mem_filter.mp hy).2)
      exact ⟨(a, F), mem_product.mpr ⟨mem_univ _, hf⟩, h⟩
  rw [card_product, card_univ, card_forms] at e
  exact e.symm

theorem counts_of_rule (pg : projective g)
    (len : 2 * q + (missing g).card + 1 = Fintype.card I) (wide : 4 ≤ q)
    (rule : ∀ y, reaches g q y ↔ opposite g y ∨ boundaryFlips g y) :
    (cosets g q).card = (masks g).card ∧
    (words g q).card = Fintype.card V * (masks g).card :=
  ⟨cosets_card pg len wide rule, words_card pg len wide rule⟩

end
end ThreeWeight.General.IntegralWalsh.Farthest
