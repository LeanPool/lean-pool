/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexFlipUniqueness

/-!
# Canonical flip sets for the farthest words

A mask is the set of changed columns, including the empty mask for the
all-one coset. Its translating form is kept separate. The separation
argument uses only the elementary distance formula.
-/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh.Farthest
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
variable {I : Type*} [Fintype I] {g : I → V} {q : ℕ}
variable {F G : Finset V} {a b : Form V} {y : I → ZMod 2}

open Classical in
/-- Allowed changes to a translate of the all-one word. -/
def masks (g : I → V) : Finset (Finset V) :=
  univ.filter fun F => F ⊆ univ.image g ∧ (F = ∅ ∨
    (flipHull (missing g ∪ F) = ⊤ ∧
      (F.card = 1 ∨ (F.card = 2 ∧ (∑ x ∈ missing g, x) ∈ flipHull F))))

open Classical in
theorem mem_masks :
    F ∈ masks g ↔ F ⊆ univ.image g ∧ (F = ∅ ∨
      (flipHull (missing g ∪ F) = ⊤ ∧
        (F.card = 1 ∨ (F.card = 2 ∧ (∑ x ∈ missing g, x) ∈ flipHull F)))) :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem empty_mask (g : I → V) : ∅ ∈ masks g :=
  mem_masks.mpr ⟨empty_subset _, Or.inl rfl⟩

theorem mask_small (h : F ∈ masks g) : F.card ≤ 2 := by
  rcases (mem_masks.mp h).2 with rfl | ⟨_, one | ⟨two, _⟩⟩
  · simp
  · omega
  · omega

open Classical in
/-- A translated all-one word, toggled at the positions with columns in F. -/
def encode (g : I → V) (F : Finset V) (a : Form V) (i : I) : ZMod 2 :=
  if g i ∈ F then a (g i) else a (g i) + 1

omit [Fintype I] [Fintype V] in
theorem encode_iff (g : I → V) (F : Finset V) (a : Form V) (i : I) :
    encode g F a i = a (g i) ↔ g i ∈ F := by
  by_cases h : g i ∈ F
  · rw [encode, ite_eq_left h]
    exact iff_of_true rfl h
  · rw [encode, ite_eq_right h]
    exact iff_of_false ((by decide : ∀ u : ZMod 2, u + 1 ≠ u) _) h

omit [Fintype I] [Fintype V] in
theorem encode_eq (flip : ∀ i, y i = a (g i) ↔ g i ∈ F) : encode g F a = y := by
  funext i
  by_cases h : g i ∈ F
  · rw [encode, ite_eq_left h]
    exact ((flip i).mpr h).symm
  · rw [encode, ite_eq_right h]
    exact (by decide : ∀ u v : ZMod 2, v ≠ u → u + 1 = v) _ _ (mt (flip i).mp h)

theorem mask_to_word (h : F ∈ masks g) (a : Form V) :
    opposite g (encode g F a) ∨ boundaryFlips g (encode g F a) := by
  obtain ⟨inc, empty | nonempty⟩ := mem_masks.mp h
  · left
    refine ⟨a, fun i eq => ?_⟩
    have hx := (encode_iff g F a i).mp eq
    rw [empty] at hx
    exact notMem_empty _ hx
  · exact Or.inr ⟨a, F, inc, encode_iff g F a, nonempty⟩

theorem word_to_mask (h : opposite g y ∨ boundaryFlips g y) :
    ∃ F ∈ masks g, ∃ a : Form V, encode g F a = y := by
  rcases h with ⟨a, opp⟩ | ⟨a, F, inc, eq, both⟩
  · exact ⟨∅, empty_mask g, a, encode_eq fun i => iff_of_false (opp i) (notMem_empty _)⟩
  · exact ⟨F, mem_masks.mpr ⟨inc, Or.inr both⟩, a, encode_eq eq⟩

open Classical in
/-- Low-weight changes are unique. In fact the proof only needs
|F| + |G| ≤ q. For distinct forms the exact distance for one mask
contradicts the centre distance for the other. -/
theorem encode_unique (pg : projective g)
    (len : 2 * q + (missing g).card + 1 = Fintype.card I)
    (hf : F ⊆ univ.image g) (hg : G ⊆ univ.image g) (short : F.card + G.card ≤ q)
    (same : encode g F a = encode g G b) : F = G ∧ a = b := by
  have fa := encode_iff g F a
  have fb := encode_iff g G b
  rw [← same] at fb
  have eq : a = b := by
    by_contra ne
    have nz : a + b ≠ 0 := by
      intro h
      apply ne
      calc
        a = a + (a + b) := by rw [h, add_zero]
        _ = b := by rw [← add_assoc, add_own, zero_add]
    have first := flip_distance pg (q := q) (by omega) hf fa nz
    rw [← add_assoc, add_own, zero_add] at first
    have second := flip_center pg hg fb
    have tm := card_filter_le (missing g) (fun x => (a + b) x ≠ 0)
    have fm := card_filter_le F (fun x => (a + b) x ≠ 0)
    omega
  subst b
  refine ⟨?_, rfl⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp (hf hx)
    exact (fb i).mp ((fa i).mpr hx)
  · intro hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp (hg hx)
    exact (fa i).mp ((fb i).mpr hx)

theorem masks_unique (pg : projective g)
    (len : 2 * q + (missing g).card + 1 = Fintype.card I) (wide : 4 ≤ q)
    (hf : F ∈ masks g) (hg : G ∈ masks g) (same : encode g F a = encode g G b) :
    F = G ∧ a = b :=
  encode_unique pg len (mem_masks.mp hf).1 (mem_masks.mp hg).1
    ((Nat.add_le_add (mask_small hf) (mask_small hg)).trans wide) same

end
end ThreeWeight.General.IntegralWalsh.Farthest
