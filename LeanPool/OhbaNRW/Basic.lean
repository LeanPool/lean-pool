/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Ohba's conjecture: encoding and reductions

Noel, Reed, Wu, *A proof of a conjecture of Ohba*, J. Graph Theory 79 (2015).

A complete multipartite graph is encoded by a part map `p : V → ℕ` (vertices `u`, `v` are
adjacent iff `p u ≠ p v`) together with a finite vertex set `S : Finset V`.

* `IsAcceptable p S L f`: `f` is a proper colouring of the complete multipartite graph on `S`
  choosing every colour from its list.
* `numParts p S`: the number of parts met by `S` (its chromatic number).
* `OhbaBelow p n C`: Ohba's statement for all vertex sets of size `< n` (minimality).
* `exists_refine_numParts_eq`: a complete multipartite graph with at most `k ≤ #S` parts is a
  spanning subgraph of one with exactly `k` parts.
* `ohba_core_of_step`: Ohba's statement follows from the minimal-counterexample step
  (exactly `k` parts, every smaller vertex set fine).
-/

@[expose] public section

open Finset

namespace OhbaNRW

variable {V C : Type*}

/-- A native proper colouring choosing its colour from the assigned finite list. -/
def ListColourable (G : SimpleGraph V) (L : V → Finset C) : Prop :=
  ∃ c : G.Coloring C, ∀ v, c v ∈ L v

/-- Choosability for all lists over a specified, arbitrary colour type. -/
def ChoosableWith (G : SimpleGraph V) (C : Type*) (k : ℕ) : Prop :=
  ∀ L : V → Finset C, (∀ v, k ≤ (L v).card) → ListColourable G L

/-- `f` is an acceptable colouring of the complete multipartite graph with part map `p` on the
vertex set `S`, for the lists `L`. -/
def IsAcceptable (p : V → ℕ) (S : Finset V) (L : V → Finset C) (f : V → C) : Prop :=
  (∀ v ∈ S, f v ∈ L v) ∧ ∀ u ∈ S, ∀ v ∈ S, p u ≠ p v → f u ≠ f v

/-- The complete multipartite graph `(p, S)` is `L`-colourable. -/
def Colourable (p : V → ℕ) (S : Finset V) (L : V → Finset C) : Prop :=
  ∃ f : V → C, IsAcceptable p S L f

/-- The number of parts of the complete multipartite graph `(p, S)`. -/
def numParts (p : V → ℕ) (S : Finset V) : ℕ := #(S.image p)

/-- Ohba's statement for every vertex set of size less than `n` (same part map). -/
def OhbaBelow (p : V → ℕ) (n : ℕ) (C : Type*) : Prop :=
  ∀ (S : Finset V) (L : V → Finset C) (k : ℕ), #S < n → numParts p S ≤ k → #S ≤ 2 * k + 1 →
    (∀ v ∈ S, k ≤ #(L v)) → Colourable p S L

/-- Hall's theorem for a finset of indices. -/
theorem exists_injOn_of_hall {ι α : Type*} [DecidableEq α] [Nonempty α] (s : Finset ι)
    (t : ι → Finset α) (h : ∀ s' ⊆ s, #s' ≤ #(s'.biUnion t)) :
    ∃ f : ι → α, Set.InjOn f s ∧ ∀ x ∈ s, f x ∈ t x := by
  classical
  obtain ⟨f, hf, hft⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun x : s => t x)).1 (by
      intro s'
      have h' := h (s'.map (Function.Embedding.subtype _)) (by
        intro x hx
        obtain ⟨y, -, rfl⟩ := mem_map.1 hx
        exact y.property)
      rw [card_map, map_eq_image, image_biUnion] at h'
      exact h')
  refine ⟨fun x => if hx : x ∈ s then f ⟨x, hx⟩ else Classical.arbitrary α, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [mem_coe] at hx hy
    simp only [hx, hy, dite_true] at hxy
    exact congrArg Subtype.val (hf hxy)
  · intro x hx
    simp only [hx, dite_true]
    exact hft ⟨x, hx⟩

/-- Lists at least as long as the vertex set: an injective list colouring exists. -/
theorem exists_injOn_of_card_le_lists [Nonempty C] {S : Finset V}
    {L : V → Finset C} (h : ∀ v ∈ S, #S ≤ #(L v)) :
    ∃ f : V → C, Set.InjOn f S ∧ ∀ v ∈ S, f v ∈ L v := by
  classical
  apply exists_injOn_of_hall S L
  intro s' hs'
  rcases s'.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · simp
  · exact (card_le_card hs').trans <|
      (h v (hs' hv)).trans (card_le_card (subset_biUnion_of_mem L hv))

theorem isAcceptable_of_injOn {p : V → ℕ} {S : Finset V} {L : V → Finset C} {f : V → C}
    (hf : Set.InjOn f S) (hL : ∀ v ∈ S, f v ∈ L v) : IsAcceptable p S L f :=
  ⟨hL, fun u hu v hv hp h => hp (by rw [hf (mem_coe.2 hu) (mem_coe.2 hv) h])⟩

theorem colourable_of_card_le_lists [Nonempty C] (p : V → ℕ) {S : Finset V}
    {L : V → Finset C} (h : ∀ v ∈ S, #S ≤ #(L v)) : Colourable p S L := by
  obtain ⟨f, hf, hL⟩ := exists_injOn_of_card_le_lists h
  exact ⟨f, isAcceptable_of_injOn hf hL⟩

/-- Merging parts (deleting edges) preserves colourability. -/
theorem colourable_mono_parts {p q : V → ℕ} {S : Finset V} {L : V → Finset C}
    (hq : ∀ u ∈ S, ∀ v ∈ S, p u ≠ p v → q u ≠ q v) (h : Colourable q S L) :
    Colourable p S L := by
  obtain ⟨f, hf1, hf2⟩ := h
  exact ⟨f, hf1, fun u hu v hv hp => hf2 u hu v hv (hq u hu v hv hp)⟩

theorem numParts_le_card (p : V → ℕ) (S : Finset V) : numParts p S ≤ #S := card_image_le

/-- Split parts until there are exactly `k` of them. -/
theorem exists_refine_numParts_eq (S : Finset V) :
    ∀ (m : ℕ) (p : V → ℕ) (k : ℕ), k - numParts p S = m → numParts p S ≤ k → k ≤ #S →
      ∃ q : V → ℕ, (∀ u ∈ S, ∀ v ∈ S, p u ≠ p v → q u ≠ q v) ∧ numParts q S = k
  | 0, p, k, hm, h1, _ => ⟨p, fun _ _ _ _ h => h, by omega⟩
  | m + 1, p, k, hm, h1, h2 => by
    classical
    have hlt : #(S.image p) < #S := by unfold numParts at *; omega
    obtain ⟨u, hu, w, hw, huw, hpuw⟩ := Finset.exists_ne_map_eq_of_card_image_lt hlt
    set N := (S.image p).sup id + 1 with hNdef
    have hN : ∀ v ∈ S, p v ≠ N := by
      intro v hv h
      have : p v ≤ (S.image p).sup id := Finset.le_sup (f := id) (Finset.mem_image_of_mem p hv)
      omega
    set p' := Function.update p w N with hp'
    have himg : S.image p' = insert N (S.image p) := by
      ext x
      simp only [mem_image, mem_insert]
      constructor
      · rintro ⟨v, hv, rfl⟩
        by_cases hvw : v = w
        · subst hvw; left; simp [p']
        · right; exact ⟨v, hv, by simp [p', hvw]⟩
      · rintro (rfl | ⟨v, hv, rfl⟩)
        · exact ⟨w, hw, by simp [p']⟩
        · by_cases hvw : v = w
          · subst hvw; exact ⟨u, hu, by simp [p', huw, hpuw]⟩
          · exact ⟨v, hv, by simp [p', hvw]⟩
    have hcard : numParts p' S = numParts p S + 1 := by
      unfold numParts
      rw [himg, card_insert_of_notMem]
      intro hmem
      obtain ⟨v, hv, hv'⟩ := mem_image.1 hmem
      exact hN v hv hv'
    obtain ⟨q, hq, hqk⟩ := exists_refine_numParts_eq S m p' k (by omega) (by omega) h2
    refine ⟨q, fun a ha b hb hab => hq a ha b hb ?_, hqk⟩
    intro h'
    apply hab
    by_cases haw : a = w <;> by_cases hbw : b = w
    · rw [haw, hbw]
    · subst haw
      simp only [p', Function.update_self, Function.update_of_ne hbw] at h'
      exact absurd h'.symm (hN b hb)
    · subst hbw
      simp only [p', Function.update_self, Function.update_of_ne haw] at h'
      exact absurd h' (hN a ha)
    · simpa only [p', Function.update_of_ne haw, Function.update_of_ne hbw] using h'

/-- **Reduction to the minimal-counterexample step.** If every complete multipartite graph with
exactly `k` parts, at most `2k+1` vertices and all smaller vertex sets fine is `k`-choosable,
then Ohba's statement holds. -/
theorem ohba_core_of_step [Nonempty C]
    (step : ∀ (p : V → ℕ) (S : Finset V) (L : V → Finset C) (k : ℕ), OhbaBelow p #S C →
      numParts p S = k → #S ≤ 2 * k + 1 → (∀ v ∈ S, k ≤ #(L v)) → Colourable p S L) :
    ∀ (n : ℕ) (p : V → ℕ) (S : Finset V) (L : V → Finset C) (k : ℕ), #S = n →
      numParts p S ≤ k → #S ≤ 2 * k + 1 → (∀ v ∈ S, k ≤ #(L v)) → Colourable p S L := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p S L k hn hparts hcard hL
    by_cases hk : #S < k
    · exact colourable_of_card_le_lists p (fun v hv => hk.le.trans (hL v hv))
    · obtain ⟨q, hq, hqk⟩ := exists_refine_numParts_eq S _ p k rfl hparts (not_lt.1 hk)
      apply colourable_mono_parts hq
      apply step q S L k _ hqk hcard hL
      intro S' L' k' hS' h1 h2 h3
      exact ih #S' (hn ▸ hS') q S' L' k' rfl h1 h2 h3

end OhbaNRW
