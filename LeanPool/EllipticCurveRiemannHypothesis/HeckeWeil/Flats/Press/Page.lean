/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Press.Facts

/-! Bounded wire assignments. -/

@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

variable {I J K : Type}

open scoped Classical in
/-- Reindexing witness for finite sums. -/
structure Reindex (s : Finset I) (t : Finset J) (f : I → J) : Prop where
  maps : ∀ x ∈ s, f x ∈ t
  inj : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y
  card : #s = #t

open scoped Classical in
lemma Reindex.trans {s : Finset I} {t : Finset J} {u : Finset K} {f g}
    (p : Reindex s t f) (q : Reindex t u g) : Reindex s u (g ∘ f) where
  maps x h := q.maps _ (p.maps x h)
  inj x h y k e := p.inj x h y k (q.inj _ (p.maps x h) _ (p.maps y k) e)
  card := p.card.trans q.card

open scoped Classical in
lemma Reindex.sum {s : Finset I} {t : Finset J} {f} (p : Reindex s t f)
    {A : Type} [AddCommMonoid A] {g : I → A} {h : J → A}
    (e : ∀ x ∈ s, g x = h (f x)) : ∑ x ∈ s, g x = ∑ y ∈ t, h y := by
  have hi : Set.InjOn f s := fun x hx y hy => p.inj x hx y hy
  have eq : t = s.image f := (eq_of_subset_of_card_le (image_subset_iff.mpr p.maps)
    (by rw [card_image_of_injOn hi, p.card])).symm
  rw [eq, sum_image hi]
  exact sum_congr rfl e

variable [Fintype I]

open scoped Classical in
/-- Cartesian product. -/
def grid {T : I → Type} (s : ∀ i, Finset (T i)) := Fintype.piFinset s

open scoped Classical in
@[simp] lemma mem_grid {T : I → Type} {s : ∀ i, Finset (T i)} {x} :
    x ∈ grid s ↔ ∀ i, x i ∈ s i := Fintype.mem_piFinset

open scoped Classical in
lemma card_grid {T : I → Type} (s : ∀ i, Finset (T i)) :
    #(grid s) = ∏ i, #(s i) := Fintype.card_piFinset _

open scoped Classical in
lemma prod_sum_grid {T : I → Type} {R : Type} [CommSemiring R]
    (s : ∀ i, Finset (T i)) (f : ∀ i, T i → R) :
    ∏ i, ∑ x ∈ s i, f i x = ∑ x ∈ grid s, ∏ i, f i (x i) := prod_univ_sum ..

open scoped Classical in
/-- Set of assignments to a family of wires with bit-widths `w`. Unrelated to pages in the
task model. -/
def page (w : I → ℕ) : Finset (I → ℕ) := grid fun i => range (2 ^ w i)

open scoped Classical in
lemma mem_page {w : I → ℕ} {x} : x ∈ page w ↔ ∀ i, x i < 2 ^ w i := by simp [page]

open scoped Classical in
lemma card_page (w : I → ℕ) : #(page w) = 2 ^ (∑ i, w i) := by
  simp only [page, card_grid, card_range, prod_pow_eq_pow_sum]

open scoped Classical in
/-- Read/write a bundle of assignments with one short word. -/
def shelf (w : I → ℕ) : Fin (2 ^ (∑ i, w i)) ≃ ↥(page w) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, card_page])

open scoped Classical in
/-- Decode a short word to assignments of a bundle, zero on overflow. -/
def read (w : I → ℕ) (z : ℕ) : I → ℕ :=
  if h : _ then (shelf w ⟨z, h⟩).val else fun _ => 0

open scoped Classical in
lemma read_ok (w : I → ℕ) (z : ℕ) : read w z ∈ page w := by
  unfold read; split
  · exact Subtype.property _
  · exact mem_page.mpr fun _ => pow_pos (by decide) _

open scoped Classical in
lemma read_inj {w : I → ℕ} {x y : ℕ}
    (hx : x < 2 ^ (∑ i, w i)) (hy : y < 2 ^ (∑ i, w i))
    (e : read w x = read w y) : x = y := by
  rw [read, dite_eq_left hx, read, dite_eq_left hy] at e
  exact congrArg Fin.val ((shelf w).injective (Subtype.ext e))

variable [Fintype J]

open scoped Classical in
/-- Restrict to assignments on a subfamily, dropping only zero-width wires. Condition given
via testing width-weighted sums. -/
lemma restrict_reindex (w : I → ℕ) (v : J → ℕ) {loc : J → I} (hto : Function.Injective loc)
    (he : ∀ f : I → ℕ, ∑ i, w i * f i = ∑ j, v j * f (loc j)) :
    Reindex (page w) (page v) (fun x j => x (loc j)) := by
  have test (i : I) : w i = ∑ j, if loc j = i then v j else 0 := by
    simpa using he (fun r => if r = i then 1 else 0)
  refine ⟨fun x h => mem_page.mpr fun j => ?_, ?_, ?_⟩
  · have : w (loc j) = v j := by rw [test]; simp [hto.eq_iff]
    rw [← this]; exact mem_page.mp h _
  · intro x hx y hy e
    funext i
    by_cases p : ∃ j, loc j = i
    · obtain ⟨j, rfl⟩ := p; exact congrFun e j
    push Not at p
    have : w i = 0 := by simp [test, p]
    have a := mem_page.mp hx i; have b := mem_page.mp hy i
    rw [this, pow_zero] at a b; omega
  · rw [card_page, card_page]; congr 1; simpa using he (fun _ => 1)

end OAI.NumberTheory.HeckeWeil.Flats.Press
