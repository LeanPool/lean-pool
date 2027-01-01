/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Bose.Tap
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Chip.Book

/-! # A bundle of taps for one signal -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bose

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S A B C K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

open Chip

namespace Device
variable [CommRing A] [Algebra K A]

open scoped Classical in
/-- The product device of the taps of `x` at the site and score of each pair in `F`. -/
@[simps! X w val]
abbrev bundle (F : Finset (Pair S)) (x : A) : Device S A :=
  pi fun p : F => tap p.val.site p.val.score x

open scoped Classical in
lemma bundle_val_pow (F : Finset (Pair S)) (x : A) (d : F → ℕ) :
    (bundle F x).val d = x^(∑ p, d p) := by
  simp [Finset.prod_pow_eq_pow_sum]

open scoped Classical in
lemma stock_bundle (F : Finset (Pair S)) (x : A) : Stock P (bundle F x) :=
  stock_pi fun _ => stock_tap ..

variable {P} {F G : Finset (Pair S)} {x : A}

open scoped Classical in
lemma Stock.bundle_le {D : Device S A} (h : Stock P D)
    (ht : ∀ p ∈ F, Le P (tap p.site p.score x) D) :
    Le P (bundle F x) D :=
  h.pi_le fun p => ht p p.property

open scoped Classical in
lemma tap_le_bundle {p : Pair S} (h : p ∈ F) : Le P (tap p.site p.score x) (bundle F x) :=
  le_pi (D := fun q : F => tap q.val.site q.val.score x) (fun _ => stock_tap ..) ⟨p,h⟩

open scoped Classical in
lemma bundle_fit (h : ∀ p ∈ F, ∃ q ∈ G, Pair.Fits p q) :
    Le P (bundle F x) (bundle G x) := by
  refine (stock_bundle ..).bundle_le (fun p hp => ?_)
  obtain ⟨q,hq,e,i⟩ := h p hp
  rw [e]
  exact (tap_weaken _ _ i _).trans (tap_le_bundle hq)

open scoped Classical in
lemma bundle_mono (h : F ⊆ G) : Le P (bundle F x) (bundle G x) :=
  (stock_bundle ..).bundle_le fun _ hp => tap_le_bundle (h hp)

variable (P F G x)

open scoped Classical in
lemma bundle_union :
    Same P (bundle (F ∪ G) x) ((bundle F x).prod (bundle G x)) := by
  refine Le.antisymm ?_ ((stock_bundle ..).sup (bundle_mono Finset.subset_union_left)
    (bundle_mono Finset.subset_union_right))
  refine ((stock_bundle ..).prod (stock_bundle ..)).bundle_le fun p hp => ?_
  rcases Finset.mem_union.mp hp with hp | hp
  · exact (tap_le_bundle hp).trans ((stock_bundle ..).fst _)
  · exact (tap_le_bundle hp).trans ((stock_bundle ..).snd _)

open scoped Classical in
lemma bundle_empty : Same P (bundle ∅ x) (pure 1) :=
  pi_empty _

open scoped Classical in
lemma bundle_singleton (p : Pair S) :
    Same P (bundle {p} x) (tap p.site p.score x) := by
  refine ((stock_tap ..).bundle_le ?_).antisymm (tap_le_bundle (by simp))
  intro q h
  rw [Finset.mem_singleton.mp h]

open scoped Classical in
lemma bundle_add (y : A) : Le P (bundle F (x+y)) ((bundle F x).prod (bundle F y)) :=
  ((stock_bundle ..).prod (stock_bundle ..)).bundle_le fun _ hp =>
    (tap_add ..).trans ((tap_le_bundle hp).prod (tap_le_bundle hp))

open scoped Classical in
lemma bundle_neg : Same P (bundle F (-x)) (bundle F x) :=
  same_pi fun _ => tap_neg ..

open scoped Classical in
omit [Algebra K A] in
lemma bundle_map [CommRing B] [Algebra K B] {H : Type*} [FunLike H A B] [MonoidHomClass H A B]
    (f : H) :
    Same P ((bundle F x).map f) (bundle F (f x)) :=
  same_equiv (.refl _) (fun _ _ _ h => h)
    (fun _ => by rw [map_val,bundle_val_pow, bundle_val_pow, map_pow]; rfl) (fun _ => rfl)

open scoped Classical in
lemma bundle_index {I : Type} [Fintype I] (p : I → Pair S)
    (h : ∀ q, q ∈ F ↔ ∃ i, p i = q) :
    Same P (bundle F x) (pi fun i => tap (p i).site (p i).score x) := by
  refine Le.antisymm ((stock_pi (fun _ => stock_tap ..)).bundle_le ?_)
    ((stock_bundle ..).pi_le (fun i => tap_le_bundle ((h _).2 ⟨i,rfl⟩)))
  intro q hq
  obtain ⟨i,rfl⟩ := (h q).1 hq
  exact le_pi (D := fun j => tap (p j).site (p j).score x) (fun _ => stock_tap ..) i

end Device

end OAI.NumberTheory.RankCircuits.Bose
