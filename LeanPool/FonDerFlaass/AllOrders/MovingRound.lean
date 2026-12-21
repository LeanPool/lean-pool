/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.MovingScore

/-!
# Rounding a positive core to complete label classes

The copied endpoint and each intermediate graph are pullbacks of the
original graph along a label map. The preimages of individual labels have
identical neighborhoods, so the one - class rounding lemma applies repeatedly.
-/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section
namespace FonDerFlaassV2

variable {V W : Type}

open scoped Classical in
private def UniformOn (P : Finset W) (f : W → V) (R : Finset V) (A : Finset W) : Prop :=
  ∀ u ∈ P, ∀ v ∈ P, f u ∈ R → f u = f v → (u ∈ A ↔ v ∈ A)

open scoped Classical in
private theorem uniform_next {P : Finset W} {f : W → V} {R : Finset V} {i : V}
    {A A' : Finset W} (hA : A ⊆ P) (hu : UniformOn P f R A)
    (h : A' = A \ P.filter (fun u => f u = i) ∨
      A' = (A \ P.filter (fun u => f u = i)) ∪ P.filter (fun u => f u = i)) :
    A' ⊆ P ∧ UniformOn P f (insert i R) A' := by
  constructor
  · rcases h with rfl | rfl
    · exact sdiff_subset.trans hA
    · exact union_subset (sdiff_subset.trans hA) (filter_subset _ _)
  intro u hpu v hpv hR huv
  by_cases hi : f u = i
  · rcases h with rfl | rfl <;> simp [hpu, hpv, ← huv, hi]
  have hm := hu u hpu v hpv ((mem_insert.mp hR).resolve_left hi) huv
  rcases h with rfl | rfl <;> simp [hpu, hpv, ← huv, hi, hm]

open scoped Classical in
private theorem uniform_core {G : W → W → Prop} (ho : oriented G)
    (P : Finset W) (f : W → V) (t : ℤ)
    (hf : ∀ u v : W, f u = f v → ∀ z, adj G u z ↔ adj G v z)
    (hc : hasCore G P t) (R : Finset V) :
    ∃ A B : Finset W, A ⊆ P ∧ B ⊆ P ∧ Disjoint A B ∧
      t < (A.card : ℤ) ∧ t < (B.card : ℤ) ∧ 0 < score G A B t ∧
      UniformOn P f R A ∧ UniformOn P f R B := by
  induction R using Finset.induction_on with
  | empty =>
    obtain ⟨A, B, ha, hb, hd, hna, hnb, hp⟩ := hc
    exact ⟨A, B, ha, hb, hd, hna, hnb, hp, by simp [UniformOn], by simp [UniformOn]⟩
  | @insert i R _ ih =>
    obtain ⟨A, B, ha, hb, hd, hna, hnb, hp, hua, hub⟩ := ih
    let U := P.filter (fun u => f u = i)
    by_cases hx : U.Nonempty
    · obtain ⟨x, hx⟩ := hx
      have hflat (u : W) (hu : u ∈ U) : ∀ z, adj G u z ↔ adj G x z :=
        hf u x ((mem_filter.mp hu).2.trans (mem_filter.mp hx).2.symm)
      obtain ⟨A', B', ha', hb', hd', hna', hnb', hp'⟩ :=
        coord_flat_round ho A B U t x hflat hd hna hnb hp
      obtain ⟨haP, hua'⟩ := uniform_next ha hua ha'
      obtain ⟨hbP, hub'⟩ := uniform_next hb hub hb'
      exact ⟨A', B', haP, hbP, hd', hna', hnb', hp', hua', hub'⟩
    · have hkeep (C : Finset W) (hu : UniformOn P f R C) : UniformOn P f (insert i R) C := by
        intro u hpu v hpv hR huv
        have hi : f u ≠ i := fun h => hx ⟨u, mem_filter.mpr ⟨hpu, h⟩⟩
        exact hu u hpu v hpv ((mem_insert.mp hR).resolve_left hi) huv
      exact ⟨A, B, ha, hb, hd, hna, hnb, hp, hkeep _ hua, hkeep _ hub⟩

open scoped Classical in
theorem label_core {G : W → W → Prop} (ho : oriented G)
    (P : Finset W) (S : Finset V) (f : W → V) (t : ℤ)
    (hs : ∀ u ∈ P, f u ∈ S) (hf : ∀ u v : W, f u = f v → ∀ z, adj G u z ↔ adj G v z)
    (hc : hasCore G P t) :
    ∃ A B : Finset V, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
      t < ((P.filter (fun u => f u ∈ A)).card : ℤ) ∧
      t < ((P.filter (fun u => f u ∈ B)).card : ℤ) ∧
      0 < score G (P.filter (fun u => f u ∈ A)) (P.filter (fun u => f u ∈ B)) t := by
  obtain ⟨A, B, ha, hb, hd, hna, hnb, hp, hua, hub⟩ := uniform_core ho P f t hf hc S
  have heq (C : Finset W) (hC : C ⊆ P) (hu : UniformOn P f S C) :
      P.filter (fun u => f u ∈ C.image f) = C := by
    ext u
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := mem_filter.mp h
      obtain ⟨v, hv, hf'⟩ := mem_image.mp h2
      exact (hu u h1 v (hC hv) (hs u h1) hf'.symm).mpr hv
    · exact fun h => mem_filter.mpr ⟨hC h, mem_image_of_mem f h⟩
  refine ⟨A.image f, B.image f, ?_, ?_, ?_, ?_⟩
  · exact image_subset_iff.mpr fun u h => hs u (ha h)
  · exact image_subset_iff.mpr fun u h => hs u (hb h)
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
    obtain ⟨v, hv, hvu⟩ := mem_image.mp hj
    exact disjoint_left.mp hd hu ((hub v (hb hv) u (ha hu) (hs v (hb hv)) hvu).mp hv)
  · rw [heq A ha hua, heq B hb hub]
    exact ⟨hna, hnb, hp⟩

variable {x y : V} {k d : ℕ} {S : Finset V}

open scoped Classical in
theorem label_mem (hx : x ∈ S) (y : V) {u : V} (hu : u ∈ S) : coordCopy x y u ∈ S := by
  by_cases h : u = y <;> simp [coordCopy, h, hx, hu]

open scoped Classical in
theorem movingLabel_mem (hx : x ∈ S) (y : V) (k : ℕ) {u : V × ℕ}
    (hu : u ∈ S ×ˢ range d) : movingLabel x y k u ∈ S := by
  have hu' := (mem_product.mp hu).1
  unfold movingLabel
  split
  · exact label_mem hx _ hu'
  · exact hu'

open scoped Classical in
theorem moving_core {G : V → V → Prop} (ho : oriented G) (hx : x ∈ S)
    (t : ℤ) (hc : hasCore (movingGraph G x y k) (S ×ˢ range d) (t * d)) :
    ∃ A B : Finset V, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
      t * d < ((movingSet S x y k d A).card : ℤ) ∧ t * d < ((movingSet S x y k d B).card : ℤ) ∧
      0 < score (movingGraph G x y k) (movingSet S x y k d A) (movingSet S x y k d B) (t * d) :=
  label_core (movingGraph_oriented ho x y k) _ S (movingLabel x y k) _
    (fun _ hu => movingLabel_mem hx _ _ hu)
    (fun _ _ h _ => by simp only [adj, movingGraph, h]) hc

open scoped Classical in
theorem copied_core {G : V → V → Prop} (ho : oriented G) (hx : x ∈ S)
    (t : ℤ) (hc : hasCore (coordRemap G (coordCopy x y)) S t) :
    ∃ A B : Finset V, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
      t < ((copiedSet S x y A).card : ℤ) ∧ t < ((copiedSet S x y B).card : ℤ) ∧
      0 < score (coordRemap G (coordCopy x y)) (copiedSet S x y A) (copiedSet S x y B) t :=
  label_core (coord_remap_oriented ho _) S S (coordCopy x y) _
    (fun _ hu => label_mem hx _ hu) (fun _ _ h _ => by simp only [adj, coordRemap, h]) hc

end FonDerFlaassV2
