/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Foliage.Hut

/-! # Board objects as products over leaves -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C10.Hut
open C09 Weaver Sheet
open scoped Function

section
open Finset
variable {I J K L R : Type} {M : Type*} [Fintype L] [Finite R] [Monoid M]

open scoped Classical in
lemma flatten (s : Finset I) (v : Finset J) (u : Finset K)
    (f : R ↪ ((I ⊕ J) × L) ⊕ K)
    (r₁ : ∀ i l, Sum.inl (.inl i, l) ∈ Set.range f ↔ i ∈ s)
    (r₂ : ∀ j l, Sum.inl (.inr j, l) ∈ Set.range f ↔ j ∈ v)
    (r₃ : ∀ k, Sum.inr k ∈ Set.range f ↔ k ∈ u)
    {X : ((I ⊕ J) × L) ⊕ K → M} (hx : Pairwise (Commute on X)) :
    batch (X ∘ f) =
      s.ten (fun i => univ.ten fun l => X (.inl (.inl i, l))) *
      (v.ten (fun j => univ.ten fun l => X (.inl (.inr j, l))) *
        u.ten (fun k => X (.inr k))) := by
  let b (i : I ⊕ J) : L ↪ ((I ⊕ J) × L) ⊕ K := ⟨fun l => .inl (i,l), by simp [Function.Injective]⟩
  let y i := univ.map (b i)
  have hb (i l) : b i l = .inl (i, l) := rfl
  have e : (indices R).map f =
      (s.biUnion fun i => y (.inl i)) ∪ ((v.biUnion fun j => y (.inr j)) ∪ u.map .inr) := by
    ext z
    simp only [mem_map, mem_indices, true_and, ← Set.mem_range]
    rcases z with (⟨(i|j),l⟩|k)
    · rw [r₁]; simp [y,hb]
    · rw [r₂]; simp [y,hb]
    · rw [r₃]; simp [y,hb]
  have pw (s : Set _) : s.Pairwise (Commute on X) := fun _ _ _ _ h => hx h
  rw [batch_image hx, e, ten_union _ (pw _), ten_union _ (pw _),
    ten_biUnion _ (pw _), ten_biUnion _ (pw _)]
  · refine congrArg₂ _ (ten_congr rfl fun _ _ => ten_map_embedding _ _ hx fun _ _ => rfl)
      (congrArg₂ _ (ten_congr rfl fun _ _ => ten_map_embedding _ _ hx fun _ _ => rfl)
        (ten_map_embedding _ _ hx fun _ _ => rfl))
  · intro i _ j _ h; apply disjoint_left.mpr; simp [y,hb, Ne.symm h]
  · intro i _ j _ h; apply disjoint_left.mpr; simp [y,hb, Ne.symm h]
  · apply disjoint_left.mpr; simp [y,hb]
  · apply disjoint_left.mpr; simp [y,hb]

open scoped Classical in
lemma flatten_all [Fintype I] [Fintype J] [Fintype K]
    {X : ((I ⊕ J) × L) ⊕ K → M} (hx : Pairwise (Commute on X)) :
    batch X =
      univ.ten (fun i => univ.ten fun l => X (.inl (.inl i, l))) *
      (univ.ten (fun j => univ.ten fun l => X (.inl (.inr j, l))) *
        univ.ten (fun k => X (.inr k))) :=
  flatten univ univ univ (.refl _) (by simp) (by simp) (by simp) hx

end

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (h : Hut W G a)
variable {I : Type} [Fintype I] (x : NW) (t : I ↪ ℕ) (A : Atom I)

open scoped Classical in
lemma window (v : Ind I) (k : ℕ) (l r : ℝ) :
    (h.kit x).window v k l r = h.L.pane (ochre k) (rate.indWidth v x) ⟨l, r⟩ :=
  Foliage.plug_ind ..

open scoped Classical in
lemma pane_ind (k : A.K) :
    (h.c x t A).paneAt (front x A) (.inr k) = (h.kit x).full (A.ind k) (A.ink k) :=
  (h.window ..).symm

open scoped Classical in
lemma canopy_pull {R : Type} [Finite R] (f : R ↪ A.Leaf x.n)
    (s : Finset I) (v : Finset A.spr.J) (u : Finset A.K)
    (r₁ : ∀ i l, Sum.inl (.inl i, l) ∈ Set.range f ↔ i ∈ s)
    (r₂ : ∀ j l, Sum.inl (.inr j, l) ∈ Set.range f ↔ j ∈ v)
    (r₃ : ∀ k, Sum.inr k ∈ Set.range f ↔ k ∈ u) :
    ((h.c x t A).pull f).canopy (front x A ∘ f) =
      (h.kit x).ancOn t s *
        ((h.kit x).plateOn A.spr A.tint v * (h.kit x).trayOn A u) := by
  refine (flatten s v u f r₁ r₂ r₃ ((h.c x t A).commute_pane (front x A))).trans ?_
  refine congrArg₂ _ rfl (congrArg₂ _ (Finset.ten_congr rfl fun j _ => ?_)
    (Finset.ten_congr rfl fun k _ => h.pane_ind x t A k))
  change _ = Foliage.plug h.L a x _ (.spr _ 1)
  rw [Foliage.plug]
  refine Finset.ten_congr rfl fun i _ => ?_
  rw [Foliage.shape, Foliage.slice_one]
  rfl

open scoped Classical in
lemma canopy : (h.c x t A).canopy (front x A) = ((h.kit x).board t A : W.N.Ob) :=
  h.canopy_pull x t A (.refl _) .univ .univ .univ (by simp) (by simp) (by simp)

open scoped Classical in
lemma atom_le : (h.kit x).atom t A ≤ ((h.kit x).board t A).full := by
  rw [← h.canopy]
  exact (h.q_clear x t A).nCut_le

open scoped Classical in
lemma project (v : Ind I) (k) {l r : ℝ} (j : Set.Ico l r ⊆ Set.Ico 0 v.h) :
    (h.kit x).project v k l r =
      h.L.move (ochre k) (ochre k) (rate.indWidth v x) (initial v.h) ⟨l, r⟩ :=
  Foliage.go_ind h.L a x _ _ _ j

open scoped Classical in
lemma transfer_retag (t' : I ↪ ℕ) (s : A.spr.J ↪ Shade) (i : A.K ↪ ℕ) :
    (h.c x t A).transfer (front x A) (front x A) (h.c x t' (A.recolor s i)).color =
      (h.kit x).boardRetag t t' A s i := by
  rw [Cloth.transfer, flatten_all ((h.c x t A).commute_shift ..)]
  refine congrArg₂ _ (Finset.ten_congr rfl fun j _ => ?_) (congrArg₂ _
    (Finset.ten_congr rfl fun j _ => ?_) (Finset.ten_congr rfl fun k _ => ?_))
  · change _ = Foliage.go h.L a x _ _ .anc .anc
    rw [Foliage.go, ite_eq_left (Plug.To.refl _)]
    rfl
  · change _ = Foliage.go h.L a x _ _ (.spr _ 1) (.spr _ 1)
    rw [Foliage.go, ite_eq_left (Plug.To.refl _)]
    refine Finset.ten_congr rfl fun _ _ => ?_
    rw [Foliage.shape, Foliage.slice_one]
    rfl
  · change _ = Foliage.go h.L a x _ _ (.ind _ _ _) (.ind _ _ _)
    rw [Foliage.go_ind _ _ _ _ _ _ le_rfl]
    rfl

end OAI.NumberTheory.BSD.RADCOM.C10.Hut
