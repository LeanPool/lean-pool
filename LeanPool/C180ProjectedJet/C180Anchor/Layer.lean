/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C180ProjectedJet.C180ReviewModel.ProjectedJet
public import LeanPool.C180ProjectedJet.C180Anchor.MomentCurve
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Actual real reciprocal line/plane containment for integer layer
anchors, including shifts a + h away from the already assigned planes. -/

@[expose] public section

noncomputable section
open Set Finset Submodule
open scoped BigOperators

namespace C180.Anchor

theorem physical_add {d : ℕ} (a b : Lattice d) : physical (a + b) = physical a + physical b := by
  funext i
  simp [physical]

theorem physical_on_ray {d : ℕ} (h : Lattice d) : physical h ∈ ray h :=
  Submodule.subset_span (Set.mem_singleton _)

theorem ray_le_plane {d : ℕ} (h a : Lattice d) : ray h ≤ selectedPlane h a := by
  apply Submodule.span_mono
  intro x hx
  simp [show x = physical h from hx]

theorem anchor_in_plane {d : ℕ} (h a : Lattice d) : physical a ∈ selectedPlane h a :=
  Submodule.subset_span (by simp)

theorem tag_in_plane {d : ℕ} (h a : Lattice d) : physical (a + h) ∈ selectedPlane h a := by
  rw [physical_add]
  exact (selectedPlane h a).add_mem (anchor_in_plane h a) (ray_le_plane h a (physical_on_ray h))

theorem selected_plane_proper {d : ℕ} (hd : 3 ≤ d) (h a : Lattice d) : selectedPlane h a < ⊤ := by
  classical
  apply Submodule.lt_top_of_finrank_lt_finrank
  have fin : Module.finrank ℝ (Space d) = d := by simp [Space]
  rw [fin]
  have H := finrank_span_finset_le_card (R := ℝ) ({physical a, physical h} : Finset (Space d))
  have R : Module.finrank ℝ (selectedPlane h a) ≤ 2 := by
    have H' : ({physical a, physical h} : Finset (Space d)).card ≤ 2 := by
      calc
        _ ≤ ({physical h} : Finset (Space d)).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    have HH := H.trans H'
    have e : (({physical a, physical h} : Finset (Space d)) : Set (Space d)) =
        ({physical a, physical h} : Set (Space d)) := by ext x; simp
    change Module.finrank ℝ (span ℝ (↑({physical a, physical h} : Finset (Space d)) : Set (Space
      d))) ≤ 2 at HH
    rw [e] at HH
    exact HH
  omega

theorem ray_proper {d : ℕ} (hd : 3 ≤ d) (h : Lattice d) : ray h < ⊤ :=
  (ray_le_plane h h).trans_lt (selected_plane_proper hd h h)

theorem exclude_new_plane {d : ℕ} {h a k : Lattice d}
    (nonparallel : physical k ∉ ray h) (avoid : physical a ∉ selectedPlane h k) :
    physical k ∉ selectedPlane h a := by
  intro hm
  exact avoid (mem_span_insert_exchange hm nonparallel)

/-- The chosen anchor or its shift by the indexed layer label. -/
def shiftedReference {d : ℕ} {G : Finset (Lattice d)} (a : Lattice d) (j : Option G) : Lattice d :=
  match j with
  | none => a
  | some h => a + h.val

/-- A successful anchor for one original nonparallel payload layer.
The first bank and the second / quarter - phase bank use the same geometric
step, with different old planes. -/
structure LayerAnchor {d : ℕ} (S R G : Finset (Lattice d)) {I : Type*}
    (old : I → Submodule ℝ (Space d)) (a : Lattice d) : Prop where
  targetIndependent : ∀ h ∈ G, physical a ∉ ray h
  excludeOther : ∀ h ∈ G, ∀ k ∈ S∪R, physical k ∉ ray h → physical k ∉ selectedPlane h a
  avoidPayload : ∀ j : Option G, ∀ k ∈ S, physical (shiftedReference a j) ∉ ray k
  avoidOld : ∀ j : Option G, ∀ i, physical (shiftedReference a j) ∉ old i

/-- Finite test indices for all required anchor exclusions. -/
abbrev LayerTests {d : ℕ} (S R G : Finset (Lattice d)) (I : Type*) :=
  G ⊕ ((G × (S∪R : Finset (Lattice d))) ⊕ (Option G × (S ⊕ I)))

theorem actual_layer_anchor {d : ℕ} (hd : 3 ≤ d) (S R G : Finset (Lattice d))
    {I : Type*} [Fintype I] (old : I → Submodule ℝ (Space d)) (proper : ∀ i, old i < ⊤) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ d * Fintype.card (LayerTests S R G I) + 1 ∧
       LayerAnchor S R G old (latticeMoment d t) := by
  classical
  let J := LayerTests S R G I
  let A : J → Submodule ℝ (Space d) :=
    fun j => match j with
      | Sum.inl h => ray h.val
      | Sum.inr (Sum.inl (h, k)) => if physical k.val ∈ ray h.val then ray h.val else
        selectedPlane h.val k.val
      | Sum.inr (Sum.inr (_j, Sum.inl k)) => ray k.val
      | Sum.inr (Sum.inr (_j, Sum.inr i)) => old i
  let B : J → Space d :=
    fun j => match j with
      | Sum.inr (Sum.inr (some h, _k)) => -(physical h.val)
      | _ => 0
  have ap : ∀ j, A j < ⊤ := by
    rintro (h|⟨h, k⟩|⟨j, k|i⟩)
    · exact ray_proper hd h
    · dsimp [A]
      split_ifs
      · exact ray_proper hd h
      · exact selected_plane_proper hd _ _
    · exact ray_proper hd k
    · exact proper i
  obtain ⟨t, t0, th, cert⟩ := lattice_moment_avoids_affine A B ap
  let a := latticeMoment d t
  refine ⟨t, t0, th, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro h hh
    simpa only [A, B, sub_zero] using cert (Sum.inl ⟨h, hh⟩)
  · intro h hh k hk np
    have av := cert (Sum.inr (Sum.inl (⟨h, hh⟩, ⟨k, hk⟩)))
    exact exclude_new_plane np (by simpa only [A, B, sub_zero, ite_eq_right np] using av)
  · rintro (_|h) k hk
    · simpa only [A, B, sub_zero, shiftedReference] using cert (Sum.inr (Sum.inr (none, Sum.inl
      ⟨k, hk⟩)))
    · simpa only [A, B, sub_neg_eq_add, shiftedReference, physical_add] using
        cert (Sum.inr (Sum.inr (some h, Sum.inl ⟨k, hk⟩)))
  · rintro (_|h) i
    · simpa only [A, B, sub_zero, shiftedReference] using cert (Sum.inr (Sum.inr (none, Sum.inr
      i)))
    · simpa only [A, B, sub_neg_eq_add, shiftedReference, physical_add] using
        cert (Sum.inr (Sum.inr (some h, Sum.inr i)))

theorem own_tag_only {d : ℕ} {S R G : Finset (Lattice d)} {I : Type*}
    {old : I → Submodule ℝ (Space d)} {a : Lattice d} (cert : LayerAnchor S R G old a)
    (sub : G ⊆ S) (separate : ∀ h ∈ G, ∀ k ∈ G, k ≠ h → physical k ∉ ray h)
    {h k : Lattice d} (hh : h ∈ G) (hk : k ∈ G) :
    physical (a + k) ∈ selectedPlane h a ↔ k = h := by
  constructor
  · intro hmem
    by_contra ne
    have e := (selectedPlane h a).sub_mem hmem (anchor_in_plane h a)
    rw [physical_add, add_sub_cancel_left] at e
    exact cert.excludeOther h hh k (Finset.mem_union_left _ (sub hk)) (separate h hh k hk ne) e
  · intro e
    subst k
    exact tag_in_plane h a

end C180.Anchor
