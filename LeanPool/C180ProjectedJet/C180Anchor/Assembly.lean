/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C180ProjectedJet.C180Anchor.Layer

/-! Appending one actual integer layer preserves all old calibrated
planes, separates every distinct reference ray, and adds exactly one
anchor and one tag per label. These are finite exact assertions. -/

@[expose] public section

noncomputable section
open Set Finset Submodule

namespace C180.Anchor

theorem physical_zero_iff {d : ℕ} (a : Lattice d) : physical a = 0 ↔ a = 0 := by
  constructor
  · intro h
    funext i
    have z : ((a i : ℤ) : ℝ) = 0 := congrFun h i
    exact_mod_cast z
  · rintro rfl
    funext i
    simp [physical]

theorem reverse_ray {d : ℕ} {a b : Lattice d} (a0 : a ≠ 0)
    (h : physical a ∈ ray b) : physical b ∈ ray a := by
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp h
  have ns : s ≠ 0 := by
    intro e
    rw [e, zero_smul] at hs
    exact a0 ((physical_zero_iff a).mp hs.symm)
  apply Submodule.mem_span_singleton.mpr
  refine ⟨s⁻¹, ?_⟩
  rw [←hs, smul_smul, inv_mul_cancel₀ ns, one_smul]

theorem ray_le_from_point {d : ℕ} {a : Lattice d} {P : Submodule ℝ (Space d)}
    (h : physical a ∈ P) : ray a ≤ P := (Submodule.span_singleton_le_iff_mem _ _).mpr h

/-- A target label paired with a reference anchor. -/
abbrev Row (d : ℕ) := Lattice d × Lattice d

/-- The anchor, shifted tag, target incidence and exclusions for one observed row. -/
def RowGeometry {d : ℕ} (S R : Finset (Lattice d)) (j : Row d) : Prop :=
  j.1 ∈ S ∧ j.2 ∈ R ∧ j.2 + j.1 ∈ R ∧ physical j.2 ∉ ray j.1 ∧
      (∀ r ∈ R, physical r ∈ selectedPlane j.1 j.2 ↔ r = j.2 ∨ r = j.2 + j.1) ∧
      (∀ k ∈ S, physical k ∈ selectedPlane j.1 j.2 ↔ physical k ∈ ray j.1)

/-- Global incidence, line separation and nonzero constraints for the reference bank. -/
structure ValidBank {d : ℕ} (S R : Finset (Lattice d))
    (rows : Finset (Row d)) : Prop where
  refsNonzero : ∀ r ∈ R, r ≠ 0
  offPayload : ∀ r ∈ R, ∀ k ∈ S, physical r ∉ ray k
  distinctRays : ∀ r ∈ R, ∀ s ∈ R, s ≠ r → physical s ∉ ray r
  covered : ∀ r ∈ R, ∃ j ∈ rows, physical r ∈ selectedPlane j.1 j.2
  actual : ∀ j ∈ rows, RowGeometry S R j

theorem empty_bank {d : ℕ} (S : Finset (Lattice d)) : ValidBank S ∅ ∅ := by
  constructor <;> simp

/-- The reference anchor together with the layer's shifted labels. -/
def layerRefs {d : ℕ} (G : Finset (Lattice d)) (a : Lattice d) : Finset (Lattice d) :=
  Finset.univ.image (fun j : Option G => shiftedReference a j)

theorem layer_refs_card {d : ℕ} {G : Finset (Lattice d)} (a : Lattice d)
    (nz : ∀ h ∈ G, h ≠ 0) : (layerRefs G a).card = G.card + 1 := by
  classical
  have inj : Function.Injective (fun j : Option G => shiftedReference a j) := by
    intro i j eq
    rcases i with _|i <;> rcases j with _|j
    · rfl
    · exfalso
      exact nz j j.property (add_left_cancel (show a + j.val = a + 0 by simpa [shiftedReference]
        using eq.symm))
    · exfalso
      exact nz i i.property (add_left_cancel (show a + i.val = a + 0 by simpa [shiftedReference]
        using eq))
    · exact congrArg some (Subtype.ext (add_left_cancel eq))
  unfold layerRefs
  rw [Finset.card_image_of_injective _ inj]
  simp

theorem fresh_nonparallel {d : ℕ} {S R G : Finset (Lattice d)}
    {I : Type*} {old : I → Submodule ℝ (Space d)} {a : Lattice d}
    (cert : LayerAnchor S R G old a) (sub : G ⊆ S) (ne : G.Nonempty)
    (nz : ∀ h ∈ G, h ≠ 0) (sep : ∀ h ∈ G, ∀ k ∈ G, k ≠ h → physical k ∉ ray h) :
    (∀ r ∈ layerRefs G a, r ≠ 0) ∧
      ∀ r ∈ layerRefs G a, ∀ s ∈ layerRefs G a, s ≠ r → physical s ∉ ray r := by
  have fresh0 (j : Option G) : shiftedReference a j ≠ 0 := by
    obtain ⟨h, hh⟩ := ne
    intro he
    have av := cert.avoidPayload j h (sub hh)
    rw [(physical_zero_iff _).mpr he] at av
    exact av (Submodule.zero_mem _)
  have an (h : G) : physical (a + h.val) ∉ ray a := by
    intro hr
    have e := (ray a).sub_mem hr (physical_on_ray a)
    rw [physical_add, add_sub_cancel_left] at e
    exact cert.targetIndependent h h.property (reverse_ray (nz h h.property) e)
  constructor
  · intro r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hr
    exact fresh0 i
  · intro r hr s hs neq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hs
    rcases i with _|i <;> rcases j with _|j
    · exact (neq rfl).elim
    · exact an j
    · intro h
      exact an i (reverse_ray (fresh0 none) h)
    · intro h
      have hc : physical (a + j.val) ∈ selectedPlane i.val a :=
        ray_le_from_point (tag_in_plane i.val a) h
      have e := (own_tag_only cert sub sep i.property j.property).mp hc
      apply neq
      change a + j.val = a + i.val
      rw [e]

theorem layerRefs_mem_iff {d : ℕ} {G : Finset (Lattice d)} {a s : Lattice d} :
    s ∈ layerRefs G a ↔ ∃ j : Option G, shiftedReference a j = s := by
  unfold layerRefs
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

theorem row_persists_under_append {d : ℕ} {S R F : Finset (Lattice d)}
    {j : Row d} (geo : RowGeometry S R j) (fresh : ∀ r ∈ F, physical r ∉ selectedPlane j.1 j.2) :
    RowGeometry S (R∪F) j := by
  obtain ⟨jp, jr, jt, ji, jref, jpay⟩ := geo
  refine ⟨jp, Finset.mem_union_left _ jr, Finset.mem_union_left _ jt, ji, ?_, jpay⟩
  intro r hr
  constructor
  · intro e
    rcases Finset.mem_union.1 hr with hR|hF
    · exact (jref r hR).mp e
    · exact (fresh r hF e).elim
  · rintro (rfl|rfl)
    · exact anchor_in_plane _ _
    · exact tag_in_plane _ _

theorem fresh_row_geometry {d : ℕ} {S R G : Finset (Lattice d)} {a : Lattice d}
    {rows : Finset (Row d)} (bank : ValidBank S R rows)
    (c : LayerAnchor S R G (fun j : rows => selectedPlane j.val.1 j.val.2) a)
    (sub : G ⊆ S) (sep : ∀ h ∈ G, ∀ k ∈ G, k ≠ h → physical k ∉ ray h)
    (h : Lattice d) (hh : h ∈ G) :
    RowGeometry S (R∪layerRefs G a) (h, a) := by
  have ha : a ∈ layerRefs G a := layerRefs_mem_iff.2 ⟨none, rfl⟩
  have hh' : a + h ∈ layerRefs G a := layerRefs_mem_iff.2 ⟨some ⟨h, hh⟩, rfl⟩
  refine ⟨sub hh, Finset.mem_union_right _ ha, Finset.mem_union_right _ hh', c.targetIndependent
    h hh, ?_, ?_⟩
  · intro r hr
    constructor
    · intro e
      rcases Finset.mem_union.1 hr with hR|hF
      · exact (c.excludeOther h hh r (Finset.mem_union_right _ hR) (bank.offPayload r hR h (sub
        hh)) e).elim
      · obtain ⟨i, rfl⟩ := layerRefs_mem_iff.1 hF
        rcases i with _|k
        · exact Or.inl rfl
        · exact Or.inr (congrArg (fun j => a + j) ((own_tag_only c sub sep hh k.property).mp e))
    · rintro (rfl|rfl)
      · exact anchor_in_plane _ _
      · exact tag_in_plane _ _
  · intro k hk
    constructor
    · intro e
      by_contra n
      exact c.excludeOther h hh k (Finset.mem_union_left _ hk) n e
    · intro hm
      exact ray_le_plane h a hm

theorem covered_new_reference {d : ℕ} {G : Finset (Lattice d)} {a s : Lattice d}
    (ne : G.Nonempty) (hs : s ∈ layerRefs G a) :
    ∃ h ∈ G, physical s ∈ selectedPlane h a := by
  obtain ⟨j, rfl⟩ := layerRefs_mem_iff.1 hs
  rcases j with _|h
  · obtain ⟨h, hG⟩ := ne
    exact ⟨h, hG, anchor_in_plane h a⟩
  · exact ⟨h.val, h.property, tag_in_plane (d := d) h.val a⟩

theorem append_actual_layer {d : ℕ}
    {S R G : Finset (Lattice d)} {rows : Finset (Row d)} {a : Lattice d}
    (bank : ValidBank S R rows)
    (c : LayerAnchor S R G (fun j : rows => selectedPlane j.val.1 j.val.2) a)
    (sub : G ⊆ S) (ne : G.Nonempty)
    (nz : ∀ h ∈ G, h ≠ 0) (sep : ∀ h ∈ G, ∀ k ∈ G, k ≠ h → physical k ∉ ray h) :
      let refs := R∪layerRefs G a
      let rows' := rows∪G.image (fun h => (h, a))
      ValidBank S refs rows' ∧ refs.card = R.card + G.card + 1 ∧
      Disjoint R (layerRefs G a) ∧
      ∀ h ∈ G, (h, a) ∈ rows' := by
  let F := layerRefs G a
  let O := rows∪G.image (fun h => (h, a))
  have fa (r : Lattice d) (hr : r ∈ F) (k : Lattice d) (hk : k ∈ S) :
      physical r ∉ ray k := by
    obtain ⟨i, rfl⟩ := layerRefs_mem_iff.1 hr
    exact c.avoidPayload i k hk
  have fo (r : Lattice d) (hr : r ∈ F) (j : Row d) (hj : j ∈ rows) :
      physical r ∉ selectedPlane j.1 j.2 := by
    obtain ⟨i, rfl⟩ := layerRefs_mem_iff.1 hr
    exact c.avoidOld i ⟨j, hj⟩
  have fd (r : Lattice d) (hr : r ∈ R) (s : Lattice d) (hs : s ∈ F) :
      physical s ∉ ray r := by
    obtain ⟨j, hj, e⟩ := bank.covered r hr
    exact fun q => fo s hs j hj (ray_le_from_point e q)
  have dis : Disjoint R F := by
    apply Finset.disjoint_left.mpr
    intro r hr hF
    exact fd r hr r hF (physical_on_ray r)
  have Fsep := fresh_nonparallel c sub ne nz sep
  have row (h : Lattice d) (hh : h ∈ G) : (h, a) ∈ O :=
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨h, hh, rfl⟩)
  refine ⟨?_, ?_, dis, row⟩
  · constructor
    · intro r hr
      rcases Finset.mem_union.1 hr with hr|hr
      · exact bank.refsNonzero r hr
      · exact Fsep.1 r hr
    · intro r hr k hk
      rcases Finset.mem_union.1 hr with hr|hr
      · exact bank.offPayload r hr k hk
      · exact fa r hr k hk
    · intro r hr s hs neq
      rcases Finset.mem_union.1 hr with hr|hr <;> rcases Finset.mem_union.1 hs with hs|hs
      · exact bank.distinctRays r hr s hs neq
      · exact fd r hr s hs
      · exact fun q => fd s hs r hr (reverse_ray (bank.refsNonzero s hs) q)
      · exact Fsep.2 r hr s hs neq
    · intro r hr
      rcases Finset.mem_union.1 hr with hr|hr
      · obtain ⟨j, hj, e⟩ := bank.covered r hr
        exact ⟨j, Finset.mem_union_left _ hj, e⟩
      · obtain ⟨h, hh, e⟩ := covered_new_reference ne hr
        exact ⟨(h, a), row h hh, e⟩
    · intro j hj
      rcases Finset.mem_union.1 hj with hz|hz
      · exact row_persists_under_append (bank.actual j hz) (fun r hr => fo r hr j hz)
      · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hz
        exact fresh_row_geometry bank c sub sep h hh
  · change (R∪F).card = R.card + G.card + 1
    rw [Finset.card_union_of_disjoint dis, layer_refs_card a nz]
    omega

theorem extend_actual_bank {d : ℕ} (hd : 3 ≤ d)
    {S R G : Finset (Lattice d)} {rows : Finset (Row d)}
    (bank : ValidBank S R rows) (sub : G ⊆ S) (ne : G.Nonempty)
    (nz : ∀ h ∈ G, h ≠ 0) (sep : ∀ h ∈ G, ∀ k ∈ G, k ≠ h → physical k ∉ ray h) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ d * Fintype.card (LayerTests S R G rows) + 1 ∧
      let a := latticeMoment d t
      let refs := R∪layerRefs G a
      let rows' := rows∪G.image (fun h => (h, a))
      ValidBank S refs rows' ∧ refs.card = R.card + G.card + 1 ∧
      Disjoint R (layerRefs G a) ∧
      ∀ h ∈ G, (h, a) ∈ rows' := by
  classical
  let old (j : rows) := selectedPlane j.val.1 j.val.2
  have prop (j : rows) : old j < ⊤ := selected_plane_proper hd _ _
  obtain ⟨t, t0, ht, c⟩ := actual_layer_anchor hd S R G old prop
  let a := latticeMoment d t
  exact ⟨t, t0, ht, append_actual_layer bank c sub ne nz sep⟩

end C180.Anchor
