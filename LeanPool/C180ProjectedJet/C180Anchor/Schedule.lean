/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C180ProjectedJet.C180Anchor.Assembly

/-! Sequential orthogonal-plane calibration geometry, with exact
reference counts and true prevention of anchor / row reuse across banks. -/

@[expose] public section

noncomputable section
open Set Finset Submodule

namespace C180.Anchor

/-- A layer of support labels with pairwise distinct lines. -/
def admissibleLayer {d : ℕ} (S G : Finset (Lattice d)) : Prop :=
  G ⊆ S ∧ G.Nonempty ∧ ∀ h ∈ G, ∀ k ∈ G, k ≠ h → physical k ∉ ray h

/-- The number of reference labels allocated across a list of layers. -/
def referenceBudget {d : ℕ} (layers : List (Finset (Lattice d))) : ℕ :=
  (layers.map (fun G => G.card + 1)).sum

theorem assemble_layer_schedule {d : ℕ} (hd : 3 ≤ d) {S : Finset (Lattice d)}
    (s0 : (0 : Lattice d) ∉ S) (layers : List (Finset (Lattice d)))
    (legal : ∀ G ∈ layers, admissibleLayer S G)
    {R : Finset (Lattice d)} {rows : Finset (Row d)} (bank : ValidBank S R rows) :
    ∃ (R' : Finset (Lattice d)) (rows' : Finset (Row d)),
      ValidBank S R' rows' ∧ R ⊆ R' ∧ rows ⊆ rows' ∧ R'.card = R.card + referenceBudget layers ∧
      ∀ h, (∃ G ∈ layers, h ∈ G) →
        ∃ a, (h, a) ∈ rows' ∧ a ∉ R := by
  classical
  induction layers generalizing R rows with
  | nil =>
      exact ⟨R, rows, bank, Finset.Subset.rfl, Finset.Subset.rfl, by simp [referenceBudget], by
        simp⟩
  | cons G rest ih =>
      obtain ⟨Gsub, Gne, Gsep⟩ := legal G (by simp)
      have G0 : ∀ h ∈ G, h ≠ 0 := fun h hh eq => s0 (eq ▸ Gsub hh)
      obtain ⟨t, _, _, vg, card, dis, rr⟩ := extend_actual_bank hd bank Gsub Gne G0 Gsep
      let a := latticeMoment d t
      let R₁ := R∪layerRefs G a
      let rows₁ := rows∪G.image (fun h => (h, a))
      obtain ⟨R₂, rows₂, v₂, rr₂, ss₂, c₂, find⟩ := ih (fun F hF => legal F
        (List.mem_cons_of_mem _ hF)) vg
      refine ⟨R₂, rows₂, v₂, Finset.subset_union_left.trans rr₂,
        Finset.subset_union_left.trans ss₂, ?_, ?_⟩
      · rw [c₂, card]
        simp only [referenceBudget, List.map_cons, List.sum_cons]
        omega
      · intro h hh
        obtain ⟨F, hF, hm⟩ := hh
        rcases List.mem_cons.1 hF with eq|hr
        · subst F
          have ha : a ∈ layerRefs G a := Finset.mem_image.2 ⟨none, Finset.mem_univ _, rfl⟩
          have notOld : a ∉ R := fun hx => Finset.disjoint_left.mp dis hx ha
          exact ⟨a, ss₂ (rr h hm), notOld⟩
        · obtain ⟨v, hv, hR₁⟩ := find h ⟨F, hr, hm⟩
          exact ⟨v, hv, fun vR => hR₁ (Finset.mem_union_left _ vR)⟩

theorem two_actual_banks_for_layers {d : ℕ} (hd : 3 ≤ d) {S : Finset (Lattice d)}
    (s0 : (0 : Lattice d) ∉ S) (layers : List (Finset (Lattice d)))
    (legal : ∀ G ∈ layers, admissibleLayer S G)
    (covered : ∀ h ∈ S, ∃ G ∈ layers, h ∈ G) :
    ∃ (R : Finset (Lattice d)) (rows : Finset (Row d)) (a : S → Bool → Lattice d),
      ValidBank S R rows ∧ R.card = 2 * referenceBudget layers ∧
      (∀ h q, (h.val, a h q) ∈ rows) ∧ (∀ h, a h false ≠ a h true) := by
  classical
  obtain ⟨R₀, rows₀, v₀, _, _, c₀, find₀⟩ := assemble_layer_schedule hd s0 layers legal
    (empty_bank S)
  obtain ⟨R₁, rows₁, v₁, _, old, c₁, find₁⟩ := assemble_layer_schedule hd s0 layers legal v₀
  choose al lrow _ using (fun h : S => find₀ h (covered h h.property))
  choose ar rrow nonold using (fun h : S => find₁ h (covered h h.property))
  let a (h : S) (q : Bool) := if q then ar h else al h
  refine ⟨R₁, rows₁, a, v₁, ?_, ?_, ?_⟩
  · rw [c₁, c₀, Finset.card_empty, zero_add, two_mul]
  · intro h q
    cases q
    · exact old (lrow h)
    · exact rrow h
  · intro h eq
    have p := (v₀.actual _ (lrow h)).2.1
    change al h = ar h at eq
    rw [eq] at p
    exact nonold h p

end C180.Anchor
