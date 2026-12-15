/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C180ProjectedJet.C180Anchor.Layering

/-! A single phase dictionary for the entire physical reference.
An old coefficient is never reassigned. Each appended layer has its
anchor at zero phase and its own tags at the requested quadrature. -/

@[expose] public section

noncomputable section
open Finset
namespace C180.Generic
open C180.Anchor

theorem append_phased_schedule {d : ℕ} (hd : 3 ≤ d) {S : Finset (Lattice d)}
    (s0 : (0 : Lattice d) ∉ S) (layers : List (Finset (Lattice d)))
    (legal : ∀ G ∈ layers, admissibleLayer S G)
    {R : Finset (Lattice d)} {rows : Finset (Row d)} (bank : ValidBank S R rows)
    (old : Lattice d → Bool) (q : Bool) :
    ∃ (R' : Finset (Lattice d)) (rows' : Finset (Row d)) (phase : Lattice d → Bool),
      ValidBank S R' rows' ∧ R ⊆ R' ∧ rows ⊆ rows' ∧ R'.card = R.card + referenceBudget layers ∧
      (∀ r ∈ R, phase r = old r) ∧ ∀ h, (∃ G ∈ layers, h ∈ G) →
        ∃ a, (h, a) ∈ rows' ∧ a ∉ R ∧ phase a = false ∧ phase (a + h) = q := by
  classical
  induction layers generalizing R rows old with
  | nil =>
      exact ⟨R, rows, old, bank, Finset.Subset.rfl, Finset.Subset.rfl, by simp
        [referenceBudget], by simp, by simp⟩
  | cons G rest ih =>
      obtain ⟨Gsub, Gne, Gsep⟩ := legal G (by simp)
      have G0 : ∀ h ∈ G, h ≠ 0 := fun h hh eq => s0 (eq ▸ Gsub hh)
      obtain ⟨t, _, _, vg, card, dis, rr⟩ := extend_actual_bank hd bank Gsub Gne G0 Gsep
      let a := latticeMoment d t
      let F := layerRefs G a
      let R₁ := R∪F
      let rows₁ := rows∪G.image (fun h => (h, a))
      let p₁ (r : Lattice d) := if r ∈ F then if r = a then false else q else old r
      have keep : ∀ r ∈ R, p₁ r = old r := by
        intro r hr
        change (if r ∈ F then (if r = a then false else q) else old r) = old r
        rw [ite_eq_right (show r ∉ F from fun hF => Finset.disjoint_left.mp dis hr hF)]
      obtain ⟨R₂, rows₂, p₂, v₂, rr₂, ss₂, c₂, keep₂, find⟩ :=
        ih (fun F hF => legal F (List.mem_cons_of_mem _ hF)) vg p₁
      refine ⟨R₂, rows₂, p₂, v₂, Finset.subset_union_left.trans rr₂,
        Finset.subset_union_left.trans ss₂, ?_, ?_, ?_⟩
      · rw [c₂, card]
        simp only [referenceBudget, List.map_cons, List.sum_cons]
        omega
      · intro r hr
        exact (keep₂ r (mem_union_left _ hr)).trans (keep r hr)
      · intro h hh
        obtain ⟨H, hH, hm⟩ := hh
        rcases List.mem_cons.1 hH with eq|hr
        · subst H
          have ha : a ∈ F := layerRefs_mem_iff.mpr ⟨none, rfl⟩
          have hb : a + h ∈ F := layerRefs_mem_iff.mpr ⟨some ⟨h, hm⟩, rfl⟩
          have neq : a + h ≠ a := fun e => G0 h hm (add_left_cancel (e.trans (add_zero _).symm))
          have notOld : a ∉ R := fun hx => Finset.disjoint_left.mp dis hx ha
          exact ⟨a, ss₂ (rr h hm), notOld, (keep₂ a (mem_union_right _ ha)).trans
            (by simp [p₁, ha]), (keep₂ (a + h) (mem_union_right _ hb)).trans (by simp [p₁, hb,
              neq])⟩
        · obtain ⟨v, hv, hR₁, hp, hb⟩ := find h ⟨H, hr, hm⟩
          exact ⟨v, hv, fun vR => hR₁ (Finset.mem_union_left _ vR), hp, hb⟩

theorem actual_two_quadrature_phase_dictionary {d : ℕ} (hd : 3 ≤ d)
    (S : Finset (Lattice d)) (s0 : (0 : Lattice d) ∉ S) :
    ∃ (R : Finset (Lattice d)) (rows : Finset (Row d)) (a : S → Bool → Lattice d)
        (phase : Lattice d → Bool),
      ValidBank S R rows ∧ R.card = 2 * S.card + 2 * maxRayMultiplicity S ∧
      (∀ h, a h false ≠ a h true) ∧
      ∀ h q, (h.val, a h q) ∈ rows ∧ phase (a h q) = false ∧ phase (a h q + h.val) = q := by
  classical
  let ls := List.ofFn (directionLayer S)
  have legal : ∀ G ∈ ls, admissibleLayer S G := by
    intro G hg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hg
    exact directionLayer_legal s0 i
  have covers (h : S) : ∃ G ∈ ls, h.val ∈ G := by
    have he : h.val ∈ Finset.univ.biUnion (directionLayer S) := by
      simpa only [(direction_layer_partition S).1] using h.property
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 he
    exact ⟨directionLayer S i, List.mem_ofFn.2 ⟨i, rfl⟩, hi⟩
  have b : referenceBudget ls = S.card + maxRayMultiplicity S := by
    unfold referenceBudget ls
    rw [List.map_ofFn, List.sum_ofFn]
    change (∑ i, ((directionLayer S i).card + 1)) = S.card + maxRayMultiplicity S
    rw [Finset.sum_add_distrib, (direction_layer_partition S).2]
    simp
  obtain ⟨L, rs, l, vl, _, _, cl, _, fl⟩ :=
    append_phased_schedule hd s0 ls legal (empty_bank S) (fun _ => false) false
  obtain ⟨R, rows, p, vp, _, rsle, cr, keep, fr⟩ :=
    append_phased_schedule hd s0 ls legal vl l true
  choose al rl _ hl bl using fun h : S => fl h.val (covers h)
  choose ar rr nr hr br using fun h : S => fr h.val (covers h)
  let a (h : S) (q : Bool) := if q then ar h else al h
  refine ⟨R, rows, a, p, vp, ?_, ?_, ?_⟩
  · rw [cr, cl, card_empty, zero_add, b]
    omega
  · intro h eql
    change al h = ar h at eql
    exact nr h (eql ▸ (vl.actual _ (rl h)).2.1)
  · intro h q
    cases q
    · have hrow := vl.actual _ (rl h)
      exact ⟨rsle (rl h), (keep _ hrow.2.1).trans (hl h), (keep _ hrow.2.2.1).trans (bl h)⟩
    · exact ⟨rr h, hr h, br h⟩

end C180.Generic
