/-
Copyright (c) 2026 Caius Folkerts, The Formal Papers Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts, The Formal Papers Authors
-/

/-
Copyright (c) 2026 Caius Folkerts. All rights reserved.
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for the standalone crossing inequalities project.
-/
module

public import LeanPool.CrossingInequalities.Planarization

import LeanPool.CrossingInequalities.Preliminaries.Ribbon
import TauCeti.GroupTheory.Perm.SwapFactors
import LeanPool.CrossingInequalities.PlanarizationFaces

/-!
# Smoothing a planarization

An embedding of the subdivided graph may place the two darts of a strand consecutively
at a contact. We can undo all such unmarked contacts at once. At each of them, a transposition
splits the cyclic order into the two continuations along the strands. Each transposition
costs at most one face in the Euler bound and removes four crossing darts. We then suppress
all bivalent vertices by following each strand to the next retained vertex.

We work with permutations throughout. In particular there is no assumption of transversality
on the paths of the original drawing.

## References

* C. Folkerts, *Indecomposable generalized permutahedra*, proof of Theorem 8.5.
  The count of discarded darts adapts the disjoint endpoint argument in the Lean proofs
  `GraphicalZonotopes.PathJoin.transition_endpoints_disjoint` and
  `GraphicalZonotopes.PathJoin.transition_card_le`.
* E. Ackerman, *On topological graphs with at most four crossings per edge* (2019), §2,
  for the plane map obtained by cutting the edges at their crossings.
* S. K. Lando and A. K. Zvonkin, *Graphs on Surfaces and Their Applications* (2004),
  for the permutation description of maps.
-/

public section

open Equiv Equiv.Perm TauCeti

namespace PaperLib.SimpleGraph.Planarization

universe u v
variable {V : Type u} {D : Type v} {P : Planarization V D} {keep : D → Prop}

/-- `P.Refines Q mark` records the passage from `P` to a simpler planarization `Q`.
The original edges retain their individual depth bounds. All intersecting pairs
involving a marked edge persist. Unmarked original darts have a neighbour in their rotation. -/
structure Refines {D' : Type v} (P : Planarization V D) (Q : Planarization V D')
    (mark : Sym2 V → Prop) : Prop where
  euler : ∀ {n}, P.HasEulerBound n → Q.HasEulerBound n
  card_original : Nat.card {d // Q.Original d} = Nat.card {d // P.Original d}
  card_crossing : Nat.card {d // Q.Crossing d} ≤ Nat.card {d // P.Crossing d}
  depth : ∀ {k : Sym2 V → ℕ}, (∀ d, P.depth d ≤ k (P.edge d)) →
    ∀ d, Q.depth d ≤ k (Q.edge d)
  original : ∀ u v, (∃ d, Q.Original d ∧ Q.tail d = u ∧ Q.tail (Q.rev d) = v) ↔
    ∃ d, P.Original d ∧ P.tail d = u ∧ P.tail (P.rev d) = v
  crosses : ∀ ⦃e f⦄, Q.Crosses e f → P.Crosses e f
  marked : ∀ ⦃e f⦄, mark e → P.Crosses e f → Q.Crosses e f
  noLeaves : ∀ d, Q.Original d → ¬ mark (Q.edge d) → Q.rot d ≠ d

/-- Only bivalent vertices and contacts with consecutive, paired strands may be removed. -/
private structure Cut (P : Planarization V D) (keep : D → Prop) : Prop where
  rot : ∀ d, keep (P.rot d) ↔ keep d
  orig : ∀ d, P.Original d → keep d
  opposite : ∀ d, P.strand d = P.rot (P.rot d) → keep d

namespace Cut

private lemma strand (h : Cut P keep) (d : D) : keep (P.strand d) ↔ keep d := by
  exact Iff.of_eq ((P.strand_cycle d).apply_eq_of_apply_eq (f := keep)
    fun a ↦ propext (h.rot a)).symm

/-! ### Following a strand through the removed darts -/

open Classical in
private noncomputable def exit (h : Cut P keep) (d : D) : Subtype keep :=
  if hd : keep d then ⟨d, hd⟩ else exit h (P.rev (P.strand d))
termination_by P.rank d
decreasing_by exact P.rank_lt d (mt (h.orig d) hd)

private lemma exit_of_keep (h : Cut P keep) {d : D} (hd : keep d) : h.exit d = ⟨d, hd⟩ := by
  rw [exit, dite_eq_left hd]

private lemma exit_step (h : Cut P keep) {d : D} (hd : ¬ keep d) :
    h.exit d = h.exit (P.rev (P.strand d)) := by
  rw [exit, dite_eq_right hd]

private lemma exit_spec (h : Cut P keep) (d : D) :
    P.tail (h.exit d) = P.tail d ∧ P.rank (h.exit d) ≤ P.rank d ∧
      P.depth (h.exit d) ≤ P.depth d := by
  induction d using (measure P.rank).wf.induction with
  | h d ih =>
    by_cases hd : keep d
    · rw [h.exit_of_keep hd]
      exact ⟨rfl, le_rfl, le_rfl⟩
    have hn := mt (h.orig d) hd
    have hlt := P.rank_lt d hn
    obtain ⟨ht, hr, hc⟩ := ih _ hlt
    have hs := P.tail_strand (P.strand d) (P.not_original_strand d hn)
    rw [P.strand_strand] at hs
    rw [h.exit_step hd]
    exact ⟨ht.trans hs.symm, hr.trans hlt.le, hc.trans (P.depth_le d hn)⟩

/-- Reversing at the far end of a suppressed chain leads back to the same retained dart
as reversing at any point on the chain. -/
private lemma exit_rev_exit (h : Cut P keep) (d : D) :
    h.exit (P.rev (h.exit d)) = h.exit (P.rev d) := by
  induction d using (measure P.rank).wf.induction with
  | h d ih =>
    by_cases hd : keep d
    · rw [h.exit_of_keep hd]
    have hs := mt (h.strand d).mp hd
    rw [h.exit_step hd, ih _ (P.rank_lt d (mt (h.orig d) hd)), P.rev_rev,
      h.exit_step hs, P.strand_strand]

private lemma exit_rev_involutive (h : Cut P keep) :
    Function.Involutive (fun d : Subtype keep ↦ h.exit (P.rev d)) := by
  intro d
  change h.exit (P.rev (h.exit (P.rev d))) = d
  rw [h.exit_rev_exit, P.rev_rev, h.exit_of_keep d.property]

private noncomputable def glue (h : Cut P keep) : Perm (Subtype keep) :=
  h.exit_rev_involutive.toPerm _

/-! ### Splitting the contacts -/

private lemma backwards (h : Cut P keep) {d : D} (hd : ¬ keep d) (he : P.strand d ≠ P.rot d) :
    P.strand d = P.rot (P.rot (P.rot d)) :=
  ((P.strand_rot d (mt (h.orig d) hd)).resolve_left he).resolve_left (mt (h.opposite d) hd)

/-- At a removed contact exactly one pair of opposite darts points backwards in the rotation.
Swapping this pair before rotating joins each strand to itself. -/
private def turnsBack (P : Planarization V D) (keep : D → Prop) (d : D) : Prop :=
  ¬ keep d ∧ P.strand d ≠ P.rot d

private lemma turnsBack_spec (h : Cut P keep) {d : D} (hd : turnsBack P keep d) :
    P.Crossing d ∧ ¬ turnsBack P keep (P.rot d) ∧ turnsBack P keep (P.rot (P.rot d)) := by
  have hn := mt (h.orig d) hd.1
  have hb := h.backwards hd.1 hd.2
  have hne : P.rot (P.rot d) ≠ d := fun he ↦ hd.2 (by rw [hb, he])
  have hopp : turnsBack P keep (P.rot (P.rot d)) :=
    ⟨by rw [h.rot, h.rot]; exact hd.1, fun he ↦ hne (P.strand.injective (he.trans hb.symm))⟩
  have htwo := h.backwards hopp.1 hopp.2
  rw [P.rot_four d hn] at htwo
  have hone := P.strand_strand (P.rot (P.rot d))
  rw [htwo] at hone
  exact ⟨⟨hn, hne⟩, fun e ↦ e.2 hone, hopp⟩

open Finset in
/-- Each transition uses one place of each color in `s`. If both endpoint maps are
injective, the two colors give disjoint copies of the transitions. -/
private lemma count_transitions {ι α : Type*} [DecidableEq α] (T : Finset ι) (s : Finset α)
    {l r : ι → α} (hl : Function.Injective l) (hr : Function.Injective r) (p : α → Prop)
    (h : ∀ i ∈ T, (l i ∈ s ∧ p (l i)) ∧ (r i ∈ s ∧ ¬ p (r i))) :
    Disjoint (T.image l) (T.image r) ∧ 2 * T.card ≤ s.card := by
  classical
  have h₀ : T.image l ⊆ s.filter p :=
    image_subset_iff.mpr fun i hi ↦ mem_filter.mpr (h i hi).1
  have h₁ : T.image r ⊆ s.filter (fun x ↦ ¬ p x) :=
    image_subset_iff.mpr fun i hi ↦ mem_filter.mpr (h i hi).2
  refine ⟨(disjoint_filter_filter_not s s p).mono h₀ h₁, ?_⟩
  have hc := Nat.add_le_add (card_le_card h₀) (card_le_card h₁)
  rwa [card_image_of_injective _ hl, card_image_of_injective _ hr, ← two_mul,
    card_filter_add_card_filter_not] at hc

open Finset in
/-- Write `0` for a backward dart and `1` for a forward dart at a removed contact.
The two ends of the `01` transitions give disjoint copies of the backward darts among
the discarded crossing darts. -/
private lemma count_turns (h : Cut P keep) [Finite D] :
    2 * Nat.card {d // turnsBack P keep d} + Nat.card {d : Subtype keep // P.Crossing d.val} ≤
      Nat.card {d // P.Crossing d} := by
  classical
  let _ := Fintype.ofFinite D
  let T := univ.filter (turnsBack P keep)
  let C := univ.filter P.Crossing
  have hc : 2 * T.card ≤ (C.filter fun d ↦ ¬ keep d).card := by
    refine (count_transitions T _ Function.injective_id P.rot.injective (turnsBack P keep) ?_).2
    intro d hd
    simp only [T, C, mem_filter, mem_univ, true_and, id_eq] at hd ⊢
    obtain ⟨hx, hnext, -⟩ := h.turnsBack_spec hd
    have hn := mt (h.rot d).mp hd.1
    have hr : P.Crossing (P.rot d) :=
      ⟨mt (h.orig _) hn, fun e ↦ hx.2 (P.rot.injective e)⟩
    exact ⟨⟨⟨hx, hd.1⟩, hd⟩, ⟨hr, hn⟩, hnext⟩
  rw [Nat.card_congr (subtypeSubtypeEquivSubtypeInter keep P.Crossing)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← card_filter_add_card_filter_not (s := C) keep, Nat.add_comm]
  exact Nat.add_le_add (by simp [C, filter_filter, and_comm]) hc

/-- Replace the rotation by the strand pairing at removed points. At worst one face is lost
per transposition, and each transposition accounts for four discarded crossing darts. -/
private lemma split (h : Cut P keep) [Finite D] {n : ℕ} (heuler : P.HasEulerBound n) :
    ∃ ρ : Perm D, (∀ d, keep d → ρ d = P.rot d) ∧ (∀ d, ¬ keep d → ρ d = P.strand d) ∧
      2 * Nat.card {d // P.Original d} + Nat.card {d : Subtype keep // P.Crossing d.val} + 8 ≤
        4 * (n + orbitCount (P.rev * ρ)) := by
  classical
  let _ := Fintype.ofFinite D
  let t (d : D) := if turnsBack P keep d then P.rot (P.rot d) else d
  have ht : Function.Involutive t := by
    intro d
    by_cases hd : turnsBack P keep d
    · obtain ⟨hc, -, hopp⟩ := h.turnsBack_spec hd
      simp only [t, ite_eq_left hd, ite_eq_left hopp, P.rot_four d hc.left]
    · simp only [t, ite_eq_right hd]
  let τ := ht.toPerm t
  have hm (d : D) : τ d ≠ d ↔ turnsBack P keep d := by
    change t d ≠ d ↔ _
    by_cases hd : turnsBack P keep d
    · simp [t, hd, (h.turnsBack_spec hd).left.right]
    · simp [t, hd]
  refine ⟨P.rot * τ, ?_, ?_, ?_⟩
  · intro d hd
    exact congrArg P.rot (show t d = d from ite_eq_right (fun e ↦ e.1 hd))
  · intro d hd
    change P.rot (t d) = _
    by_cases he : P.strand d = P.rot d
    · rw [show t d = d from ite_eq_right (fun e ↦ e.2 he), he]
    rw [show t d = _ from ite_eq_left (show turnsBack P keep d from ⟨hd, he⟩), h.backwards hd he]
  · have hc := (P.rev * (P.rot * τ)).orbitCount_mul_add_orbitCount_le_orbitCount_add_card τ
    have hττ : τ * τ = 1 := Perm.ext ht
    rw [mul_assoc, mul_assoc, hττ, mul_one, orbitCount_mul_comm P.rev P.rot] at hc
    have he := involutionEdgeCount_add_orbitCount τ
    have ht' := two_mul_involutionEdgeCount (α := τ) ht
    have hm' := Nat.card_congr (subtypeEquivRight hm)
    have hcount := h.count_turns
    rw [Nat.card_eq_fintype_card] at hm'
    rw [Nat.card_eq_fintype_card] at hc
    simp only [HasEulerBound, face, Original, Crossing] at heuler hcount ⊢
    omega

/-! ### Suppression preserves the Euler bound -/

/-- Each orbit of the split face permutation contains a retained dart. Skipping the removed
darts cannot merge two orbits, so the number of faces does not decrease. -/
private lemma count_faces (h : Cut P keep) [Finite D] (ρ : Perm D)
    (hr : ∀ d, keep d → ρ d = P.rot d) (hs : ∀ d, ¬ keep d → ρ d = P.strand d) :
    orbitCount (P.rev * ρ) ≤ orbitCount (h.glue * P.rot.subtypePerm h.rot) := by
  let ψ := P.rev * ρ
  let ψ' := h.glue * P.rot.subtypePerm h.rot
  have hexit (d : D) : ψ.SameCycle d (h.exit d) := by
    induction d using (measure P.rank).wf.induction with
    | h d ih =>
      by_cases hd : keep d
      · rw [h.exit_of_keep hd]
      rw [h.exit_step hd]
      apply SameCycle.of_apply_left
      change ψ.SameCycle (P.rev (ρ d)) _
      rw [hs d hd]
      exact ih _ (P.rank_lt d (mt (h.orig d) hd))
  have hstep (d : Subtype keep) : ψ.SameCycle d.val (ψ' d).val := by
    apply SameCycle.of_apply_left
    change ψ.SameCycle (P.rev (ρ d)) (h.exit (P.rev (P.rot d)))
    rw [hr d d.property]
    exact hexit _
  let f : Quotient (SameCycle.setoid ψ') → Quotient (SameCycle.setoid ψ) :=
    Quotient.map Subtype.val fun _ _ e ↦ SameCycle.map_of_forall_sameCycle_apply
      (g := Subtype.val) hstep e
  rw [orbitCount_def, orbitCount_def]
  apply Nat.card_le_card_of_surjective f
  intro a
  obtain ⟨d, rfl⟩ := Quotient.exists_rep a
  exact ⟨Quotient.mk _ (h.exit d), Quotient.sound (hexit d).symm⟩

/-- Glue the remaining segments, keeping their endpoint labels and restricting both the
rotation and the strand pairing. -/
private noncomputable def smooth (h : Cut P keep) :
    Planarization V (Subtype keep) := by
  let ρ := P.rot.subtypePerm h.rot
  let σ := P.strand.subtypePerm h.strand
  have horig (d : Subtype keep) : σ d = d ↔ P.Original d.val := Subtype.ext_iff
  have ht (d : Subtype keep) : P.tail (h.glue d) = P.tail (P.rev d) := (h.exit_spec _).1
  exact
    { rev := h.glue
      rot := ρ
      strand := σ
      tail := fun d ↦ P.tail d
      rank := fun d ↦ P.rank d
      depth := fun d ↦ P.depth d
      rev_rev := h.exit_rev_involutive
      strand_strand := fun d ↦ Subtype.ext (P.strand_strand d.val)
      tail_ne := fun d ↦ by rw [ht]; exact P.tail_ne d.val
      original_rot := fun d hd ↦ Subtype.ext (P.original_rot d.val ((horig d).mp hd))
      tail_rot := fun d hd ↦ P.tail_rot d.val ((horig d).mp hd)
      simple := fun d e hd he ht' hu ↦ by
        rw [ht, ht] at hu
        exact Subtype.ext (P.simple d.val e.val ((horig d).mp hd) ((horig e).mp he) ht' hu)
      tail_strand := fun d hd ↦ (P.tail_strand d.val (mt (horig d).mpr hd)).trans (ht d).symm
      rank_lt := fun d hd ↦ lt_of_le_of_lt (h.exit_spec _).2.1
        (P.rank_lt d.val (mt (horig d).mpr hd))
      depth_le := fun d hd ↦ (h.exit_spec _).2.2.trans (P.depth_le d.val (mt (horig d).mpr hd))
      depth_lt := fun d hd he ↦ lt_of_le_of_lt (h.exit_spec _).2.2
        (P.depth_lt d.val (mt (horig d).mpr hd) (mt (fun h ↦ Subtype.ext h) he))
      rot_four := fun d hd ↦ Subtype.ext (P.rot_four d.val (mt (horig d).mpr hd))
      strand_cycle := fun d ↦ sameCycle_subtypePerm.mpr (P.strand_cycle d.val)
      distinct_tails := fun _ _ hd hc he ↦ P.distinct_tails (mt (fun h ↦ Subtype.ext h) hd)
        (sameCycle_subtypePerm.mp hc) (mt (fun h ↦ Subtype.ext h) he) }

private lemma original_iff (h : Cut P keep) (d : Subtype keep) :
    h.smooth.Original d ↔ P.Original d.val := Subtype.ext_iff

private lemma crossing_iff (h : Cut P keep) (d : Subtype keep) :
    h.smooth.Crossing d ↔ P.Crossing d.val :=
  and_congr (not_congr (h.original_iff d)) (not_congr Subtype.ext_iff)

private lemma edge (h : Cut P keep) (d : Subtype keep) :
    h.smooth.edge d = P.edge d.val :=
  congrArg (fun x ↦ s(P.tail d, x)) (h.exit_spec (P.rev d)).1

private lemma card_crossing (h : Cut P keep) :
    Nat.card {d // h.smooth.Crossing d} = Nat.card {d : {x // P.Crossing x} // keep d.val} :=
  Nat.card_congr ((subtypeEquivRight h.crossing_iff).trans
    ⟨fun d ↦ ⟨⟨d.val.val, d.property⟩, d.val.property⟩,
      fun d ↦ ⟨⟨d.val.val, d.property⟩, d.val.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩)

private lemma refines (h : Cut P keep) [Finite D] {mark : Sym2 V → Prop}
    (hm : ∀ d, P.Crossing d → mark (P.edge d) → keep d)
    (hl : ∀ d, P.Original d → ¬ mark (P.edge d) → P.rot d ≠ d) :
    P.Refines h.smooth mark where
  euler hn := by
    obtain ⟨ρ, hr, hs, he⟩ := h.split hn
    rw [HasEulerBound, Nat.card_congr (subtypeEquivRight h.original_iff),
      Nat.card_congr (subtypeSubtypeEquivSubtype (p := keep) (q := P.Original)
        fun {_} ↦ h.orig _), Nat.card_congr (subtypeEquivRight h.crossing_iff)]
    rw [face, orbitCount_mul_comm]
    exact he.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (h.count_faces ρ hr hs) _))
  card_original := Nat.card_congr ((subtypeEquivRight h.original_iff).trans
    (subtypeSubtypeEquivSubtype fun {_} ↦ h.orig _))
  card_crossing := h.card_crossing.le.trans (Finite.card_subtype_le _)
  depth hd d := by rw [h.edge]; exact hd d.val
  original u v := by
    constructor
    · rintro ⟨d, hd, hu, hv⟩
      exact ⟨d.val, (h.original_iff d).mp hd, hu, (h.exit_spec (P.rev d)).1.symm.trans hv⟩
    · rintro ⟨d, hd, hu, hv⟩
      let a : Subtype keep := ⟨d, h.orig d hd⟩
      exact ⟨a, (h.original_iff a).mpr hd, hu, (h.exit_spec (P.rev d)).1.trans hv⟩
  crosses := by
    rintro e f ⟨d, b, hd, hc, he, hf, hne⟩
    exact ⟨d.val, b.val, (h.crossing_iff d).mp hd, (sameCycle_subtypePerm (h := h.rot)).mp hc,
      (h.edge d).symm.trans he, (h.edge b).symm.trans hf, hne⟩
  marked := by
    rintro e f he ⟨d, b, hd, ⟨n, rfl⟩, rfl, rfl, hne⟩
    let a : Subtype keep := ⟨d, hm d hd he⟩
    refine ⟨a, (P.rot.subtypePerm h.rot ^ n) a, (h.crossing_iff a).mpr hd,
      ⟨n, rfl⟩, h.edge a, ?_, hne⟩
    rw [h.edge, subtypePerm_zpow]
    rfl
  noLeaves d hd he e := by
    rw [h.edge] at he
    exact hl d.val ((h.original_iff d).mp hd) he (congrArg Subtype.val e)

end Cut

/-- Suppress all bivalent cuts and all unmarked nontransverse contacts.
Marking whole components of the crossing graph lets us preserve contact patterns in specified
subdrawings. The number of crossing darts strictly decreases if any contact is removed. -/
theorem exists_smoothing (P : Planarization V D) [Finite D] (mark : Sym2 V → Prop)
    (hmark : ∀ e f, P.Crosses e f → (mark e ↔ mark f))
    (hleaf : ∀ d, P.Original d → ¬ mark (P.edge d) → P.rot d ≠ d) :
    ∃ (D' : Type v) (_ : Finite D') (Q : Planarization V D'),
      P.Refines Q mark ∧ (∀ d, ¬ Q.Original d → Q.Crossing d) ∧
      (∀ d, ¬ mark (Q.edge d) → ¬ Q.Original d → Q.strand d = Q.rot (Q.rot d)) ∧
      ((∃ d, ¬ mark (P.edge d) ∧ P.Crossing d ∧ P.strand d ≠ P.rot (P.rot d)) →
        Nat.card {d // Q.Crossing d} < Nat.card {d // P.Crossing d}) := by
  let keep (d : D) := P.Original d ∨ P.strand d = P.rot (P.rot d) ∨
    P.Crossing d ∧ mark (P.edge d)
  have hf (d : D) (hd : keep d) : keep (P.rot d) := by
    by_cases ho : P.Original d
    · exact Or.inl (P.original_rot d ho)
    rcases hd.resolve_left ho with he | ⟨hc, hm⟩
    · exact Or.inr (Or.inl (P.transverse_turn ⟨ho, he⟩).2)
    have hn := mt (P.original_turn d).mp ho
    refine Or.inr (Or.inr ⟨⟨hn, fun e ↦ hc.2 (P.rot.injective e)⟩, ?_⟩)
    by_cases he : P.edge d = P.edge (P.rot d)
    · exact he ▸ hm
    exact (hmark _ _ ⟨d, P.rot d, hc, SameCycle.rfl.apply_right, rfl, rfl, he⟩).mp hm
  have hrot (d : D) : keep (P.rot d) ↔ keep d :=
    ⟨fun e ↦ P.rot.symm_apply_apply d ▸ perm_symm_on_of_perm_on_finite hf e, hf d⟩
  let cut : Cut P keep := ⟨hrot, fun _ ↦ Or.inl, fun _ e ↦ Or.inr (Or.inl e)⟩
  refine ⟨Subtype keep, inferInstance, cut.smooth, cut.refines
    (fun _ hc hm ↦ Or.inr (Or.inr ⟨hc, hm⟩)) hleaf, ?_, ?_, ?_⟩
  · intro d hd
    rw [cut.crossing_iff]
    have hn := mt (cut.original_iff d).mpr hd
    rcases d.property.resolve_left hn with e | he
    · exact ⟨hn, fun h ↦ hn (e.trans h)⟩
    exact he.1
  · intro d hm hd
    apply Subtype.ext
    rw [cut.edge] at hm
    exact (d.property.resolve_left (mt (cut.original_iff d).mpr hd)).resolve_right
      (fun he ↦ hm he.2)
  · rintro ⟨d, hm, hd, he⟩
    rw [cut.card_crossing]
    exact Finite.card_subtype_lt (x := ⟨d, hd⟩)
      (fun hk ↦ hm (((hk.resolve_left hd.1).resolve_left he).2))

end PaperLib.SimpleGraph.Planarization
