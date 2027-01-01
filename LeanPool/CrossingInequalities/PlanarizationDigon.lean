/-
Copyright (c) 2026 Caius Folkerts, The Formal Papers Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts, The Formal Papers Authors
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for the standalone crossing inequalities project.
-/
module

public import LeanPool.CrossingInequalities.PlanarizationSmoothing
import LeanPool.CrossingInequalities.PlanarizationFaces

/-!
# Removing digons from a planarization

Suppose two segments bound a digon whose ends are transverse crossings. Interchange the
segments, at both ends, in the cyclic orders. This conjugates the rotation by a permutation
commuting with reversal, so it leaves the number of faces unchanged. Each of the two crossings
is now a contact between consecutive strands and can be smoothed. The original edges and
their endpoints have not changed. The argument works even if the two edges meet elsewhere.

We can protect selected components of the graph of intersecting edges. At those components
we suppress bivalent subdivision points but keep every contact.

## References

* E. Ackerman, *On topological graphs with at most four crossings per edge* (2019), §2,
  for the plane map of a drawing.
* S. K. Lando and A. K. Zvonkin, *Graphs on Surfaces and Their Applications* (2004),
  for the permutation description of maps.
-/

public section

open Equiv Equiv.Perm TauCeti

namespace PaperLib.SimpleGraph.Planarization

universe u v
variable {V : Type u} {D : Type v} {P : Planarization V D} {a b : D}

section Rotation

private lemma original_cycle (ha : P.Original a) (hab : P.rot.SameCycle a b) :
    P.Original b :=
  (hab.apply_eq_of_apply_eq (f := P.Original) fun d ↦ propext (P.original_turn d)) ▸ ha

/-- A new cyclic order obtained by permuting the incident segments within each contact. -/
private structure Reorder (P : Planarization V D) (e : Perm D) : Prop where
  fixed : ∀ a, P.Original a → e a = a
  local_order : ∀ a, P.rot.SameCycle a (e a)
  reverse : ∀ a, e (P.rev a) = P.rev (e a)
  full : ∀ a, ¬ P.Original a → P.Crossing a

namespace Reorder

variable {e : Perm D}

private abbrev turn (P : Planarization V D) (e : Perm D) := e⁻¹ * P.rot * e

private lemma cycles (h : P.Reorder e) (a b : D) :
    (turn P e).SameCycle a b ↔ P.rot.SameCycle a b := by
  rw [turn, show e⁻¹ * P.rot * e = e⁻¹ * P.rot * (e⁻¹)⁻¹ by
    rw [inv_inv], sameCycle_conj, inv_inv]
  exact ⟨fun hab ↦ (h.local_order a).trans (hab.trans (h.local_order b).symm),
    fun hab ↦ (h.local_order a).symm.trans (hab.trans (h.local_order b))⟩

private lemma turn_original (h : P.Reorder e) (ha : P.Original a) : turn P e a = P.rot a := by
  rw [turn, Perm.mul_apply, Perm.mul_apply, h.fixed _ ha, Perm.inv_def, symm_apply_eq,
    h.fixed _ (P.original_rot _ ha)]

private lemma not_original (h : P.Reorder e) (ha : ¬ P.Original a) : ¬ P.Original (e a) :=
  fun hb ↦ ha (original_cycle hb (h.local_order a).symm)

private lemma twice (h : P.Reorder e) (ha : ¬ P.Original a) : turn P e (turn P e a) ≠ a := by
  intro he
  apply (h.full _ (h.not_original ha)).2
  simpa only [turn, Perm.mul_apply, Perm.inv_def, apply_symm_apply] using congrArg e he

private lemma four (h : P.Reorder e) (ha : ¬ P.Original a) :
    turn P e (turn P e (turn P e (turn P e a))) = a := by
  simp only [turn, Perm.mul_apply, Perm.inv_def, apply_symm_apply,
    P.rot_four _ (h.not_original ha), symm_apply_apply]

private lemma next_ne (h : P.Reorder e) (ha : ¬ P.Original a) : turn P e a ≠ a := by
  intro he
  exact h.twice ha (by rw [he, he])

private lemma face_count (h : P.Reorder e) : orbitCount (turn P e * P.rev) = orbitCount P.face := by
  have hc : e * P.rev = P.rev * e := Equiv.ext h.reverse
  have he : turn P e * P.rev = e⁻¹ * P.face * (e⁻¹)⁻¹ := by
    rw [turn, face, mul_assoc (e⁻¹ * P.rot), hc, inv_inv, mul_assoc, mul_assoc, mul_assoc]
  rw [he, orbitCount_conj]

private lemma crossing_iff (h : P.Reorder e) (d : D) :
    (P.strand d ≠ d ∧ turn P e (turn P e d) ≠ d) ↔ P.Crossing d :=
  ⟨fun hd ↦ h.full _ hd.1, fun hd ↦ ⟨hd.1, h.twice hd.1⟩⟩

private noncomputable def reorder (h : P.Reorder e) : Planarization V D := { P with
  rot := turn P e
  original_rot d hd := by rw [h.turn_original hd]; exact P.original_rot d hd
  tail_rot d hd := by rw [h.turn_original hd]; exact P.tail_rot d hd
  depth_lt d hd _ := P.depth_lt d hd (h.full _ hd).2
  rot_four _ hd := h.four hd
  strand_cycle d := (h.cycles _ _).mpr (P.strand_cycle d)
  distinct_tails _ _ hd hc hn := P.distinct_tails hd ((h.cycles _ _).mp hc) hn }

variable {mark : Sym2 V → Prop}

private lemma refines (h : P.Reorder e)
    (hl : ∀ d, P.Original d → ¬ mark (P.edge d) → P.rot d ≠ d) :
    P.Refines h.reorder mark where
  euler {n} hn := by
    change 2 * Nat.card {d // P.Original d} +
      Nat.card {d // P.strand d ≠ d ∧ turn P e (turn P e d) ≠ d} + 8 ≤
        4 * (n + orbitCount (turn P e * P.rev))
    rw [h.face_count, Nat.card_congr (subtypeEquivRight h.crossing_iff)]
    exact hn
  card_original := rfl
  card_crossing := le_of_eq (Nat.card_congr (subtypeEquivRight h.crossing_iff))
  depth h := h
  original _ _ := .rfl
  crosses := by
    rintro x y ⟨d, b, hd, hc, hx, hy, hxy⟩
    exact ⟨d, b, (h.crossing_iff _).mp hd, (h.cycles _ _).mp hc, hx, hy, hxy⟩
  marked := by
    rintro x y _ ⟨d, b, hd, hc, hx, hy, hxy⟩
    exact ⟨d, b, (h.crossing_iff _).mpr hd, (h.cycles _ _).mpr hc, hx, hy, hxy⟩
  noLeaves d hd hm := by
    change turn P e d ≠ d
    rw [h.turn_original hd]
    exact hl d hd hm

end Reorder

/-! ### The two ends of a digon -/

variable {mark : Sym2 V → Prop}

private lemma no_loop (ha : P.Transverse a) : ¬ P.rot.SameCycle a (P.rev a) := by
  intro hc
  have hs := P.strand_cycle a
  have hn := P.not_original_strand _ ha.1
  have he : P.strand a = P.rev a := by
    by_contra hne
    exact P.distinct_tails hn (hs.symm.trans hc) hne (P.tail_strand _ ha.1)
  have hl := P.rank_lt _ ha.1
  rw [he, P.rev_rev] at hl
  exact lt_irrefl _ hl

private lemma digon_transverse
    (ho : ∀ d, ¬ mark (P.edge d) → ¬ P.Original d → P.strand d = P.rot (P.rot d))
    (hl : ∀ d, P.Original d → ¬ mark (P.edge d) → P.rot d ≠ d)
    (hm : ¬ mark (P.edge a)) (hf : P.face (P.face a) = a) :
    P.Transverse (P.rev a) ∧ P.Transverse a := by
  have hm' : ¬ mark (P.edge (P.rev a)) := by rwa [edge_rev]
  have ha : ¬ P.Original a := by
    intro ha
    have hc : P.Original (P.rev (P.face a)) := (P.original_face _).mp (by rw [hf]; exact ha)
    have hne : P.rot (P.rev a) ≠ P.rev a := fun e ↦
      hl _ (Classical.byContradiction fun h ↦ P.rot_ne _ h e) hm' e
    have ht := P.distinct_ends hne (fun h ↦ ⟨h, ho _ hm' h⟩)
    rw [P.rev_rev] at ht
    have hh := P.tail_rot _ hc
    change P.tail (P.face (P.face a)) = _ at hh
    rw [hf] at hh
    exact ht hh
  have ht : P.Transverse a := ⟨ha, ho _ hm ha⟩
  refine ⟨?_, ht⟩
  suffices hn : ¬ P.Original (P.rev a) from ⟨hn, ho _ hm' hn⟩
  intro hc
  have hu := P.transverse_turn (P.transverse_turn (P.transverse_turn ht))
  have he : P.rot (P.rot (P.rot a)) = P.rev (P.face a) :=
    P.rot.injective ((P.rot_four _ ha).trans hf.symm)
  rw [he] at hu
  have hh := P.distinct_ends (P.rot_ne _ hu.1) (fun _ ↦ hu)
  rw [P.rev_rev, show P.rot (P.rev (P.face a)) = a from hf] at hh
  exact hh (P.tail_rot _ hc)

private lemma swap_local [DecidableEq D] {σ : Perm D} (h : σ.SameCycle a b) (d : D) :
    σ.SameCycle d (swap a b d) := by
  by_cases ha : d = a
  · rw [ha, swap_apply_left]; exact h
  by_cases hb : d = b
  · rw [hb, swap_apply_right]; exact h.symm
  rw [swap_apply_of_ne_of_ne ha hb]

private lemma digon_swap (ha : P.Transverse a)
    (hb : P.Transverse (P.rev a)) (he : P.rot (P.rev (P.rot a)) = P.rev a)
    (hfull : ∀ d, ¬ P.Original d → P.Crossing d) :
    ∃ e : Perm D, P.Reorder e ∧ Reorder.turn P e a = P.strand a := by
  classical
  let b := P.rot a
  let x := P.rev a
  let y := P.rev b
  have hab : P.rot.SameCycle a b := sameCycle_apply_right.mpr .rfl
  have hxy : P.rot.SameCycle x y := by
    change P.rot.SameCycle (P.rev a) (P.rev (P.rot a))
    rw [← he, sameCycle_apply_left]
  have hsep {d t : D} (hd : P.rot.SameCycle a d) (ht : P.rot.SameCycle x t) : d ≠ t :=
    fun e ↦ no_loop ha (hd.trans (e.symm ▸ ht.symm))
  -- The swaps have disjoint support since the digon has distinct ends.
  let e := swap a b * swap x y
  have hc : P.Reorder e := by
    refine ⟨?_, fun d ↦ (swap_local hxy d).trans (swap_local hab _), ?_, hfull⟩
    · intro d hd
      have hn {s t : D} (hs : ¬ P.Original s) (hst : P.rot.SameCycle s t) : d ≠ t :=
        fun e ↦ hs (original_cycle (e ▸ hd) hst.symm)
      rw [show e d = swap a b (swap x y d) from rfl,
        swap_apply_of_ne_of_ne (hn hb.1 .rfl) (hn hb.1 hxy),
        swap_apply_of_ne_of_ne (hn ha.1 .rfl) (hn ha.1 hab)]
    · intro d
      have disj : Perm.Disjoint (swap a b) (swap x y) := by
        apply disjoint_swap_swap
        have hne : a ≠ b := (P.rot_ne _ ha.1).symm
        have hne' : x ≠ y := P.rev.injective.ne hne
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hne, hsep .rfl .rfl, hsep .rfl hxy⟩, ⟨hsep hab .rfl, hsep hab hxy⟩, hne'⟩
      rw [show e (P.rev d) = (swap x y * swap a b) (P.rev d) by rw [← disj.commute.eq]]
      simp only [e, x, y, Perm.mul_apply, ← P.rev.injective.swap_apply,
        P.rev_rev a, P.rev_rev b]
  refine ⟨e, hc, ?_⟩
  have hs := P.strand_cycle a
  have hsb : P.strand a ≠ b := fun h ↦ P.rot_ne _ ha.1 (P.rot.injective (ha.2.symm.trans h))
  have he₁ : e a = b := by
    rw [show e a = swap a b (swap x y a) from rfl,
      swap_apply_of_ne_of_ne (hsep .rfl .rfl) (hsep .rfl hxy), swap_apply_left]
  have he₂ : e (P.strand a) = P.strand a := by
    rw [show e _ = swap a b (swap x y (P.strand a)) from rfl,
      swap_apply_of_ne_of_ne (hsep hs .rfl) (hsep hs hxy), swap_apply_of_ne_of_ne ha.1 hsb]
  rw [Reorder.turn, Perm.mul_apply, Perm.mul_apply, he₁, Perm.inv_def, symm_apply_eq, he₂]
  exact ha.2.symm

end Rotation

/-- A refinement with only four-valent cuts, with unmarked intersections transverse and
unmarked faces of length at least three. -/
structure IsReduction {D' : Type v} (P : Planarization V D) (Q : Planarization V D')
    (mark : Sym2 V → Prop) : Prop extends P.Refines Q mark where
  full : ∀ d, ¬ Q.Original d → Q.Crossing d
  opposite : ∀ d, ¬ mark (Q.edge d) → ¬ Q.Original d → Q.strand d = Q.rot (Q.rot d)
  face : ∀ d, ¬ mark (Q.edge d) → Q.face (Q.face d) ≠ d

private lemma Refines.trans {D' D'' : Type v} {Q : Planarization V D'} {R : Planarization V D''}
    {mark : Sym2 V → Prop} (h : P.Refines Q mark) (g : Q.Refines R mark) : P.Refines R mark where
  euler hn := g.euler (h.euler hn)
  card_original := g.card_original.trans h.card_original
  card_crossing := g.card_crossing.trans h.card_crossing
  depth hk := g.depth (h.depth hk)
  original u v := (g.original u v).trans (h.original u v)
  crosses _ _ hx := h.crosses (g.crosses hx)
  marked _ _ hm hx := g.marked hm (h.marked hm hx)
  noLeaves := g.noLeaves

private lemma reduce_digon [Finite D] (mark : Sym2 V → Prop)
    (hmark : ∀ e f, P.Crosses e f → (mark e ↔ mark f))
    (hl : ∀ d, P.Original d → ¬ mark (P.edge d) → P.rot d ≠ d)
    (hfull : ∀ d, ¬ P.Original d → P.Crossing d)
    (ho : ∀ d, ¬ mark (P.edge d) → ¬ P.Original d → P.strand d = P.rot (P.rot d))
    (hm : ¬ mark (P.edge a)) (hf : P.face (P.face a) = a) :
    ∃ (D' : Type v) (_ : Finite D') (Q : Planarization V D'),
      P.Refines Q mark ∧ Nat.card {d // Q.Crossing d} < Nat.card {d // P.Crossing d} := by
  classical
  obtain ⟨hu, hv⟩ := digon_transverse ho hl hm hf
  obtain ⟨e, he, ht⟩ := digon_swap hu (by rwa [P.rev_rev]) (by rw [P.rev_rev]; exact hf) hfull
  have hr := he.refines hl
  obtain ⟨D', hD', Q, hQ, _, _, hlt⟩ := he.reorder.exists_smoothing mark
    (fun x y h ↦ hmark _ _ (hr.crosses h)) hr.noLeaves
  refine ⟨D', hD', Q, hr.trans hQ, lt_of_lt_of_le (hlt ?_) hr.card_crossing⟩
  have hc : he.reorder.Crossing (P.rev a) := (he.crossing_iff _).mpr (hfull _ hu.1)
  refine ⟨P.rev a, show ¬ mark (P.edge (P.rev a)) by rwa [edge_rev], hc, ?_⟩
  change P.strand (P.rev a) ≠ Reorder.turn P e (Reorder.turn P e (P.rev a))
  rw [← ht]
  exact fun hh ↦ (he.next_ne hu.1).symm ((Reorder.turn P e).injective hh)

/-- Smooth contacts and remove empty digons. The total number of crossing darts does
not increase, and each edge retains its upper bound on strand depth. At a marked
component only subdivisions are suppressed. -/
theorem exists_reduction {D : Type v} [Finite D] (P : Planarization V D) (mark : Sym2 V → Prop)
    (hmark : ∀ e f, P.Crosses e f → (mark e ↔ mark f))
    (hleaf : ∀ d, P.Original d → ¬ mark (P.edge d) → P.rot d ≠ d) :
    ∃ (D' : Type v) (_ : Finite D') (Q : Planarization V D'), P.IsReduction Q mark := by
  classical
  obtain ⟨D', hD', Q, hQ, hf, ho, _⟩ := P.exists_smoothing mark hmark hleaf
  by_cases hall : ∀ d, ¬ mark (Q.edge d) → Q.face (Q.face d) ≠ d
  · exact ⟨D', hD', Q, hQ, hf, ho, hall⟩
  push Not at hall
  obtain ⟨a, hm, he⟩ := hall
  obtain ⟨D'', hD'', R, hR, hlt⟩ := reduce_digon mark
    (fun e f h ↦ hmark _ _ (hQ.crosses h)) hQ.noLeaves hf ho hm he
  have hr := hQ.trans hR
  obtain ⟨D₁, hD₁, S, hS⟩ := exists_reduction R mark
    (fun e f h ↦ hmark _ _ (hr.crosses h)) hr.noLeaves
  exact ⟨D₁, hD₁, S, hr.trans hS.toRefines, hS.full, hS.opposite, hS.face⟩
termination_by Nat.card {d // P.Crossing d}
decreasing_by exact hlt.trans_le hQ.card_crossing

end PaperLib.SimpleGraph.Planarization
