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

/- Source paper attribution (adapted work):
Aaron Büngener, A Simplified Proof for the Edge-Density of 4-Planar Graphs,
https://arxiv.org/abs/2509.20999v3 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
A split rotation supplies the budget for isolated triples. -/

public import LeanPool.CrossingInequalities.AckermanTriangleFreeFaces

import TauCeti.GroupTheory.Perm.Cycle.Enumeration
import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Charging isolated triples

Split each original vertex into its incident darts. A triple of pairwise crossing edges
then becomes a connected map with six leaves, even when two of its edges meet several
times or touch tangentially. After suppressing bivalent cuts, the Euler inequality for
permutations bounds its face count by the number of crossings minus one.

In units of one eighteenth of the usual face charge, an original corner supplies 30
and a crossing corner supplies 18. Each face needs 72. At a marked original corner we
reserve another 12. This lets a face with at least two such corners pay for itself.

Allocate 72 to each face of the split map, including the 12 for each original corner on
it. This is possible since there are at most six such corners. A face made entirely of
marked darts with at most one original corner survives the splitting, so all such faces
can pay for themselves too. The face count shows that we save at least 72 per triple,
enough for the six omitted edges.

## References

* Compare the nine-edge count in A. Büngener, *A Simplified Proof for the Edge-Density of
  4-Planar Graphs*, [arXiv:2509.20999v3](https://arxiv.org/abs/2509.20999v3),
  Proposition 7. Here the split rotation accounts for the triple and the deleted edges.
-/

open Equiv Equiv.Perm MulAction TauCeti

namespace PaperLib.SimpleGraph.Planarization

variable {V D ι : Type*} {P : Planarization V D} {T : ι → Set (Sym2 V)}

/-! ### The split map -/

/-- Splitting at the original vertices amounts to fixing all their darts. -/
private noncomputable def splitRot (P : Planarization V D) : Perm D := by
  classical
  exact ofSubtype (P.rot.subtypePerm (p := fun d ↦ ¬ P.Original d)
    fun d ↦ not_congr (P.original_turn d))

private theorem splitRot_orig (P : Planarization V D) {d : D} (hd : P.Original d) :
    P.splitRot d = d := by
  classical
  exact ofSubtype_apply_of_not_mem _ (not_not.mpr hd)

private theorem splitRot_crossing (P : Planarization V D) {d : D} (hd : ¬ P.Original d) :
    P.splitRot d = P.rot d := by
  classical
  rw [splitRot, ofSubtype_apply_of_mem (p := fun d ↦ ¬ P.Original d) _ hd]
  rfl

namespace IsolatedTriples

/-- Darts belonging to one of the triples. -/
private abbrev Darts (P : Planarization V D) (T : ι → Set (Sym2 V)) :=
  {d // InTriple T (P.edge d)}

/-- Reversal restricted to the triples. -/
private abbrev flip (P : Planarization V D) (T : ι → Set (Sym2 V)) : Perm (Darts P T) :=
  P.rev.subtypePerm fun d ↦ by rw [P.edge_rev]

variable (h : P.IsolatedTriples T)

include h

private theorem splitRot_mem (i : ι) (d : D) : P.edge (P.splitRot d) ∈ T i ↔ P.edge d ∈ T i := by
  by_cases hd : P.Original d
  · rw [P.splitRot_orig hd]
  · rw [P.splitRot_crossing hd, h.closed i d hd]

private theorem splitRot_mark (d : D) :
    InTriple T (P.edge (P.splitRot d)) ↔ InTriple T (P.edge d) :=
  exists_congr fun i ↦ h.splitRot_mem i d

/-- Rotation on the triples, with the original vertices split into leaves. -/
private noncomputable abbrev turn : Perm (Darts P T) := P.splitRot.subtypePerm h.splitRot_mark

/-- The triple containing the given dart. -/
private noncomputable def index (d : Darts P T) : ι := d.property.choose

omit h in
private theorem index_mem (d : Darts P T) : P.edge d ∈ T (index d) := d.property.choose_spec

private theorem index_eq_iff (d : Darts P T) (i : ι) : index d = i ↔ P.edge d ∈ T i :=
  ⟨fun he ↦ he ▸ index_mem d, h.unique (index_mem d)⟩

private theorem index_turn (d : Darts P T) : index (h.turn d) = index d :=
  (h.index_eq_iff _ _).mpr ((h.splitRot_mem _ d).mpr (index_mem d))

private theorem index_flip (d : Darts P T) : index (flip P T d) = index d := by
  apply (h.index_eq_iff _ _).mpr
  change P.edge (P.rev d) ∈ _
  rw [P.edge_rev]
  exact index_mem d

/-! ### Connectivity after splitting the original vertices -/

variable {β : Type*} (f : Darts P T → β)
  (hf : ∀ d, f (flip P T d) = f d) (hr : ∀ d, f (h.turn d) = f d)

include hr in
private theorem turn_pow (d : Darts P T) (n : ℕ) : f ((h.turn ^ n) d) = f d := by
  have hs : h.turn.SameCycle d ((h.turn ^ n) d) := sameCycle_pow_right.mpr (.refl _ _)
  exact (hs.apply_eq_of_apply_eq hr).symm

private theorem turn_pow_val (d : Darts P T) (hd : ¬ P.Original d) (n : ℕ) :
    ((h.turn ^ n) d).val = (P.rot ^ n) d := by
  classical
  rw [turn, subtypePerm_pow]
  change (P.splitRot ^ n) d.val = _
  rw [splitRot, ← map_pow, subtypePerm_pow, ofSubtype_apply_of_mem
    (p := fun d ↦ ¬ P.Original d) _ hd]
  rfl

include hf hr in
private theorem reach_original (d : Darts P T) :
    ∃ a : Darts P T, P.Original a ∧ P.tail a = P.tail d ∧
      P.tail (P.rev a) = P.tail (P.rev d) ∧ f a = f d := by
  by_cases hd : P.Original d
  · exact ⟨d, hd, rfl, rfl, rfl⟩
  obtain ⟨n, -, hn⟩ := (P.strand_cycle d.val).exists_pos_pow_eq_of_mem_periodicPts
    ⟨4, by decide, P.rot_four d.val hd⟩
  let b := flip P T ((h.turn ^ n) d)
  have he : b.val = P.rev (P.strand d) := congrArg P.rev ((h.turn_pow_val d hd n).trans hn)
  have hlt : P.rank b < P.rank d := he.symm ▸ P.rank_lt d hd
  obtain ⟨a, ha, h₁, h₂, hfa⟩ := reach_original b
  refine ⟨a, ha, ?_, ?_, ?_⟩
  · rw [h₁, he, ← P.tail_strand _ (P.not_original_strand d hd), P.strand_strand]
  · rw [h₂, he, P.rev_rev, P.tail_strand d hd]
  · rw [hfa, show b = flip P T ((h.turn ^ n) d) from rfl, hf, h.turn_pow f hr d n]
termination_by P.rank d
decreasing_by exact hlt

include hf hr in
private theorem same_orientation (a b : Darts P T)
    (hx : P.tail a = P.tail b) (hy : P.tail (P.rev a) = P.tail (P.rev b)) : f a = f b := by
  obtain ⟨d, hd, hx₁, hy₁, hfd⟩ := h.reach_original f hf hr a
  obtain ⟨e, he, hx₂, hy₂, hfe⟩ := h.reach_original f hf hr b
  have hde : d = e := Subtype.ext (P.simple d e hd he (hx₁.trans (hx.trans hx₂.symm))
    (hy₁.trans (hy.trans hy₂.symm)))
  rw [← hfd, ← hfe, hde]

include hf hr in
private theorem same_edge (a b : Darts P T) (hab : P.edge a = P.edge b) : f a = f b := by
  rcases Sym2.eq_iff.mp hab with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact h.same_orientation f hf hr a b hx hy
  rw [← hf b]
  refine h.same_orientation f hf hr a (flip P T b) hx ?_
  change P.tail (P.rev a) = P.tail (P.rev (P.rev b))
  rwa [P.rev_rev]

include hf hr in
private theorem same_triple (a b : Darts P T) (hab : index a = index b) :
    f a = f b := by
  by_cases he : P.edge a = P.edge b
  · exact h.same_edge f hf hr a b he
  obtain ⟨d, e, hd, hde, ha, hb, -⟩ :=
    h.contact _ ((h.index_eq_iff a _).mp hab) (index_mem b) he
  let d' : Darts P T := ⟨d, ha.symm ▸ a.property⟩
  obtain ⟨n, -, hn⟩ := hde.exists_pos_pow_eq_of_mem_periodicPts
    ⟨4, by decide, P.rot_four d hd.left⟩
  rw [h.same_edge f hf hr a d' ha.symm, ← h.turn_pow f hr d' n]
  apply h.same_edge f hf hr
  rw [h.turn_pow_val d' hd.left n]
  exact (congrArg P.edge hn).trans hb

/-! ### Euler's inequality -/

variable [Finite ι]

private theorem components :
    Nat.card (orbitRel.Quotient (Subgroup.closure {flip P T, h.turn}) (Darts P T)) ≤
      Nat.card ι := by
  let G := Subgroup.closure ({flip P T, h.turn} : Set (Perm (Darts P T)))
  let q : Darts P T → orbitRel.Quotient G (Darts P T) := Quotient.mk _
  have hq (g : Perm (Darts P T)) (hg : g ∈ G) (d : Darts P T) : q (g d) = q d :=
    Quotient.sound (orbitRel_apply.mpr ⟨⟨g, hg⟩, rfl⟩)
  refine Nat.card_le_card_of_injective (fun x : orbitRel.Quotient G (Darts P T) ↦
    index x.out) ?_
  intro x y he
  have hc := h.same_triple q (hq _ (Subgroup.subset_closure (Set.mem_insert _ _)))
    (hq _ (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))) x.out y.out he
  exact x.out_eq.symm.trans (hc.trans y.out_eq)

variable [Finite D]

private theorem card_original :
    Nat.card {d : Darts P T // P.Original d} = 6 * Nat.card ι := by
  classical
  let A := {d : Darts P T // P.Original d}
  let l (d : A) := index d.val
  have hc (i : ι) : Nat.card {d : A // l d = i} = 6 := by
    refine (Nat.card_congr ?_).trans (h.six i)
    exact ⟨fun d ↦ ⟨d.val.val, (h.index_eq_iff _ _).mp d.property, d.val.property⟩,
      fun d ↦ ⟨⟨⟨d.val, i, d.property.1⟩, d.property.2⟩, (h.index_eq_iff _ _).mpr d.property.1⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let := Fintype.ofFinite ι
  change Nat.card A = _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv l), Nat.card_sigma]
  simp only [hc, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card,
    mul_comm]

omit h [Finite ι] in
private theorem card_flip_le : Nat.card (Darts P T) ≤ 2 * orbitCount (flip P T) := by
  have hs : flip P T ^ 2 = 1 := by
    ext d
    exact P.rev_rev d
  exact (flip P T).card_le_orderOf_mul_orbitCount.trans
    (Nat.mul_le_mul_right _ (orderOf_le_of_pow_eq_one (by decide) hs))

omit [Finite ι] in
private theorem card_turn_le :
    Nat.card (Darts P T) + 3 * Nat.card {d : Darts P T // P.Original d} ≤
      4 * orbitCount h.turn := by
  classical
  let e := Equiv.sumCompl (fun d : Darts P T ↦ P.Original d)
  have he (d : Darts P T) : ¬ P.Original (h.turn d) ↔ ¬ P.Original d := by
    change ¬ P.Original (P.splitRot d) ↔ _
    by_cases hd : P.Original d
    · rw [P.splitRot_orig hd]
    · rw [P.splitRot_crossing hd, P.original_turn]
  let r := h.turn.subtypePerm (p := fun d : Darts P T ↦ ¬ P.Original d) he
  have hsplit : e.permCongr (Perm.sumCongr 1 r) = h.turn := by
    ext d
    obtain ⟨a | b, rfl⟩ := e.surjective d
    · rw [permCongr_apply, e.symm_apply_apply]
      exact (P.splitRot_orig a.property).symm
    · rw [permCongr_apply, e.symm_apply_apply]
      rfl
  have hr : r ^ 4 = 1 := by
    unfold r
    rw [subtypePerm_pow]
    ext d
    exact (h.turn_pow_val d.val d.property 4).trans (P.rot_four _ d.property)
  have hc := r.card_le_orderOf_mul_orbitCount.trans
    (Nat.mul_le_mul_right _ (orderOf_le_of_pow_eq_one (by decide) hr))
  have hd := Nat.card_congr e
  rw [Nat.card_sum] at hd
  rw [← hsplit, Equiv.orbitCount_permCongr, Perm.orbitCount_sumCongr, orbitCount_one]
  omega

/-- The Euler bound for the split map. After suppressing bivalent cuts its dart count
is `4*c + 6*t`, where `c` counts crossings and `t` counts triples. This gives at most
`c - t` faces. -/
private theorem faces_le :
    4 * orbitCount (h.turn * flip P T) + 10 * Nat.card ι ≤ Nat.card (Darts P T) := by
  have he := (flip P T).orbitCount_add_orbitCount_add_orbitCount_mul_le h.turn
  have hcomp := h.components
  have hα := card_flip_le (P := P) (T := T)
  have hρ := h.card_turn_le
  rw [h.card_original] at hρ
  omega

end IsolatedTriples

end PaperLib.SimpleGraph.Planarization

public section

/-! ### Distributing the charge of a split face -/

namespace PaperLib.SimpleGraph.Planarization.IsolatedTriples

variable {V D ι : Type*} {P : Planarization V D} {T : ι → Set (Sym2 V)}
  (h : P.IsolatedTriples T)

private noncomputable abbrev splitFace : Perm (Darts P T) := h.turn * flip P T

private theorem index_splitFace (d : Darts P T) : index (h.splitFace d) = index d := by
  rw [splitFace, Perm.mul_apply, h.index_turn, h.index_flip]

private theorem index_cycle {a b : Darts P T} (hab : h.splitFace.SameCycle a b) :
    index b = index a :=
  (hab.apply_eq_of_apply_eq h.index_splitFace).symm

variable [Fintype D]

open Classical in
private noncomputable def reserve (d : Darts P T) : ℤ := if P.Original d then 12 else 0

open Classical in
private theorem reserve_le (a : Darts P T) :
    (∑ b with h.splitFace.SameCycle a b, reserve b) ≤ 72 := by
  let S := (Finset.univ.filter (h.splitFace.SameCycle a)).filter fun b ↦ P.Original b.val
  let U := Finset.univ.filter fun d ↦ P.edge d ∈ T (index a) ∧ P.Original d
  have hc : S.card ≤ U.card := by
    refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro b hb
    obtain ⟨hb, ho⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (h.index_eq_iff b _).mp (h.index_cycle (Finset.mem_filter.mp hb).2), ho⟩
  have hu : U.card = 6 := by
    unfold U
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact h.six _
  unfold reserve
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (S.card : ℤ) * 12 ≤ 72
  omega

open Classical in
/-- Put the unused part of each split face's allocation on one representative dart. -/
private noncomputable def supplement (d : Darts P T) : ℤ :=
  if d = (Quotient.mk (SameCycle.setoid h.splitFace) d).out then
    72 - ∑ b with h.splitFace.SameCycle d b, reserve b
  else 0

private theorem supplement_nonneg (d : Darts P T) : 0 ≤ h.supplement d := by
  unfold supplement
  split
  · exact sub_nonneg.mpr (h.reserve_le d)
  · exact le_rfl

open Classical in
private theorem budget (d : Darts P T) :
    (∑ b with h.splitFace.SameCycle d b, (reserve b + h.supplement b)) = 72 := by
  let q := Quotient.mk (SameCycle.setoid h.splitFace) d
  let S := Finset.univ.filter (h.splitFace.SameCycle d)
  have hq : q.out ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.exact q.out_eq.symm⟩
  have hs (b) (hb : b ∈ S) :
      h.supplement b = if b = q.out then 72 - ∑ e ∈ S, reserve e else 0 := by
    have hc := (Finset.mem_filter.mp hb).2
    have he : Quotient.mk (SameCycle.setoid h.splitFace) b = q := Quotient.sound hc.symm
    have hrel : Finset.univ.filter (h.splitFace.SameCycle b) = S :=
      Finset.filter_congr fun _ _ ↦ ⟨hc.trans, hc.symm.trans⟩
    rw [supplement, he, hrel]
  rw [Finset.sum_add_distrib, Finset.sum_congr rfl hs, Finset.sum_ite_eq', ite_eq_left hq]
  exact add_sub_cancel _ _

open Classical in
private noncomputable def charge (d : D) : ℤ :=
  if hd : InTriple T (P.edge d) then
    (if P.Original d then 30 else 0) + (reserve ⟨d, hd⟩ + h.supplement ⟨d, hd⟩)
  else if P.Original d then 30 else 18

open Classical in
private theorem charge_marked (d : Darts P T) :
    h.charge d = (if P.Original d then 30 else 0) + (reserve d + h.supplement d) := by
  rw [charge, dite_eq_left d.property]

open Classical in
private theorem charge_lower (d : D) :
    (if P.Original d then if InTriple T (P.edge d) then 42 else 30
      else if InTriple T (P.edge d) then 0 else 18) ≤ h.charge d := by
  by_cases hd : InTriple T (P.edge d)
  · have := h.supplement_nonneg ⟨d, hd⟩
    rw [charge, dite_eq_left hd, reserve]
    split_ifs <;> omega
  · rw [charge, dite_eq_right hd]
    simp only [ite_eq_right hd, le_refl]

/-! ### Faces meeting at most one original vertex -/

omit [Fintype D] in
private theorem split_iterate (a : Darts P T)
    (hu : ∀ b, P.face.SameCycle a b → P.Original b → b = a) (n : ℕ) :
    ((h.splitFace ^ n) a).val = (P.face ^ n) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let b := flip P T ((h.splitFace ^ n) a)
    have hb : b.val = P.rev ((P.face ^ n) a) := congrArg P.rev ih
    rw [pow_succ', pow_succ' P.face, Perm.mul_apply, Perm.mul_apply]
    change P.splitRot b.val = P.rot (P.rev ((P.face ^ n) a))
    rw [← hb]
    by_cases ho : P.Original b
    · have hba : P.rot b = a.val := hu _ (by
        rw [hb]
        exact sameCycle_apply_right.mpr (sameCycle_pow_right.mpr (SameCycle.refl P.face _)))
        (P.original_rot _ ho)
      have ha : P.Original a := hba ▸ P.original_rot _ ho
      have hi : index b = index a :=
        (h.index_flip _).trans (h.index_cycle (sameCycle_pow_right.mpr (SameCycle.refl _ _)))
      have ht : P.tail b = P.tail a := (P.tail_rot _ ho).symm.trans (congrArg P.tail hba)
      rw [P.splitRot_orig ho, hba]
      exact h.ends _ ((h.index_eq_iff _ _).mp hi) (index_mem a) ho ha ht
    · exact P.splitRot_crossing ho

private theorem charge_single (a : Darts P T)
    (hu : ∀ b, P.face.SameCycle a b → P.Original b → b = a) :
    72 ≤ P.total h.charge a := by
  classical
  have he : (∑ b with h.splitFace.SameCycle a b, h.charge b) = P.total h.charge a := by
    refine Finset.sum_bij (fun b _ ↦ b.val) ?_ (fun _ _ _ _ ↦ Subtype.ext) ?_
      (fun _ _ ↦ rfl)
    · intro b hb
      obtain ⟨n, rfl⟩ := (Finset.mem_filter.mp hb).2.exists_nat_pow_eq
      rw [h.split_iterate a hu]
      exact mem_boundary.mpr (sameCycle_pow_right.mpr (SameCycle.refl P.face _))
    · intro e he
      obtain ⟨n, rfl⟩ := (mem_boundary.mp he).exists_nat_pow_eq
      exact ⟨(h.splitFace ^ n) a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        sameCycle_pow_right.mpr (SameCycle.refl _ _)⟩, h.split_iterate a hu n⟩
  rw [← he, ← h.budget a]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [h.charge_marked]
  exact le_add_of_nonneg_left (by split <;> decide)

private theorem charge_face (d : D)
    (hd : ∀ e ∈ P.boundary d, InTriple T (P.edge e)) :
    72 ≤ P.total h.charge d := by
  classical
  let S := P.boundary d
  by_cases htwo : 2 ≤ (S.filter P.Original).card
  · calc
      72 ≤ ∑ e ∈ S, (if P.Original e then (42 : ℤ) else 0) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        change (72 : ℤ) ≤ (S.filter P.Original).card * 42
        omega
      _ ≤ _ := Finset.sum_le_sum fun e he ↦ by
        simpa only [ite_eq_left (hd e he)] using h.charge_lower e
  by_cases ho : ∃ a ∈ S, P.Original a
  · obtain ⟨a, ha, hoa⟩ := ho
    rw [← total_same _ ha]
    refine h.charge_single ⟨a, hd a ha⟩ fun b hb hob ↦ ?_
    have hle : (S.filter P.Original).card ≤ 1 := by omega
    exact Finset.card_le_one.mp hle b
      (Finset.mem_filter.mpr ⟨mem_boundary.mpr ((mem_boundary.mp ha).trans hb), hob⟩)
      a (Finset.mem_filter.mpr ⟨ha, hoa⟩)
  · exact h.charge_single ⟨d, hd d (boundary_self _ _)⟩ fun b hb hob ↦
      (ho ⟨b, mem_boundary.mpr hb, hob⟩).elim

/-! ### Total charge -/

open Classical in
private theorem sum_budget :
    (∑ a : Darts P T, (reserve a + h.supplement a)) = 72 * (orbitCount h.splitFace : ℤ) := by
  let := Fintype.ofFinite (Quotient (SameCycle.setoid h.splitFace))
  rw [← h.splitFace.sum_quotient_sameCycle_sum_range, orbitCount_def, Nat.card_eq_fintype_card,
    ← nsmul_eq_mul', ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun q _ ↦ (h.splitFace.sum_range_minimalPeriod
    (fun x ↦ reserve x + h.supplement x) q.out).trans (h.budget q.out)

open Classical in
private noncomputable def initial (P : Planarization V D) (d : D) : ℤ :=
  if P.Original d then 30 else 18

private theorem sum_initial (P : Planarization V D) :
    ∑ d, initial P d = 18 * (Nat.card D : ℤ) + 12 * Nat.card {d // P.Original d} := by
  classical
  have he (d : D) : initial P d = 18 + (if P.Original d then 12 else 0) := by
    unfold initial
    split <;> rfl
  simp only [he, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_filter, Fintype.card_subtype, Nat.card_eq_fintype_card, mul_comm]

open Classical in
private theorem charge_diff :
    ∑ d, (h.charge d - initial P d) =
      (∑ a : Darts P T, (reserve a + h.supplement a)) +
        18 * Nat.card {d : Darts P T // P.Original d} - 18 * Nat.card (Darts P T) := by
  let M := fun d ↦ InTriple T (P.edge d)
  have he (a : Darts P T) :
      h.charge a - initial P a =
        reserve a + h.supplement a + (if P.Original a then 18 else 0) - 18 := by
    rw [h.charge_marked, initial]
    split <;> omega
  have hz (d : {d // ¬ M d}) : h.charge d - initial P d = 0 := by
    rw [charge, dite_eq_right d.property, initial, sub_self]
  rw [← Fintype.sum_subtype_add_sum_subtype M]
  change (∑ a : Darts P T, (h.charge a - initial P a)) + _ = _
  simp only [he, hz, Finset.sum_const_zero, add_zero, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_filter, Fintype.card_subtype, Nat.card_eq_fintype_card, mul_comm]

private theorem sum_charge [Finite ι] :
    ∑ d, h.charge d + 72 * Nat.card ι ≤
      18 * (Nat.card D : ℤ) + 12 * Nat.card {d // P.Original d} := by
  have hd := h.charge_diff
  rw [Finset.sum_sub_distrib, sum_initial, h.sum_budget, h.card_original] at hd
  have hf : 4 * orbitCount h.splitFace + 10 * Nat.card ι ≤ Nat.card (Darts P T) := h.faces_le
  omega

/-- An isolated crossing triple pays for six more edges. All faces consisting only of
marked darts are paid in full. Mixed faces receive at least 42 at each marked original corner. -/
theorem exists_charge [Finite ι] (h : P.IsolatedTriples T) :
    ∃ w : D → ℤ, TriangleFreeOutside.ValidCharge P (InTriple T) w ∧
      ∑ d, w d + 72 * Nat.card ι ≤
        18 * (Nat.card D : ℤ) + 12 * Nat.card {d // P.Original d} :=
  ⟨h.charge, ⟨h.charge_lower, h.charge_face⟩, h.sum_charge⟩

end PaperLib.SimpleGraph.Planarization.IsolatedTriples
