/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Penrose.Cancellation

/-! Literal interval certification: every physical graph subset lies in
exactly one of the greedy intervals, including when the baseline graph
is nonempty. The aggregate signed identity needs no oracle of intervals. -/

@[expose] public section

namespace C183Penrose
noncomputable section

open Classical Finset C183Coeff in
/-- Membership in the interval between the core and its union with the optional edges. -/
def inCell {n : ℕ} (c : Cell n) (G : Edges n) : Prop :=
  c.1⊆G ∧ G⊆c.1∪c.2

open Classical Finset C183Coeff in
theorem interval_optional_erase_iff {n : ℕ} {e : IndexEdge n} {c : Cell n}
    (miss : e ∉ c.1) (G : Edges n) :
    inCell (addOptional e c) G ↔ inCell c (G.erase e) := by
  unfold inCell addOptional
  change (c.1⊆G ∧ G⊆c.1∪insert e c.2) ↔ _
  constructor
  · rintro ⟨sub,sup⟩
    refine ⟨fun k hk=>mem_erase.mpr ⟨fun h=>miss (h ▸ hk),sub hk⟩, ?_⟩
    intro k hk
    rcases mem_union.mp (sup (mem_erase.mp hk).2) with a|a
    · exact mem_union_left _ a
    · rcases mem_insert.mp a with eq|b
      · exact ((mem_erase.mp hk).1 eq).elim
      · exact mem_union_right _ b
  · rintro ⟨sub,sup⟩
    refine ⟨sub.trans (erase_subset _ _),?_⟩
    intro k hk
    by_cases eq : k=e
    · exact mem_union_right _ (mem_insert.mpr (Or.inl eq))
    · rcases mem_union.mp (sup (mem_erase.mpr ⟨eq,hk⟩)) with a|a
      · exact mem_union_left _ a
      · exact mem_union_right _ (mem_insert_of_mem a)

open Classical Finset C183Coeff in
theorem interval_forced_erase_iff {n : ℕ} {e : IndexEdge n} {c : Cell n}
    (miss : e ∉ c.1) (G : Edges n) :
    inCell (addCore e c) G ↔ e∈G ∧ inCell c (G.erase e) := by
  have conv : inCell (addCore e c) G ↔ e∈G ∧ inCell (addOptional e c) G := by
    unfold inCell addCore addOptional
    change (insert e c.1⊆G ∧ G⊆insert e c.1∪c.2) ↔
      e∈G ∧ (c.1⊆G ∧ G⊆c.1∪insert e c.2)
    rw [Finset.insert_union,Finset.union_insert]
    constructor
    · rintro ⟨sub,sup⟩
      exact ⟨sub (mem_insert_self _ _),(subset_insert _ _).trans sub,sup⟩
    · rintro ⟨inG,sub,sup⟩
      exact ⟨insert_subset_iff.mpr ⟨inG,sub⟩,sup⟩
  rw [conv,interval_optional_erase_iff miss]

open Classical Finset C183Coeff in
theorem interval_skipped_erase_iff {n : ℕ} {e : IndexEdge n} {c : Cell n}
    (missT : e ∉ c.1) (missO : e ∉ c.2) (G : Edges n) :
    inCell c G ↔ e∉G ∧ inCell c (G.erase e) := by
  constructor
  · intro h
    have no : e∉G := fun k=>(mem_union.mp (h.2 k)).elim missT missO
    exact ⟨no,by rwa [erase_eq_of_notMem no]⟩
  · rintro ⟨no,h⟩
    rwa [erase_eq_of_notMem no] at h

open Classical Finset C183Coeff in
theorem greedy_intervals_cover_unique {n : ℕ} (ls : List (IndexEdge n))
    (K G : Edges n) (nd : ls.Nodup) (sub : G ⊆ ls.toFinset) :
    ∃! c : Cell n,c∈cells ls K ∧ inCell c G := by
  induction ls generalizing K G with
  | nil =>
    have g0 : G=∅ := by exact subset_empty.mp sub
    subst G
    refine ⟨(∅,∅),by simp [cells,inCell],?_⟩
    intro a h
    exact mem_singleton.mp h.1
  | cons e es ih =>
    have miss : e∉es.toFinset := by simpa using (List.nodup_cons.mp nd).1
    have nd' := (List.nodup_cons.mp nd).2
    have tail : G.erase e⊆es.toFinset := by
      intro a ha
      have hh := sub (mem_erase.mp ha).2
      rw [List.toFinset_cons] at hh
      exact (mem_insert.mp hh).resolve_left (mem_erase.mp ha).1
    have mt (Q : Edges n) {c : Cell n} (h : c∈cells es Q) : e∉c.1 :=
      fun q=>miss ((cell_both_in_remaining es Q h).1 q)
    have mo (Q : Edges n) {c : Cell n} (h : c∈cells es Q) : e∉c.2 :=
      fun q=>miss ((cell_both_in_remaining es Q h).2 q)
    by_cases close : reach K e.1 e.2
    · rw [cells,ite_eq_left close]
      obtain ⟨c,h,uniq⟩ := ih K (G.erase e) nd' tail
      refine ⟨addOptional e c,⟨mem_image.mpr ⟨c,h.1,rfl⟩,
        (interval_optional_erase_iff (mt K h.1) G).mpr h.2⟩,?_⟩
      intro y hy
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hy.1
      exact congrArg (addOptional e) (uniq d ⟨hd,(interval_optional_erase_iff (mt K hd) G).mp hy.2⟩)
    · rw [cells,ite_eq_right close]
      by_cases inG : e∈G
      · obtain ⟨c,h,uniq⟩ := ih (insert e K) (G.erase e) nd' tail
        refine ⟨addCore e c,⟨mem_union_right _ (mem_image.mpr ⟨c,h.1,rfl⟩),
          (interval_forced_erase_iff (mt _ h.1) G).mpr ⟨inG,h.2⟩⟩,?_⟩
        intro y hy
        rcases mem_union.mp hy.1 with nop|yes
        · exact (((interval_skipped_erase_iff (mt _ nop) (mo _ nop) G).mp hy.2).1 inG).elim
        · obtain ⟨d,hd,rfl⟩ := mem_image.mp yes
          exact congrArg (addCore e)
            (uniq d ⟨hd,((interval_forced_erase_iff (mt _ hd) G).mp hy.2).2⟩)
      · obtain ⟨c,h,uniq⟩ := ih K (G.erase e) nd' tail
        refine ⟨c,⟨mem_union_left _ h.1,
          (interval_skipped_erase_iff (mt _ h.1) (mo _ h.1) G).mpr ⟨inG,h.2⟩⟩,?_⟩
        intro y hy
        rcases mem_union.mp hy.1 with nop|yes
        · exact uniq y ⟨nop,((interval_skipped_erase_iff (mt _ nop) (mo _ nop) G).mp hy.2).2⟩
        · obtain ⟨d,hd,rfl⟩ := mem_image.mp yes
          exact (inG ((interval_forced_erase_iff (mt _ hd) G).mp hy.2).1).elim

open Classical Finset C183Coeff in
theorem interval_preserves_actual_components {n : ℕ} (ls : List (IndexEdge n))
    (K G : Edges n) (nd : ls.Nodup) {c : Cell n} (hc : c ∈ cells ls K) (hit : inCell c G)
    (i j : Fin n) : reach (K∪G) i j ↔ reach (K∪c.1) i j := by
  induction ls generalizing K G c with
  | nil =>
    have eq : c=(∅,∅) := mem_singleton.mp hc
    subst c
    have g0 : G=∅ := by apply subset_empty.mp; simpa using hit.2
    simp [g0]
  | cons e es ih =>
    have miss : e∉es.toFinset := by simpa using (List.nodup_cons.mp nd).1
    have nd' := (List.nodup_cons.mp nd).2
    have mt (Q : Edges n) {d : Cell n} (h : d∈cells es Q) : e∉d.1 :=
      fun q=>miss ((cell_both_in_remaining es Q h).1 q)
    have mo (Q : Edges n) {d : Cell n} (h : d∈cells es Q) : e∉d.2 :=
      fun q=>miss ((cell_both_in_remaining es Q h).2 q)
    by_cases close : reach K e.1 e.2
    · rw [cells,ite_eq_left close] at hc
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hc
      have cut := (interval_optional_erase_iff (mt _ hd) G).mp hit
      change reach (K∪G) i j ↔ reach (K∪d.1) i j
      by_cases hg : e∈G
      · calc
          _↔reach (insert e (K∪G.erase e)) i j := by rw [←Finset.union_insert,insert_erase hg]
          _↔reach (K∪G.erase e) i j := close_insert_preserves_reach close i j
          _↔_ := ih K (G.erase e) nd' hd cut
      · exact ih K G nd' hd (by simpa only [erase_eq_of_notMem hg] using cut)
    · rw [cells,ite_eq_right close,mem_union] at hc
      rcases hc with skip|force
      · exact ih K G nd' skip hit
      · obtain ⟨d,hd,rfl⟩ := mem_image.mp force
        obtain ⟨ge,cut⟩ := (interval_forced_erase_iff (mt _ hd) G).mp hit
        change reach (K∪G) i j ↔ reach (K∪insert e d.1) i j
        calc
          _↔reach ((insert e K)∪G.erase e) i j := by
            rw [Finset.insert_union,←Finset.union_insert,insert_erase ge]
          _↔reach ((insert e K)∪d.1) i j := ih _ _ nd' hd cut
          _↔_ := by rw [Finset.insert_union,Finset.union_insert]

end
end C183Penrose
