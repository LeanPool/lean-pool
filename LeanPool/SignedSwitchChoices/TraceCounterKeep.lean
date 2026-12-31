/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterFamily

/-!
# Retaining the unchanged trails of a partition

An edge lying in both discrepancies has its colour determined by
membership in the common target H. Discard just those trails which
use at least one edge of the new discrepancy outside the old one.
Each discarded trail costs at least four edges. If it meets k new
edges it contributes k-1 to the saving in the bound on their number.
-/

@[expose] public section
namespace TraceCounter

variable {n : Nat} {G G' H D R B X Y : Graph n} {P : List (Walk n)}
  {e f : Edge n} {W : Walk n}

private theorem keepPair {E : Graph n} (h : pairs R B E = true)
    (sub : E ⊆ D)
    (re : ∀ u ∈ D, u ∈ R → u ∈ X)
    (bl : ∀ u ∈ D, u ∈ B → u ∈ Y) : pairs X Y E = true := by
  induction E using pairs.induct with
  | case1 => rfl
  | case2 => simp [pairs] at h
  | case3 a b rest ih =>
    simp [pairs] at h ⊢
    have ma : a ∈ D := sub (List.mem_cons_self ..)
    have mb : b ∈ D := sub (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have tail : rest ⊆ D :=
      fun _ m => sub (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))
    exact ⟨⟨re a ma h.1.1, bl b mb h.1.2⟩, ih h.2 tail⟩

/-- A trail avoiding the added edges is still alternating, including
when the first edge is blue. No switch hypothesis is needed. -/
theorem keepTrail (tr : Trail G' H W) (sub : W.edges ⊆ diff G H) :
    Trail G H W := by
  have re : ∀ u ∈ diff G H, u ∈ red G' H → u ∈ red G H := by
    intro u mem col
    simp [diff,red,blue] at mem col ⊢
    exact mem.resolve_right (fun h => col.2 h.1)
  have bl : ∀ u ∈ diff G H, u ∈ blue G' H → u ∈ blue G H := by
    intro u mem col
    simp [diff,red,blue] at mem col ⊢
    exact mem.resolve_left (fun h => h.2 col.1)
  refine ⟨tr.1, ?_⟩
  rcases tr.2 with alt | alt
  · exact Or.inl (keepPair alt sub re bl)
  · exact Or.inr (keepPair alt sub bl re)

/-- Sum of all hits beyond the first on each trail, measured against
an edge list D. A trail wholly contained in D contributes zero. -/
def extraHits (D : Graph n) : List (Walk n) → Nat
  | [] => 0
  | T :: L => (red T.edges D).length - 1 + extraHits D L

theorem extraHits_ge (D : Graph n) (hw : W ∈ P) :
    (red W.edges D).length - 1 ≤ extraHits D P := by
  induction P with
  | nil => simp at hw
  | cons T L ih =>
    rw [extraHits]
    rcases List.mem_cons.mp hw with rfl | h
    · omega
    · have k := ih h
      omega

private theorem redJoin (E F D : Graph n) :
    (red (E ++ F) D).length = (red E D).length + (red F D).length := by
  simp only [red, List.filter_append, List.length_append]

private theorem keepPartial (G : Graph n) (tr : ∀ W ∈ P, Trail G' H W) :
    ∃ Q : List (Walk n), (∀ W ∈ Q, Trail G H W) ∧
      List.Sublist (Q.flatMap Walk.edges) (P.flatMap Walk.edges) ∧
      P.length + extraHits (diff G H) P =
        Q.length + (red (P.flatMap Walk.edges) (diff G H)).length ∧
      (Q.flatMap Walk.edges).length + 4 * P.length ≤
        (P.flatMap Walk.edges).length + 4 * Q.length := by
  induction P with
  | nil => exact ⟨[], by simp [extraHits, red]⟩
  | cons T L ih =>
    have top := tr T (List.mem_cons_self ..)
    obtain ⟨Q,good,inc,count,edges⟩ :=
      ih (fun U hu => tr U (List.mem_cons_of_mem _ hu))
    by_cases empty : (red T.edges (diff G H)).length = 0
    · have sub : T.edges ⊆ diff G H := by
        have s := List.length_eq_zero_iff.mp empty
        intro u h
        by_cases d : u ∈ diff G H
        · exact d
        have mem : u ∈ red T.edges (diff G H) := List.mem_filter.mpr ⟨h, by simp [d]⟩
        rw [s] at mem
        exact False.elim (List.not_mem_nil mem)
      refine ⟨T :: Q, ?_, ?_, ?_, ?_⟩
      · intro U hu
        rcases List.mem_cons.mp hu with rfl | h
        · exact keepTrail top sub
        · exact good U h
      · simp only [List.flatMap_cons]
        exact inc.append_left _
      · rw [List.length_cons, List.length_cons, extraHits, List.flatMap_cons, redJoin]
        omega
      · simp only [List.flatMap_cons, List.length_append, List.length_cons]
        omega
    · refine ⟨Q, good, ?_, ?_, ?_⟩
      · rw [List.flatMap_cons]
        exact List.sublist_append_of_sublist_right inc
      · rw [List.length_cons, extraHits, List.flatMap_cons, redJoin]
        omega
      · have four := four_le top
        rw [List.flatMap_cons, List.length_append, List.length_cons]
        omega

/-- Exact accounting for all multiple hits in the new partition. -/
theorem keepCount (G : Graph n) (hp : Partition G' H P) :
    ∃ Q, Family G H Q ∧
      P.length + extraHits (diff G H) P =
        Q.length + (red (diff G' H) (diff G H)).length ∧
      (Q.flatMap Walk.edges).length + 4 * P.length ≤
        (diff G' H).length + 4 * Q.length := by
  obtain ⟨Q,good,inc,count,edges⟩ := keepPartial G hp.1
  have perm : (red (P.flatMap Walk.edges) (diff G H)).length =
      (red (diff G' H) (diff G H)).length :=
    (hp.2.2.filter (fun e : Edge n => decide (e ∉ diff G H))).length_eq
  rw [perm] at count
  rw [hp.2.2.length_eq] at edges
  exact ⟨Q, familyOf good (inc.nodup hp.2.1), count, edges⟩

theorem keepFamily (hp : Partition G' H P) :
    ∃ Q, Family G H Q ∧
      P.length ≤ Q.length + (red (diff G' H) (diff G H)).length ∧
      (Q.flatMap Walk.edges).length + 4 * P.length ≤
        (diff G' H).length + 4 * Q.length := by
  obtain ⟨Q,fam,count,edges⟩ := keepCount G hp
  exact ⟨Q,fam,by omega,edges⟩

/-- If two distinct added edges lie on one trail, at least one of the
charges for a discarded trail is saved. -/
theorem keepTogether (hp : Partition G' H P)
    (he : e ∈ red (diff G' H) (diff G H))
    (hf : f ∈ red (diff G' H) (diff G H))
    (hne : e ≠ f) (ht : Together P e f) :
    ∃ Q, Family G H Q ∧
      P.length + 1 ≤ Q.length + (red (diff G' H) (diff G H)).length ∧
      (Q.flatMap Walk.edges).length + 4 * P.length ≤
        (diff G' H).length + 4 * Q.length := by
  obtain ⟨Q,fam,count,edges⟩ := keepCount G hp
  obtain ⟨T,ht,te,tf⟩ := ht
  have sub : [e,f] ⊆ red T.edges (diff G H) := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact List.mem_filter.mpr ⟨te, (List.mem_filter.mp he).2⟩
    · have eq := List.mem_singleton.mp hu
      subst u
      exact List.mem_filter.mpr ⟨tf, (List.mem_filter.mp hf).2⟩
  have distinct : [e,f].Nodup := by simp [hne]
  have two : 2 ≤ (red T.edges (diff G H)).length := distinct.length_le_of_subset sub
  have saved := extraHits_ge (diff G H) ht
  exact ⟨Q,fam,by omega,edges⟩

end TraceCounter
