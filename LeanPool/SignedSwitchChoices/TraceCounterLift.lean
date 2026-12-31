/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterRevision

/-!
# Lifting each optimal partition across a shortest first move

A legal switch changes four statuses. A shortest first move can be
certified using one old optimal partition and replacing a single
member by precisely as many trails as there are gained discrepancies.
The new partition is then optimal. Conversely every new optimum
is obtained in this way, possibly from different old optima.
-/

@[expose] public section
namespace TraceCounter
variable {n : Nat} {G X H : Graph n} {a b c d : Fin n}
  {P Q R : List (Walk n)} {p q : Nat}

theorem movePartition (t : Partition G H P) (e : P.Perm Q) : Partition G H Q := by
  have u := List.Perm.flatMap_right Walk.edges e
  exact ⟨fun T h => t.1 T (e.mem_iff.mpr h), u.nodup_iff.mp t.2.1,
    u.symm.trans t.2.2⟩

private theorem cutMarked (G : Graph n) (t : ∀ T ∈ P, Trail X H T) :
    ∃ R Q : List (Walk n), P.Perm (R ++ Q) ∧ (∀ T ∈ Q, Trail G H T) ∧
      R.length ≤ (red (P.flatMap Walk.edges) (diff G H)).length ∧
      4 * R.length ≤ (R.flatMap Walk.edges).length := by
  induction P with
  | nil => exact ⟨[],[], by simp⟩
  | cons T L ih =>
    have u := t T (List.mem_cons_self ..)
    obtain ⟨R,Q,h,good,bound,num⟩ :=
      ih (fun V hv => t V (List.mem_cons_of_mem _ hv))
    have split : (red ((T :: L).flatMap Walk.edges) (diff G H)).length =
        (red T.edges (diff G H)).length + (red (L.flatMap Walk.edges) (diff G H)).length := by
      simp only [List.flatMap_cons, red, List.filter_append, List.length_append]
    by_cases z : (red T.edges (diff G H)).length = 0
    · refine ⟨R,T::Q,(List.Perm.cons T h).trans List.perm_middle.symm,?_,by omega,num⟩
      have sub : T.edges ⊆ diff G H := by
        intro e he
        apply Classical.byContradiction
        intro fail
        have hy : e ∈ red T.edges (diff G H) := List.mem_filter.mpr ⟨he,decide_eq_true fail⟩
        have := List.length_pos_of_mem hy
        omega
      intro V hv
      rcases List.mem_cons.mp hv with rfl | inside
      · exact keepTrail u sub
      · exact good V inside
    · refine ⟨T::R,Q,List.Perm.cons T h,good,?_,?_⟩
      · rw [List.length_cons]
        omega
      · have size := four_le u
        rw [List.length_cons,List.flatMap_cons,List.length_append]
        omega

/-- R replaces a trail of an old optimum, keeping Q, and its length counts gained discrepancies. -/
def Replacement (G X H : Graph n) (R Q : List (Walk n)) : Prop :=
  (∃ T, Partition G H (T :: Q) ∧ Maximum G H (Q.length + 1)) ∧
  Partition X H (R ++ Q) ∧ R.length = (red (diff X H) (diff G H)).length

theorem liftOptimum (h : Instance G X H a b c d) (first : FirstStep G X H)
    (m : Maximum X H P.length) (t : Partition X H P) :
    ∃ R Q, P.Perm (R ++ Q) ∧ Replacement G X H R Q := by
  obtain ⟨p,k⟩ := maximumExists h.1 h.2.2.1 h.2.2.2.1
  have exactSize := (firstStepIff h k m).mp first
  obtain ⟨R,Q,pr,good,bound,num⟩ := cutMarked G t.1
  have newpart := movePartition t pr
  have nd := newpart.2.1
  rw [List.flatMap_append] at nd
  have f := familyOf good (List.nodup_append.mp nd).2.1
  have len := pr.length_eq
  rw [List.length_append] at len
  have hcard := newpart.2.2.length_eq
  rw [List.flatMap_append,List.length_append] at hcard
  have beq : (red (P.flatMap Walk.edges) (diff G H)).length =
      (red (diff X H) (diff G H)).length :=
    (t.2.2.filter (fun e : Edge n => decide (e ∉ diff G H))).length_eq
  have size := switchDiffSize h
  obtain ⟨le,eq⟩ := compareFamily h.1 h.2.2.1 h.2.2.2.1 k f
  have short : Q.length < p := by
    apply Classical.byContradiction
    intro hq
    specialize eq (by omega)
    omega
  have ep : Q.length + 1 = p := by omega
  have miss : ¬ Partition G H Q := by
    intro u
    have e := u.2.2.length_eq
    omega
  obtain ⟨T,g⟩ := augmentFamily h.1 h.2.2.1 f
    (residualBalance h.1 h.2.2.1 h.2.2.2.1 f.1 f.2.1) miss
  have old := partitionOfTop h.1 h.2.2.1 h.2.2.2.1 k g (by simpa only [List.length_cons] using ep)
  exact ⟨R,Q,pr,⟨T,old,ep.symm ▸ k⟩,newpart,by omega⟩

theorem replacementOptimal (h : Instance G X H a b c d) (r : Replacement G X H R Q) :
    Maximum X H (R ++ Q).length ∧ FirstStep G X H := by
  obtain ⟨⟨T,_,m⟩,hp,len⟩ := r
  obtain ⟨q,t⟩ := maximumExists h.2.1 h.2.2.1 (switchChecks h).2.1
  have lo := t.2 _ hp
  have hi := (switchStepIff h _ _).mp (lemmaSix h _ _ m t)
  rw [List.length_append] at lo
  constructor
  · rw [List.length_append,show R.length + Q.length = q by omega]
    exact t
  · exact (firstStepIff h m t).mpr (by omega)

/-- Only an old optimum and an ordinary partition after the exchange
are needed for this single-trail certificate. -/
theorem replacementIff (h : Instance G X H a b c d) :
    FirstStep G X H ↔ ∃ R Q, Replacement G X H R Q := by
  constructor
  · intro first
    obtain ⟨q,m⟩ := maximumExists h.2.1 h.2.2.1 (switchChecks h).2.1
    obtain ⟨P,t,rfl⟩ := m.1
    obtain ⟨R,Q,_,r⟩ := liftOptimum h first m t
    exact ⟨R,Q,r⟩
  · rintro ⟨R,Q,r⟩
    exact (replacementOptimal h r).2

end TraceCounter
