/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterDistance

/-!
# A local test via a common family of alternating trails

When two graphs have the same target, edges of their two differences
agree in colour on the intersection. We count how many trails can be
kept wholly in that intersection.
-/

@[expose] public section
namespace TraceCounter
variable {n : Nat} {G X H D : Graph n} {P : List (Walk n)}
  {p q : Nat} {e f : Edge n}

/-- Q is a family of edge-disjoint alternating closed trails for both G and X against H. -/
def CommonFamily (G X H : Graph n) (Q : List (Walk n)) : Prop :=
  Family G H Q ∧ Family X H Q

/-- The largest attained number of trails in a common family for G and X against H is c. -/
def CommonMaximum (G X H : Graph n) (c : Nat) : Prop :=
  (∃ Q, CommonFamily G X H Q ∧ Q.length = c) ∧
  ∀ Q, CommonFamily G X H Q → Q.length ≤ c

/-- An existential condition on a partition attaining the maximum. -/
def CanShare (G H : Graph n) (e f : Edge n) : Prop :=
  ∃ P, Partition G H P ∧ Maximum G H P.length ∧ Together P e f

private theorem redLength (U V D : Graph n) :
    (red (U ++ V) D).length = (red U D).length + (red V D).length := by
  simp only [red, List.filter_append, List.length_append]

private theorem trimAux (D : Graph n) (P : List (Walk n)) :
    ∃ Q : List (Walk n), Q.Sublist P ∧ (∀ T ∈ Q, T.edges ⊆ D) ∧
      P.length + extraHits D P = Q.length + (red (P.flatMap Walk.edges) D).length := by
  induction P with
  | nil => exact ⟨[], by simp [extraHits, red]⟩
  | cons T L ih =>
    obtain ⟨Q,inc,inside,ct⟩ := ih
    by_cases z : (red T.edges D).length = 0
    · refine ⟨T :: Q, inc.cons_cons T, ?_, ?_⟩
      · intro V hv
        rcases List.mem_cons.mp hv with rfl|t
        · intro e he
          apply Classical.byContradiction
          intro h
          have m : e ∈ red V.edges D := List.mem_filter.mpr ⟨he,decide_eq_true h⟩
          have := List.length_pos_of_mem m
          omega
        · exact inside V t
      · rw [List.length_cons, List.length_cons, extraHits, List.flatMap_cons, redLength]
        omega
    · refine ⟨Q,inc.cons T,inside,?_⟩
      rw [List.length_cons, extraHits, List.flatMap_cons, redLength]
      omega

private theorem subTrails {Q : List (Walk n)} (inc : Q.Sublist P) :
    (Q.flatMap Walk.edges).Sublist (P.flatMap Walk.edges) := by
  induction inc with
  | slnil => exact List.Sublist.refl _
  | cons a _ ih => exact List.sublist_append_of_sublist_right ih
  | cons_cons a _ ih => exact ih.append_left _

theorem commonTrim (X : Graph n) (t : Partition G H P) :
    ∃ Q, CommonFamily G X H Q ∧
      P.length + extraHits (diff X H) P = Q.length + (red (diff G H) (diff X H)).length := by
  obtain ⟨Q,inc,inside,ct⟩ := trimAux (diff X H) P
  have sub : (Q.flatMap Walk.edges).Sublist (P.flatMap Walk.edges) :=
    subTrails inc
  have nd := sub.nodup t.2.1
  have a : ∀ V ∈ Q, Trail G H V := fun V h => t.1 _ (inc.subset h)
  have b : ∀ V ∈ Q, Trail X H V := fun V h => keepTrail (a V h) (inside V h)
  have eq := (t.2.2.filter (fun e : Edge n => decide (e ∉ diff X H))).length_eq
  exact ⟨Q,⟨familyOf a nd,familyOf b nd⟩,ct.trans (congrArg (Q.length + ·) eq)⟩

private theorem boundedCommon {P : Nat → Prop} (m : Nat) (ex : ∃ k, P k)
    (hb : ∀ k, P k → k ≤ m) : ∃ p, P p ∧ ∀ q, P q → q ≤ p := by
  induction m with
  | zero =>
    obtain ⟨p,hp⟩ := ex
    exact ⟨p, hp, fun q hq => Nat.le_trans (hb q hq) (Nat.zero_le p)⟩
  | succ m ih =>
    by_cases t : P (m+1)
    · exact ⟨m+1,t,hb⟩
    apply ih
    intro k hk
    have nn : k ≠ m+1 := by rintro rfl; exact t hk
    specialize hb k hk
    omega

theorem commonExists (G X H : Graph n) : ∃ c, CommonMaximum G X H c := by
  let hit (k : Nat) := ∃ Q, CommonFamily G X H Q ∧ Q.length = k
  have h : hit 0 := ⟨[], by simp [CommonFamily, Family],rfl⟩
  have b : ∀ k, hit k → k ≤ (diff G H).length := by
    rintro k ⟨Q,t,rfl⟩
    exact familyBound t.1
  obtain ⟨c,u,m⟩ := boundedCommon (diff G H).length ⟨_,h⟩ b
  exact ⟨c,u,fun Q t => m Q.length ⟨Q,t,rfl⟩⟩

theorem CommonMaximum.swap (c : CommonMaximum G X H q) : CommonMaximum X G H q := by
  obtain ⟨Q,t,e⟩ := c.1
  exact ⟨⟨Q,t.symm,e⟩,fun R s => c.2 R s.symm⟩

theorem partitionOfTop (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (m : Maximum G H p) (u : Family G H P) (len : P.length = p) :
    Partition G H P := by
  apply Classical.byContradiction
  intro h
  obtain ⟨W,w⟩ := augmentFamily sg sh u (residualBalance sg sh hd u.1 u.2.1) h
  have v := (compareFamily sg sh hd m w).1
  rw [List.length_cons, len] at v
  omega

private theorem noCover (u : CommonFamily G X H P)
    (he : e ∈ red (diff G H) (diff X H)) : ¬ Partition G H P := by
  intro t
  obtain ⟨a,b⟩ := List.mem_filter.mp he
  exact of_decide_eq_true b (u.2.2.2 (t.2.2.mem_iff.mpr a))

private theorem firstHit {T : Walk n} (u : Family X H P) (v : Partition G H (T :: P))
    (he : e ∈ red (diff G H) (diff X H)) : e ∈ T.edges := by
  obtain ⟨a,b⟩ := List.mem_filter.mp he
  have h := v.2.2.mem_iff.mpr a
  rw [List.flatMap_cons] at h
  exact (List.mem_append.mp h).resolve_right (fun t => of_decide_eq_true b (u.2.2 t))

/-- Can one trail of an optimum contain every lost discrepancy? -/
def OneBlock (G X H : Graph n) : Prop :=
  ∃ P T, Partition G H P ∧ Maximum G H (List.length P) ∧ T ∈ P ∧
    red (diff G H) (diff X H) ⊆ Walk.edges T

theorem commonBounds (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (m : Maximum G H p) (c : CommonMaximum G X H q)
    (he : e ∈ red (diff G H) (diff X H)) :
    q + 1 ≤ p ∧ p ≤ q + (red (diff G H) (diff X H)).length := by
  obtain ⟨Q,u,rfl⟩ := c.1
  obtain ⟨T,v⟩ := augmentFamily sg sh u.1
    (residualBalance sg sh hd u.1.1 u.1.2.1) (noCover u he)
  obtain ⟨P,t,rfl⟩ := m.1
  obtain ⟨R,h,j⟩ := commonTrim X t
  have l := c.2 R h
  exact ⟨(compareFamily sg sh hd m v).1,by omega⟩

theorem oneBlockIff (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (m : Maximum G H p) (c : CommonMaximum G X H q)
    (he : e ∈ red (diff G H) (diff X H)) :
    OneBlock G X H ↔ p = q + 1 := by
  have lo := (commonBounds sg sh hd m c he).1
  constructor
  · rintro ⟨P,T,t,op,hT,allIn⟩
    obtain ⟨Q,u,j⟩ := commonTrim X t
    have lim := c.2 Q u
    have plen := maximum_unique m op
    have save := extraHits_ge (diff X H) hT
    have inc : red (diff G H) (diff X H) ⊆ red T.edges (diff X H) := by
      intro a ha
      exact List.mem_filter.mpr ⟨allIn ha,(List.mem_filter.mp ha).2⟩
    have nd : (red (diff G H) (diff X H)).Nodup :=
      List.filter_sublist.nodup (diffNodup sg.1 sh.1)
    have lower := nd.length_le_of_subset inc
    omega
  · intro k
    obtain ⟨Q,u,rfl⟩ := c.1
    obtain ⟨T,v⟩ := augmentFamily sg sh u.1
      (residualBalance sg sh hd u.1.1 u.1.2.1) (noCover u he)
    have t := partitionOfTop sg sh hd m v k.symm
    refine ⟨T :: Q,T,t,?_,List.mem_cons_self ..,fun _ h => firstHit u.2 t h⟩
    rwa [List.length_cons, ← k]

theorem shareBlock (v : (red (diff G H) (diff X H)).Perm [e,f]) :
    OneBlock G X H ↔ CanShare G H e f := by
  constructor
  · rintro ⟨P,T,t,op,hT,u⟩
    exact ⟨P,t,op,T,hT,u (v.mem_iff.mpr (List.mem_cons_self ..)),
      u (v.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_self ..)))⟩
  · rintro ⟨P,t,op,T,hT,he,hf⟩
    refine ⟨P,T,t,op,hT,?_⟩
    intro x hx
    have h := v.mem_iff.mp hx
    rcases List.mem_cons.mp h with rfl|h
    · exact he
    · rw [List.mem_singleton.mp h]
      exact hf

theorem pairExcess (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (m : Maximum G H p) (c : CommonMaximum G X H q)
    (v : (red (diff G H) (diff X H)).Perm [e,f]) :
    (CanShare G H e f ↔ p = q+1) ∧ (¬ CanShare G H e f ↔ p = q+2) := by
  have he := v.mem_iff.mpr (List.mem_cons_self ..)
  obtain ⟨lo,hi⟩ := commonBounds sg sh hd m c he
  have z : (red (diff G H) (diff X H)).length = 2 := v.length_eq
  have a := (shareBlock v).symm.trans (oneBlockIff sg sh hd m c he)
  refine ⟨a,?_⟩
  rw [a]
  omega

end TraceCounter
