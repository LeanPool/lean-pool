/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterBlocked

/-!
# An arbitrary greedy order succeeds on shortest signed representations

The recursion quantifies over every currently legal occurrence, with
the unchosen occurrences kept as a multiset. No intermediate graph
and no total order on the instructions is supplied as input.
-/

@[expose] public section
namespace TraceCounter
variable {n : Nat} {G X H : Graph n} {L K : List (Move n)} {p k : Nat}

/-- A legal ordering, ending at the target up to permutation of edges. -/
inductive Plays (H : Graph n) : Graph n → List (Move n) → Prop where
  /-- With no moves left, the current edge list is a permutation of the target. -/
  | done {X : Graph n} (e : X.Perm H) : Plays H X []
  /-- The head move is legal and the remaining moves play in order from its result. -/
  | next {X : Graph n} {m : Move n} {K : List (Move n)}
      (ok : Move.ok X m = true) (rest : Plays H (m.fire X) K) : Plays H X (m::K)

/-- Some first move is available whenever the list is nonempty,
and *every* such choice leaves a successful greedy instance. -/
inductive Greedy (H : Graph n) : Graph n → List (Move n) → Prop where
  /-- The empty multiset succeeds when the current graph agrees with H up to edge order. -/
  | done {X : Graph n} (e : X.Perm H) : Greedy H X []
  /-- A legal move exists and each legal choice leaves a greedy instance in any remaining order. -/
  | next {X : Graph n} {L : List (Move n)}
      (pick : ∃ m K, L.Perm (m :: K) ∧ Move.ok X m = true)
      (all : ∀ m K, L.Perm (m :: K) → Move.ok X m = true →
        Greedy H (m.fire X) K) : Greedy H X L

theorem Plays.reach (t : Plays H G L) (sg : Simple G) :
    Reaches G H L.length := by
  induction t with
  | done e => exact Reaches.zero e
  | next ok _ ih =>
    have s := Move.toSwitch ok
    have r := (Reaches.single sg s).trans (ih (simpleSwitched sg s))
    rwa [List.length_cons, Nat.add_comm]

theorem Greedy.schedule (g : Greedy H G L) :
    ∃ K, L.Perm K ∧ Plays H G K := by
  induction g with
  | done e => exact ⟨[],.refl _,.done e⟩
  | next pick _ ih =>
    obtain ⟨m,K,pr,ok⟩ := pick
    obtain ⟨A,pa,run⟩ := ih m K pr ok
    exact ⟨m::A,pr.trans (.cons _ pa),.next ok run⟩

theorem Greedy.reach (g : Greedy H G L) (sg : Simple G) :
    Reaches G H L.length := by
  obtain ⟨K,pr,u⟩ := g.schedule
  rw [pr.length_eq]
  exact u.reach sg

theorem Move.pick (a : 0 < ready G L) :
    ∃ m K, L.Perm (m::K) ∧ Move.ok G m = true := by
  rw [ready,List.countP_eq_length_filter] at a
  obtain ⟨m,hm⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos a)
  obtain ⟨mem,ok⟩ := List.mem_filter.mp hm
  obtain ⟨B,C,rfl⟩ := List.append_of_mem mem
  exact ⟨m,B++C,List.perm_middle,ok⟩

private theorem positiveReady (sg : Simple G) (sh : Simple H)
    (m : Maximum G H p) (s : Represents G H L) (pos : 0 < L.length)
    (tight : L.length + p ≤ half G H) : 0 < ready G L := by
  have b := readyBound sg sh s
  obtain ⟨P,t,rfl⟩ := m.1
  cases P with
  | nil =>
    have e := t.2.2.length_eq.symm
    simp only [List.flatMap_nil,List.length_nil] at e
    unfold half at tight
    omega
  | cons W P =>
    rw [List.length_cons] at tight
    omega

private theorem greedyAux (k : Nat) (sg : Simple G) (sh : Simple H)
    (hd : SameDegrees G H) (m : Maximum G H p) (s : Represents G H L)
    (len : L.length = k) (tight : L.length + p ≤ half G H) : Greedy H G L := by
  induction k generalizing L G p with
  | zero =>
    have e := List.length_eq_zero_iff.mp len
    subst L
    exact .done s
  | succ k ih =>
    refine .next (Move.pick (positiveReady sg sh m s (by omega) tight)) ?_
    intro x K pr ok
    have sw := Move.toSwitch ok
    have sx := simpleSwitched sg sw
    have h : Instance G (x.fire G) H x.a x.b x.c x.d := ⟨sg,sx,sh,hd,sw⟩
    have sd := (switchChecks h).2.1
    obtain ⟨q,mq⟩ := maximumExists sx sh sd
    have next := (representsStep (m := x) sw).mp (representsPerm pr s)
    have eq := pr.length_eq
    rw [List.length_cons] at eq
    apply ih sx sd mq next (by omega)
    have a := lemmaSix h p q m mq
    unfold Step potential at a
    omega

theorem greedyOrders (sg : Simple G) (sh : Simple H)
    (hd : SameDegrees G H) (m : Maximum G H p) (s : Represents G H L)
    (tight : L.length + p ≤ half G H) :
    Greedy H G L ∧ Distance G H L.length ∧ p ≤ ready G L := by
  have g := greedyAux L.length sg sh hd m s rfl tight
  have a := (g.reach sg).lower sg sh hd m
  unfold potential at a
  have d := (distanceIff sg sh hd m L.length).mpr (by omega)
  exact ⟨g,d,optimumReady sg sh hd s m d⟩

theorem signedLower (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (m : Maximum G H p) (s : Represents G H L) :
    half G H ≤ L.length + p := by
  by_cases tight : L.length + p ≤ half G H
  · have d := (greedyOrders sg sh hd m s tight).2.1
    exact Nat.le_of_eq ((distanceIff sg sh hd m _).mp d).symm
  · omega

/-- The minimum size of a signed representation, with no scheduling
or feasibility requirements on its summands. -/
def SignedMinimum (G H : Graph n) (k : Nat) : Prop :=
  (∃ L, Represents G H L ∧ L.length = k) ∧
  ∀ L, Represents G H L → k ≤ L.length

theorem signedDistance (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H) (k : Nat) :
    SignedMinimum G H k ↔ Distance G H k := by
  obtain ⟨p,m⟩ := maximumExists sg sh hd
  refine ⟨?_,?_⟩
  · rintro ⟨⟨L,s,rfl⟩,lo⟩
    obtain ⟨t,d,size⟩ := exactDistance sg sh hd m
    obtain ⟨K,u,rfl⟩ := representsOfReach d.1
    have := lo K u
    exact (greedyOrders sg sh hd m s (by omega)).2.1
  · intro d
    have e := (distanceIff sg sh hd m _).mp d
    refine ⟨representsOfReach d.1,?_⟩
    intro L s
    have := signedLower sg sh hd m s
    omega

end TraceCounter
