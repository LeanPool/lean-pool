/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterChoices

/-!
# The union of enabled supports cannot have five edges

Two switches from the same simple graph with their supports in a set
of at most five edges have the same result up to permutation. Otherwise
the resulting graphs would have equal degrees and differ on at most
two edges, too few to contain a nonempty alternating trail.

The support theorems apply to arbitrary lists of instructions and even
to arbitrary input edge lists. We restrict the input to a simple graph
without losing any enabled instruction.
-/

@[expose] public section
namespace TraceCounter

variable {n : Nat} {G H X Y E F : Graph n} {L : List (Move n)}
  {m x : Move n} {a b c d u v w z : Fin n}

/-- The duplicate-free union of all pairs touched by enabled instructions. -/
def ExactCover (G : Graph n) (L : List (Move n)) (E : Graph n) : Prop :=
  Covers G L E ∧ E.Nodup ∧
    ∀ e ∈ E, ∃ m ∈ L, Move.ok G m = true ∧ (e ∈ m.remove ∨ e ∈ m.add)

private theorem enumerateEdges (F : Graph n) :
    ∃ E : Graph n, E.Nodup ∧ ∀ e, e ∈ E ↔ e ∈ F := by
  induction F with
  | nil => exact ⟨[],by simp,fun _ => Iff.rfl⟩
  | cons e F ih =>
    obtain ⟨E,nd,mem⟩ := ih
    by_cases h : e ∈ E
    · refine ⟨E,nd,?_⟩
      intro f
      rw [List.mem_cons, ← mem f]
      constructor
      · exact Or.inr
      · rintro (rfl | h')
        · exact h
        · exact h'
    · refine ⟨e :: E,List.nodup_cons.mpr ⟨h,nd⟩,?_⟩
      intro f
      rw [List.mem_cons, List.mem_cons, mem f]

theorem exactCoverExists (G : Graph n) (L : List (Move n)) :
    ∃ E, ExactCover G L E := by
  obtain ⟨E,nd,mem⟩ := enumerateEdges
    ((L.filter (Move.ok G)).flatMap (fun m => m.remove ++ m.add))
  refine ⟨E,?_,nd,?_⟩
  · intro m hm on
    have h : m ∈ L.filter (Move.ok G) := List.mem_filter.mpr ⟨hm,on⟩
    constructor
    · intro e he
      exact (mem e).mpr (List.mem_flatMap.mpr ⟨m,h,List.mem_append_left _ he⟩)
    · intro e he
      exact (mem e).mpr (List.mem_flatMap.mpr ⟨m,h,List.mem_append_right _ he⟩)
  · intro e he
    obtain ⟨m,hm,hm'⟩ := List.mem_flatMap.mp ((mem e).mp he)
    obtain ⟨inL,on⟩ := List.mem_filter.mp hm
    exact ⟨m,inL,on,List.mem_append.mp hm'⟩

theorem ExactCover.subset (h : ExactCover G L E) (c : Covers G L F) : E ⊆ F := by
  intro e he
  obtain ⟨m,hm,on,used⟩ := h.2.2 e he
  obtain ⟨rem,ins⟩ := c m hm on
  exact used.elim (fun h' => rem h') (fun h' => ins h')

theorem ExactCover.perm (h : ExactCover G L E) (k : ExactCover G L F) : E.Perm F := by
  apply (List.perm_ext_iff_of_nodup h.2.1 k.2.1).mpr
  intro e
  exact ⟨fun a => h.subset k.1 a, fun a => k.subset h.1 a⟩

/-- Two legal switches sharing a pool of at most five pairs coincide
as changes of the underlying graph. -/
theorem switchFivePerm (sg : Simple G)
    (s : Switch G X a b c d) (t : Switch G Y u v w z)
    (left : diff G X ⊆ E) (right : diff G Y ⊆ E) (small : E.length ≤ 5) :
    X.Perm Y := by
  have sx := simpleSwitched sg s
  have sy := simpleSwitched sg t
  have h : Instance G X Y a b c d := ⟨sg,sx,sy,switchDegrees t,s⟩
  have nd : (red (diff X Y) (diff G Y) ++ diff G Y).Nodup := by
    refine List.nodup_append.mpr
      ⟨List.filter_sublist.nodup (diffNodup sx.1 sy.1),diffNodup sg.1 sy.1,?_⟩
    rintro e he f hf rfl
    have ne : e ∉ diff G Y := of_decide_eq_true (List.mem_filter.mp he).2
    exact ne hf
  have sub : red (diff X Y) (diff G Y) ++ diff G Y ⊆ E := by
    intro e he
    rcases List.mem_append.mp he with gain | old
    · have mem : e ∈ diff (diff X Y) (diff G Y) := List.mem_append_left _ gain
      exact left ((switchPairs sg s).mem_iff.mpr ((switchToggle h).mem_iff.mp mem))
    · exact right old
  have bound := nd.length_le_of_subset sub
  rw [List.length_append] at bound
  have four : (diff G Y).length = 4 := (switchPairs sg t).length_eq
  have size := switchDiffSize h
  obtain ⟨_,⟨P,hp,_⟩,_⟩ := maximumExists sx sy (switchChecks h).2.1
  have lo := countBound hp
  have zero : (diff X Y).length = 0 := by
    by_cases pos : 0 < (diff X Y).length
    · have := nonemptyCount hp pos
      omega
    · omega
  exact reachesZero.mp (emptyStep sx sy zero)

private theorem touched (c : Covers G L E) (hm : m ∈ L) (on : Move.ok G m = true) :
    m.remove ++ m.add ⊆ E := by
  intro e he
  obtain ⟨rem,ins⟩ := c m hm on
  exact (List.mem_append.mp he).elim (fun u => rem u) (fun u => ins u)

private theorem increasingEdge (ne : a ≠ b) :
    (edge a b).1.val < (edge a b).2.val := by
  unfold edge
  split
  · exact Nat.lt_of_le_of_ne ‹_› (fun h => ne (Fin.ext h))
  · exact Nat.lt_of_not_ge ‹_›

private theorem ExactCover.restrict (h : ExactCover G L E) :
    ∃ X : Graph n, Simple X ∧ ∀ m ∈ L, Move.ok G m = true → Move.ok X m = true := by
  let X := E.filter (fun e => decide (e ∈ G ∧ e.1.val < e.2.val))
  have mem (e : Edge n) : e ∈ X ↔ e ∈ E ∧ e ∈ G ∧ e.1.val < e.2.val := by
    simp only [X,List.mem_filter,decide_eq_true_iff]
  refine ⟨X,⟨List.filter_sublist.nodup h.2.1,fun e he => ((mem e).mp he).2.2⟩,?_⟩
  intro m hm on
  have cov := (h.1 m hm on).1
  obtain ⟨hab,hcd,nac,nbd⟩ := Move.ok_iff.mp on
  obtain ⟨na,tail⟩ := List.nodup_cons.mp m.distinct
  have nc := (List.nodup_cons.mp (List.nodup_cons.mp tail).2).1
  have ab : m.a ≠ m.b := fun eq => na (by simp [eq])
  have cd : m.c ≠ m.d := fun eq => nc (by simp [eq])
  apply Move.ok_iff.mpr
  exact ⟨(mem _).mpr ⟨cov (List.mem_cons_self ..),hab,increasingEdge ab⟩,
    (mem _).mpr ⟨cov (List.mem_cons_of_mem _ (List.mem_cons_self ..)),hcd,increasingEdge cd⟩,
    fun he => nac ((mem _).mp he).2.1,fun he => nbd ((mem _).mp he).2.1⟩

theorem ExactCover.four_le (h : ExactCover G L E) (pos : 0 < ready G L) :
    4 ≤ E.length := by
  obtain ⟨X,sx,keep⟩ := h.restrict
  obtain ⟨m,K,p,on⟩ := Move.pick pos
  have hm := p.mem_iff.mpr (List.mem_cons_self ..)
  have s := Move.toSwitch (keep m hm on)
  have r : (diff X (m.fire X)).Perm (m.remove ++ m.add) := switchPairs sx s
  have nd := r.nodup (diffNodup sx.1 (simpleSwitched sx s).1)
  have lo := nd.length_le_of_subset (touched h.1 hm on)
  exact lo

private theorem signs (on : Move.ok G m = true) :
    (m.remove ++ m.add).filter (fun e => decide (e ∈ G)) = m.remove ∧
    (m.remove ++ m.add).filter (fun e => decide (e ∉ G)) = m.add := by
  obtain ⟨s,t,u,v⟩ := Move.ok_iff.mp on
  simp [Move.remove,Move.add,s,t,u,v]

/-- The same signed vector may occur many times under different
orderings of the four endpoints. Any one enabled occurrence represents
them all if the union has at most five pairs. -/
theorem ExactCover.singleton (h : ExactCover G L E) (small : E.length ≤ 5)
    (hm : m ∈ L) (on : Move.ok G m = true) : Representatives G L [m] := by
  obtain ⟨X,sx,keep⟩ := h.restrict
  intro x hx enabled
  have s := Move.toSwitch (keep x hx enabled)
  have t := Move.toSwitch (keep m hm on)
  have a : (diff X (x.fire X)).Perm (x.remove ++ x.add) := switchPairs sx s
  have b : (diff X (m.fire X)).Perm (m.remove ++ m.add) := switchPairs sx t
  have q := switchFivePerm sx s t (E := E)
    (fun _ he => touched h.1 hx enabled (a.mem_iff.mp he))
    (fun _ he => touched h.1 hm on (b.mem_iff.mp he)) small
  have d : (diff X (x.fire X)).Perm (diff X (m.fire X)) := flipPerm (List.Perm.refl X) q
  have same := a.symm.trans (d.trans b)
  refine ⟨m,List.mem_cons_self ..,?_,?_⟩
  · have rem := same.filter (fun e => decide (e ∈ G))
    rwa [(signs enabled).1,(signs on).1] at rem
  · have ins := same.filter (fun e => decide (e ∉ G))
    rwa [(signs enabled).2,(signs on).2] at ins

theorem ExactCover.le_four_of_singleton (h : ExactCover G L E)
    (r : Representatives G L [m]) : E.length ≤ 4 := by
  have hi := h.2.1.length_le_of_subset (h.subset (coversOfRepresentatives r))
  exact hi

theorem ExactCover.noFive (h : ExactCover G L E) : E.length ≠ 5 := by
  intro five
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil E (List.ne_nil_of_length_pos (by omega))
  obtain ⟨m,hm,on,_⟩ := h.2.2 e he
  have := h.le_four_of_singleton (h.singleton (by omega) hm on)
  omega

theorem ExactCover.shape (h : ExactCover G L E) (pos : 0 < ready G L) :
    4 ≤ E.length ∧ E.length ≠ 5 :=
  ⟨h.four_le pos,h.noFive⟩

theorem ExactCover.four_iff (h : ExactCover G L E) (pos : 0 < ready G L) :
    E.length = 4 ↔ ∃ m, Representatives G L [m] := by
  constructor
  · intro eq
    obtain ⟨m,K,p,on⟩ := Move.pick pos
    exact ⟨m,h.singleton (by omega) (p.mem_iff.mpr (List.mem_cons_self ..)) on⟩
  · rintro ⟨m,r⟩
    exact Nat.le_antisymm (h.le_four_of_singleton r) (h.four_le pos)

/-- When the linear support bound gives five, it rounds up to six.
At six the number of enabled occurrences is the maximum trail count. -/
theorem ExactCover.exceptional {p : Nat} (h : ExactCover G L E)
    (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (m : Maximum G H p) (s : Represents G H L) (u : SignedMinimum G H L.length)
    (eq : 5 * p = L.length + 5) : 6 ≤ E.length ∧ (E.length = 6 → ready G L = p) := by
  have d := (signedDistance sg sh hd _).mp u
  have e := (distanceIff sg sh hd m _).mp d
  have a := optimumReady sg sh hd s m d
  have b := blockedIdentity sg sh s
  have c := supportCost sg sh s h.1
  have ne := h.noFive
  constructor
  · omega
  · intro six
    omega

end TraceCounter
