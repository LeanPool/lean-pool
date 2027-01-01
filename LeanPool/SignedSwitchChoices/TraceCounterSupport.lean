/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterGreedy

/-!
# Choice at a greedy step

Counting enabled occurrences and counting different moves give
different bounds. We begin with arbitrary sets of pairs covering
all enabled occurrences.
-/

@[expose] public section
namespace TraceCounter
variable {n : Nat} {G H E : Graph n} {L : List (Move n)} {p : Nat}

/-- Every pair touched by any enabled instruction belongs to E. -/
def Covers (G : Graph n) (L : List (Move n)) (E : Graph n) : Prop :=
  ∀ m ∈ L, Move.ok G m = true → m.remove ⊆ E ∧ m.add ⊆ E

private theorem countInside (G : Graph n) (L : List (Move n))
    (f : Move n → Graph n) (z : Edge n → Bool)
    (two : ∀ m, (f m).length = 2)
    (all : ∀ m ∈ L, Move.ok G m = true → ∀ e ∈ f m, z e = true) :
    2 * ready G L ≤ ((L.flatMap f).filter z).length := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons m K ih =>
    specialize ih (fun x hx => all x (List.mem_cons_of_mem _ hx))
    unfold ready at *
    rw [List.countP_cons, List.flatMap_cons, List.filter_append, List.length_append]
    by_cases b : Move.ok G m = true
    · rw [ite_eq_left b, List.filter_eq_self.mpr (all m (List.mem_cons_self ..) b), two]
      omega
    · rw [ite_eq_right b]
      omega

private def present (G E : Graph n) (e : Edge n) : Bool :=
  decide (e ∈ E) && decide (e ∈ G)

private def absent (G E : Graph n) (e : Edge n) : Bool :=
  decide (e ∈ E) && decide (e ∉ G)

private theorem coverLimit (sg : Simple G) (sh : Simple H) (E : Graph n) :
    (G.filter (present G E)).length + (H.filter (absent G E)).length ≤ E.length := by
  have nd : (G.filter (present G E) ++ H.filter (absent G E)).Nodup := by
    refine List.nodup_append.mpr ⟨List.filter_sublist.nodup sg.1,
      List.filter_sublist.nodup sh.1,?_⟩
    rintro e he f hf rfl
    have h := (List.mem_filter.mp hf).2
    have ne : e ∉ G := of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2
    exact ne (List.mem_filter.mp he).1
  rw [← List.length_append]
  apply nd.length_le_of_subset
  intro e he
  rcases List.mem_append.mp he with h|h <;>
    exact of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.mem_filter.mp h).2).1

private theorem visible (G E V : Graph n) :
    (V.filter (present G E)).length ≤ (V.filter (fun e => decide (e ∈ G))).length ∧
    (V.filter (absent G E)).length ≤ (red V G).length := by
  have a := List.length_filter_le (fun e => decide (e ∈ E))
    (V.filter (fun e => decide (e ∈ G)))
  have b := List.length_filter_le (fun e => decide (e ∈ E))
    (V.filter (fun e => decide (e ∉ G)))
  rw [List.filter_filter] at a b
  exact ⟨a,b⟩

/-- Multiple legal occurrences using the same pairs have a cost in
blocked edge requirements, even for nonoptimal expressions. -/
theorem supportCost (sg : Simple G) (sh : Simple H) (s : Represents G H L)
    (c : Covers G L E) : 4 * ready G L ≤ E.length + blocked G L := by
  have lo : 2 * ready G L ≤ ((L.flatMap Move.remove).filter (present G E)).length := by
    apply countInside G L Move.remove _ (fun _ => rfl)
    intro m hm ok e he
    obtain ⟨u,v,_,_⟩ := Move.ok_iff.mp ok
    have y : e ∈ G := by
      rcases List.mem_cons.mp he with rfl | k
      · exact u
      · rw [List.mem_singleton.mp k]
        exact v
    exact Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true ((c m hm ok).1 he),decide_eq_true y⟩
  have hi : 2 * ready G L ≤ ((L.flatMap Move.add).filter (absent G E)).length := by
    apply countInside G L Move.add _ (fun _ => rfl)
    intro m hm ok e he
    obtain ⟨_,_,u,v⟩ := Move.ok_iff.mp ok
    have y : e ∉ G := by
      rcases List.mem_cons.mp he with rfl | k
      · exact u
      · rw [List.mem_singleton.mp k]
        exact v
    exact Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true ((c m hm ok).2 he),decide_eq_true y⟩
  have a := (s.filter (present G E)).length_eq
  have b := (s.filter (absent G E)).length_eq
  simp only [List.filter_append,List.length_append] at a b
  have l := (visible G E (L.flatMap Move.add)).1
  have r := (visible G E (L.flatMap Move.remove)).2
  have e := coverLimit sg sh E
  rw [blocked_eq]
  omega

theorem minSupport (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (m : Maximum G H p) (s : Represents G H L) (u : SignedMinimum G H L.length)
    (c : Covers G L E) : 5*p ≤ E.length + L.length := by
  have d := (signedDistance sg sh hd _).mp u
  have e := (distanceIff sg sh hd m _).mp d
  have r := optimumReady sg sh hd s m d
  have v := blockedIdentity sg sh s
  have b := supportCost sg sh s c
  omega

end TraceCounter
