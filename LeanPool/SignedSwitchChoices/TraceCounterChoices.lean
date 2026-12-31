/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterSupport

/-!
# Occurrences and distinct vectors at the start of a shortest schedule
-/

@[expose] public section
namespace TraceCounter
variable {n : Nat} {G H E : Graph n} {L K : List (Move n)} {p : Nat}

/-- K contains an instruction for each signed vector now enabled in L.
A representative may use a different ordering of the same endpoints.
The inequality allows extra entries or repeated representatives. -/
def Representatives (G : Graph n) (L K : List (Move n)) : Prop :=
  ∀ m ∈ L, Move.ok G m = true → ∃ x ∈ K, m.remove.Perm x.remove ∧ m.add.Perm x.add

theorem coversOfRepresentatives (r : Representatives G L K) :
    Covers G L (K.flatMap Move.remove ++ K.flatMap Move.add) := by
  intro m hm h
  obtain ⟨x,hx,a,b⟩ := r m hm h
  constructor
  · intro e he
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨x,hx,a.mem_iff.mp he⟩)
  · intro e he
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,hx,b.mem_iff.mp he⟩)

theorem distinctCost (sg : Simple G) (sh : Simple H) (s : Represents G H L)
    (r : Representatives G L K) : 4 * ready G L ≤ 4 * K.length + blocked G L := by
  have u := supportCost sg sh s (coversOfRepresentatives r)
  rw [List.length_append] at u
  have := signedSize K
  omega

private theorem blockedOnce (G : Graph n) (m : Move n) (L : List (Move n)) :
    blocked G (m::L) = blocked G [m] + blocked G L := by
  simp only [blocked, List.flatMap_cons,List.flatMap_nil,List.append_nil,red,
    List.filter_append,List.length_append]
  omega

private theorem atMostFour (G : Graph n) (m : Move n) : blocked G [m] ≤ 4 := by
  have a := List.length_filter_le (fun e => decide (e ∈ G)) m.add
  have b := List.length_filter_le (fun e => decide (e ∉ G)) m.remove
  have u : m.add.length = 2 := rfl
  have v : m.remove.length = 2 := rfl
  simp only [blocked_eq,red,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  omega

private theorem clear (G : Graph n) (m : Move n) (on : Move.ok G m = true) :
    blocked G [m] = 0 := by
  obtain ⟨s,t,u,v⟩ := Move.ok_iff.mp on
  simp [blocked_eq,red,Move.remove,Move.add,s,t,u,v]

theorem blockedUpper (G : Graph n) (L : List (Move n)) :
    blocked G L + 4 * ready G L ≤ 4 * L.length := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons m L ih =>
    unfold ready at *
    rw [List.length_cons,List.countP_cons,blockedOnce]
    by_cases h : Move.ok G m = true
    · rw [ite_eq_left h, clear G m h]
      omega
    · rw [ite_eq_right h]
      have := atMostFour G m
      omega

/-- Any smallest formal sum has a feasible schedule after each greedy
choice. The count of ready instructions is by occurrence. -/
theorem shortestChoices (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (m : Maximum G H p) (s : Represents G H L) (u : SignedMinimum G H L.length) :
    Greedy H G L ∧ p ≤ ready G L ∧ 4 * ready G L ≤ 3 * L.length + p ∧
    ∀ K, Representatives G L K → ready G L ≤ K.length + (L.length - p) / 4 := by
  have d := (signedDistance sg sh hd _).mp u
  have e := (distanceIff sg sh hd m _).mp d
  obtain ⟨g,_,lo⟩ := greedyOrders sg sh hd m s (Nat.le_of_eq e)
  have v := blockedIdentity sg sh s
  have b := blockedUpper G L
  refine ⟨g,lo,by omega,?_⟩
  intro K r
  have z := distinctCost sg sh s r
  omega

end TraceCounter
