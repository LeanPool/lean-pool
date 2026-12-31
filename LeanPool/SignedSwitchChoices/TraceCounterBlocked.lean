/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterSigned

/-!
# The number of instructions which can be executed now

For a signed representation of length t, count missing deletions
and present insertions with multiplicity. Their sum is exactly
2t minus half the symmetric difference. Every disabled occurrence
contributes at least one such obstruction.
-/

@[expose] public section
namespace TraceCounter
variable {n : Nat} {G H : Graph n} {L : List (Move n)}

/-- Count instructions by occurrence even if two vectors coincide. -/
def ready (G : Graph n) (L : List (Move n)) : Nat := L.countP (Move.ok G)

/-- Count failed edge requirements across the multiset of instructions. -/
def blocked (G : Graph n) (L : List (Move n)) : Nat :=
  (red (L.flatMap Move.remove) G).length +
    ((L.flatMap Move.add).filter G.contains).length

theorem blocked_eq (G : Graph n) (L : List (Move n)) :
    blocked G L = (red (L.flatMap Move.remove) G).length +
      ((L.flatMap Move.add).filter (fun e => decide (e ∈ G))).length := by
  unfold blocked
  have eq : G.contains = fun e => decide (e ∈ G) := by
    funext e
    simp
  rw [eq]

private theorem redAppend (A B G : Graph n) :
    (red (A ++ B) G).length = (red A G).length + (red B G).length := by
  simp only [red, List.filter_append, List.length_append]

private theorem redWithin (A G : Graph n) :
    (red A G).length + (A.filter (fun e => decide (e ∈ G))).length = A.length := by
  induction A with
  | nil => rfl
  | cons x xs ih =>
    unfold red at *
    by_cases h : x ∈ G <;> simp only [List.filter_cons,h,not_true_eq_false,
      decide_false, decide_true, Bool.false_eq_true, not_false_eq_true, ite_false, ite_true, List.length_cons] <;> omega

private theorem selfRed (G : Graph n) : (red G G).length = 0 := by
  have x : red G G = [] := List.eq_nil_iff_forall_not_mem.mpr (by simp [red])
  rw [x]
  rfl

theorem blockedIdentity (sg : Simple G) (sh : Simple H) (s : Represents G H L) :
    blocked G L + half G H = 2 * L.length := by
  have a : (red (L.flatMap Move.add ++ G) G).length =
      (red (L.flatMap Move.remove ++ H) G).length :=
    (s.filter (fun e : Edge n => decide (e ∉ G))).length_eq
  rw [redAppend,redAppend,selfRed] at a
  have b := redWithin (L.flatMap Move.add) G
  have c := (signedSize L).1
  have d := diffSizeIdentity sg.1 sh.1
  have f := s.size
  have e : (diff G H).length = (red G H).length + (red H G).length := by
    rw [diff, blue,List.length_append]
  rw [blocked_eq]
  unfold half
  omega

private theorem blockedAdd (G : Graph n) (m : Move n) (L : List (Move n)) :
    blocked G (m::L) = blocked G [m] + blocked G L := by
  simp only [blocked, List.flatMap_cons,List.flatMap_nil,List.append_nil,
    redAppend,List.filter_append,List.length_append]
  omega

private theorem oneBad (G : Graph n) (m : Move n) (h : Move.ok G m ≠ true) :
    1 ≤ blocked G [m] := by
  apply Classical.byContradiction
  intro zero
  rw [blocked_eq] at zero
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at zero
  have a : red m.remove G = [] := List.length_eq_zero_iff.mp (by omega)
  have b : m.add.filter (fun e => decide (e ∈ G)) = [] :=
    List.length_eq_zero_iff.mp (by omega)
  have u : ∀ e ∈ m.remove, e ∈ G := by
    intro e he
    by_cases k : e ∈ G
    · exact k
    have x : e ∈ red m.remove G := List.mem_filter.mpr ⟨he,decide_eq_true k⟩
    simp [a] at x
  have v : ∀ e ∈ m.add, e ∉ G := by
    intro e he k
    have x : e ∈ m.add.filter (fun e => decide (e ∈ G)) :=
      List.mem_filter.mpr ⟨he,decide_eq_true k⟩
    simp [b] at x
  apply h
  exact Move.ok_iff.mpr ⟨u _ (List.mem_cons_self ..),
    u _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
    v _ (List.mem_cons_self ..), v _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩

theorem countBad (G : Graph n) (L : List (Move n)) :
    L.length ≤ ready G L + blocked G L := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons m L ih =>
    unfold ready at *
    rw [List.length_cons,List.countP_cons,blockedAdd]
    by_cases h : Move.ok G m = true
    · rw [ite_eq_left h]
      omega
    · rw [ite_eq_right h]
      have := oneBad G m h
      omega

theorem readyBound (sg : Simple G) (sh : Simple H) (s : Represents G H L) :
    half G H ≤ L.length + ready G L := by
  have := blockedIdentity sg sh s
  have := countBad G L
  omega

theorem optimumReady {p : Nat} (sg : Simple G) (sh : Simple H)
    (hd : SameDegrees G H) (s : Represents G H L)
    (m : Maximum G H p) (d : Distance G H L.length) : p ≤ ready G L := by
  have a := (distanceIff sg sh hd m _).mp d
  have b := readyBound sg sh s
  omega

end TraceCounter
