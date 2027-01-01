/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayIndexedTargets

/-! Check seven-position keys by direct lookup of the marked edges. Share
connectivity and the graph's automorphisms across the whole group. -/

@[expose] public section

namespace EN.Certificate

/-- Read the marks of an active mask with the specified encoded pair number. -/
def markAtIndex {n : Fin 6} (m : ActiveMask n) (index : ℕ) : Option (Mark m) := do
  let (i, j) ← (pairs (n.val + 2))[index]?
  if hi : i < n.val + 2 then
    if hj : j < n.val + 2 then
      let u : A n := ⟨i, hi⟩
      let v : A n := ⟨j, hj⟩
      if h : u < v ∧ maskAdj m u v = true then some ⟨(u, v), h⟩ else none
    else none
  else none

private theorem markAtIndex_mem {n : Fin 6} (m : ActiveMask n) (index : ℕ) (p : Mark m)
    (_ : markAtIndex m index = some p) : p ∈ markList m := by
  obtain ⟨⟨u, v⟩, hp⟩ := p
  exact List.mem_flatMap.mpr ⟨u, List.mem_finRange u, List.mem_filterMap.mpr
    ⟨v, List.mem_finRange v, by simp [hp]⟩⟩

/-- Check that a key occurs in the seven-vertex canonical enumeration. -/
def sevenTargetOK (m : ActiveMask 5) (actions : List (Array ℕ)) (key : PatternKey) : Bool :=
  (markAtIndex m key.firstMark).any fun p =>
    (markAtIndex m key.secondMark).any fun q =>
      let a := markIndex p
      let b := markIndex q
      decide ((⟨7, m.val, a, b, #[0, 0, 0, 0, 0, 0, 0]⟩ : PatternKey) = key) &&
        (decide (a ≤ b) && actions.all fun images =>
          let (c, d) := zeroMarkPair p q ⟨images, #[]⟩
          decide (a < c ∨ a = c ∧ b ≤ d))

private theorem sevenTargetOK_direct (m : ActiveMask 5) (key : PatternKey)
    (hconn : decide (graphFromMask 7 m.val).Connected = true)
    (h : sevenTargetOK m (backtrackImages m) key = true) : directSevenKeyOK m key = true := by
  unfold sevenTargetOK at h
  cases hp : markAtIndex m key.firstMark with
  | none => simp [hp] at h
  | some p =>
    cases hq : markAtIndex m key.secondMark with
    | none => simp [hp, hq] at h
    | some q =>
      simp only [hp, hq, Option.any_some] at h
      unfold directSevenKeyOK
      rw [hconn, Bool.true_and]
      exact List.any_eq_true.mpr ⟨p, markAtIndex_mem _ _ _ hp, List.any_eq_true.mpr
        ⟨q, markAtIndex_mem _ _ _ hq, h⟩⟩

/-- Check seven-vertex target keys using one graph enumeration. -/
def sharedTargetsOKSeven (m : ActiveMask 5) (targets : List PatternKey) : Bool :=
  if m = completeSeven then canonicalTargetsOKSeven m targets
  else
    let images := backtrackImages m
    decide (graphFromMask 7 m.val).Connected && targets.all (sevenTargetOK m images)

theorem sharedTargetsOK_seven_sound (m : ActiveMask 5) (hmin : ∀ p, m ≤ permuteMask m p)
    (targets : List PatternKey) (h : sharedTargetsOKSeven m targets = true)
    (key : PatternKey) (hk : key ∈ targets) : ∃ K, serialize K = key := by
  apply canonicalTargetsOK_seven_sound m hmin targets _ key hk
  by_cases hm : m = completeSeven
  · simpa only [sharedTargetsOKSeven, ite_eq_left hm] using h
  · simp only [sharedTargetsOKSeven, ite_eq_right hm, Bool.and_eq_true] at h
    simp only [canonicalTargetsOKSeven, ite_eq_right hm, List.all_eq_true]
    exact fun k hk => sevenTargetOK_direct m k h.1 (List.all_eq_true.mp h.2 k hk)

end EN.Certificate
