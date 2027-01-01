/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayBacktrackTargets

/-! Recover the two marked edges independently and check their orbit only
after the mark indices have been matched. -/

@[expose] public section

namespace EN.Certificate

/-- Find the encoded pair index of the specified distinguished edge. -/
def markIndex {n : Fin 6} {m : ActiveMask n} (p : Mark m) : ℕ :=
  LabelledPattern.pairIndex p.val.1 p.val.2

/-- Check a seven-vertex key using the indexed mark lookup. -/
def indexedSevenKeyOK (m : ActiveMask 5) (key : PatternKey) : Bool :=
  let marks := markList m
  decide (graphFromMask 7 m.val).Connected &&
    (marks.find? fun p => decide (markIndex p = key.firstMark)).any fun p =>
      (marks.find? fun q => decide (markIndex q = key.secondMark)).any fun q =>
        let a := markIndex p
        let b := markIndex q
        decide ((⟨7, m.val, a, b, Array.ofFn (fun _ : Fin 7 => 0)⟩ : PatternKey) = key) &&
          (decide (a ≤ b) && (backtrackImages m).all fun images =>
            let (c, d) := zeroMarkPair p q ⟨images, #[]⟩
            decide (a < c ∨ a = c ∧ b ≤ d))

private theorem mem_of_some_find {α : Type*} {s : List α} {p : α → Bool} {a : α}
    (h : s.find? p = some a) : a ∈ s := by
  induction s with
  | nil => simp at h
  | cons b s ih =>
    simp only [List.find?_cons] at h
    split at h
    · cases h
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

theorem indexedSevenKeyOK_direct (m : ActiveMask 5) (key : PatternKey)
    (h : indexedSevenKeyOK m key = true) : directSevenKeyOK m key = true := by
  obtain ⟨hc, h⟩ := Bool.and_eq_true_iff.mp h
  unfold directSevenKeyOK
  refine Bool.and_eq_true_iff.mpr ⟨hc, ?_⟩
  cases hp : (markList m).find? (fun p => decide (markIndex p = key.firstMark)) with
  | none => simp [hp] at h
  | some p =>
    cases hq : (markList m).find? (fun q => decide (markIndex q = key.secondMark)) with
    | none => simp [hp, hq] at h
    | some q =>
      rw [hp, Option.any_some, hq, Option.any_some] at h
      exact List.any_eq_true.mpr ⟨p, mem_of_some_find hp, List.any_eq_true.mpr
        ⟨q, mem_of_some_find hq, h⟩⟩

/-- Check the target catalogue against the indexed seven-vertex key test. -/
def indexedTargetsOKSeven (m : ActiveMask 5) (targets : List PatternKey) : Bool :=
  if m = completeSeven then canonicalTargetsOKSeven m targets
  else targets.all (indexedSevenKeyOK m)

theorem indexedTargetsOK_seven_sound (m : ActiveMask 5)
    (hmin : ∀ p, m ≤ permuteMask m p) (targets : List PatternKey)
    (h : indexedTargetsOKSeven m targets = true) (key : PatternKey) (hk : key ∈ targets) :
    ∃ K, serialize K = key := by
  apply canonicalTargetsOK_seven_sound m hmin targets _ key hk
  by_cases hm : m = completeSeven
  · simpa only [indexedTargetsOKSeven, ite_eq_left hm] using h
  · simp only [indexedTargetsOKSeven, ite_eq_right hm, List.all_eq_true] at h
    simp only [canonicalTargetsOKSeven, ite_eq_right hm, List.all_eq_true]
    exact fun k hk => indexedSevenKeyOK_direct m k (h k hk)

end EN.Certificate
