/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayBacktracking
public import LeanPool.ErdosNesetril.Certificate.ReplayCompleteSeven
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness

/-! Check a proposed canonical key directly at active size seven. The mark
coordinates are checked before computing their images under automorphisms. -/

@[expose] public section

namespace EN.Certificate

/-- Test a single key, skipping the orbit comparison for all other mark pairs. -/
def directSevenKeyOK (m : ActiveMask 5) (key : PatternKey) : Bool :=
  decide (graphFromMask 7 m.val).Connected &&
    (markList m).any fun p => (markList m).any fun q =>
      let a := LabelledPattern.pairIndex p.val.1 p.val.2
      let b := LabelledPattern.pairIndex q.val.1 q.val.2
      decide ((⟨7, m.val, a, b, Array.ofFn (fun _ : Fin 7 => 0)⟩ : PatternKey) = key) &&
        (decide (a ≤ b) && (backtrackImages m).all fun images =>
          let (c, d) := zeroMarkPair p q ⟨images, #[]⟩
          decide (a < c ∨ a = c ∧ b ≤ d))

theorem directSevenKeyOK_sound (m : ActiveMask 5) (key : PatternKey)
    (h : directSevenKeyOK m key = true) :
    key ∈ compactKeysOfMask m (compactStabilizer m) := by
  unfold directSevenKeyOK at h
  obtain ⟨hc, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨p, hp, h⟩ := List.any_eq_true.mp h
  obtain ⟨q, hq, h⟩ := List.any_eq_true.mp h
  obtain ⟨hkey, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hab, hall⟩ := Bool.and_eq_true_iff.mp h
  have hc' : (graphFromMask ((5 : Fin 6).val + 2) m.val).Connected := of_decide_eq_true hc
  rw [compactKeysOfMask_seven_backtrack, compactZeroKeysOfMask, ite_eq_left hc']
  apply List.mem_flatMap.mpr
  refine ⟨p, hp, List.mem_filterMap.mpr ⟨q, hq, ?_⟩⟩
  simp only [List.all_map, Function.comp_def]
  rw [ite_eq_left ⟨of_decide_eq_true hab, hall⟩]
  exact congrArg some (of_decide_eq_true hkey)

/-- Check that each supplied key is canonical for the chosen seven-vertex mask. -/
def canonicalTargetsOKSeven (m : ActiveMask 5) (targets : List PatternKey) : Bool :=
  if m = completeSeven then
    let keys := compactZeroKeysOfMask completeSeven (completeSevenShortPerms.map compactAction)
    targets.all fun k => keys.contains k
  else targets.all (directSevenKeyOK m)

theorem canonicalTargetsOK_seven_sound (m : ActiveMask 5)
    (hmin : ∀ p, m ≤ permuteMask m p) (targets : List PatternKey)
    (h : canonicalTargetsOKSeven m targets = true) (key : PatternKey) (hk : key ∈ targets) :
    ∃ K, serialize K = key := by
  have hm : key ∈ compactKeysOfMask m (compactStabilizer m) := by
    unfold canonicalTargetsOKSeven at h
    split at h
    · rename_i he
      subst m
      rw [completeSeven_compactKeys]
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h key hk)
    · exact directSevenKeyOK_sound m key (List.all_eq_true.mp h key hk)
  rw [compactKeysOfMask_eq _ hmin _ rfl] at hm
  obtain ⟨K, _, he⟩ := List.mem_map.mp hm
  exact ⟨K, he⟩

end EN.Certificate
