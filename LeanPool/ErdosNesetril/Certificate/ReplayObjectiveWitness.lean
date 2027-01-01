/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveMasks
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingWitness

/-! Fast replay of the loss objective using reuse of canonical targets. -/

@[expose] public section

namespace EN.Certificate

/-- Check candidate canonical targets against the computed keys of one mask. -/
def canonicalTargetsOK {n : Fin 6} (mask : ActiveMask n) (targets : List PatternKey) : Bool :=
  let keys := compactKeysOfMask mask (compactStabilizer mask)
  targets.all fun key => keys.contains key

theorem canonicalTargetsOK_sound {n : Fin 6} (mask : ActiveMask n)
    (hmin : ∀ p, mask ≤ permuteMask mask p) (targets : List PatternKey)
    (h : canonicalTargetsOK mask targets = true) (key : PatternKey) (hk : key ∈ targets) :
    ∃ K, serialize K = key := by
  have hm : key ∈ compactKeysOfMask mask (compactStabilizer mask) :=
    List.contains_iff_mem.mp (List.all_eq_true.mp h key hk)
  rw [compactKeysOfMask_eq _ hmin _ rfl] at hm
  obtain ⟨K, _, rfl⟩ := List.mem_map.mp hm
  exact ⟨K, rfl⟩

/-- Carry the objective's coefficients alongside the replayed canonical keys. -/
def replayObjectiveWithWitnesses (targets : Array PatternKey) (inputs : List ObjectiveInput)
    (witnesses : List (ℕ × ReplayPermutation)) : Option (List (PatternKey × ℚ)) := do
  let keys ← replayGluingWithWitnesses targets (inputs.map Prod.fst) witnesses
  return keys.zip (inputs.map Prod.snd)

theorem replayObjectiveWithWitnesses_sound (targets : Array PatternKey)
    (htargets : ∀ k ∈ targets.toList, ∃ K, serialize K = k)
    (inputs : List ObjectiveInput) (witnesses : List (ℕ × ReplayPermutation))
    (terms : List (PatternKey × ℚ))
    (h : replayObjectiveWithWitnesses targets inputs witnesses = some terms) :
    replayObjectiveKeys inputs = terms := by
  unfold replayObjectiveWithWitnesses at h
  cases he : replayGluingWithWitnesses targets (inputs.map Prod.fst) witnesses with
  | none => simp [he] at h
  | some keys =>
    have hkeys := replayGluingWithWitnesses_sound targets htargets (inputs.map Prod.fst)
      witnesses keys he
    have ht : keys.zip (inputs.map Prod.snd) = terms := by simpa [he] using h
    rw [← ht, ← hkeys]
    clear h he hkeys ht
    induction inputs with
    | nil => rfl
    | cons a b ih =>
      obtain ⟨⟨n, raw⟩, c⟩ := a
      simp only [replayObjectiveKeys, RootedFlag.replayGluingKeys, List.map_cons,
        List.zip_cons_cons] at ih ⊢
      rw [ih]

end EN.Certificate
