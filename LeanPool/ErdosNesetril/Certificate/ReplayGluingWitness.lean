/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactKeys

/-! Check relabelling witnesses against reusable canonical targets. -/

@[expose] public section

namespace EN.Certificate

/-- Convert the endpoints of a mark to its encoded pair index. -/
abbrev replayMarkNumber {a : ℕ} (p : Fin a × Fin a) := LabelledPattern.pairIndex p.1 p.2

/-- Compute the serialized pattern fields for a replay label. -/
def replayLabelFields {n : Fin 6} (T : LabelledPattern (n.val + 2)) : PatternKey :=
  ⟨n.val + 2, T.mask.val, replayMarkNumber T.firstMark, replayMarkNumber T.secondMark,
    Array.ofFn fun i => (T.leaves i).val⟩

/-- Match the result of a supplied relabelling with a canonical key. -/
def replayRelabelMatches (n : Fin 6) (raw : ReplayLabel) (target : PatternKey)
    (witness : ReplayPermutation) : Bool :=
  (witness.decode n).any fun p =>
    let T := replayRelabel (raw.toLabel n) p
    decide (T.firstMark.1 < T.firstMark.2 ∧ T.secondMark.1 < T.secondMark.2 ∧
      replayMarkNumber T.firstMark ≤ replayMarkNumber T.secondMark ∧ replayLabelFields T = target)

private theorem sameLabel {n : Fin 6} (S T : LabelledPattern (n.val + 2))
    (hm : S.mask = T.mask) (hp : S.firstMark = T.firstMark)
    (hq : S.secondMark = T.secondMark) (hl : S.leaves = T.leaves) : S = T := by
  cases S
  cases T
  simpa only [LabelledPattern.mk.injEq] using And.intro hm (And.intro hp (And.intro hq hl))

theorem replaySerializeData_of_match (n : Fin 6) (raw : ReplayLabel) (K : Pattern)
    (witness : ReplayPermutation) (h : replayRelabelMatches n raw (serialize K) witness = true) :
    replaySerializeData (raw.toLabel n) = some (serialize K) := by
  obtain ⟨⟨m, U⟩, hU⟩ := K
  unfold replayRelabelMatches at h
  cases hp : witness.decode n with
  | none => simp [hp] at h
  | some p =>
    rw [hp, Option.any_some, decide_eq_true_eq] at h
    let T := replayRelabel (raw.toLabel n) p
    obtain ⟨hfirst, hsecond, hsort, hfields⟩ : T.firstMark.1 < T.firstMark.2 ∧
        T.secondMark.1 < T.secondMark.2 ∧ replayMarkNumber T.firstMark ≤ replayMarkNumber
          T.secondMark ∧
        replayLabelFields T = serialize (⟨⟨m, U⟩, hU⟩ : Pattern) := h
    have hnm : n = m := Fin.ext (Nat.add_right_cancel (congrArg PatternKey.activeSize hfields))
    subst m
    have pair_eq (a b : Stability.IndexedPair (n.val + 2))
        (heq : replayMarkNumber a.val = replayMarkNumber b.val) : a.val = b.val :=
      congrArg Subtype.val ((Stability.pairIndex_spec_small n).2 heq)
    have hmask : T.mask = U.mask := Fin.ext (congrArg PatternKey.mask hfields)
    have hfirst' : T.firstMark = U.firstMark :=
      pair_eq ⟨_, hfirst⟩ ⟨_, hU.2.2.1⟩ (congrArg PatternKey.firstMark hfields)
    have hsecond' : T.secondMark = U.secondMark :=
      pair_eq ⟨_, hsecond⟩ ⟨_, hU.2.2.2.2.1⟩ (congrArg PatternKey.secondMark hfields)
    have hleaves : T.leaves = U.leaves := by
      have hd := congrArg (fun p : PatternKey => p.leaves.toList) hfields
      simp only [replayLabelFields, serialize, Pattern.data, Array.toList_ofFn] at hd
      exact funext fun i => Fin.ext (congrFun (List.ofFn_injective hd) i)
    have he : T = U := sameLabel T U hmask hfirst' hsecond' hleaves
    have hlabel : ReplayLabel.ofLabel (replayRelabel (raw.toLabel n) p) =
        ReplayLabel.ofLabel U := congrArg ReplayLabel.ofLabel he
    have hk := replayKey_of_witness (raw.toLabel n) U hU p hlabel
    unfold replaySerializeData
    rw [hk, key_refl U hU.2.2.2.2.2.2.1]
    simp only [serialize, Pattern.data, List.cons_append, List.nil_append, List.toArray_ofFn]

/-- Every key in a compact catalogue represents a valid pattern. -/
theorem compactCatalogue_sound {n : Fin 6} (catalogue : ReplayCatalogue n)
    (key : PatternKey) (h : key ∈ compactCatalogue catalogue.masks) : ∃ K, serialize K = key := by
  rw [compactCatalogue_eq _ catalogue.minimum] at h
  obtain ⟨K, _, rfl⟩ := List.mem_map.mp h
  exact ⟨K, rfl⟩

/-- A sequence of gluing witnesses references a shared array of canonical keys.
Missing witnesses and out-of-range indices are rejected. -/
def replayGluingWithWitnesses (targets : Array PatternKey) :
    List (Fin 6 × ReplayLabel) → List (ℕ × ReplayPermutation) → Option (List PatternKey)
  | [], [] => some []
  | (n, raw) :: inputs, (i, perm) :: witnesses => do
      let key ← targets[i]?
      if replayRelabelMatches n raw key perm then
        return key :: (← replayGluingWithWitnesses targets inputs witnesses)
      else none
  | _, _ => none

theorem replayGluingWithWitnesses_sound (targets : Array PatternKey)
    (htargets : ∀ key ∈ targets.toList, ∃ K, serialize K = key)
    (inputs : List (Fin 6 × ReplayLabel)) (witnesses : List (ℕ × ReplayPermutation))
    (keys : List PatternKey) (h : replayGluingWithWitnesses targets inputs witnesses = some keys) :
    RootedFlag.replayGluingKeys inputs = keys := by
  induction inputs generalizing witnesses keys with
  | nil =>
    cases witnesses with
    | nil => simpa [replayGluingWithWitnesses, RootedFlag.replayGluingKeys] using h
    | cons _ _ => simp [replayGluingWithWitnesses] at h
  | cons input inputs ih =>
    obtain ⟨n, raw⟩ := input
    cases witnesses with
    | nil => simp [replayGluingWithWitnesses] at h
    | cons witness witnesses =>
      obtain ⟨i, perm⟩ := witness
      unfold replayGluingWithWitnesses at h
      cases he : targets[i]? with
      | none => simp [he] at h
      | some key =>
        by_cases hm : replayRelabelMatches n raw key perm = true
        · have hstep : (do
              let tail ← replayGluingWithWitnesses targets inputs witnesses
              pure (key :: tail)) = some keys := by
            simpa [he, hm] using h
          cases ht : replayGluingWithWitnesses targets inputs witnesses with
          | none => simp [ht] at hstep
          | some tail =>
            have hkeys : key :: tail = keys := by simpa [ht] using hstep
            have hmem : key ∈ targets.toList := by
              obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp he
              simp
            obtain ⟨K, rfl⟩ := htargets key hmem
            simp only [RootedFlag.replayGluingKeys, List.map_cons, replaySerializeData_of_match
              n raw K perm hm,
              Option.getD_some]
            rw [show (inputs.map fun (n, p) =>
              (replaySerializeData (p.toLabel n)).getD ⟨0, 0, 0, 0, #[]⟩) = tail from ih _ _ ht]
            exact hkeys
        · simp [he, hm] at h

end EN.Certificate
