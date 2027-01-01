/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayGluingWitness

/-! A witness can cite a previously proved canonical key directly. The
kernel then checks the relabelling using only the fields of that key. -/

@[expose] public section

namespace EN.Certificate

/-- A canonical serialization together with a valid pattern and its equality proof. -/
structure VerifiedReplayKey where
  /-- The serialized key identified by the included pattern certificate. -/
  key : PatternKey
  canonical : ∃ K, serialize K = key

/-- Reuse a proof for a list of canonical keys. The stored field is the
literal key, so subsequent projections need no lookup in the list. -/
def VerifiedReplayKey.entry (ks : List PatternKey)
    (valid : ∀ k ∈ ks, ∃ K, serialize K = k)
    (i : ℕ) (key : PatternKey) (h : ks[i]? = some key) : VerifiedReplayKey :=
  ⟨key, valid _ (List.mem_of_getElem? h)⟩

/-- Read canonical keys by checking each labelled input against its relabeling witness. -/
def replayDirectKeys : List (Fin 6 × ReplayLabel) →
    List (VerifiedReplayKey × ReplayPermutation) → Option (List PatternKey)
  | [], [] => some []
  | (n, raw) :: labels, (target, p) :: witnesses =>
    if replayRelabelMatches n raw target.key p then
      (replayDirectKeys labels witnesses).map (target.key :: ·)
    else none
  | _, _ => none

theorem replayDirectKeys_sound (labels : List (Fin 6 × ReplayLabel))
    (witnesses : List (VerifiedReplayKey × ReplayPermutation)) (keys : List PatternKey)
    (h : replayDirectKeys labels witnesses = some keys) : RootedFlag.replayGluingKeys labels =
      keys := by
  induction labels generalizing witnesses keys with
  | nil =>
    cases witnesses with
    | nil => simpa [replayDirectKeys, RootedFlag.replayGluingKeys] using h
    | cons => simp [replayDirectKeys] at h
  | cons head labels ih =>
    obtain ⟨n, raw⟩ := head
    cases witnesses with
    | nil => simp [replayDirectKeys] at h
    | cons seed witnesses =>
      obtain ⟨target, p⟩ := seed
      by_cases hm : replayRelabelMatches n raw target.key p = true
      · cases ht : replayDirectKeys labels witnesses with
        | none => simp [replayDirectKeys, hm, ht] at h
        | some tail =>
          have hk : target.key :: tail = keys := by simpa [replayDirectKeys, hm, ht] using h
          obtain ⟨K, hK⟩ := target.canonical
          have he : replaySerializeData (raw.toLabel n) = some target.key := by
            rw [← hK] at hm ⊢
            exact replaySerializeData_of_match _ _ _ _ hm
          simp only [← hk, RootedFlag.replayGluingKeys, List.map_cons, he, Option.getD_some]
          exact congrArg (target.key :: ·) (ih witnesses tail ht)
      · simp [replayDirectKeys, hm] at h

end EN.Certificate
