/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeDirect
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedRelabel

/-! When several labelled completions have the same graph and vertex
permutation, check their shared graph relabelling once. -/

@[expose] public section

namespace EN.Certificate

/-- The graph mask reached by a verified permutation. -/
structure CheckedMaskMove where
  /-- The active-size index of the source and destination masks. -/
  level : Fin 6
  /-- The active mask before relabeling. -/
  source : ActiveMask level
  /-- The active mask after relabeling. -/
  destination : ActiveMask level
  /-- The stored vertex relabeling between the two masks. -/
  witness : ReplayPermutation
  valid : (witness.decode level).isSome
  mask_eq : destination = permuteMaskFast source (witness.checked level valid)

/-- Check that the stored mask and mark relabeling sends the input to the proposed key. -/
def maskMoveMatches (n : Fin 6) (raw : ReplayLabel) (key : PatternKey)
    (p : CheckedMaskMove) : Bool :=
  if n = p.level then
    let t := raw.toLabel p.level
    let u : LabelledPattern (p.level.val + 2) :=
      { relabel t (p.witness.checked p.level p.valid) with mask := p.destination }
    decide (t.mask = p.source) &&
      decide (u.firstMark.1 < u.firstMark.2 ∧ u.secondMark.1 < u.secondMark.2 ∧
        replayMarkNumber u.firstMark ≤ replayMarkNumber u.secondMark ∧ replayLabelFields u = key)
  else false

theorem maskMoveMatches_sound (n : Fin 6) (raw : ReplayLabel) (key : PatternKey)
    (p : CheckedMaskMove) (h : maskMoveMatches n raw key p = true) :
    replayRelabelMatches n raw key p.witness = true := by
  unfold maskMoveMatches at h
  split at h
  next hn =>
    subst n
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    unfold replayRelabelMatches replayRelabel
    rw [p.witness.decode_checked _ p.valid, Option.any_some]
    have hp : p.destination = permuteMaskFast (raw.toLabel p.level).mask
        (p.witness.checked p.level p.valid) := p.mask_eq.trans (congrArg (fun m =>
          permuteMaskFast m _) h.1.symm)
    simpa only [hp, decide_eq_true_eq] using h.2
  next => contradiction

/-- Read canonical keys by checking their compact mask relabeling witnesses. -/
def replayMaskMoveKeys : List (Fin 6 × ReplayLabel) →
    List (VerifiedReplayKey × CheckedMaskMove) → Option (List PatternKey)
  | [], [] => some []
  | (n, raw) :: labels, (target, p) :: witnesses =>
    if maskMoveMatches n raw target.key p then
      (replayMaskMoveKeys labels witnesses).map (target.key :: ·)
    else none
  | _, _ => none

theorem replayMaskMoveKeys_direct (labels : List (Fin 6 × ReplayLabel))
    (witnesses : List (VerifiedReplayKey × CheckedMaskMove)) (keys : List PatternKey)
    (h : replayMaskMoveKeys labels witnesses = some keys) :
    replayDirectKeys labels (witnesses.map fun (key, p) => (key, p.witness)) = some keys := by
  induction labels generalizing witnesses keys with
  | nil =>
    cases witnesses with
    | nil => simpa [replayMaskMoveKeys, replayDirectKeys] using h
    | cons => simp [replayMaskMoveKeys] at h
  | cons head labels ih =>
    obtain ⟨n, raw⟩ := head
    cases witnesses with
    | nil => simp [replayMaskMoveKeys] at h
    | cons seed witnesses =>
      obtain ⟨target, p⟩ := seed
      by_cases hp : maskMoveMatches n raw target.key p = true
      · cases ht : replayMaskMoveKeys labels witnesses with
        | none => simp [replayMaskMoveKeys, hp, ht] at h
        | some tail =>
          have hk : target.key :: tail = keys := by simpa [replayMaskMoveKeys, hp, ht] using h
          simp only [List.map_cons, replayDirectKeys, maskMoveMatches_sound _ _ _ _ hp,
            ite_true, ih witnesses tail ht, Option.map_some, hk]
      · simp [replayMaskMoveKeys, hp] at h

/-- Check a degree row using mask relabeling certificates for its terms. -/
def degreeRowMaskMovesOK (K : Pattern) (h : size K ≤ 6) (i : K.Active)
    (witnesses : List (VerifiedReplayKey × CheckedMaskMove)) (row : WeightedRow) : Bool :=
  (replayMaskMoveKeys (programDegreeInputs K h i) witnesses).any fun keys =>
    decide (replayCollect replayPatternDescending ((serialize K, (1 : ℤ)) :: keys.map fun k =>
      (k, -1)) =
      replayCollect replayPatternDescending row.terms.toList)

theorem replayDegreeOK_of_maskMoves (K : Pattern) (h : size K ≤ 6) (i : K.Active)
    (witnesses : List (VerifiedReplayKey × CheckedMaskMove)) (row : WeightedRow)
    (hc : degreeRowMaskMovesOK K h i witnesses row = true) : replayDegreeOK K h i row = true := by
  unfold degreeRowMaskMovesOK at hc
  cases he : replayMaskMoveKeys (programDegreeInputs K h i) witnesses with
  | none => simp [he] at hc
  | some keys =>
    apply replayDegreeOK_of_direct K h i (witnesses.map fun (key, p) => (key, p.witness)) row
    simpa only [degreeRowDirectOK, replayMaskMoveKeys_direct _ _ _ he, he, Option.any_some] using hc

end EN.Certificate
