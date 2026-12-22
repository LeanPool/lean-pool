/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayGluingWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayBlock
public import LeanPool.ErdosNesetril.Certificate.ReplayDegree

/-! Use the same relabelling check for flag products and degree identities. -/

@[expose] public section

namespace EN.Certificate

/-- Compute the type of a flag with a list fold so the kernel can reduce the
root mask while decoding flags of that type. -/
def replayFlagType (r : ℕ) (f : FlagKey) : TypeKey :=
  let ps := pairs r
  let mask := (List.range ps.size).foldl (fun out k =>
    let (i, j) := ps[k]!
    if f.mask.testBit (pairNumber (r + f.extensionSize) i j)
      then out ||| (1 <<< k) else out) 0
  ⟨r, mask, f.active % (1 <<< r)⟩

theorem replayBlockGluing_of_witnesses (block : CertificateBlock) (root : TypeKey)
    (targets : Array PatternKey) (htargets : ∀ k ∈ targets.toList, ∃ K, serialize K = k)
    (i j : Fin block.flags.size)
    (F : RootedFlag root.graph root.status (Fin block.flags[i.val].extensionSize))
    (G : RootedFlag root.graph root.status (Fin block.flags[j.val].extensionSize))
    (hi : decodeFlag root block.flags[i.val] = some F)
    (hj : decodeFlag root block.flags[j.val] = some G)
    (inputs : List (Fin 6 × ReplayLabel))
    (hinputs : replayBlockInputs block root i j = some inputs)
    (witnesses : List (ℕ × ReplayPermutation)) (keys : List PatternKey)
    (hkeys : replayGluingWithWitnesses targets inputs witnesses = some keys) :
    F.replayGluing G = some keys := by
  rw [RootedFlag.replayGluing_eq,
    ← replayBlockInputs_eq block root i j F G hi hj, hinputs, Option.map_some]
  congr 1
  exact replayGluingWithWitnesses_sound targets htargets inputs witnesses keys hkeys

/-- Check one gluing entry with a certificate for the canonical relabellings. -/
def replayGluingCellOK (block : CertificateBlock) (root : TypeKey)
    (targets : Array PatternKey) (i j : Fin block.flags.size)
    (witnesses : List (ℕ × ReplayPermutation)) (keys : List PatternKey) : Bool :=
  (replayBlockInputs block root i j).any fun inputs =>
    decide (replayGluingWithWitnesses targets inputs witnesses = some keys)

theorem replayGluingCellOK_sound (block : CertificateBlock) (root : TypeKey)
    (targets : Array PatternKey) (htargets : ∀ k ∈ targets.toList, ∃ K, serialize K = k)
    (i j : Fin block.flags.size) (witnesses : List (ℕ × ReplayPermutation))
    (keys : List PatternKey) (h : replayGluingCellOK block root targets i j witnesses keys = true) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧ decodeFlag root block.flags[j.val] =
      some G ∧
      RootedFlag.replayGluing F G = some keys := by
  unfold replayGluingCellOK at h
  cases hi : decodeFlag root block.flags[i.val] with
  | none => simp [replayBlockInputs, hi] at h
  | some F =>
    cases hj : decodeFlag root block.flags[j.val] with
    | none => simp [replayBlockInputs, hi, hj] at h
    | some G =>
      cases he : replayBlockInputs block root i j with
      | none => simp [he] at h
      | some inputs =>
        simp only [he, Option.any_some, decide_eq_true_eq] at h
        exact ⟨F, G, rfl, rfl,
          replayBlockGluing_of_witnesses block root targets htargets i j F G hi hj inputs he _ _ h⟩

/-- Compare a supplied degree row with the verified relabellings of its extensions. -/
def degreeRowWitnessOK (targets : Array PatternKey)
    (K : Pattern) (h : size K ≤ 6) (i : K.Active)
    (witnesses : List (ℕ × ReplayPermutation)) (row : WeightedRow) : Bool :=
  (replayGluingWithWitnesses targets (replayDegreeInputs K h i) witnesses).any fun keys =>
    replayEqualRows ((serialize K, 1) :: keys.map fun key => (key, (-1 : ℚ)))
      (row.terms.toList.map fun (key, c) => (key, (c : ℚ)))

theorem replayDegreeOK_of_witnesses (targets : Array PatternKey)
    (htargets : ∀ k ∈ targets.toList, ∃ K, serialize K = k)
    (K : Pattern) (h : size K ≤ 6) (i : K.Active)
    (witnesses : List (ℕ × ReplayPermutation)) (row : WeightedRow)
    (hcheck : degreeRowWitnessOK targets K h i witnesses row = true) :
    replayDegreeOK K h i row = true := by
  unfold degreeRowWitnessOK at hcheck
  cases he : replayGluingWithWitnesses targets (replayDegreeInputs K h i) witnesses with
  | none => simp [he] at hcheck
  | some keys =>
    have hk := replayGluingWithWitnesses_sound targets htargets (replayDegreeInputs K h i)
      witnesses keys he
    simpa only [replayDegreeOK, replayDegreeRecipe_eq_inputs, hk, he, Option.any_some] using hcheck

end EN.Certificate
