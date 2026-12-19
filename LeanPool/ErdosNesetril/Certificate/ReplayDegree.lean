/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayGluing
public import LeanPool.ErdosNesetril.Certificate.ReplaySparse

/-! Replay the coefficients of one degree identity using its original
canonical pattern and the supplied attachment position. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

/-- The uncollected coefficients in one instance of Lemma 3.4(ii). -/
def replayDegreeRecipe (K : Pattern) (h : size K ≤ 6) (i : K.Active) :
    Option (List (PatternKey × ℚ)) := do
  let leaf ← replaySerializeData (leafExtensionData K h i)
  let extensions ← (extensionSignatures K i).mapM fun sig =>
    replaySerializeData (activeExtensionDataFast K h sig.val)
  return (serialize K, 1) :: (leaf, -1) :: extensions.map fun key => (key, -1)

theorem replayDegreeRecipe_eq (K : Pattern) (h : size K ≤ 6) (i : K.Active) :
    replayDegreeRecipe K h i = some ((degreeRecipe K h i).map fun (K, c) => (serialize K, c)) := by
  simpa only [replayDegreeRecipe, replaySerializeData_eq_cached, cachedDegreeRecipe] using
    cachedDegreeRecipe_eq K h i

/-- Compute the labelled extensions before canonicalizing them. -/
def replayDegreeInputs (K : Pattern) (h : size K ≤ 6) (i : K.Active) : List (Fin 6 × ReplayLabel) :=
  (K.val.1, ReplayLabel.ofLabel (leafExtensionData K h i)) ::
    (extensionSignatures K i).map fun sig =>
      (extendedActiveSize K h, ReplayLabel.ofLabel (activeExtensionDataFast K h sig.val))

theorem replayDegreeRecipe_eq_inputs (K : Pattern) (h : size K ≤ 6) (i : K.Active) :
    replayDegreeRecipe K h i = some ((serialize K, 1) ::
      (RootedFlag.replayGluingKeys (replayDegreeInputs K h i)).map fun key => (key, -1)) := by
  have hleaf : replaySerializeData (leafExtensionData K h i) =
      some (serialize (leafExtension K h i)) := by
    rw [replaySerializeData_eq_cached, allMaskCaches_eq]
    unfold leafExtension
    exact cachedSerialize_eq _ _ _ _ _
  have hactive (sig : Signatures K i) :
      replaySerializeData (activeExtensionDataFast K h sig.val) =
        some (serialize (activeExtension K h i sig)) := by
    rw [replaySerializeData_eq_cached, allMaskCaches_eq, activeExtensionDataFast_eq]
    unfold activeExtension
    exact cachedSerialize_eq _ _ _ _ _
  rw [replayDegreeRecipe_eq]
  simp only [degreeRecipe, replayDegreeInputs, RootedFlag.replayGluingKeys,
    ReplayLabel.toLabel_ofLabel, List.map_cons, List.map_map, Function.comp_def, hleaf, hactive,
    Option.getD_some]

/-- A replayed degree row evaluates to zero against the density vector. -/
theorem replayDegree_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (K : Pattern) (h : size K ≤ 6) (i : K.Active)
    (le : PatternKey → PatternKey → Bool) (raw : List (PatternKey × ℚ))
    (hr : replayDegreeRecipe K h i = some raw) :
    evaluate ((replayCollect le raw).foldl addSparseTerm ∅) (fun L => tK L H w D) = 0 := by
  rw [replayDegreeRecipe_eq] at hr
  have he := Option.some.inj hr
  subst raw
  simp only [evaluate, coefficient, getD_sparseSum, coefficient_replayCollect]
  simpa only [accumulatePatterns, getD_sparseSum] using degreeRecipe_table_zero K h i H w D hD

/-- Check a supplied integer degree row against the computed recipe. -/
def replayDegreeOK (K : Pattern) (h : size K ≤ 6) (i : K.Active)
    (row : WeightedRow) : Bool :=
  (replayDegreeRecipe K h i).any fun recipe =>
    replayEqualRows recipe (row.terms.toList.map fun (key, c) => (key, (c : ℚ)))

theorem replayDegreeOK_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D)
    (K : Pattern) (h : size K ≤ 6) (i : K.Active)
    (row : WeightedRow) (hr : replayDegreeOK K h i row = true) :
    evaluate (rowTable row.terms) (fun L => tK L H w D) = 0 := by
  unfold replayDegreeOK at hr
  cases he : replayDegreeRecipe K h i with
  | none => simp [he] at hr
  | some recipe =>
    simp only [he, Option.any_some] at hr
    have hz := replayDegree_zero H w D hD K h i (fun _ _ => true) recipe he
    rw [← hz]
    simp only [evaluate, coefficient, rowTable, getD_sparseSum, coefficient_replayCollect]
    exact Finset.sum_congr rfl (fun L _ => by rw [replayEqualRows_sound _ _ hr])

end EN.Certificate
