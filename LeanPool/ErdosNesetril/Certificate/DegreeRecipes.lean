/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.DegreeRows
public import LeanPool.ErdosNesetril.Certificate.Signatures
public import LeanPool.ErdosNesetril.Certificate.SparseDensity

/-! Every generated degree row has a witness consisting of its original
pattern and the active position to which the new position is attached. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

/-- Enumerate the admissible active-neighbour signatures for a degree extension. -/
def extensionSignatures (K : Pattern) (i : K.Active) : List (Signatures K i) :=
  (signatureList (K.val.1.val + 2)).filterMap fun f =>
    if h : f i = true then some ⟨f, h⟩ else none

private theorem mem_extensionSignatures (K : Pattern) (i : K.Active) (s : Signatures K i) :
    s ∈ extensionSignatures K i := by
  apply List.mem_filterMap.mpr
  exact ⟨s.val, mem_signatureList s.val, by cases s; simp [*]⟩

private theorem extensionSignatures_nodup (K : Pattern) (i : K.Active) :
    (extensionSignatures K i).Nodup := by
  unfold extensionSignatures
  apply (signatureList_nodup _).filterMap
  intro _ _ a h₁ h₂
  split at h₁ <;> split at h₂ <;> simp_all [Subtype.ext_iff]

/-- The terms of an exact degree identity before collecting isomorphic extensions. -/
def degreeRecipe (K : Pattern) (h : size K ≤ 6) (i : K.Active) : List (Pattern × ℚ) :=
  (K, 1) :: (leafExtension K h i, -1) ::
    ((extensionSignatures K i).map fun sig => (activeExtension K h i sig, -1))

/-- The proof of Lemma 3.4(ii) applies to precisely the entries in each recipe. -/
theorem degreeRecipe_zero (K : Pattern) (h : size K ≤ 6) (i : K.Active)
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    (((degreeRecipe K h i).map fun (L, q) => (q : ℝ) * tK L H w D).sum) = 0 := by
  have hs : (extensionSignatures K i).toFinset = Finset.univ := by
    ext s
    simp [mem_extensionSignatures]
  have hsum :
      ((extensionSignatures K i).map fun s => tK (activeExtension K h i s) H w D).sum =
        ∑ s : Signatures K i, tK (activeExtension K h i s) H w D := by
    rw [← hs]
    exact (List.sum_toFinset (fun s => tK (activeExtension K h i s) H w D)
      (extensionSignatures_nodup K i)).symm
  have he := tK_degree K h i H w D hD
  rw [← hsum] at he
  have hneg (xs : List (Signatures K i)) :
      (xs.map (fun s => -tK (activeExtension K h i s) H w D)).sum =
        -(xs.map (fun s => tK (activeExtension K h i s) H w D)).sum := by
    induction xs with
    | nil => simp
    | cons s xs ih => simp [ih, add_comm]
  simp only [degreeRecipe, List.map_cons, List.map_map, List.sum_cons,
    Rat.cast_one, one_mul, Rat.cast_neg, neg_one_mul]
  have localEq : ((extensionSignatures K i).map
      ((fun x : Pattern × ℚ => (x.2 : ℝ) * tK x.1 H w D) ∘
        fun s => (activeExtension K h i s, -1))) =
        (extensionSignatures K i).map (fun s => -tK (activeExtension K h i s) H w D) := by
    apply List.map_congr_left
    intro s _
    change ((-1 : ℚ) : ℝ) * tK (activeExtension K h i s) H w D = _
    simp
  rw [localEq, hneg]
  linarith

/-- The coefficient table of a degree recipe has zero density evaluation. -/
theorem degreeRecipe_table_zero (K : Pattern) (h : size K ≤ 6) (i : K.Active)
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    (∑ L : Pattern,
      ((accumulatePatterns (degreeRecipe K h i)).getD (serialize L) 0 : ℝ) * tK L H w D) = 0 := by
  rw [dot_accumulatePatterns]
  exact degreeRecipe_zero K h i H w D hD

end EN.Certificate
