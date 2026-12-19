/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedTerms

/-! Split the sparse contraction of a block into batches of rows before
collecting equal pattern keys. -/

@[expose] public section

namespace EN.Certificate

/-- Read a contiguous portion of the weighted terms of a checked block. -/
def replayBlockTermsSlice {n : ℕ} (q : Fin n → Fin n → ℚ)
    (keys : Fin n → Fin n → List PatternKey) (start count : ℕ) (h : start + count ≤ n) :
      ReplayTerms :=
  (List.ofFn (fun i : Fin count => (⟨start + i.val, by have := i.isLt; omega⟩ : Fin n))).flatMap
    fun i => (List.finRange n).flatMap fun j => (keys i j).map fun key => (key, q i j)

theorem replayBlockTermsSlice_full {n : ℕ} (q : Fin n → Fin n → ℚ)
    (keys : Fin n → Fin n → List PatternKey) :
    replayBlockTermsSlice q keys 0 n (by omega) = replayBlockTerms q keys := by
  simp only [replayBlockTermsSlice, replayBlockTerms, List.finRange, Nat.zero_add, Fin.eta]

theorem replayBlockTermsSlice_append {n : ℕ} (q : Fin n → Fin n → ℚ)
    (keys : Fin n → Fin n → List PatternKey) (start count rest : ℕ) (h : start + (count + rest)
      ≤ n) :
    replayBlockTermsSlice q keys start (count + rest) h =
      replayBlockTermsSlice q keys start count (by omega) ++
        replayBlockTermsSlice q keys (start + count) rest (by omega) := by
  unfold replayBlockTermsSlice
  rw [List.ofFn_add]
  simp only [List.flatMap_append, Fin.val_castLE, Fin.val_natAdd, Nat.add_assoc]

end EN.Certificate
