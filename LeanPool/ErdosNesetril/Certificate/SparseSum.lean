/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Std.Data.HashMap

/-! Correctness of accumulating a sparse vector by successive additions
at its keys. This applies to both integer table rows and rational sums. -/

@[expose] public section

namespace EN.Certificate

variable {K R : Type*} [BEq K] [LawfulBEq K] [Hashable K] [AddCommMonoid R]

/-- Add a term to the coefficient at its key. -/
def addSparseTerm (out : Std.HashMap K R) (term : K × R) : Std.HashMap K R :=
  out.insert term.1 (out.getD term.1 0 + term.2)

/-- Retrieve the coefficient contributed by a list of sparse terms. -/
def sparseCoefficient [DecidableEq K] (key : K) (terms : List (K × R)) : R :=
  (terms.map fun p => if p.1 = key then p.2 else 0).sum

/-- Updating a sparse vector changes only the indicated coefficient. -/
theorem getD_addSparseTerm [DecidableEq K] (out : Std.HashMap K R) (p : K × R) (key : K) :
    (addSparseTerm out p).getD key 0 = out.getD key 0 + if p.1 = key then p.2 else 0 := by
  rw [addSparseTerm, Std.HashMap.getD_insert]
  by_cases h : p.1 = key
  · simp [h]
  · simp [h]

/-- Folding sparse updates has exactly the coefficient obtained by summing
the terms with the requested key. -/
theorem getD_foldSparse [DecidableEq K] (out : Std.HashMap K R) (terms : List (K × R)) (key : K) :
    (terms.foldl addSparseTerm out).getD key 0 =
      out.getD key 0 + sparseCoefficient key terms := by
  induction terms generalizing out with
  | nil => simp [sparseCoefficient]
  | cons p terms ih =>
    rw [List.foldl_cons, ih, getD_addSparseTerm]
    simp only [sparseCoefficient, List.map_cons, List.sum_cons, add_assoc]

/-- Sparse accumulation from zero gives the desired coefficient sum. -/
theorem getD_sparseSum [DecidableEq K] (terms : List (K × R)) (key : K) :
    (terms.foldl addSparseTerm (∅ : Std.HashMap K R)).getD key 0 =
      sparseCoefficient key terms := by
  rw [getD_foldSparse, Std.HashMap.getD_empty, zero_add]

end EN.Certificate
