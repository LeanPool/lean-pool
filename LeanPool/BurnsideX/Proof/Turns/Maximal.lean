/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Interface
public import Mathlib.Data.Nat.Find

/-!
# Existence of maximal enclosing rank occurrences

Only a finite bound on interval lengths is used. Uniqueness of a maximal
prolongation of a long occurrence is a separate overlap theorem.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Every supplied fractional occurrence has a maximal enclosing occurrence.
The chosen period may change; short occurrences are not assumed to determine
their period uniquely. -/
theorem exists_maximalRankOccurrence_containing {m : ℕ} (n j : ℕ) (hj : 0 < j)
    (A : FreeGroup (Fin m)) (L u R : List (Fin m × Bool))
    (hword : A.toWord = L ++ u ++ R)
    (hperiod : ∃ a : FreeGroup (Fin m), ∃ K : ℕ, a ^ n ∈ relators n j ∧
      u <+: (List.replicate K a.toWord).flatten) :
    ∃ L' u' R' : List (Fin m × Bool),
      IsMaximalRankOccurrence n j A L' u' R' ∧ L'.length ≤ L.length ∧
        L.length + u.length ≤ L'.length + u'.length := by
  classical
  let P : ℕ → Prop := fun k => ∃ L' u' R' : List (Fin m × Bool),
    A.toWord = L' ++ u' ++ R' ∧
    (∃ a : FreeGroup (Fin m), ∃ K : ℕ, a ^ n ∈ relators n j ∧
      u' <+: (List.replicate K a.toWord).flatten) ∧
    L'.length ≤ L.length ∧ L.length + u.length ≤ L'.length + u'.length ∧ u'.length = k
  have hbound (V W Z : List (Fin m × Bool)) (h : A.toWord = V ++ W ++ Z) :
      W.length ≤ A.toWord.length := by
    have hlen := congrArg List.length h
    simp only [List.length_append] at hlen
    omega
  have hstart : P u.length := ⟨L, u, R, hword, hperiod, le_rfl, le_rfl, rfl⟩
  obtain ⟨L', u', R', hword', hperiod', hleft, hright, hlen⟩ :=
    Nat.findGreatest_spec (hbound L u R hword) hstart
  refine ⟨L', u', R', (isMaximalRankOccurrence_iff n j A L' u' R').mpr
    ⟨hj, hword', hperiod', ?_⟩, hleft, hright⟩
  intro V W Z hword'' hperiod'' hleft' hright'
  have hW : P W.length := ⟨V, W, Z, hword'', hperiod'',
    hleft'.trans hleft, hright.trans hright', rfl⟩
  have hle := Nat.le_findGreatest (hbound V W Z hword'') hW
  rwa [← hlen] at hle

end BurnsideX.Proof
