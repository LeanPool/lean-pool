/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.DBonacciShifts.Phase

/-!
# Factors at prefix addresses

A factor of any finite length at the address of a legal prefix. The address condition is
stable for arbitrary further suffix widths.
-/

@[expose] public section

namespace Multinacci.Dyadic
open CanonicalPoint

variable {d : ℕ} {p : List Bool} {x y : List ℕ}

/-- A finite factor at the address of p, compatible with every further suffix width. -/
def Frame (d : ℕ) (p : List Bool) (x : List ℕ) : Prop :=
  ∃ n z, z ++ x <+: block d n 0 ∧
    ∀ u, (z.flatMap (block d u.length)).length + value d u = value d (p ++ u)

lemma Frame.start {n : ℕ} (h : x <+: block d n 0) : Frame d [] x :=
  ⟨n, [], by simpa, by simp⟩

lemma Frame.prefix (h : Frame d p x) (e : y <+: x) : Frame d p y := by
  obtain ⟨n, z, a, b⟩ := h
  exact ⟨n, z, (put _ e).trans a, b⟩

/-- Advancing by one digit expands the window, skipping a zero on the right child. -/
lemma Frame.step (h : Frame d p x) (b : Bool)
    (step : (if b then [0] else []) ++ y <+: x.flatMap (subst d)) :
    Frame d (p ++ [b]) y := by
  obtain ⟨n, z, pre, addr⟩ := h
  let skip : List ℕ := if b then [0] else []
  refine ⟨1 + n, z.flatMap (subst d) ++ skip, ?_, ?_⟩
  · have grown := expand_prefix d 1 pre
    rw [List.flatMap_append, expand_depth, ← lifted, ← lifted] at grown
    rw [List.append_assoc]
    exact (put _ step).trans grown
  · intro u
    rw [List.append_assoc, ← addr]
    rw [List.flatMap_append, lifted, List.flatMap_assoc]
    have eq (a : ℕ) : (block d 1 a).flatMap (block d u.length) =
        block d (u.length + 1) a := expand_depth _ _ _
    cases b <;> simp [skip, eq, value, weight, Nat.add_assoc]

lemma Frame.get (h : Frame d p x) (hd : 2 ≤ d) (i : ℕ) (hi : i < x.length) :
    letterAt d (value d p + i) = x[i]? := by
  obtain ⟨n, z, ⟨u, hu⟩, addr⟩ := h
  have len : z.length = value d p := by
    simpa [value, block] using addr []
  have lt : value d p + i < (block d n 0).length := by
    rw [← hu, List.length_append, List.length_append, len]
    omega
  rw [stable hd lt, ← hu, ← len, List.getElem?_append_left (by simp [hi]),
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

end Multinacci.Dyadic
