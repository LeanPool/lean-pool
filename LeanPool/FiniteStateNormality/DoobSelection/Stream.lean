/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.DoobSelection.Selector

/-!
# Stream
-/

@[expose] public section
namespace DoobSelection
variable {α : Type u} {Q : Type v} {R : Type w}

/-- The first `n` letters, with positions starting at zero. -/
def prefixList (x : Nat → α) (n : Nat) : List α := List.ofFn (fun i : Fin n => x i)

@[simp] theorem prefix_length (x : Nat → α) (n : Nat) : (prefixList x n).length = n := by
  simp [prefixList]

@[simp] theorem prefix_zero (x : Nat → α) : prefixList x 0 = [] := by simp [prefixList]

theorem prefix_add (x : Nat → α) (n m : Nat) :
    prefixList x (n + m) = prefixList x n ++ prefixList (fun i => x (n + i)) m := by
  simp [prefixList, List.ofFn_add]

namespace Selector

/-- Exact finite-prefix consistency of a selected infinite output. -/
def Produces (M : Selector α Q) (x y : Nat → α) : Prop :=
  ∀ n, M.select M.start (prefixList x n) =
    prefixList y (M.select M.start (prefixList x n)).length

/-- Excludes finite outputs, without adding a density assumption. -/
def InfiniteOutput (M : Selector α Q) (x : Nat → α) : Prop :=
  ∀ k, ∃ n, k ≤ (M.select M.start (prefixList x n)).length

/-- Reading more input can only append to the output. -/
theorem select_prefix_length_mono (M : Selector α Q) (q : Q) (x : Nat → α)
    {n m : Nat} (h : n ≤ m) :
    (M.select q (prefixList x n)).length ≤ (M.select q (prefixList x m)).length := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [prefix_add, select_append, List.length_append]
  exact Nat.le_add_right _ _

/-- The composition law also respects infinite-output prefix semantics. -/
theorem Produces.comp {M : Selector α Q} {N : Selector α R}
    {x y z : Nat → α} (hM : M.Produces x y) (hN : N.Produces y z) :
    (M.comp N).Produces x z := by
  intro n
  change (M.comp N).select (M.start, N.start) (prefixList x n) =
    prefixList z ((M.comp N).select (M.start, N.start) (prefixList x n)).length
  have h := (select_comp M N M.start N.start (prefixList x n)).trans
    (congrArg (N.select N.start) (hM n))
  rw [h]
  exact hN _

/-- Infinite outputs compose; no lower-density assumption is used. -/
theorem InfiniteOutput.comp {M : Selector α Q} {N : Selector α R}
    {x y : Nat → α} (hM : M.Produces x y)
    (hMI : M.InfiniteOutput x) (hNI : N.InfiniteOutput y) :
    (M.comp N).InfiniteOutput x := by
  intro k
  obtain ⟨m, hm⟩ := hNI k
  obtain ⟨n, hn⟩ := hMI m
  refine ⟨n, ?_⟩
  change k ≤ ((M.comp N).select (M.start, N.start) (prefixList x n)).length
  rw [select_comp, hM n]
  exact Nat.le_trans hm (N.select_prefix_length_mono N.start y hn)

@[simp] theorem all_produces (x : Nat → α) : (all α).Produces x x := by
  intro n
  change (all α).select () (prefixList x n) =
    prefixList x ((all α).select () (prefixList x n)).length
  simp only [select_all, prefix_length]

@[simp] theorem all_infiniteOutput (x : Nat → α) : (all α).InfiniteOutput x := by
  intro k
  refine ⟨k, ?_⟩
  change k ≤ ((all α).select () (prefixList x k)).length
  simp only [select_all, prefix_length, Nat.le_refl]

theorem none_not_infiniteOutput (x : Nat → α) : ¬ (none α).InfiniteOutput x := by
  intro h
  obtain ⟨n, hn⟩ := h 1
  change 1 ≤ ((none α).select () (prefixList x n)).length at hn
  simp only [select_none, List.length_nil] at hn
  exact Nat.not_le_of_gt (by decide : 0 < 1) hn

end Selector
end DoobSelection
