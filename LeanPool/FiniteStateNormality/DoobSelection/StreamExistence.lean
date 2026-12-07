/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.DoobSelection.Stream

/-!
# Stream Existence
-/

@[expose] public section
namespace DoobSelection.Selector
variable {α : Type u} {Q : Type v}

/-- A longer input prefix extends the output prefix without changing it. -/
theorem select_prefix_mono (M : Selector α Q) (q : Q) (x : Nat → α)
    {n m : Nat} (h : n ≤ m) :
    List.IsPrefix (M.select q (prefixList x n)) (M.select q (prefixList x m)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [prefix_add, select_append]
  exact ⟨_, rfl⟩

/-- Once a selected symbol has been emitted, every sufficiently long run agrees on it. -/
theorem select_prefix_getElem_eq (M : Selector α Q) (q : Q) (x : Nat → α)
    (n m i : Nat) (hn : i < (M.select q (prefixList x n)).length)
    (hm : i < (M.select q (prefixList x m)).length) :
    (M.select q (prefixList x n))[i] = (M.select q (prefixList x m))[i] := by
  cases Nat.le_total n m with
  | inl h => exact (M.select_prefix_mono q x h).getElem hn
  | inr h => exact ((M.select_prefix_mono q x h).getElem hm).symm

/-- Every selector with unbounded output length determines an actual infinite stream. -/
theorem InfiniteOutput.exists_produces {M : Selector α Q} {x : Nat → α}
    (h : M.InfiniteOutput x) : ∃ y : Nat → α, M.Produces x y := by
  classical
  let t : Nat → Nat := fun k => Classical.choose (h (k + 1))
  have ht (k : Nat) : k < (M.select M.start (prefixList x (t k))).length :=
    Nat.lt_of_succ_le (Classical.choose_spec (h (k + 1)))
  let y : Nat → α := fun k => (M.select M.start (prefixList x (t k)))[k]'(ht k)
  refine ⟨y, ?_⟩
  intro n
  apply List.ext_getElem
  · simp only [prefix_length]
  · intro i hi₁ hi₂
    simp only [prefixList, List.getElem_ofFn]
    exact M.select_prefix_getElem_eq M.start x n (t i) i hi₁ (ht i)

/-- The produced infinite stream is unique; no arbitrary default letters are exposed. -/
theorem Produces.unique {M : Selector α Q} {x y z : Nat → α}
    (hy : M.Produces x y) (hz : M.Produces x z) (h : M.InfiniteOutput x) : y = z := by
  funext i
  obtain ⟨n, hn⟩ := h (i + 1)
  have hi : i < (M.select M.start (prefixList x n)).length := Nat.lt_of_succ_le hn
  have he := (hy n).symm.trans (hz n)
  have hg := congrArg (fun l : List α => l[i]?) he
  have hi' : i < (M.select M.start (List.ofFn (fun j : Fin n => x j))).length := hi
  simpa [prefixList, hi'] using hg

/-- Infinite output guarantees both existence and uniqueness of the produced stream. -/
theorem InfiniteOutput.existsUnique_produces {M : Selector α Q} {x : Nat → α}
    (h : M.InfiniteOutput x) :
    ∃ y : Nat → α, M.Produces x y ∧ ∀ z, M.Produces x z → z = y := by
  obtain ⟨y, hy⟩ := h.exists_produces
  exact ⟨y, hy, fun z hz => hz.unique hy h⟩

end DoobSelection.Selector
