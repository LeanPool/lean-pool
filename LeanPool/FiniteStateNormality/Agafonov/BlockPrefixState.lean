/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.WeightedGambler
public import Mathlib.Data.Fintype.Vector

/-!
# Block Prefix State
-/

@[expose] public section

namespace Agafonov
noncomputable section

/-- The state remembers exactly the proper prefix of the current aligned block. -/
abbrev BlockPrefixState (b k : ℕ) := {u : List (Fin b) // u.length < k}

instance blockPrefixStateFinite (b k : ℕ) : Finite (BlockPrefixState b k) := by
  let f : BlockPrefixState b k → Σ i : Fin k, List.Vector (Fin b) i :=
    fun u => ⟨⟨u.val.length, u.property⟩, ⟨u.val, rfl⟩⟩
  apply Finite.of_injective f
  intro u v h
  have hl : u.val = v.val := congrArg (fun z : Σ i : Fin k, List.Vector (Fin b) i => z.2.val) h
  exact Subtype.ext hl

instance blockPrefixStateFintype (b k : ℕ) : Fintype (BlockPrefixState b k) :=
  Fintype.ofFinite _

/-- State of the block-prefix process before it receives any letters. -/
def blockPrefixStart {b k : ℕ} (hk : 0 < k) : BlockPrefixState b k := ⟨[], hk⟩

/-- A completed block resets the memory before the next letter. -/
def blockPrefixStep {b k : ℕ} (hk : 0 < k) (q : BlockPrefixState b k) (a : Fin b) :
    BlockPrefixState b k :=
  if h : (q.val ++ [a]).length < k then ⟨q.val ++ [a], h⟩ else blockPrefixStart hk

/-- The prefix-memory transition is an ordinary selector transition. -/
def blockPrefixMachine {b k : ℕ} (hk : 0 < k) : Selector (Fin b) (BlockPrefixState b k) where
  step := blockPrefixStep hk
  start := blockPrefixStart hk
  keep _ := false

theorem blockPrefixMachine_run {b k : ℕ} (hk : 0 < k) (q : BlockPrefixState b k)
    (v : List (Fin b)) (hv : q.val.length + v.length ≤ k) :
    (blockPrefixMachine hk).run q v =
      if h : (q.val ++ v).length < k then ⟨q.val ++ v, h⟩ else blockPrefixStart hk := by
  induction v generalizing q with
  | nil =>
    simp only [Selector.run, List.append_nil]
    rw [dite_eq_left q.property]
  | cons a v ih =>
    by_cases h : (q.val ++ [a]).length < k
    · let q' : BlockPrefixState b k := ⟨q.val ++ [a], h⟩
      have hv' : q'.val.length + v.length ≤ k := by
        simpa only [q', List.length_append, List.length_singleton, List.length_cons,
          List.length_nil, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hv
      change (blockPrefixMachine hk).run (blockPrefixStep hk q a) v = _
      rw [blockPrefixStep, dite_eq_left h, ih q' hv']
      simp only [q', List.append_assoc, List.singleton_append]
    · have hnil : v = [] := by
        have hq := q.property
        simp only [List.length_append, List.length_singleton] at h
        simp only [List.length_cons] at hv
        have : v.length = 0 := by omega
        exact List.eq_nil_of_length_eq_zero this
      subst v
      change blockPrefixStep hk q a = _
      simp only [blockPrefixStep, h, ↓reduceDIte]

/-- Every complete block returns to the same start state, independently of its symbols. -/
theorem blockPrefixMachine_run_block {b k : ℕ} (hk : 0 < k)
    (w : List (Fin b)) (hw : w.length = k) :
    (blockPrefixMachine hk).run (blockPrefixStart hk) w = blockPrefixStart hk := by
  rw [blockPrefixMachine_run hk _ _ (by simp [blockPrefixStart, hw])]
  simp [blockPrefixStart, hw]

end
end Agafonov
