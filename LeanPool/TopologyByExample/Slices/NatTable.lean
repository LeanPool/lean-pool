/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Monotone.Basic

/-!
# Checked increasing tables of natural numbers

A balanced lookup tree supports logarithmic lookup. Its summary checks ordering and subtree
sizes in one traversal; checking the summary suffices to prove that lookup is strictly increasing.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
namespace TopologyByExample.Slices

/-- A nonempty lookup tree. A branch records the number of entries in its left subtree. -/
inductive NatTable where
  /-- A single entry. -/
  | leaf (value : ℕ)
  /-- Two consecutive subtrees, with the declared size of the left subtree. -/
  | branch (cut : ℕ) (left right : NatTable)

namespace NatTable

/-- The length and endpoint values of a checked increasing table. -/
structure Summary where
  /-- Number of entries. -/
  size : ℕ
  /-- First entry. -/
  first : ℕ
  /-- Last entry. -/
  last : ℕ
  deriving DecidableEq

/-- Look up an entry; the summary theorem supplies the valid index range. -/
def get : NatTable → ℕ → ℕ
  | .leaf value, _ => value
  | .branch cut left right, i => if i < cut then left.get i else right.get (i - cut)

/-- Check subtree sizes and increasing order, returning the length and endpoints. -/
def summary : NatTable → Option Summary
  | .leaf value => some ⟨1, value, value⟩
  | .branch cut left right =>
    match left.summary, right.summary with
    | some a, some b =>
      if cut = a.size ∧ a.last < b.first then
        some ⟨a.size + b.size, a.first, b.last⟩
      else none
    | _, _ => none

/-- A checked summary bounds each entry and certifies strictly increasing lookup. -/
theorem summary_sound (table : NatTable) (s : Summary) (h : table.summary = some s) :
    s.first ≤ s.last ∧ (∀ i, i < s.size → s.first ≤ table.get i ∧ table.get i ≤ s.last) ∧
      (∀ i j, i < j → j < s.size → table.get i < table.get j) := by
  induction table generalizing s with
  | leaf value =>
    simp only [summary, Option.some.injEq] at h
    subst s
    refine ⟨le_rfl, ?_⟩
    constructor
    · intro i hi
      exact ⟨le_rfl, le_rfl⟩
    · intro i j hij hj
      simp only at hj
      omega
  | branch cut left right ihl ihr =>
    cases ha : left.summary with
    | none => simp [summary, ha] at h
    | some a =>
      cases hb : right.summary with
      | none => simp [summary, ha, hb] at h
      | some b =>
        simp only [summary, ha, hb] at h
        split at h
        next hc =>
          have hs := Option.some.inj h
          subst s
          rcases hc with ⟨rfl, hab⟩
          obtain ⟨hal, hlb, hlm⟩ := ihl a ha
          obtain ⟨hbl, hrb, hrm⟩ := ihr b hb
          refine ⟨hal.trans (hab.le.trans hbl), ?_⟩
          constructor
          · intro i hi
            change i < a.size + b.size at hi
            simp only [get]
            split
            next hil =>
              obtain ⟨hlo, hhi⟩ := hlb i hil
              exact ⟨hlo, hhi.trans (hab.le.trans hbl)⟩
            next hir =>
              have hidx : i - a.size < b.size := by omega
              obtain ⟨hlo, hhi⟩ := hrb _ hidx
              exact ⟨hal.trans (hab.le.trans hlo), hhi⟩
          · intro i j hij hj
            change j < a.size + b.size at hj
            simp only [get]
            by_cases hi : i < a.size
            · rw [ite_eq_left hi]
              by_cases hjl : j < a.size
              · rw [ite_eq_left hjl]
                exact hlm i j hij hjl
              · rw [ite_eq_right hjl]
                exact ((hlb i hi).2.trans_lt hab).trans_le (hrb _ (by omega)).1
            · have hjr : ¬j < a.size := by omega
              rw [ite_eq_right hi, ite_eq_right hjr]
              exact hrm _ _ (by omega) (by omega)
        next hc => simp at h

/-- The entries indexed by a checked summary form a strictly increasing function. -/
theorem strictMono_get {table : NatTable} {s : Summary} (h : table.summary = some s) :
    StrictMono (fun i : Fin s.size ↦ table.get i.val) :=
  fun i j hij ↦ (summary_sound table s h).2.2 i j hij j.isLt

-- The checker rejects both malformed indices and non-increasing data.
example : (branch 2 (leaf 3) (leaf 5)).summary = none := by decide +kernel
example : (branch 1 (leaf 3) (leaf 3)).summary = none := by decide +kernel
example : (branch 1 (leaf 5) (leaf 3)).summary = none := by decide +kernel
example : (branch 1 (leaf 3) (branch 1 (leaf 5) (leaf 8))).summary =
    some ⟨3, 3, 8⟩ := by decide +kernel

end NatTable
end TopologyByExample.Slices
