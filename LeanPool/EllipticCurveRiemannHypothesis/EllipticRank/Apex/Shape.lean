/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open scoped Classical in
/-- Shape of a matrix product YX: m rows, ℓ inner indices, n lanes (output columns). -/
structure Chunk where
  l : ℕ
  m : ℕ
  n : ℕ

namespace Chunk
variable (c : Chunk)

open scoped Classical in
abbrev Col := Fin c.l
open scoped Classical in
abbrev Row := Fin c.m
open scoped Classical in
abbrev Lane := Fin c.n

open scoped Classical in
/-- Input slots of a chunk. -/
abbrev Slot := (c.Col × c.Lane) ⊕ (c.Row × c.Col)

open scoped Classical in
/-- Output entries. -/
abbrev Entry := c.Row × c.Lane

open scoped Classical in
def x (i : c.Col) (j : c.Lane) : c.Slot := .inl (i,j)
open scoped Classical in
def y (k : c.Row) (i : c.Col) : c.Slot := .inr (k,i)

variable {c}

open scoped Classical in
/-- Geometric rates `R` (typically lower bounds on window masses)
eligible for a target payoff. -/
structure Wet (R : c.Slot → ℝ) (q : ℝ) : Prop where
  q_pos : 0 < q
  q_le : q ≤ 1/100
  rate : ∀ r, 0 < R r
  service : 0 < c.n →
    (c.l = 1 ∧ c.m = 1 ∧
      ∀ i k, (∑ j, R (c.x i j)) ≤ 4*q*R (c.y k i)) ∨
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      (∀ i j, R (c.x i j) = a) ∧ (∀ k i, R (c.y k i) = b) ∧
      c.n ≤ q^2 * (c.l:ℝ) ∧ c.l*(a+b) ≤ c.m*b)

open scoped Classical in
/-- Target rate per unit output threshold: nearly the whole input rate counting X. -/
def payoff (R : c.Slot → ℝ) (q : ℝ) :=
  (1-20*q) * ∑ i, ∑ j, R (c.x i j)

end Chunk

open scoped Classical in
/-- Decomposition into chunks. -/
structure Fleet where
  I : Type
  [finite : Fintype I]
  c : I → Chunk

open scoped Classical in
attribute [instance] Fleet.finite

namespace Fleet
variable (F : Fleet)
open scoped Classical in
abbrev Slot := (i : F.I) × (F.c i).Slot
open scoped Classical in
abbrev Entry := (i : F.I) × (F.c i).Entry

open scoped Classical in
def x (k : F.I) (i : (F.c k).Col) (j : (F.c k).Lane) : F.Slot :=
  ⟨k,(F.c k).x i j⟩

open scoped Classical in
def y (k : F.I) (r : (F.c k).Row) (i : (F.c k).Col) : F.Slot :=
  ⟨k,(F.c k).y r i⟩

open scoped Classical in
def Wet (R : F.Slot → ℝ) (q : ℝ) :=
  ∀ k, (F.c k).Wet (fun s => R ⟨k,s⟩) q

open scoped Classical in
/-- Credit formula: input rate contribution scaled by output threshold, chunkwise. -/
def payoff (R : F.Slot → ℝ) (q : ℝ) (height : F.I → ℝ) :=
  ∑ k, height k * (F.c k).payoff (fun s => R ⟨k,s⟩) q

end Fleet
end OAI.NumberTheory.EllipticRank.Apex
