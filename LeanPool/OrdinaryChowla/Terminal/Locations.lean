/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Terminal.Reduction
public import LeanPool.OrdinaryChowla.MarkedGraph.Selection
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Selection of many disjoint intervals with large correlation -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped ComplexConjugate BigOperators
namespace Chowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph

/-- Data held fixed through the descent in dimension. -/
structure Scene where
  /-- Real ambient scale of the terminal estimate. -/
  x : ℝ
  /-- Reference scale of the inner primes. -/
  P : ℕ
  /-- Scale of the outer primes. -/
  Q : ℕ
  /-- Length of each block in the terminal estimate. -/
  h : ℕ
  /-- Set of inner marking primes. -/
  S : Finset ℕ
  /-- Order of the inner divisibility count. -/
  j : ℕ

namespace Scene

variable (D : Scene)

/-- Integral starting scale obtained by rounding up. -/
def X := ⌈D.x⌉₊
/-- Dyadic band of outer primes. -/
def U := primes D.Q
/-- Height of the associated marked graph. -/
def Y := MarkedGraph.height D.X D.h
/-- Absolute marked score of a word on the block starting at `u`. -/
def sizeAt (u : ℕ) (f : Word) := ‖score D.S D.U D.j D.h u f‖
/-- Marked mass of the block starting at `u`. -/
def massAt (u : ℕ) := blockMass D.S D.U D.j D.h u

/-- The scene satisfies the prescribed terminal window bounds. -/
def Window (a b B C : ℝ) : Prop :=
  TerminalWindow D.x D.P D.Q D.h D.S a b B C

/-- Bound on the sum of deviations of marked block masses from the block length. -/
def MassError (ε : ℝ) : Prop :=
  (∑ u ∈ Ico D.X (2 * D.X), |D.massAt u - D.h|) ≤ ε * D.X * D.h / 8

/-- A large individual block. Both thresholds are explicit. -/
structure Large (T : ℝ) (u : ℕ) (f : Word) : Prop where
  support : MarkedGraph.Supported u D.h f
  bounded : UnitTest f
  mass : D.massAt u ≤ 2 * D.h
  corr : (D.h : ℝ) ≤ T * D.sizeAt u f

/-- The same test model works on all retained blocks. The polynomial
and observable parameters may depend on the block. -/
structure Many (T : ℝ) (M : ℕ → Word → Prop) : Prop where
  one : 1 ≤ T
  data : ∃ V : Finset ℕ, Blocks D.X D.h (fun x : V => x.val) ∧
    D.Y ≤ T * V.card ∧ ∀ u ∈ V, ∃ f, M u f ∧ D.Large T u f

variable {D : Scene} {M M' : ℕ → Word → Prop} {T T' : ℝ} {V : Finset ℕ}
  {f : Word} {u : ℕ} {A : Family}

theorem size_nonneg (D : Scene) (u : ℕ) (f : Word) : 0 ≤ D.sizeAt u f := norm_nonneg _

theorem Large.mono (h : D.Large T u f) (ht : T ≤ T') : D.Large T' u f :=
  {h with corr := h.corr.trans (mul_le_mul_of_nonneg_right ht (size_nonneg ..))}

theorem Many.transfer (h : D.Many T M) (ht : T ≤ T')
    (hf : ∀ u f, D.Large T u f → M u f → ∃ g, M' u g ∧ D.Large T' u g) :
    D.Many T' M' := by
  obtain ⟨V, hV, hd, hg⟩ := h.data
  refine ⟨h.one.trans ht, V, hV, hd.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)),
    fun u hu => ?_⟩
  obtain ⟨f, hm, hl⟩ := hg u hu
  exact hf u f hl hm

theorem many_of_large (hh : 0 < D.h) (hr : 1 ≤ R D.x)
    (he : D.MassError (1 / (R D.x) ^ 2))
    (hf : ¬ LocalSum A D.S D.U D.j D.h D.X (1 / (R D.x) ^ 2)) :
    D.Many (4 * (R D.x) ^ 2) (Test A D.h) := by
  unfold LocalSum at hf
  push Not at hf
  obtain ⟨f, hf, hb⟩ := hf
  have hr' : 0 < R D.x := by linarith
  obtain ⟨V, hV, hd, hv, hg⟩ := select_blocks hh (by positivity)
    (fun u hu => (hf u hu).unit) hb.le he
  refine ⟨by nlinarith, V, hv, ?_, fun u hu => ?_⟩
  · change (1 / (R D.x) ^ 2 / 4) * D.Y ≤ (V.card : ℝ) at hd
    field_simp at hd
    linarith
  · obtain ⟨h₁, h₂⟩ := hg u hu
    refine ⟨f u, hf u (hV hu), (hf u (hV hu)).support, (hf u (hV hu)).unit, h₂, ?_⟩
    change 1 / (R D.x) ^ 2 / 4 * D.h ≤ D.sizeAt u (f u) at h₁
    field_simp at h₁
    linarith

end Scene

end Chowla.Terminal
