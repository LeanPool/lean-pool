/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NcA

/-! # Disjoint realizations

`notes-review/AL-blueprint-B.md`, 3 (R1), (R2). `Real`: what the analytic half delivers, a finite
family of disjoint rectangles in the plane of the polynomial whose leaves have the given classes.
Hops and classes around petals are included. The rectangles are images under a marking, so they
are continuous and open, not holomorphic.
-/

@[expose] public section

open Set Filter Topology Complex MeasureTheory

namespace MLC.Nc
open MLC.Surf

noncomputable section

/-- A realization of the curve classes by disjoint rectangles whose leaves have the given words. -/
structure Real {p q : ℕ} [NeZero p] [NeZero q] (r : ℝ → ℝ → ℂ) (K : Pt p q → Set ℂ)
    (a : ZMod p → ℂ) (θ : Pt p q → ℝ) (ι : Type) (W : ι → ℝ) (Q : ι → ℂ → ℂ)
    (σ : ι → Cl p q) : Prop where
  pos : ∀ i, 0 < W i
  cont : ∀ i, ContinuousOn (Q i) (Bx (W i))
  opn : ∀ i, ∀ O ⊆ Bx (W i), IsOpen O → IsOpen (Q i '' O)
  inj : ∀ i, InjOn (Q i) (Bx (W i))
  off : ∀ i, ∀ z ∈ Bx (W i), ∀ k, Q i z ∉ K k
  disj : ∀ i j, i ≠ j → Disjoint (Q i '' Bx (W i)) (Q j '' Bx (W j))
  /--
  almost every leaf is a curve of the class, and its end points avoid a given countable set
  -/
  leaf :
    ∀ i,
      ∀ A : Set ℂ,
        A.Countable →
          ∀ᵐ x : ℝ,
            x ∈ Ioo 0 (W i) →
              ∃ γ,
                InC r K a θ γ (σ i) ∧
                  γ 0 ∉ A ∧ γ 1 ∉ A ∧ ∀ y ∈ Ioo (0 : ℝ) 1, γ y = Q i (x + y * I)
end
end MLC.Nc
