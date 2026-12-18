/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.MarkedGraph.Edges
public import LeanPool.OrdinaryChowla.MarkedGraph.Selection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The dense symmetric graph of tests -/

@[expose] public section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

open Chowla.Lift

/-- Each edge labelled (p,q) at (i,l) correlates the q-dilate of i
against the p-dilate of l, on their common support. -/
structure Graph {ι : Type*} [Fintype ι] (E : Edges ι) (z : ι → ℕ)
    (f : ι → ℕ → ℂ) (U : Finset ℕ) (X h : ℕ) (Q δ : ℝ) : Prop where
  positions : Positions E (fun i => position h (z i)) U (height X h) Q
  balanced : Balanced E
  dense : δ * height X h * (U.card : ℝ) ^ 2 ≤ countEdges E univ univ
  off : ∀ ⦃i l p q⦄, (p, q) ∈ E i l → i ≠ l ∧ p ≠ q
  large : ∀ ⦃i l p q⦄, (p, q) ∈ E i l →
    δ * width h Q ≤ ‖overlap (length X Q) (f i) (f l) p q‖

variable {ι : Type*} [Fintype ι] {P U : Finset ℕ} {Q σ δ η κ : ℝ}
  {X h j : ℕ} {z : ι → ℕ} {f : ι → ℕ → ℂ}

theorem graph_of_overlap (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) (hu : ∀ i, UnitTest (f i))
    (hn : 4 ≤ η ^ 2 * U.card)
    (ha : 3 * η ^ 2 * height X h * width h Q * (U.card : ℝ) ^ 2 ≤
      overlapSum (length X Q) U f) :
    Graph (strong (length X Q) U f (η ^ 2 / 4 * width h Q)) z f U X h Q (η ^ 2 / 4) := by
  have hs := b.positions a g hf (length X Q)
  refine ⟨hs.sub strong_sub, strong_balanced, ?_, ?_, ?_⟩
  · have hw : 0 < width h Q := zero_lt_one.trans_le a.wide
    have hy := a.ypos
    have ht := ha.trans (overlapSum_le a b g hf hu
      (show 0 ≤ η ^ 2 / 4 * width h Q by positivity) _)
    apply le_of_mul_le_mul_right _ hw
    have h₁ := mul_le_mul_of_nonneg_right hn
      (show 0 ≤ height X h * width h Q * U.card by positivity)
    linarith only [ht, h₁, show 0 ≤ η ^ 2 * height X h * width h Q * (U.card : ℝ) ^ 2 by positivity]
  · intro i l p q he
    obtain ⟨h₁, h₂, _⟩ := mem_strong.mp he
    exact ⟨(diag_iff hs a.small h₁).not.mpr h₂, h₂⟩
  · exact fun _ _ _ _ he => (mem_strong.mp he).2.2

/-- A significant total over the vertices suffices for extraction.
No compatibility of the chosen phases across vertices is used. -/
theorem extract (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) (hu : ∀ i, UnitTest (f i))
    (hη : 0 < η)
    (hb : η * X ≤ ∑ i, ‖score P U j h (z i) (f i)‖)
    (ha : Discrepancy P U j (length X Q) (step h Q) f κ)
    (hk : 128 * κ ≤ η ^ 2) (hn : 4 ≤ η ^ 2 * U.card) :
    ∃ E, Graph E z f U X h Q (η ^ 2 / 4) := by
  have _ : Nonempty ι := by
    by_contra! h
    have ht := a.xpos
    have h₁ : 0 < η * X := by positivity
    simpa using (not_le_of_gt h₁) (by simpa using hb)
  exact ⟨_, graph_of_overlap a b g hf hu hn (b.overlaps a g hf hη hb ha hk)⟩

/-- Vertex density and a per-vertex lower bound in the sliding
normalization imply an explicit graph density. -/
theorem extract_per_vertex (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) (hu : ∀ i, UnitTest (f i))
    (hδ : 0 < δ) (hσ : 0 < σ) (hv : δ * height X h ≤ Fintype.card ι)
    (hb : ∀ i, σ * h ≤ ‖score P U j h (z i) (f i)‖)
    (ha : Discrepancy P U j (length X Q) (step h Q) f κ)
    (hk : 128 * κ ≤ (δ * σ / 100) ^ 2) (hn : 4 ≤ (δ * σ / 100) ^ 2 * U.card) :
    ∃ E, Graph E z f U X h Q ((δ * σ / 100) ^ 2 / 4) :=
  extract a b g hf hu (by positivity) (score_lower a hδ hσ hv hb) ha hk hn

end Chowla.MarkedGraph
