/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.ChartBound

/-!
# A finite horizontal obstruction from polynomial charts

The alternative is explicit. Either one of the tested horizontal
integer forms is already small, or the upper bound for the central
drift makes a nonzero column of that drift small.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift ErdosGRH

variable {α ι : Type*} [Fintype α] {J n : ℕ} {V : Finset ι} {E : Edges ι}
  {X : ι → ℝ} {P : ι → Polynomial ℝ} {W L : α → ℝ} {D K F R Y Q : ℝ}

/-- One nonzero integer column suffices. -/
def HasColumn (W L : α → ℝ) (D : ℝ) : Prop :=
  ∃ (t : α) (m : α → ℤ), m ≠ 0 ∧ (∀ i, |(m i : ℝ)| ≤ D) ∧
    L t = ∑ i, (m i : ℝ) * W i

/-- A bounded nonzero integer linear form takes a small value on the horizontal vector. -/
def HorizontalObstruction (W : α → ℝ) (D A : ℝ) : Prop :=
  ∃ m : α → ℤ, m ≠ 0 ∧ (∀ i, |(m i : ℝ)| ≤ D) ∧ |∑ i, (m i : ℝ) * W i| < A

theorem ChartGraph.obstruction (h : ChartGraph (n + 2) W L K F Y X P E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q)
    (hs : HorizontalGap W R → StripBudget W Y Q K R J)
    (hF : 0 < F) (hc : HasColumn W L D)
    (hd : ((n : ℝ) + 1) * 12 * stripCost Q J * Y < edgeMass Q E V) :
    HorizontalObstruction W (max D (2 * R + 2)) (max (chartMargin n R F) (2 * R + 1)) := by
  classical
  by_cases hg : HorizontalGap W R
  · obtain ⟨t, m, hm, hb, he⟩ := hc
    refine ⟨m, hm, fun i => (hb i).trans (le_max_left _ _), ?_⟩
    rw [← he]
    exact (h.small_drift hp (hs hg) hF hd t).trans_le (le_max_left _ _)
  · unfold HorizontalGap at hg
    push Not at hg
    obtain ⟨m, hm, hb, he⟩ := hg
    exact ⟨m, hm, fun i => (hb i).trans (le_max_right _ _), he.trans_le (le_max_right _ _)⟩

/-- Polynomial-chart form of the horizontal obstruction, uniformly over
all choices of the graph, lifts, charts and integer row. -/
theorem eventually_chart_obstruction (hGRH : GRH.DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q K R : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y → 1 ≤ K → R ≤ Y →
    ∀ {α ι : Type*} [Fintype α] (W L : α → ℝ) (J n : ℕ) (D F : ℝ)
      (E : Edges ι) (V : Finset ι) (X : ι → ℝ) (P : ι → Polynomial ℝ),
      (Fintype.card α : ℝ) ≤ Y → 0 < J →
      (cellCount (Fintype.card α) K : ℝ) ^ Fintype.card α * J ≤ R →
      (∀ t, |W t| ≤ Y ^ C) → 0 < F → HasColumn W L D →
      Positions E X (dyadicPrimes Q) Y Q → ChartGraph (n + 2) W L K F Y X P E V →
      ((n : ℝ) + 1) * 12 * stripCost Q J * Y < edgeMass Q E V →
      HorizontalObstruction W (max D (2 * R + 2)) (max (chartMargin n R F) (2 * R + 1)) := by
  filter_upwards [eventually_stripBudget hGRH C hC] with Y hs
  intro Q K R hQ₁ hQ₂ hK hRY α ι _ W L J n D F E V X P hα hJ hR hW hF hc hp h hd
  exact h.obstruction hp (fun hg => hs Q K R hQ₁ hQ₂ hK hRY W J hα hJ hR hg hW) hF hc hd

end Chowla.PrimeTwist.Spectrum
