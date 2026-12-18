/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.CentralGraph

/-!
# Terminal obstruction after the central lift

The size of the obstruction is explicit, as are the graph density,
height and inverse-polynomial loss required for this step.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift ErdosGRH

variable {α ι : Type*} [Fintype α] {J N A : ℕ} {B : Bracket α} {W : α → ℝ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ}
  {D K R h Y Q : ℝ}

/-- The size of a central comparison error after correction and truncation. -/
def centralLoss (r N A : ℕ) (D K : ℝ) :=
  driftError r D K + 2 * chartApproxError N A

/-- Margin large enough for the central comparison and both sides of the chart. -/
def centralMargin (r N A : ℕ) (D K R : ℝ) :=
  max (chartMargin A R (centralLoss r N A D K)) (2 * R + 1)

theorem CentralGraph.obstruction (g : CentralGraph B W N A K h Y X v z E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hB : B.Bounded D)
    (hN : (N : ℝ) * ((A + 3 : ℕ) : ℝ) ≤ Y) (hK : 1 ≤ K)
    (hs : HorizontalGap W R → StripBudget W Y Q K R J)
    (hd : ((A : ℝ) + 1) * 12 * stripCost Q J * Y < edgeMass Q E V) :
    HorizontalObstruction W (max (2 * D) (2 * R + 2))
      (centralMargin (Fintype.card α) N A D K R) := by
  have hK' := zero_lt_one.trans_le hK
  have hD := hB.nonneg
  exact (g.expGraph hp hB hK'.le).obstruction hp hN hs
    (by unfold driftError; positivity) (hB.column W) hd

/-- Uniform terminal geometry for bounded degree and polynomial height,
including the actual sharp prime interval and its logarithmic cutoff. -/
theorem eventually_central_obstruction (hGRH : GRH.DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q K R : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y → 1 ≤ K → R ≤ Y →
    ∀ {α ι : Type*} [Fintype α] (B : Bracket α) (W : α → ℝ) (J N A : ℕ) (D h : ℝ)
      (E : Edges ι) (V : Finset ι) (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ),
      (Fintype.card α : ℝ) ≤ Y → (N : ℝ) * ((A + 3 : ℕ) : ℝ) ≤ Y → 0 < J →
      (cellCount (Fintype.card α) K : ℝ) ^ Fintype.card α * J ≤ R →
      (∀ t, |W t| ≤ Y ^ C) → B.Bounded D →
      Positions E X (dyadicPrimes Q) Y Q → CentralGraph B W N A K h Y X v z E V →
      ((A : ℝ) + 1) * 12 * stripCost Q J * Y < edgeMass Q E V →
      HorizontalObstruction W (max (2 * D) (2 * R + 2))
        (centralMargin (Fintype.card α) N A D K R) := by
  filter_upwards [eventually_stripBudget hGRH C hC] with Y hs
  intro Q K R hQ₁ hQ₂ hK hRY α ι _ B W J N A D h E V X v z hα hN hJ hR hW hB hp g hd
  exact g.obstruction hp hB hN hK (fun hg => hs Q K R hQ₁ hQ₂ hK hRY W J hα hJ hR hg hW) hd

end Chowla.PrimeTwist.Spectrum
