/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.StripEdges

/-!
# A uniform budget for the strip tests

A single choice works simultaneously for all subgraphs and real
coefficients. Height and polynomial frequency conditions occur explicitly.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift ErdosGRH

variable {α ι : Type*} [Fintype α] {J : ℕ} {X b c : ι → ℝ}
  {S T : Finset ι} {E : Edges ι} {W ℓ : α → ℝ} {a R K Y Q τ C : ℝ}

/-- Number of cells used to discretize a coordinate of the strip. -/
def cellCount (r : ℕ) (K : ℝ) : ℕ := ⌈32 * ((r : ℝ) + 1) * K⌉₊

/-- A single budget is sufficient for every coefficient and every bin. -/
structure StripBudget (W : α → ℝ) (Y Q K R : ℝ) (J : ℕ) : Prop where
  unit : 1 ≤ K
  count : 0 < J
  height : (cellCount (Fintype.card α) K : ℝ) ^ Fintype.card α * J ≤ R
  gap : HorizontalGap W R
  frequency : ∃ Z H : ℝ, PrimeQuality Y Q Z ∧ (∀ t, |W t| ≤ H) ∧
    Y + 16 * Y * (R + Fintype.card α * ((R + 1) * H)) ≤ Z

theorem StripBudget.R_nonneg (h : StripBudget W Y Q K R J) : 0 ≤ R :=
  le_trans (by positivity) h.height

theorem StripBudget.charge (h : StripBudget W Y Q K R J)
    (hpos : Positions E X (dyadicPrimes Q) Y Q)
    (hτ : R * τ ≤ 1 / 32) (hn : StripNormal a ℓ)
    (he : ∀ i ∈ S, ∀ j ∈ T, ∀ ⦃p q⦄, (p, q) ∈ E i j →
      InStrip a ℓ W K τ (b i - c j) (delta Y X i j p q)) :
    ((∑ i ∈ S, ∑ j ∈ T, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      stripCost Q J * ((S.card : ℝ) + T.card) := by
  obtain ⟨Z, H, hz, hw, hw'⟩ := h.frequency
  exact PrimeQuality.strip_charge hz hpos h.unit (Nat.le_ceil _) h.count h.height hτ hn h.gap
    hw hw' he

theorem eventually_stripBudget (hGRH : GRH.DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q K R : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y → 1 ≤ K → R ≤ Y →
    ∀ {α : Type*} [Fintype α] (W : α → ℝ) (J : ℕ), (Fintype.card α : ℝ) ≤ Y → 0 < J →
      (cellCount (Fintype.card α) K : ℝ) ^ Fintype.card α * J ≤ R →
      HorizontalGap W R → (∀ t, |W t| ≤ Y ^ C) → StripBudget W Y Q K R J := by
  filter_upwards [eventually_ge_atTop 64,
    eventually_primeQuality hGRH (C + 4) (by linarith)] with Y hY hp
  intro Q K R hQ₁ hQ₂ hK hRY α _ W J hα hJ hR hg hW
  exact ⟨hK, hJ, hR, hg, Y ^ (C + 4), Y ^ C, hp Q hQ₁ hQ₂, hW,
    strip_frequency_window _ hY hα (le_trans (by positivity) hR) hRY hC⟩

end Chowla.PrimeTwist.Spectrum
