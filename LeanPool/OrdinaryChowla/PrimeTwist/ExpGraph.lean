/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.ChartObstruction
public import LeanPool.OrdinaryChowla.PrimeTwist.ExpChart

/-!
# Horizontal obstruction for exponential charts

The displacement is precisely the logarithm of the ratio of
the labelled positions. The approximation step uses the A+3 samples
required to descend in the polynomial degree.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift ErdosGRH

variable {α ι : Type*} [Fintype α] {J N A : ℕ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {Z : ι → ℝ → ℝ}
  {W L : α → ℝ} {D K F R Y Q : ℝ}

/-- Exponential charts together with their prescribed affine edge drifts.
Only the A+3 consecutive integer samples 0 through A+2 are used. -/
structure ExpGraph (N A : ℕ) (W L : α → ℝ) (K F Y : ℝ) (X : ι → ℝ)
    (Z : ι → ℝ → ℝ) (E : Edges ι) (V : Finset ι) : Prop where
  chart : ∀ i ∈ V, ExpChart N A Y (Z i)
  edge : ∀ i ∈ V, ∀ j ∈ V, ∀ ⦃p q⦄, (p, q) ∈ E i j →
    ∃ (v : α → ℝ) (b : ℝ), EdgeLift W K (delta Y X i j p q) v ∧
      ∀ t ∈ range (A + 2 + 1), |Z i t - Z j ((t : ℝ) - delta Y X i j p q) - b -
        (∑ r, L r * v r) * t| ≤ F

theorem ExpGraph.approximate (h : ExpGraph N A W L K F Y X Z E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hN : (N : ℝ) * ((A + 3 : ℕ) : ℝ) ≤ Y) :
    ∃ P : ι → Polynomial ℝ, ChartGraph (A + 2) W L K (F + 2 * chartApproxError N A) Y X P E V := by
  classical
  have hv : ∀ i, ∃ p : Polynomial ℝ, p.natDegree ≤ A + 2 ∧
      ∀ u, i ∈ V → |u| ≤ ((A + 3 : ℕ) : ℝ) → |Z i u - p.eval u| ≤ chartApproxError N A := by
    intro i
    by_cases hi : i ∈ V
    · obtain ⟨p, hdeg, hu⟩ := (h.chart i hi).approximate hp.hY hN
      exact ⟨p, hdeg, fun u _ => hu u⟩
    · exact ⟨0, by simp, fun u h => (hi h).elim⟩
  choose P hdeg hu using hv
  refine ⟨P, fun i _ => hdeg i, ?_⟩
  intro i hi j hj p q hpq
  obtain ⟨v, b, hv, he⟩ := h.edge i hi j hj hpq
  refine ⟨v, b, hv, ?_⟩
  intro t ht
  have ht' : (t : ℝ) + 1 ≤ ((A + 3 : ℕ) : ℝ) := by
    exact_mod_cast (mem_range.mp ht)
  have h₁ : |(t : ℝ)| ≤ ((A + 3 : ℕ) : ℝ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    linarith
  have h₂ : |(t : ℝ) - delta Y X i j p q| ≤ ((A + 3 : ℕ) : ℝ) :=
    (abs_sub _ _).trans (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; linarith [delta_small hp hpq])
  have hx := hu i _ hi h₁
  have hy := hu j _ hj h₂
  have hh := he t ht
  rw [abs_le] at hx hy hh ⊢
  constructor <;> linarith

theorem ExpGraph.obstruction (h : ExpGraph N A W L K F Y X Z E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hN : (N : ℝ) * ((A + 3 : ℕ) : ℝ) ≤ Y)
    (hs : HorizontalGap W R → StripBudget W Y Q K R J)
    (hF : 0 < F) (hc : HasColumn W L D)
    (hd : ((A : ℝ) + 1) * 12 * stripCost Q J * Y < edgeMass Q E V) :
    HorizontalObstruction W (max D (2 * R + 2))
      (max (chartMargin A R (F + 2 * chartApproxError N A)) (2 * R + 1)) := by
  obtain ⟨P, hg⟩ := h.approximate hp hN
  have hf := chartApproxError_nonneg N A
  exact hg.obstruction hp hs (by positivity) hc hd

end Chowla.PrimeTwist.Spectrum
