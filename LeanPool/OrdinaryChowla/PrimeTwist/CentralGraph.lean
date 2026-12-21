/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.ChartCoordinates

/-!
# From central comparisons to corrected exponential charts

A constant integral right horizontal factor and a constant real central
factor suffice. Only finitely many bounded-error comparisons are needed.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {α ι : Type*} [Fintype α] {J N A : ℕ} {B : Bracket α} {W : α → ℝ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ}
  {D K R h Y Q : ℝ}

/-- Comparison with a constant right factor and a bounded left factor
at common parameter t. -/
def CentralComparison (B : Bracket α) (N : ℕ)
    (vx vy : ℕ → α → ℝ) (zx zy : ℕ → ℝ) (p q : ℕ) (c : α → ℝ) (b K t : ℝ) : Prop :=
  ∃ (e : α → ℝ) (g : ℝ), (∀ r, |e r| ≤ K) ∧ |g| ≤ K ∧
    vectorEval N vx (q * t) = e + vectorEval N vy (p * t) + c ∧
    coeffEval N zx (q * t) - coeffEval N zy (p * t) = b + g +
      B.apply e (vectorEval N vy (p * t)) + B.apply (e + vectorEval N vy (p * t)) c

/-- Local chart bounds and central comparison data on the edges of the induced graph. -/
structure CentralGraph (B : Bracket α) (W : α → ℝ) (N A : ℕ) (K h Y : ℝ)
    (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ) (E : Edges ι) (V : Finset ι) : Prop where
  height : ∀ i ∈ V, ChartHeight B W N A h (X i) Y (v i) (z i)
  horizontal : ∀ i ∈ V, ∀ u : ℝ, |u| ≤ ((A + 3 : ℕ) : ℝ) →
    ∀ r, |chartResidual W u (vectorEval N (v i) (chartPoint h (X i) Y u)) r| ≤ K
  edge : ∀ i ∈ V, ∀ j ∈ V, ∀ ⦃p q⦄, (p, q) ∈ E i j →
    ∃ (c : α → ℤ) (b : ℝ),
      (∀ r, |(c r : ℝ) - delta Y X i j p q * W r| ≤ K) ∧
      ∀ t ∈ range (A + 2 + 1),
        CentralComparison B N (v i) (v j) (z i) (z j) p q (fun r => c r) b K
          (chartPoint h (X i) Y t / q)

theorem CentralGraph.expGraph (g : CentralGraph B W N A K h Y X v z E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hB : B.Bounded D) (hK : 0 ≤ K) :
    ExpGraph N A W (B.row W) K (driftError (Fintype.card α) D K) Y X
      (fun i => chartValue B W N (v i) (z i) h (X i) Y) E V := by
  refine ⟨fun i hi => (g.height i hi).chart, ?_⟩
  intro i hi j hj p q hpq
  obtain ⟨c, b, hc, he⟩ := g.edge i hi j hj hpq
  let C := fun r => (c r : ℝ)
  let Δ := delta Y X i j p q
  refine ⟨chartResidual W Δ C, b - Δ * B.apply W (chartResidual W Δ C),
    ⟨hc, fun r => ⟨c r, ?_⟩⟩, ?_⟩
  · change (c r : ℝ) - Δ * W r + W r * Δ = c r
    ring
  intro t ht
  obtain ⟨hp', hq'⟩ := hp.labels hpq
  have hp₀ := (hp.primes p hp').pos
  have hq₀ := (hp.primes q hq').pos
  have hs : chartPoint h (X j) Y ((t : ℝ) - Δ) =
      p * (chartPoint h (X i) Y t / q) :=
    chartPoint_shift h hp.ypos hp₀ hq₀ (hp.xpos i) (hp.xpos j)
  obtain ⟨e, a, he', ha, hxy, hz⟩ := he t ht
  rw [chartPoint_right _ _ _ _ hq₀, ← hs] at hxy hz
  have ht' : (t : ℝ) + 1 ≤ ((A + 3 : ℕ) : ℝ) := by exact_mod_cast mem_range.mp ht
  have ht'' : |(t : ℝ) - Δ| ≤ ((A + 3 : ℕ) : ℝ) :=
    (abs_sub _ _).trans (by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      unfold Δ
      linarith [delta_small hp hpq])
  exact corrected_bound hB hK hxy hz he' ha (g.horizontal j hj _ ht'') hc

end Chowla.PrimeTwist.Spectrum
