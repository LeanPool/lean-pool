/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.RawGraph
public import LeanPool.OrdinaryChowla.PrimeTwist.LiftedGraph

/-!
# From original polynomial comparisons to the clearance hypotheses

No coefficient estimates for the central terms are assumed. They follow
from the window interpolation and the bounded horizontal residuals.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {α ι : Type*} [Fintype α] {N M A : ℕ} {B : Bracket α} {W : α → ℝ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ}
  {τ : ι → ℕ → ℤ} {D K h Y Q R : ℝ}

/-- Error bound after extending the polynomial estimate to the larger window. -/
def enlargedError (N A : ℕ) (K : ℝ) :=
  max (3 * K) (windowCost N * K * (((N : ℝ) + 1) * (4 * ((A + 2 : ℕ) : ℝ))) ^ N)

/-- Bound in physical coordinates obtained by continuing the chart estimate. -/
def physicalError (r N : ℕ) (D K R Y : ℝ) :=
  remoteCost N ((N : ℝ) + 2 * Y ^ 2) (windowError r D K R)

theorem enlargedError_ge (N A : ℕ) (hK : 0 ≤ K) : K ≤ enlargedError N A K :=
  le_trans (by linarith : K ≤ 3 * K) (le_max_left _ _)

theorem physicalError_nonneg (r N : ℕ) (hD : 0 ≤ D) (hK : 0 ≤ K) (R Y : ℝ) :
    0 ≤ physicalError r N D K R Y := by
  have hw := windowCost_pos N
  unfold physicalError remoteCost windowError
  positivity

theorem RawGraph.lifted (g : RawGraph B W N A M K h Y Q X v z τ E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hh : Q ≤ h) (hh' : h ≤ Y)
    (hY : 12 ≤ Y) (hK : 0 ≤ K) (hR : 0 ≤ R) (hA : 1 ≤ A)
    (hAY : ((A + 2 : ℕ) : ℝ) ≤ Y) (hB : B.Bounded D) (hW : ∀ t, |W t| ≤ R) :
    LiftedGraph B W N A M (enlargedError N A K)
      (physicalError (Fintype.card α) N D K R Y) h Y X v z τ E V := by
  have hQ := hp.qpos
  have hh₀ := hQ.trans_le hh
  have hrad : 1 ≤ h / Q := (one_le_div hQ).mpr hh
  have hd := hB.nonneg
  refine ⟨fun i hi u hu r =>
    (g.horizontal i hi u hu r).trans (enlargedError_ge _ _ hK), ?_⟩
  intro i j p q hpq
  obtain ⟨hi, hj⟩ := g.support hpq
  obtain ⟨c, P, ⟨e⟩, hdiv⟩ := g.edge hpq
  have hc := horizontal_edge hp hh₀ hpq e (g.horizontal i hi) (g.horizontal j hj)
  have hq := (hp.labels hpq).2
  refine ⟨c, P, ?_, fun r => (hc r).trans (le_max_left _ _), ?_⟩
  · intro s hs hsN
    refine ⟨hdiv s hs hsN, ?_⟩
    refine centralDiff_bound (H := windowError (Fintype.card α) D K R)
      (by unfold windowError; positivity) hrad
      (c := h * X i / q) (fun t ht =>
        central_window hp hh₀ hY hK hR hA hB hW hpq e (g.horizontal j hj) hc ht)
      (add_le_add le_rfl (edge_center_le hp hh₀ hh' hq i)) ?_ hsN
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  · intro t ht
    have ht' : |(t : ℝ)| ≤ ((A + 2 : ℕ) : ℝ) := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast Nat.le_of_lt_succ (mem_range.mp ht)
    exact e.enlarge hK (by positivity) (chartPoint_div_window hp hh₀ hq i ht' hAY)
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) A]) (le_max_right _ _)

end Chowla.PrimeTwist.Spectrum
