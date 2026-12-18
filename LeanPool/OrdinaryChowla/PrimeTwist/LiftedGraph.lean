/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.ClearEval
public import LeanPool.OrdinaryChowla.PrimeTwist.CentralObstruction

/-!
# Terminal geometry from lifted central comparisons

The integer coefficient adjustment appears only in divisibility.
The graph and every prescribed comparison survive clearance with exactly
the same horizontal and left factors.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {α ι : Type*} [Fintype α] [DecidableEq ι]
  {J N A M l : ℕ} {B : Bracket α} {W : α → ℝ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ}
  {τ : ι → ℕ → ℤ} {D K R h U H Y Q : ℝ}

/-- The output conditions at the last central lift. The original
polynomials and prescribed integer right factors are unchanged.
Only positive right coefficients enter the precision assumptions. -/
structure LiftedGraph (B : Bracket α) (W : α → ℝ) (N A M : ℕ) (K H h Y : ℝ)
    (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ) (τ : ι → ℕ → ℤ)
    (E : Edges ι) (V : Finset ι) : Prop where
  horizontal : ∀ i ∈ V, ∀ u : ℝ, |u| ≤ ((A + 3 : ℕ) : ℝ) →
    ∀ r, |chartResidual W u (vectorEval N (v i) (chartPoint h (X i) Y u)) r| ≤ K
  edge : ∀ ⦃i j p q⦄, (p, q) ∈ E i j →
    ∃ (c : α → ℤ) (D : ℕ → ℤ), LiftedFactor N M H z τ i j p q D ∧
      (∀ r, |(c r : ℝ) - delta Y X i j p q * W r| ≤ K) ∧
      ∀ t ∈ range (A + 2 + 1),
        let s := chartPoint h (X i) Y t / q
        CentralComparison B N (v i) (v j) (z i) (z j) p q (fun r => c r) (rightEval N D s) K s

/-- The height of each nonconstant term absorbs the residue correction. -/
def ClearanceHeight (B : Bracket α) (W : α → ℝ) (N A l : ℕ) (h Y U H : ℝ)
    (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (V : Finset ι) : Prop :=
  ∀ i ∈ V, ∀ j ∈ range (N + 1), j ≠ 0 →
    residueBound l U H * |(h * X i) ^ j| ≤ Y ^ A ∧
      |B.apply W (v i j) * (h * X i) ^ j| ≤ Y ^ A

theorem LiftedGraph.clear (g : LiftedGraph B W N A M K H h Y X v z τ E V)
    (hb : LoopBudget E (dyadicPrimes Q) V N M l U H)
    (hheight : ClearanceHeight B W N A l h Y U H X v V) :
    ∃ β, CentralGraph B W N A K h Y X v β E V := by
  have he : ∀ ⦃x y p q⦄, (p, q) ∈ E x y →
      ∃ D : ℕ → ℤ, LiftedFactor N M H z τ x y p q D := by
    intro x y p q hpq
    obtain ⟨_, D, hD, _⟩ := g.edge hpq
    exact ⟨D, hD⟩
  obtain ⟨β, hβ⟩ := hb.clear he
  refine ⟨β, ?_, g.horizontal, ?_⟩
  · intro i hi j hj hj₀
    obtain ⟨hb', hv⟩ := hheight i hi j hj hj₀
    refine ⟨?_, hv⟩
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right
      (hβ.bound i hi j (Nat.pos_of_ne_zero hj₀) (Nat.le_of_lt_succ (mem_range.mp hj)))
      (abs_nonneg _)).trans hb'
  · intro i hi j hj p q hpq
    obtain ⟨c, D, hD, hc, hcomp⟩ := g.edge hpq
    refine ⟨c, (D 0 : ℝ), hc, ?_⟩
    intro t ht
    obtain ⟨e, a, he, ha, hv, hz⟩ := hcomp t ht
    refine ⟨e, a, he, ha, hv, ?_⟩
    rw [hβ.eval hi hj hpq hD, hz]
    ring

theorem LiftedGraph.obstruction (g : LiftedGraph B W N A M K H h Y X v z τ E V)
    (hb : LoopBudget E (dyadicPrimes Q) V N M l U H)
    (hheight : ClearanceHeight B W N A l h Y U H X v V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hB : B.Bounded D)
    (hN : (N : ℝ) * ((A + 3 : ℕ) : ℝ) ≤ Y) (hK : 1 ≤ K)
    (hs : HorizontalGap W R → StripBudget W Y Q K R J)
    (hd : ((A : ℝ) + 1) * 12 * stripCost Q J * Y < edgeMass Q E V) :
    HorizontalObstruction W (max (2 * D) (2 * R + 2))
      (centralMargin (Fintype.card α) N A D K R) := by
  obtain ⟨β, hg⟩ := g.clear hb hheight
  exact hg.obstruction hp hB hN hK hs hd

end Chowla.PrimeTwist.Spectrum
