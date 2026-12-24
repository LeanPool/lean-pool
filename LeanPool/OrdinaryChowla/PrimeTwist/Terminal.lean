/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.GeometryHeight
public import LeanPool.OrdinaryChowla.PrimeTwist.HorizontalForm
public import LeanPool.OrdinaryChowla.PrimeTwist.TestHeight

/-!
# A common small form after the last central lift

The degree, chart height and the polynomial bound for the resulting
integer form are explicit. Only a fixed number of coefficient layers
and finitely many sampled comparisons are used.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift ErdosGRH

variable {α ι : Type*} [Fintype α] [DecidableEq ι]
  {N A M l a : ℕ} {B : Bracket α} {W : α → ℝ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ}
  {τ : ι → ℕ → ℤ} {D K R h U H Y Q ρ : ℝ}

/-- Conditions at one scale, after iteration of the central lift.
The only assumptions depending on the eventual scale are explicit
inequalities on the supplied numbers. -/
structure Terminal (B : Bracket α) (W : α → ℝ) (N a M l : ℕ) (D K U H h Y Q ρ : ℝ)
    (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ) (τ : ι → ℕ → ℤ)
    (E : Edges ι) (V : Finset ι) : Prop where
  positions : Positions E X (dyadicPrimes Q) Y Q
  loops : LoopBudget E (dyadicPrimes Q) V N M l U H
  graph : LiftedGraph B W N (geometryHeight N a) M K H h Y X v z τ E V
  coeff : ∀ i ∈ V, ∀ j ∈ range (N + 1), j ≠ 0 → ∀ t, |v i j t| ≤ Y ^ a
  direction : ∀ t, |W t| ≤ Y ^ a
  bracket : B.Bounded D
  matrix : D ≤ Y ^ a
  length : 0 < h ∧ h ≤ Y
  walks : (l : ℝ) ≤ Y ^ a
  denominators : loopBound l U ≤ Y ^ a
  error : H ≤ Y ^ a
  unit : 1 ≤ K
  density : 0 < ρ
  edges : ρ * Y ≤ edgeMass Q E V
  primes : primeThreshold (geometryHeight N a) Q ≤ ρ
  size : testHeight (Fintype.card α) (geometryHeight N a) K ρ ≤ Y
  dimension : (Fintype.card α : ℝ) ≤ Y
  degree : (N : ℝ) * ((geometryHeight N a + 3 : ℕ) : ℝ) ≤ Y

/-- Height allowance for the final integer form. -/
def formHeight (r N a : ℕ) (D K ρ : ℝ) :=
  max (2 * D) (2 * testHeight r (geometryHeight N a) K ρ + 2)

/-- Margin needed to apply the central obstruction estimate at the chosen height. -/
def formMargin (r N a : ℕ) (D K ρ : ℝ) :=
  centralMargin r N (geometryHeight N a) D K (testHeight r (geometryHeight N a) K ρ)

/-- One small integral form working on every retained vertex, on
the entire physical time interval. -/
def SmallForm (N : ℕ) (h : ℝ) (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (V : Finset ι)
    (M C : ℝ) : Prop :=
  ∃ m : α → ℤ, m ≠ 0 ∧ (∀ t, |(m t : ℝ)| ≤ M) ∧
    ∀ i ∈ V, ∀ s : ℝ, |s - h * X i| ≤ h →
      |∑ t, (m t : ℝ) * vectorEval N (v i) s t| ≤ C

theorem Terminal.obstruction (g : Terminal B W N a M l D K U H h Y Q ρ X v z τ E V)
    (hY : 2 ≤ Y)
    (hs : ∀ K R : ℝ, 1 ≤ K → R ≤ Y →
      ∀ J : ℕ, 0 < J → (cellCount (Fintype.card α) K : ℝ) ^ Fintype.card α * J ≤ R →
        HorizontalGap W R → StripBudget W Y Q K R J) :
    HorizontalObstruction W (formHeight (Fintype.card α) N a D K ρ)
      (formMargin (Fintype.card α) N a D K ρ) := by
  let A := geometryHeight N a
  let R := testHeight (Fintype.card α) A K ρ
  let J := testCount A ρ
  have hb := LoopBudget.height g.loops g.positions hY g.dimension g.length.1.le g.length.2
    g.walks g.denominators g.error g.bracket g.matrix g.direction g.coeff
  have hs' := hs K R g.unit g.size J (testCount_pos _ _) le_rfl
  have hd := (mul_lt_mul_of_pos_right
    (strip_cost_lt g.density g.primes) g.positions.ypos).trans_le g.edges
  exact g.graph.obstruction g.loops hb g.positions g.bracket g.degree g.unit hs' hd

theorem Terminal.smallForm (g : Terminal B W N a M l D K U H h Y Q ρ X v z τ E V)
    (hY : 2 ≤ Y)
    (hs : ∀ K R : ℝ, 1 ≤ K → R ≤ Y →
      ∀ J : ℕ, 0 < J → (cellCount (Fintype.card α) K : ℝ) ^ Fintype.card α * J ≤ R →
        HorizontalGap W R → StripBudget W Y Q K R J) :
    let r := Fintype.card α
    SmallForm N h X v V (formHeight r N a D K ρ)
      (formSize r (formHeight r N a D K ρ) (formMargin r N a D K ρ) K) := by
  obtain ⟨m, hm, hc, hL⟩ := g.obstruction hY hs
  refine ⟨m, hm, hc, ?_⟩
  have hD := g.bracket.nonneg
  intro i hi s hs
  refine form_bound hY (g.positions.scale i).1 g.length.1 hc
    (le_trans (by positivity) (le_max_left _ _)) hL.le ?_ hs
  intro u hu
  exact g.graph.horizontal i hi u
    (hu.trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) (geometryHeight N a)]))

/-- The full final step, with thresholds uniform over arbitrary finite
vertex sets, matrices, integral lifts and chart families. -/
theorem eventually_terminal_geometry (hGRH : GRH.DirichletLNonvanishingRightOfHalf) (a : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y →
    ∀ {α ι : Type*} [Fintype α] [DecidableEq ι] (B : Bracket α) (W : α → ℝ)
      (N M l : ℕ) (D K U H h ρ : ℝ) (X : ι → ℝ) (v : ι → ℕ → α → ℝ)
      (z : ι → ℕ → ℝ) (τ : ι → ℕ → ℤ) (E : Edges ι) (V : Finset ι),
      Terminal B W N a M l D K U H h Y Q ρ X v z τ E V →
      let r := Fintype.card α
      SmallForm N h X v V (formHeight r N a D K ρ)
        (formSize r (formHeight r N a D K ρ) (formMargin r N a D K ρ) K) := by
  filter_upwards [eventually_ge_atTop 2, eventually_stripBudget hGRH (a : ℝ) (Nat.cast_nonneg _)]
    with Y hY hs
  intro Q hQ₁ hQ₂ α ι _ _ B W N M l D K U H h ρ X v z τ E V g
  refine g.smallForm hY ?_
  intro K' R hK hR J hJ hcount hgap
  exact hs Q K' R hQ₁ hQ₂ hK hR W J g.dimension hJ hcount hgap
    (by simpa only [Real.rpow_natCast] using g.direction)

theorem Terminal.vertex_count (g : Terminal B W N a M l D K U H h Y Q ρ X v z τ E V) :
    ρ * Y ≤ V.card := by
  refine g.edges.trans ?_
  have hh : ∑ i ∈ V, ∑ j ∈ V, (E i j).card ≤ V.card * (dyadicPrimes Q).card ^ 2 := by
    calc
      _ ≤ ∑ _i ∈ V, (dyadicPrimes Q).card ^ 2 := by
        exact sum_le_sum fun i _ => (row_card _ _ _).symm.le.trans (g.loops.labels.row_le V i)
      _ = _ := by simp
  unfold edgeMass
  by_cases h : (dyadicPrimes Q).card = 0
  · simp [h]
  · rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hh

end Chowla.PrimeTwist.Spectrum
