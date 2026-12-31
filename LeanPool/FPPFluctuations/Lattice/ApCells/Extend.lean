/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.ApCells.Connect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-!
# Aperture cell extension

Extend a pair of vertices to the two rounded anchors, and subtract the
upper connector costs. The shape term uses the exact anchor displacement.
-/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

/-- Cell extension using the exact shape of the rounded anchor displacement. -/
theorem exists_measure_aperture_extend_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ)) :
    ∃ C θ₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ ∀ (S : ApertureRecordSeq P μ t₀)
      (hQ : ∀ j, 0 < S.Q j) (a θ : ℝ), 0 < a → a ≤ 1 → 0 < θ → θ ≤ θ₀ →
      ∀ᶠ j in atTop, ∀ (z z' : ℝ × ℝ) (v b : ℝ), 1 ≤ v →
        let c := S.chart hQ j
        |b - c.secant μ| * c.width μ ≤ c.Q →
        let x₀ := c.anchor μ (z.1 - a, z.2)
        let x₁ := c.anchor μ (z'.1 + a, z'.2)
        x₀.1 < x₁.1 →
        |((vtxY x₁ : ℝ) - vtxY x₀)| ≤ 2 * ((x₁.1 : ℝ) - x₀.1) →
        let d := c.coords μ x₁ - c.coords μ x₀
        P {ω | ∃ x ∈ c.cell μ z (θ * a), ∃ y ∈ c.cell μ z' (θ * a),
          c.reduced μ b x y (passageTime ω x y : ℝ) <
            c.shape μ b d - C * (θ * a + apertureCellTail (v / S.x j) *
              (a ^ ((1 : ℝ) / 3) + aperturePairFactor d.1 d.2))} ≤
          ENNReal.ofReal (C * Real.exp (-v)) := by
  obtain ⟨A, hA, hpair⟩ :=
    exists_measure_aperture_pair_le F hexp hzero P hP μ hμ t₀ ht₀
      d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  obtain ⟨B, θ₀, hB, hθ₀, hconn⟩ :=
    exists_measure_aperture_connect_le F hexp hzero P hP μ hμ t₀ ht₀
      d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  let C := 2 * B + A + 1
  refine ⟨C, θ₀, by dsimp [C]; positivity, hθ₀, fun S hQ a θ ha ha₁ hθ hθ₁ => ?_⟩
  filter_upwards [hpair S hQ, hconn S hQ a θ ha ha₁ hθ hθ₁] with j hj hc
  intro z z' v b hv
  dsimp only
  intro hb h01 hs
  let c := S.chart hQ j
  let x₀ := c.anchor μ (z.1 - a, z.2)
  let x₁ := c.anchor μ (z'.1 + a, z'.2)
  let d := c.coords μ x₁ - c.coords μ x₀
  let T := apertureCellTail (v / S.x j)
  let U := B * (θ * a + a ^ ((1 : ℝ) / 3) * T)
  let ep := A * T * aperturePairFactor d.1 d.2
  let E₀ : Set (Config 1) := {ω | ∃ x ∈ c.cell μ z (θ * a), U <
    max (c.reduced μ b x₀ x (passageTime ω x₀ x : ℝ))
      (c.reduced μ b x (c.anchor μ (z.1 + a, z.2)) (passageTime ω x (c.anchor μ (z.1 + a,
        z.2)) : ℝ))}
  let E₁ : Set (Config 1) := {ω | ∃ y ∈ c.cell μ z' (θ * a), U <
    max (c.reduced μ b (c.anchor μ (z'.1 - a, z'.2)) y
        (passageTime ω (c.anchor μ (z'.1 - a, z'.2)) y : ℝ))
      (c.reduced μ b y x₁ (passageTime ω y x₁ : ℝ))}
  let E₂ : Set (Config 1) := {ω | ep <
    |((passageTime ω x₀ x₁ : ℝ) - μ.val (point x₁ - point x₀)) / c.Q|}
  have hE₀ : P E₀ ≤ ENNReal.ofReal (B * Real.exp (-v)) := hc z v b hv hb
  have hE₁ : P E₁ ≤ ENNReal.ofReal (B * Real.exp (-v)) := hc z' v b hv hb
  have hE₂ : P E₂ ≤ ENNReal.ofReal (Real.exp (-v)) := hj x₀ x₁ h01 hs v hv
  have hT : 0 ≤ T := apertureCellTail_nonneg (div_nonneg (zero_le_one.trans hv)
    (zero_le_one.trans (S.one_le_x j)))
  have hd : 0 < d.1 := by
    change 0 < (c.coords μ x₁ - c.coords μ x₀).1
    rw [aperture_coords_sub_fst]
    exact div_pos (sub_pos.mpr (by exact_mod_cast h01)) c.length_pos
  have hcoeff : 2 * U + ep ≤ C * (θ * a + T * (a ^ ((1 : ℝ) / 3) + aperturePairFactor d.1 d.2)) :=
    by
    have h₀ : 0 ≤ θ * a + T * a ^ ((1 : ℝ) / 3) := by positivity
    have h₁ : 0 ≤ T * aperturePairFactor d.1 d.2 :=
      mul_nonneg hT (aperturePairFactor_nonneg hd.le _)
    dsimp only [U, ep, C]
    nlinarith only [mul_nonneg hA.le h₀, mul_nonneg hB.le h₁, h₀, h₁]
  refine (measure_mono (t := (E₀ ∪ E₁) ∪ E₂) ?_).trans ?_
  · rintro ω ⟨x, hx, y, hy, hxy⟩
    by_contra hn
    have h₀ : c.reduced μ b x₀ x (passageTime ω x₀ x : ℝ) ≤ U := by
      by_contra! h
      exact hn (Or.inl (Or.inl ⟨x, hx, h.trans_le (le_max_left _ _)⟩))
    have h₁ : c.reduced μ b y x₁ (passageTime ω y x₁ : ℝ) ≤ U := by
      by_contra! h
      exact hn (Or.inl (Or.inr ⟨y, hy, h.trans_le (le_max_right _ _)⟩))
    have h₂ : c.shape μ b d - ep ≤ c.reduced μ b x₀ x₁ (passageTime ω x₀ x₁ : ℝ) := by
      have hh : |((passageTime ω x₀ x₁ : ℝ) - μ.val (point x₁ - point x₀)) / c.Q| ≤ ep :=
        le_of_not_gt (fun h => hn (Or.inr h))
      rw [aperture_reduced_eq_shape_add]
      linarith only [(abs_le.mp hh).1]
    have h₃ := aperture_reduced_triangle c μ b ω x₀ x x₁
    have h₄ := aperture_reduced_triangle c μ b ω x y x₁
    change c.reduced μ b x y (passageTime ω x y : ℝ) <
      c.shape μ b d - C * (θ * a + T * (a ^ ((1 : ℝ) / 3) + aperturePairFactor d.1 d.2)) at hxy
    linarith only [h₀, h₁, h₂, h₃, h₄, hxy, hcoeff]
  · calc
      _ ≤ (P E₀ + P E₁) + P E₂ :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ (ENNReal.ofReal (B * Real.exp (-v)) + ENNReal.ofReal (B * Real.exp (-v))) +
          ENNReal.ofReal (Real.exp (-v)) := add_le_add (add_le_add hE₀ hE₁) hE₂
      _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (Real.exp_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        dsimp only [C]
        nlinarith only [mul_nonneg hA.le (Real.exp_nonneg (-v))]

end FPPLattice
