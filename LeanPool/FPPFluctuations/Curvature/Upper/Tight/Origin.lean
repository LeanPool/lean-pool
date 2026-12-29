/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Upper.Frame.Defs
public import LeanPool.FPPFluctuations.Curvature.Upper.Record.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Regime
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.TestWalk
import LeanPool.FPPFluctuations.Curvature.Upper.Trim.Main
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic

/-! The origin upper tail from the rounded free geodesic and trimming (pl:1092–1094). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

theorem upper_tight_origin_bound (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (X₀ : ℝ) (n : ℕ → ℕ) (A x : ℕ → ℝ) (y : ℕ → ℤ) (σ : ℤ) (d : ℝ)
    (hA : Tendsto A atTop atTop) (hn : ∀ j, 1 ≤ n j) (hx : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
    (hy : ∀ j, |(y j : ℝ)| ≤ n j) (hreg : ∀ j, UpperRecordTail P μ ρ (n j) (A j))
    (hfail : ∀ j, ENNReal.ofReal (Real.exp (-x j)) <
      P {ω | envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / 4 <
        |(passageTime ω 0 (vtx (n j) (y j)) : ℝ) - n j * slopeCost μ ((y j : ℝ) / n j)|})
    (hd : Tendsto (fun j => envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) /
      upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) atTop (𝓝 d))
    (hσ : (σ = 0 ∧ (0 < d ∨ ∀ j, |upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)| ≤
        7 / 8 * μ.val (pt2 0 1))) ∨
      (d = 0 ∧ ∀ j, 7 / 8 * μ.val (pt2 0 1) <
        |upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)| ∧
        (σ : ℝ) = SignType.sign ((y j : ℝ) / n j)))
    (N : ℕ → ℕ) (h : ℝ) (hh : 0 < h)
    (hN : Tendsto (fun j => (N j : ℝ) / ((1 + σ * ((y j : ℝ) / n j)) * n j)) atTop (𝓝 h)) :
    let t (j : ℕ) := (y j : ℝ) / n j
    let Z (j : ℕ) := A j * x j
    let Q (j : ℕ) := envelopeB μ ρ (Z j) (n j) (t j)
    let w (j : ℕ) := upperWidth μ ρ (Z j) (n j) (t j)
    let p (j : ℕ) := upperSecant μ ρ (Z j) (n j) (t j)
    let Λ (j : ℕ) := 1 + (σ : ℝ) * t j
    let W (j : ℕ) := w j / Λ j
    let _H := h + 1
    ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧
      ∀ (mode : ScPenaltyChoice) (lam : ℝ), 0 < lam → lam ≤ 1 →
      (match mode with
        | .symm M => 1 ≤ M ∧ d = 0
        | .asymm δ => σ = 0 ∧ 0 < δ ∧ 4 * δ < d) →
      ∀ᶠ j in atTop,
        let φ := upperPenalty μ mode lam (p j) (w j / Q j)
        let k : ℤ := ⌊t j * N j / Λ j⌋
        P {ω | ((B + (φ 0 0 + φ 1 (((k : ℝ) - t j * N j / Λ j) / W j)) : ℝ) : EReal) <
          upperPenalized μ σ (t j) (p j) (Q j) (w j) 0 (N j) (φ 0) (φ 1) ω 0 0} ≤
          ENNReal.ofReal ε := by
  intro t Z Q w p Λ W H ε hε
  obtain ⟨_, _, _, Cw, _, _, hCw, hσ₁, hnt, hQt, hWt, hregime⟩ :=
    upper_tight_regime F hF P hP μ hμ ρ hρ hρ' X₀ n A x y σ d hA hn hx hy hreg hfail hd hσ N h hh hN
  have hH : 1 ≤ H := by dsimp [H]; linarith only [hh]
  obtain ⟨R, hR, n₀, htest⟩ :=
    upper_tight_test_walk F hF P hP μ hμ ρ hρ hρ' Cw H (ε / 2) hCw hH (half_pos hε)
  refine ⟨R + 1, by positivity, ?_⟩
  intro mode lam hlam hlam₁ hmode
  have ht := upper_trim F hF P hP μ hμ ρ hρ hρ' X₀ n A x y σ d
    hA hn hx hy hreg hfail hd hσ N h hh hN mode lam hlam hlam₁ hmode
    2 1 (by norm_num) zero_lt_one
  have hε₀ : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
  filter_upwards [hregime, hnt.eventually_ge_atTop n₀, hQt.eventually_ge_atTop 1,
    hWt.eventually_ge_atTop 1, ht.eventually_lt_const hε₀] with j hj hnj hQj hWj htr
  obtain ⟨hZj, htj, hΛ₁, hΛ₂, _, _, hNj, hHj, hsq, _, hwC, hp, hprof, _⟩ := hj
  have hwj : 1 ≤ w j := hWj.trans ((le_mul_of_one_le_right (zero_le_one.trans hWj) hΛ₁).trans
    (div_mul_cancel₀ _ (zero_lt_one.trans_le hΛ₁).ne').le)
  let k : ℤ := ⌊t j * N j / Λ j⌋
  let φ := upperPenalty μ mode lam (p j) (w j / Q j)
  let U := upperPenalized μ σ (t j) (p j) (Q j) (w j) 0 (N j) (φ 0) (φ 1)
  let E := {ω | ¬ ∃ γ : (latticeGraph 1).Walk 0 (corVtx σ (N j) k),
    ((walkCost ω γ : ℝ) - upperForm μ (t j) (p j) (point (corVtx σ (N j) k))) / Q j ≤ R ∧
      ∀ q ∈ γ.support, |(q.1 : ℝ)| ≤ (n j : ℝ) ^ (2 : ℝ) ∧ |(q.2 0 : ℝ)| ≤ (n j : ℝ) ^ (2 : ℝ)}
  have hE : P E ≤ ENNReal.ofReal (ε / 2) :=
    htest (n j) (Z j) (x j) (t j) σ (N j) hnj (hn j) hZj (hx j).1 htj hσ₁ hΛ₁ hΛ₂ hNj hHj
      hQj hwj hwC hp hsq hprof
  let G := {ω | ∃ γ : (latticeGraph 1).Walk 0 (corVtx σ (N j) k),
    (∀ q ∈ γ.support, |(q.1 : ℝ)| ≤ (n j : ℝ) ^ (2 : ℝ) ∧ |(q.2 0 : ℝ)| ≤ (n j : ℝ) ^ (2 : ℝ)) ∧
    ((((walkCost ω γ : ℝ) - upperForm μ (t j) (p j) (point (corVtx σ (N j) k))) / Q j +
      φ 0 0 + φ 1 (((k : ℝ) - t j * N j / Λ j) / W j) : ℝ) : EReal) < U ω 0 0 - (1 : EReal)}
  have hz : corVtx σ 0 0 = 0 := by simp [corVtx, vtx]; rfl
  have hG : P G ≤ ENNReal.ofReal (ε / 2) := by
    refine le_trans (measure_mono ?_) htr.le
    rintro ω ⟨γ, hbox, hγ⟩
    refine ⟨0, k, γ.copy hz.symm rfl, 0, 0, ?_, ?_⟩
    · simpa only [SimpleGraph.Walk.support_copy] using hbox
    · simpa only [CurvatureVariance.Infra.Geodesics.walkCost_copy, hz, sub_zero, Int.cast_zero,
      zero_div, EReal.coe_one] using hγ
  change P {ω | (((R + 1) + (φ 0 0 + φ 1 (((k : ℝ) - t j * N j / Λ j) / W j)) : ℝ) : EReal) <
    U ω 0 0} ≤ _
  refine (measure_mono (t := E ∪ G) ?_).trans ((measure_union_le _ _).trans ?_)
  · intro ω hω
    by_contra hb
    obtain ⟨hE', hG'⟩ := not_or.mp (show ¬ (ω ∈ E ∨ ω ∈ G) from hb)
    obtain ⟨γ, hcost, hbox⟩ := not_not.mp hE'
    apply hG'
    refine ⟨γ, hbox, ?_⟩
    have hu := EReal.add_lt_add_right_coe hω (-1)
    rw [← EReal.coe_add] at hu
    refine lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ?_) hu
    linarith only [hcost]
  · refine (add_le_add hE hG).trans ?_
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

end FPPCurvature
