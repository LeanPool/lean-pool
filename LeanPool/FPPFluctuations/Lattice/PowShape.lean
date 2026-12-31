/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowDeduce
public import LeanPool.FPPFluctuations.Lattice.PowTransfer
public import LeanPool.FPPFluctuations.Lattice.PowTree.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.Convex.Strict
import LeanPool.FPPFluctuations.Lattice.PowMove
import LeanPool.FPPFluctuations.Lattice.PowShrink
import LeanPool.FPPFluctuations.Lattice.PowWidth.Iteration
import LeanPool.FPPFluctuations.Lattice.PowWidth.Regularity
import LeanPool.FPPFluctuations.Lattice.RegFlat.Support
import LeanPool.FPPFluctuations.Lattice.ThmD
import Mathlib.Tactic.Linarith
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges

/-! Theorem A of `power.tex` (lines 90–97 and 745–754) from the fixed-movement
contact and obstruction bounds. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

/-- Fixed-movement obstruction gives power curvature and Hölder regularity of both norms. -/
theorem pow_shape_of_atom_lt_half_of_inputs
    (h_pow_contact200_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (κ : ℝ) (_hκ : 0 < κ),
          ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
            ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ),
              PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
              ∀ h : ℝ, 1 ≤ h →
                (powCompetition n I₁ I₂ g₁ g₂ f).contactMass P h ≤
                  ENNReal.ofReal (C * Real.exp (C * h / (Real.log (2 + h)) ^ ((200 : ℝ)))))
    (h_pow_obstruction_of_contactBound_of_predictableCopy :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (κ a : ℝ) (_hκ : 0 < κ)
        (_ha : (0 < a ∧ a < 1) ∨ a = 200)
        (_hcontact : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
          ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ),
            PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
            ∀ h : ℝ, 1 ≤ h →
              (powCompetition n I₁ I₂ g₁ g₂ f).contactMass P h ≤
                ENNReal.ofReal (C * Real.exp (C * h / (Real.log (2 + h)) ^ (a))))
        (_hcopy : ∀ n : ℕ, 2 ≤ n → ∀ m : ℕ, 1 ≤ m → ∀ (I₁ I₂ : Finset ℤ), I₁.Nonempty →
          I₂.Nonempty →
          ∀ (g₁ g₂ : ℤ → ℝ), ∀ᵐ lag : ℝ ∂volume,
            ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
              (∀ᵐ ω ∂P, PowCopyTrace n m I₁ I₂ g₁ g₂ lag ω (copy ω)) ∧
              Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
              (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P),
          ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ movementParameter : Option ℕ,
            (match movementParameter with | none => 0 < a ∧ a < 1 | some m => a = 200 ∧ m₀ ≤ m) →
            ∀ c₀ : ℝ, 0 < c₀ → ∀ (t w : ℕ → ℝ),
            Tendsto (fun n => w n / n) atTop (𝓝 0) →
            (∀ᶠ n in atTop, |t n| ≤ 3 / 2 ∧ (n : ℝ) ^ c₀ ≤ w n ∧
              |deriv (slopeCost μ) (t n)| ≤ μ.val (pt2 0 1) - 4 * κ ∧
                  PowSlowWindow n (t n) (w n) μ) →
            ∀ᶠ n in atTop, c * w n / (powMovement a movementParameter n : ℝ) ≤
              powErrorScale μ n (t n) (w n) ^ 2)
    (h_isC1HolderOnCircle_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
        (∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) →
        F {minWeight F} < 1 / 2 → ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
          IsIIDWeights P F → ∀ μ : PtNorm 1, IsTimeConstant P μ →
            ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → IsC1HolderOnCircle μ (1 / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ p c α C : ℝ, 2 ≤ p ∧ 0 < c ∧ 0 < α ∧ α ≤ 1 ∧ 0 < C ∧
      (∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, |u| ≤ 1 →
        c * |u| ^ p ≤ slopeCost μ (t + u) - slopeCost μ t - deriv (slopeCost μ) t * u) ∧
      IsC1HolderOnCircle μ α ∧
      (∀ z : Pt 1, z ≠ 0 → DifferentiableAt ℝ (powDualCost μ) z) ∧
      (∀ z z' : Pt 1, ‖z‖ = 1 → ‖z'‖ = 1 →
        ‖fderiv ℝ (powDualCost μ) z - fderiv ℝ (powDualCost μ) z'‖ ≤ C * ‖z - z'‖ ^ α) := by
  have hS := strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ
  have hC1 : IsC1HolderOnCircle μ (1 / 4) := by
    simpa only [show (1 : ℝ) / 2 - 1 / 4 = 1 / 4 by norm_num] using
      h_isC1HolderOnCircle_of_atom_lt_half F hexp hatom P hP μ hμ (1 / 4)
        (by norm_num) (by norm_num)
  obtain ⟨hd, _⟩ := pow_slopeCost_deriv_holder μ hC1
  obtain ⟨gap, hgap, hvertical⟩ := exists_abs_subgradient_le_of_strictConvex μ hS (3 / 2)
  let κ := gap / 4
  have hκ : 0 < κ := div_pos hgap (by norm_num)
  have hcontact := h_pow_contact200_of_atom_lt_half F hexp hatom P hP μ hμ κ hκ
  have hcopy := pow_exists_predictableCopy F hexp (zero_atom_lt_bondCriticalProb_of_minWeight
    hatom) P hP
  obtain ⟨c, hc, m₀, hm₀, hobstruction⟩ :=
    h_pow_obstruction_of_contactBound_of_predictableCopy F hexp hatom P hP μ hμ κ 200 hκ
      (Or.inr rfl) hcontact hcopy
  have hfixed := hobstruction (some m₀) ⟨rfl, le_rfl⟩
  obtain ⟨l₀, ε, L, _, hε, hL, hshrink⟩ :=
    pow_shrink_of_obstruction μ hS hC1 200 (some m₀)
      (Or.inr ⟨m₀, rfl, Nat.zero_lt_of_lt hm₀, rfl⟩) (by
        refine ⟨c, hc, fun c₀ hc₀ t w hw hwindow => ?_⟩
        apply hfixed c₀ hc₀ t w hw
        filter_upwards [hwindow] with n hn
        refine ⟨hn.1, hn.2.1, ?_, hn.2.2⟩
        have h := hvertical (t n) hn.1 _ (reg_deriv_supporting_slope μ (hd (t n)))
        dsimp only [κ]
        linarith only [h])
  have hwidth := pow_width_le_exp_of_shrink μ l₀ L ε (by linarith only [hL]) hε (by
    simpa only [Option.isNone_some, Bool.false_eq_true, ite_false, div_one] using hshrink)
  exact pow_shape_of_width_of_inputs h_isC1HolderOnCircle_of_atom_lt_half
    F hexp hatom P hP μ hμ hwidth

end FPPLattice
