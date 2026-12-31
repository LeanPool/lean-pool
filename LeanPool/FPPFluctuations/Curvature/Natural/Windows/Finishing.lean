/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
public import LeanPool.FPPFluctuations.Lattice.IntCuts.Defs
public import LeanPool.FPPFluctuations.Lattice.IntEpiProps
public import LeanPool.FPPFluctuations.Lattice.IntLaws
public import LeanPool.FPPFluctuations.Lattice.IntWindow
public import LeanPool.FPPFluctuations.Lattice.ScWidth.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Natural.Inputs.Upper
import LeanPool.FPPFluctuations.Curvature.Natural.Windows.Local
import LeanPool.FPPFluctuations.Lattice.IntCuts
import LeanPool.FPPFluctuations.Lattice.IntLimitPoint
import LeanPool.FPPFluctuations.Lattice.IntLocalCaps

/-! Window estimates and limit-point bounds for useful laws in the unit slope chart. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Conditional (U)-twin of `FPPLattice.int_limit_point_upper_tail`
(`Lattice/IntLimitPoint/Finishing.lean`).
-/
theorem int_limit_point_upper_tail_of_useful_of_inputs
    (h_strictConvex_timeConstant :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_measure_abs_passageTime_sub_gt_le_envelopeB :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
        (_hρ' : ρ < 1 / 2),
        ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ x : ℝ, 1 ≤ x →
          P {ω | C * x ^ 2 * envelopeB μ ρ 1 n ((y : ℝ) / n) <
              |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
            ENNReal.ofReal (Real.exp (-x)))
    (h_secondDiff_le_rpow :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
        (_hε' : ε < 1 / 2),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ u : ℝ, 0 < u → u ≤ 1 →
          secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε))
    (h_pow_scaleB_le_rpow :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ C ξ : ℝ, 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
          ∀ t : ℝ, |t| ≤ 1 → ∀ r : ℝ, 1 ≤ r →
            envelopeB μ (1 / 10) 1 r t ≤ C * r ^ ((1 : ℝ) / 2 - ξ))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (K : ℝ) (hK : 1 ≤ K)
    (hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
    (L : {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (Ldisc : ℕ → {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j h, (Ldisc j h : Measure intEpiSpace) =
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (intDuration h.val (n j))))
    (hlim : ∀ h, Tendsto (fun j => Ldisc j h) atTop (𝓝 (L h))) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : {h : ℚ // 0 < h}, ∀ d : ℝ, |d| ≤ (h.val : ℝ) →
      ∀ u : ℝ, 1 ≤ u →
        1 - ENNReal.ofReal (Real.exp (-u)) ≤
          (L h : Measure intEpiSpace)
            {E | intEpiReach E 0 d ((h.val : ℝ) +
              C * u ^ 2 * (intTimeFactor (h.val : ℝ) + Real.sqrt |d|))} := by
  exact int_limit_point_upper_tail_of_inputs (Adm := @UsefulLaw)
    @h_strictConvex_timeConstant
    (@int_pair_tail_of_useful_of_inputs @h_measure_abs_passageTime_sub_gt_le_envelopeB)
    (@int_strip_compare_on_window_of_useful_of_inputs @h_strictConvex_timeConstant
      @h_secondDiff_le_rpow
      @h_pow_scaleB_le_rpow)
    F hexp hU P hP μ hμ n t hn ht hq K hK hcmp L Ldisc hmap hlim

/-- Conditional (U)-twin of `FPPLattice.int_limit_point_integrable`
(`Lattice/IntLimitPoint/Finishing.lean`).
-/
theorem int_limit_point_integrable_of_useful_of_inputs
    (h_strictConvex_timeConstant :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_measure_abs_passageTime_sub_gt_le_envelopeB :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
        (_hρ' : ρ < 1 / 2),
        ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ x : ℝ, 1 ≤ x →
          P {ω | C * x ^ 2 * envelopeB μ ρ 1 n ((y : ℝ) / n) <
              |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
            ENNReal.ofReal (Real.exp (-x)))
    (h_secondDiff_le_rpow :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
        (_hε' : ε < 1 / 2),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ u : ℝ, 0 < u → u ≤ 1 →
          secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε))
    (h_pow_scaleB_le_rpow :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ C ξ : ℝ, 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
          ∀ t : ℝ, |t| ≤ 1 → ∀ r : ℝ, 1 ≤ r →
            envelopeB μ (1 / 10) 1 r t ≤ C * r ^ ((1 : ℝ) / 2 - ξ))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (K : ℝ) (hK : 1 ≤ K)
    (hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
    (L : {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (Ldisc : ℕ → {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j h, (Ldisc j h : Measure intEpiSpace) =
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (intDuration h.val (n j))))
    (hlim : ∀ h, Tendsto (fun j => Ldisc j h) atTop (𝓝 (L h)))
    (γ : ℝ)
    (hsupport : ∀ h, ∀ᵐ E ∂(L h : Measure intEpiSpace),
      ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z) :
    ∀ y : ℝ, |y| ≤ 1 →
      let h : {h : ℚ // 0 < h} := ⟨1, zero_lt_one⟩
      (∀ᵐ E ∂(L h : Measure intEpiSpace), ∃ z : ℝ, intEpiCost E 0 y = (z : EReal)) ∧
        Integrable (fun E => (intEpiCost E 0 y).toReal) (L h : Measure intEpiSpace) := by
  exact int_limit_point_integrable_of_inputs (Adm := @UsefulLaw)
    @h_strictConvex_timeConstant
    (@int_pair_tail_of_useful_of_inputs @h_measure_abs_passageTime_sub_gt_le_envelopeB)
    (@int_strip_compare_on_window_of_useful_of_inputs @h_strictConvex_timeConstant
      @h_secondDiff_le_rpow
      @h_pow_scaleB_le_rpow)
    F hexp hU P hP μ hμ n t hn ht hq K hK hcmp L Ldisc hmap hlim γ hsupport

/-- Conditional (U)-twin of `FPPLattice.int_measure_windowed_cheap_crossing`
(`Lattice/IntWindowFin.lean`).
-/
theorem int_measure_windowed_cheap_crossing_of_useful_of_inputs
    (h_strictConvex_timeConstant :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_measure_abs_passageTime_sub_gt_le_envelopeB :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
        (_hρ' : ρ < 1 / 2),
        ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ x : ℝ, 1 ≤ x →
          P {ω | C * x ^ 2 * envelopeB μ ρ 1 n ((y : ℝ) / n) <
              |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
            ENNReal.ofReal (Real.exp (-x)))
    (h_isC1HolderOnCircle :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
        (_hε' : ε < 1 / 2),
        IsC1HolderOnCircle μ (1 / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hnear : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n j) (t j) ≤ 2 * scaleR μ (n j) (t j))
    (h : ℚ) (hh : 0 < h) (η : ℝ) (hη : 0 < η)
    (hcheap : ∀ᶠ j in atTop, ENNReal.ofReal η ≤ P (intCheapEvent μ (n j) (t j) h η)) :
    ∃ R p : ℝ, 0 < R ∧ 0 < p ∧ ∀ᶠ j in atTop,
      let m := intDuration h (n j)
      let q := scaleR μ (n j) (t j)
      let w := q ^ 2
      ∃ hw : 0 < w, ∀ a i v : ℤ,
        |v - i - round ((m : ℝ) * t j)| ≤ 1 →
        ENNReal.ofReal p ≤ P (intWindowLinks μ (t j) (symmSecant μ (t j) (w / n j)) w hw
          a (a + m) (intSpace (t j) w hw a i) R (-(η / 4) * q) {i} {v}) := by
  exact int_measure_windowed_cheap_crossing_of_inputs (Adm := @UsefulLaw)
    @h_strictConvex_timeConstant @assumptionW_input_of_useful
    (@int_cell_deficit_of_useful_of_inputs @h_strictConvex_timeConstant
      @h_measure_abs_passageTime_sub_gt_le_envelopeB)
    @h_isC1HolderOnCircle F hexp hU P hP μ hμ n t hn ht hnear h hh η hη hcheap

/-- Conditional (U)-twin of `FPPLattice.int_measure_windowed_caps`
(`Lattice/IntLocalCaps/Finishing.lean`).
-/
theorem int_measure_windowed_caps_of_useful_of_inputs
    (h_strictConvex_timeConstant :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_measure_abs_passageTime_sub_gt_le_envelopeB :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
        (_hρ' : ρ < 1 / 2),
        ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ x : ℝ, 1 ≤ x →
          P {ω | C * x ^ 2 * envelopeB μ ρ 1 n ((y : ℝ) / n) <
              |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
            ENNReal.ofReal (Real.exp (-x)))
    (h_isC1HolderOnCircle :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
        (_hε' : ε < 1 / 2),
        IsC1HolderOnCircle μ (1 / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 12 ≤ D →
      ∃ R p : ℝ, 0 < R ∧ 0 < p ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
        ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t| ≤ 1 →
        envelopeB μ (1 / 10) 1 n t ≤ K * scaleR μ n t →
        let q := scaleR μ n t
        let w := q ^ 2
        let b := symmSecant μ t (w / n)
        ∃ hw : 0 < w, ∀ (a u v : ℤ) (m : ℕ) (s : ℝ),
          D * n ≤ (m : ℝ) → (m : ℝ) ≤ 2 * D * n →
          (|intSpace t w hw (a + m) v - s| ≤ 1 →
            ENNReal.ofReal p ≤ P (intWindowLinks μ t b w hw a (a + m) s R (C * D * q)
              {i | |intSpace t w hw a i - s| ≤ D / 4} {v})) ∧
          (|intSpace t w hw a u - s| ≤ 1 →
            ENNReal.ofReal p ≤ P (intWindowLinks μ t b w hw a (a + m) s R (C * D * q)
              {u} {i | |intSpace t w hw (a + m) i - s| ≤ D / 4})) := by
  exact int_measure_windowed_caps_of_inputs (Adm := @UsefulLaw)
    @h_strictConvex_timeConstant @assumptionW_input_of_useful
    (@int_free_connect_of_useful_of_inputs @h_strictConvex_timeConstant
      @h_measure_abs_passageTime_sub_gt_le_envelopeB)
    (@int_pair_tail_of_useful_of_inputs @h_measure_abs_passageTime_sub_gt_le_envelopeB)
    (@int_cell_deficit_of_useful_of_inputs @h_strictConvex_timeConstant
      @h_measure_abs_passageTime_sub_gt_le_envelopeB)
    @h_isC1HolderOnCircle F hexp hU P hP μ hμ K hK

/-- Conditional (U)-twin of `FPPLattice.int_measure_good_cuts` (`Lattice/IntCuts/Finishing.lean`).
-/
theorem int_measure_good_cuts_of_useful_of_inputs
    (h_strictConvex_timeConstant :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_measure_abs_passageTime_sub_gt_le_envelopeB :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
        (_hρ' : ρ < 1 / 2),
        ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ x : ℝ, 1 ≤ x →
          P {ω | C * x ^ 2 * envelopeB μ ρ 1 n ((y : ℝ) / n) <
              |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
            ENNReal.ofReal (Real.exp (-x)))
    (h_measure_abs_passageTime_round_sub_gt_le_envelopeB :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
        (_hρ' : ρ < 1 / 2),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 1 ≤ x →
          P {ω | C * x ^ 2 * envelopeB μ ρ 1 n t <
              |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
            ENNReal.ofReal (Real.exp (-x)))
    (h_isC1HolderOnCircle :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
        (_hε' : ε < 1 / 2),
        IsC1HolderOnCircle μ (1 / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hplateau : ∀ k : ℝ, 1 ≤ k → ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (k * n j) (t j) = k ^ (1 / 10 : ℝ) * envelopeB μ (1 / 10) 1 (n j) (t
        j))
    (hnear : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n j) (t j) ≤ 2 * scaleR μ (n j) (t j)) :
    ∃ M : ℝ, 0 < M ∧ ∀ L : ℕ, 1 ≤ L →
      ∃ A : ℝ, 0 < A ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
        ∀ᶠ j in atTop,
          let N := L * n j
          let Q := envelopeB μ (1 / 10) 1 N (t j)
          let w := scWidth μ N (t j) Q
          ∃ hw : 0 < w, ENNReal.ofReal (1 / 2 : ℝ) ≤
            P (intGoodCuts μ (t j) (symmSecant μ (t j) (w / N)) Q w M A hw N k) := by
  exact int_measure_good_cuts_of_inputs (Adm := @UsefulLaw)
    @h_strictConvex_timeConstant @assumptionW_input_of_useful
    (@int_cell_deficit_of_useful_of_inputs @h_strictConvex_timeConstant
      @h_measure_abs_passageTime_sub_gt_le_envelopeB)
    @h_measure_abs_passageTime_round_sub_gt_le_envelopeB @h_isC1HolderOnCircle F hexp hU P hP μ hμ
    n t hn ht hplateau hnear

end FPPCurvature
