/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPFluctuations.Lattice.IntEpiProps
public import LeanPool.FPPFluctuations.Lattice.IntLaws
public import LeanPool.FPPFluctuations.Lattice.IntPinLogic
public import LeanPool.FPPFluctuations.Lattice.PowCopy.Defs
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import LeanPool.FPPFluctuations.Curvature.Natural.Negative.Pin
import LeanPool.FPPFluctuations.Curvature.Natural.Negative.SupportChains
import LeanPool.FPPFluctuations.Curvature.Natural.Negative.Zero
import LeanPool.FPPFluctuations.Lattice.IntFixedZero
import LeanPool.FPPFluctuations.Lattice.IntLimitGeom
import LeanPool.FPPFluctuations.Lattice.IntReturn
import LeanPool.FPPFluctuations.Lattice.IntReturnLower
import LeanPool.FPPFluctuations.Lattice.IntReturnPin

/-! The return profile and the cheap subsequence under (U). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- Conditional (U)-twin of `FPPLattice.int_return_pin_lower_tail`
(`Lattice/IntReturnLower/Finishing.lean`).
-/
theorem int_return_pin_lower_tail_of_useful_of_inputs
    (h_int_cell_deficit_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ K H : ℝ, 1 ≤ K → 0 < H → ∃ c A b θ : ℝ, 0 < c ∧ 0 < A ∧ 0 < b ∧ 0 < θ ∧
          ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
          ∀ q w : ℝ, ∀ hq : 0 < q, ∀ hw : 0 < w,
          scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t → envelopeB μ (1 / 10) 1 n t ≤
            K * q →
          (n : ℝ) * secondDiff μ t (w / n) = q →
          ∀ a i : ℤ, ∀ v : ℝ, 1 ≤ v →
            let p := symmSecant μ t (w / n)
            P {ω | ∃ x y : Vertex 1,
              x.1 = a ∧ 0 ≤ (y.1 - a : ℤ) ∧ (y.1 - a : ℝ) ≤ H * n ∧
              intSpace t w hw a (x.2 0) ∈ Icc (i : ℝ) (i + 1) ∧
              intFreeCost μ t p q hq ω x y <
                c * |intSpace t w hw y.1 (y.2 0) - intSpace t w hw a (x.2 0)| - v} ≤
              ENNReal.ofReal (A * Real.exp (-(b * v ^ θ))))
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
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (intDuration h.1 (n j))))
    (hlim : ∀ h, Tendsto (fun j => Ldisc j h) atTop (𝓝 (L h)))
    (h : {h : ℚ // 0 < h}) (γ v₀ lam r : ℝ)
    (hγ : |γ| ≤ 1) (hlam : 0 < lam) (hr : 0 < r)
    (hs : ∀ᵐ E ∂(L h : Measure intEpiSpace),
      ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z) :
    Tendsto (fun j =>
      let N := intDuration h.1 (n j)
      let q := scaleR μ (n j) (t j)
      let p := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
      P {ω | ∃ i a : ℤ, (i, a) ∈ intPinBox (n j) N μ (t j) r v₀ ∧
        powPinCost μ N (t j) p lam i a ω < ((-r * q : ℝ) : EReal)})
      atTop (𝓝 0) := by
  exact int_return_pin_lower_tail_of_inputs (Adm := @UsefulLaw)
    @h_int_cell_deficit_of_useful F hexp hU P hP μ hμ n t hn ht hq K hK hcmp L Ldisc hmap hlim h γ
    v₀ lam r hγ hlam hr hs

/-- Conditional (U)-twin of `FPPLattice.int_return_pin_profile`
(`Lattice/IntReturnPin/Finishing.lean`).
-/
theorem int_return_pin_profile_of_useful_of_inputs
    (h_int_free_connect_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ K : ℝ, 1 ≤ K → ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ ≤ 1 / 32 ∧
          ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 →
            ∀ n : ℕ, n₀ ≤ n → ∀ q w : ℝ, ∀ hq : 0 < q,
            0 < w → scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t → envelopeB μ (1 / 10) 1
              n t ≤ K * q →
            (n : ℝ) * secondDiff μ t (w / n) = q →
            ∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
              let b := symmSecant μ t (w / n)
              P {ω | ∃ d : Vertex 1, |(d.1 : ℝ) - a * n| ≤ θ * a * n ∧
                |(d.2 0 : ℝ) - t * d.1| ≤ θ * a * w ∧
                (C * a ^ (1 / 10 : ℝ) * v ^ 2 < intFreeCost μ t b q hq ω x (x + d) ∨
                  C * a ^ (1 / 10 : ℝ) * v ^ 2 < intFreeCost μ t b q hq ω (x - d) x)} ≤
                ENNReal.ofReal (C * Real.exp (-v)))
    (h_int_strip_compare_on_window_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
        (hq : ∀ j, 0 < scaleR μ (n j) (t j))
        (a : ℕ → ℤ) (m : ℕ → ℕ) (α β : ℝ) (_hα : 0 < α)
        (_hm : ∀ᶠ j in atTop, α * n j ≤ (m j : ℝ) ∧ (m j : ℝ) ≤ β * n j)
        (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε),
        Tendsto (fun j =>
          let q := scaleR μ (n j) (t j)
          let w := q ^ 2
          let hw := sq_pos_of_pos (hq j)
          let b := a j + (m j : ℤ)
          P {ω | ∃ u v : ℤ, |intSpace (t j) w hw (a j) u| ≤ B ∧
            |intSpace (t j) w hw b v| ≤ B ∧
            (passageTime ω (vtx (a j) u) (vtx b v) : ℝ≥0∞) + ENNReal.ofReal (ε * q) <
              stripTime (a j) b ω (vtx (a j) u) (vtx b v)}) atTop (𝓝 0))
    (h_int_cell_deficit_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ K H : ℝ, 1 ≤ K → 0 < H → ∃ c A b θ : ℝ, 0 < c ∧ 0 < A ∧ 0 < b ∧ 0 < θ ∧
          ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
          ∀ q w : ℝ, ∀ hq : 0 < q, ∀ hw : 0 < w,
          scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t → envelopeB μ (1 / 10) 1 n t ≤
            K * q →
          (n : ℝ) * secondDiff μ t (w / n) = q →
          ∀ a i : ℤ, ∀ v : ℝ, 1 ≤ v →
            let p := symmSecant μ t (w / n)
            P {ω | ∃ x y : Vertex 1,
              x.1 = a ∧ 0 ≤ (y.1 - a : ℤ) ∧ (y.1 - a : ℝ) ≤ H * n ∧
              intSpace t w hw a (x.2 0) ∈ Icc (i : ℝ) (i + 1) ∧
              intFreeCost μ t p q hq ω x y <
                c * |intSpace t w hw y.1 (y.2 0) - intSpace t w hw a (x.2 0)| - v} ≤
              ENNReal.ofReal (A * Real.exp (-(b * v ^ θ))))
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
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (intDuration h.1 (n j))))
    (hlim : ∀ h, Tendsto (fun j => Ldisc j h) atTop (𝓝 (L h)))
    (γ v σ C r₀ : ℝ) (hγ : |γ| ≤ 1) (hσ : |σ| = 1) (hC : 0 < C) (hr₀ : 0 < r₀)
    (hsupport : ∀ h, ∀ᵐ E ∂(L h : Measure intEpiSpace),
      ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z)
    (hmean : ∀ x r : ℝ, 0 < r → r ≤ r₀ →
      let h : {h : ℚ // 0 < h} := ⟨1, zero_lt_one⟩
      let y := x + v + σ * r
      (∀ᵐ E ∂(L h : Measure intEpiSpace), ∃ z : ℝ, intEpiCost E x y = (z : EReal)) ∧
      Integrable (fun E => (intEpiCost E x y).toReal) (L h : Measure intEpiSpace) ∧
      (∫ E, (intEpiCost E x y).toReal - γ * (y - x) ∂(L h : Measure intEpiSpace)) ≤ C * r) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ lam : ℝ, 0 < lam →
    ∀ r : ℝ, 0 < r → r < 1 → 6 * r ≤ r₀ →
    ∃ τ : ℚ, 0 < τ ∧ τ < 1 / 4 ∧ ∀ᶠ j in atTop,
      let h : ℚ := 1 + 2 * τ
      let v₀ := v + 4 * σ * r
      let N := intDuration h (n j)
      let q := scaleR μ (n j) (t j)
      let p := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
      let Fpin := fun i a ω => powPinCost μ N (t j) p lam i a ω
      ∀ i a : ℤ, (i, a) ∈ intPinBox (n j) N μ (t j) r v₀ →
        ENNReal.ofReal (0.95 : ℝ) ≤
          P {ω | Fpin i a ω ∈ Icc ((-(C₂ * r * q) : ℝ) : EReal) ((C₂ * r * q : ℝ) : EReal)} := by
  exact int_return_pin_profile_of_inputs (Adm := @UsefulLaw)
    @h_int_free_connect_of_useful (fun F _ P _ => int_tendsto_translated_strip_law F P)
    @h_int_strip_compare_on_window_of_useful
    (@int_return_pin_lower_tail_of_useful_of_inputs h_int_cell_deficit_of_useful)
    F hexp hU P hP μ hμ n t hn ht hq K hK hcmp L Ldisc hmap hlim γ v σ C r₀ hγ hσ hC hr₀ hsupport
    hmean

/-- Conditional (U)-twin of `FPPLattice.int_cheap_subseq_of_envelope_le`
(`Lattice/IntReturn/Finishing.lean`).
-/
theorem int_cheap_subseq_of_envelope_le_of_useful_of_inputs
    (h_int_free_connect_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ K : ℝ, 1 ≤ K → ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ ≤ 1 / 32 ∧
          ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 →
            ∀ n : ℕ, n₀ ≤ n → ∀ q w : ℝ, ∀ hq : 0 < q,
            0 < w → scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t → envelopeB μ (1 / 10) 1
              n t ≤ K * q →
            (n : ℝ) * secondDiff μ t (w / n) = q →
            ∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
              let b := symmSecant μ t (w / n)
              P {ω | ∃ d : Vertex 1, |(d.1 : ℝ) - a * n| ≤ θ * a * n ∧
                |(d.2 0 : ℝ) - t * d.1| ≤ θ * a * w ∧
                (C * a ^ (1 / 10 : ℝ) * v ^ 2 < intFreeCost μ t b q hq ω x (x + d) ∨
                  C * a ^ (1 / 10 : ℝ) * v ^ 2 < intFreeCost μ t b q hq ω (x - d) x)} ≤
                ENNReal.ofReal (C * Real.exp (-v)))
    (h_int_limit_point_upper_tail_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
        (hq : ∀ j, 0 < scaleR μ (n j) (t j))
        (K : ℝ) (_hK : 1 ≤ K)
        (_hcmp : ∀ᶠ j in atTop,
          envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
        (L : {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
        (Ldisc : ℕ → {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
        (_hmap : ∀ j h, (Ldisc j h : Measure intEpiSpace) =
          P.map (intNaturalEpi μ (n j) (t j) (hq j) (intDuration h.1 (n j))))
        (_hlim : ∀ h, Tendsto (fun j => Ldisc j h) atTop (𝓝 (L h))),
        ∃ C : ℝ, 0 < C ∧ ∀ h : {h : ℚ // 0 < h}, ∀ d : ℝ, |d| ≤ (h.1 : ℝ) →
          ∀ u : ℝ, 1 ≤ u →
            1 - ENNReal.ofReal (Real.exp (-u)) ≤
              (L h : Measure intEpiSpace)
                {E | intEpiReach E 0 d ((h.1 : ℝ) +
                  C * u ^ 2 * (intTimeFactor (h.1 : ℝ) + Real.sqrt |d|))})
    (h_int_pair_tail_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 →
          ∀ n : ℕ, 1 ≤ n → ∀ q w : ℝ, 0 < q → 0 < w → envelopeB μ (1 / 10) 1 n t ≤ K * q → w ≤
            q ^ 2 →
          ∀ a i : ℤ, ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ, |(j : ℝ) / m| ≤ 2 →
          ∀ v : ℝ, 1 ≤ v →
            P {ω | C * q * v ^ 2 * (intTimeFactor ((m : ℝ) / n) +
                Real.sqrt (|(j - t * m) / w|)) <
              |(passageTime ω (vtx a i) (vtx (a + m) (i + j)) : ℝ) -
                m * slopeCost μ ((j : ℝ) / m)|} ≤ ENNReal.ofReal (Real.exp (-v)))
    (h_secondDiff_le_rpow_input_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
        (_hε' : ε < 1 / 2),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ u : ℝ, 0 < u → u ≤ 1 →
          secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε))
    (h_pow_scaleB_le_rpow_input_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ C ξ : ℝ, 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
          ∀ t : ℝ, |t| ≤ 1 → ∀ r : ℝ, 1 ≤ r →
            envelopeB μ (1 / 10) 1 r t ≤ C * r ^ ((1 : ℝ) / 2 - ξ))
    (h_strictConvex_timeConstant_input_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        StrictConvex ℝ {x : Pt 1 | μ.1 x ≤ 1})
    (h_slopeCost_deriv_holder_input_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
        (_hε' : ε < 1 / 2),
        (∀ t : ℝ, |t| ≤ 2 → DifferentiableAt ℝ (slopeCost μ) t) ∧
          ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-2 : ℝ) 2, ∀ t ∈ Icc (-2 : ℝ) 2,
            |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε))
    (h_isC1HolderOnCircle_input_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
        (_hε' : ε < 1 / 2),
        IsC1HolderOnCircle μ (1 / 2 - ε))
    (h_pow_move_save_input_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (κ : ℝ) (_hκ : 0 < κ),
        ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε →
          ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ δ : ℝ, 0 < δ →
          ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
          ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
          ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ : ℤ → ℝ) (t p : ℝ) (ψ : ℤ → ℝ),
          |t| ≤ 3 / 2 → |p - deriv (slopeCost μ) t| ≤ η →
          (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
          let f := fun y : ℤ => -p * y + ψ y
          PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
          ∃ L : ℝ × Config 1 → ℝ≥0∞, Measurable L ∧
            (∫⁻ lag : ℝ, ∫⁻ ω, L (lag, ω) ∂P) ≤ ENNReal.ofReal δ ∧
          ∃ B : Set (ℝ × Config 1), MeasurableSet B ∧
            (volume.prod P) B ≤ ENNReal.ofReal ε ∧
            (∀ᵐ lag : ℝ ∂volume,
              ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
                (∀ᵐ ω ∂P, PowCopyTrace n m I₁ I₂ g₁ g₂ lag ω (copy ω)) ∧
                Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
                (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P ∧
                (∀ᵐ ω ∂P, (∀ ξ : Config 1,
                  powShiftedTwoMin n m (powFill (copy ω) ω ξ) I₁ I₂ g₁ g₂ f lag ≤
                    (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + (L (lag, ω) : EReal)) ∧
                  ((lag, ω) ∉ B → PowSwitch n (4 * m : ℝ) ω I₁ I₂ g₁ g₂ f lag →
                    ENNReal.ofReal p₀ ≤ P {ξ |
                      powShiftedTwoMin n m (powFill (copy ω) ω ξ) I₁ I₂ g₁ g₂ f lag + 2 ≤
                        (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + (L (lag, ω) : EReal)}))))
    (h_int_cell_deficit_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ K H : ℝ, 1 ≤ K → 0 < H → ∃ c A b θ : ℝ, 0 < c ∧ 0 < A ∧ 0 < b ∧ 0 < θ ∧
          ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
          ∀ q w : ℝ, ∀ hq : 0 < q, ∀ hw : 0 < w,
          scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t → envelopeB μ (1 / 10) 1 n t ≤
            K * q →
          (n : ℝ) * secondDiff μ t (w / n) = q →
          ∀ a i : ℤ, ∀ v : ℝ, 1 ≤ v →
            let p := symmSecant μ t (w / n)
            P {ω | ∃ x y : Vertex 1,
              x.1 = a ∧ 0 ≤ (y.1 - a : ℤ) ∧ (y.1 - a : ℝ) ≤ H * n ∧
              intSpace t w hw a (x.2 0) ∈ Icc (i : ℝ) (i + 1) ∧
              intFreeCost μ t p q hq ω x y <
                c * |intSpace t w hw y.1 (y.2 0) - intSpace t w hw a (x.2 0)| - v} ≤
              ENNReal.ofReal (A * Real.exp (-(b * v ^ θ))))
    (h_int_strip_compare_on_window_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
        (hq : ∀ j, 0 < scaleR μ (n j) (t j))
        (a : ℕ → ℤ) (m : ℕ → ℕ) (α β : ℝ) (_hα : 0 < α)
        (_hm : ∀ᶠ j in atTop, α * n j ≤ (m j : ℝ) ∧ (m j : ℝ) ≤ β * n j)
        (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε),
        Tendsto (fun j =>
          let q := scaleR μ (n j) (t j)
          let w := q ^ 2
          let hw := sq_pos_of_pos (hq j)
          let b := a j + (m j : ℤ)
          P {ω | ∃ u v : ℤ, |intSpace (t j) w hw (a j) u| ≤ B ∧
            |intSpace (t j) w hw b v| ≤ B ∧
            (passageTime ω (vtx (a j) u) (vtx b v) : ℝ≥0∞) + ENNReal.ofReal (ε * q) <
              stripTime (a j) b ω (vtx (a j) u) (vtx b v)}) atTop (𝓝 0))
    (h_int_limit_point_integrable_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
        (hq : ∀ j, 0 < scaleR μ (n j) (t j))
        (K : ℝ) (_hK : 1 ≤ K)
        (_hcmp : ∀ᶠ j in atTop,
          envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
        (L : {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
        (Ldisc : ℕ → {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
        (_hmap : ∀ j h, (Ldisc j h : Measure intEpiSpace) =
          P.map (intNaturalEpi μ (n j) (t j) (hq j) (intDuration h.1 (n j))))
        (_hlim : ∀ h, Tendsto (fun j => Ldisc j h) atTop (𝓝 (L h)))
        (γ : ℝ)
        (_hsupport : ∀ h, ∀ᵐ E ∂(L h : Measure intEpiSpace),
          ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z),
        ∀ y : ℝ, |y| ≤ 1 →
          let h : {h : ℚ // 0 < h} := ⟨1, zero_lt_one⟩
          (∀ᵐ E ∂(L h : Measure intEpiSpace), ∃ z : ℝ, intEpiCost E 0 y = (z : EReal)) ∧
            Integrable (fun E => (intEpiCost E 0 y).toReal) (L h : Measure intEpiSpace))
    (h_pow_common_endpoint_input_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (κ : ℝ) (_hκ : 0 < κ),
        ∃ lam₀ : ℝ, 0 < lam₀ ∧ lam₀ ≤ κ ∧ ∀ c₀ : ℝ, 0 < c₀ →
          ∀ (t w p lam : ℕ → ℝ) (i j a : ℕ → ℤ),
          Tendsto (fun n => w n / n) atTop (𝓝 0) →
          (∀ᶠ n in atTop, |t n| ≤ 3 / 2 ∧ (n : ℝ) ^ c₀ ≤ w n ∧
            |p n| ≤ μ.1 (pt2 0 1) - 4 * κ ∧
            (Real.log n) ^ (-4 : ℝ) ≤ lam n ∧ lam n ≤ lam₀ ∧
            |(i n : ℝ)| ≤ w n / 8 ∧ |(j n : ℝ)| ≤ w n / 8 ∧
            i n < j n ∧ |(a n : ℝ) - n * t n| ≤ w n / 8 ∧
            (∀ u : ℝ, |u| ≤ w n / (2 * n) →
              |deriv (slopeCost μ) (t n + u) - p n| ≤ (Real.log n) ^ (-50 : ℝ))) →
          Tendsto (fun n => P {ω | ¬ ∃ y : ℤ,
            let f := fun y : ℤ => -(n * slopeCost μ (t n)) - p n * ((y : ℝ) - n * t n) +
              lam n * |(y : ℝ) - a n|
            ((stripTime 0 n ω (vtx 0 (i n)) (vtx n y) : EReal) + ↑(p n * i n + f y) =
              powPinCost μ n (t n) (p n) (lam n) (i n) (a n) ω) ∧
            ((stripTime 0 n ω (vtx 0 (j n)) (vtx n y) : EReal) + ↑(p n * j n + f y) ≤
              powPinCost μ n (t n) (p n) (lam n) (j n) (a n) ω + 1)}) atTop (𝓝 0))
    (h_pow_scaleR_le_rpow_input_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ C ξ : ℝ, 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
          ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
            scaleR μ s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (K : ℝ) (hK : 1 ≤ K)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : ℚ, 0 < h ∧ ∃ η : ℝ, 0 < η ∧
      ∀ᶠ j in atTop, ENNReal.ofReal η ≤ P (intCheapEvent μ (n (φ j)) (t (φ j)) h η) := by
  exact int_cheap_subseq_of_envelope_le_of_inputs (Adm := @UsefulLaw)
    (@int_limit_supporting_slope_of_useful_of_inputs h_int_free_connect_of_useful
      h_int_limit_point_upper_tail_of_useful h_int_pair_tail_of_useful)
    (fun F _ P _ => int_limit_epi_symmetries F P)
    (@int_zero_hits_indep_of_useful_of_inputs h_secondDiff_le_rpow_input_of_useful
      h_pow_scaleB_le_rpow_input_of_useful h_strictConvex_timeConstant_input_of_useful
      h_slopeCost_deriv_holder_input_of_useful h_isC1HolderOnCircle_input_of_useful
      h_pow_move_save_input_of_useful h_int_cell_deficit_of_useful)
    (@int_limit_low_cost_chains_of_useful_of_inputs h_int_pair_tail_of_useful
      h_int_cell_deficit_of_useful h_int_strip_compare_on_window_of_useful)
    @int_fixed_zero_of_chains @h_int_limit_point_integrable_of_useful
    (@int_pin_of_useful_of_inputs h_strictConvex_timeConstant_input_of_useful
      h_secondDiff_le_rpow_input_of_useful h_slopeCost_deriv_holder_input_of_useful
      h_pow_common_endpoint_input_of_useful h_pow_scaleR_le_rpow_input_of_useful
      h_pow_move_save_input_of_useful)
    (@int_return_pin_profile_of_useful_of_inputs h_int_free_connect_of_useful
      h_int_strip_compare_on_window_of_useful h_int_cell_deficit_of_useful)
    F hexp hU P hP μ hμ K hK n t hn ht hcmp

end FPPCurvature
