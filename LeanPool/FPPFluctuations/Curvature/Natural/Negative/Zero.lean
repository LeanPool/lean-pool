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
public import LeanPool.FPPFluctuations.Lattice.IntLaws
public import LeanPool.FPPFluctuations.Lattice.IntZeroSoft.Values
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import LeanPool.FPPFluctuations.Curvature.Natural.Inputs.Upper
import LeanPool.FPPFluctuations.Curvature.Natural.Negative.Nomeet
import LeanPool.FPPFluctuations.Lattice.IntZeroInd
import LeanPool.FPPFluctuations.Lattice.IntZeroOpt
import LeanPool.FPPFluctuations.Lattice.IntZeroSoft

/-! Soft samples and independence of zero-cost hits under (U). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- Conditional (U)-twin of `FPPLattice.int_zero_soft_samples_converge`
(`Lattice/IntZeroSoft/Finishing.lean`).
-/
theorem int_zero_soft_samples_converge_of_useful_of_inputs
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
    (L : ProbabilityMeasure intEpiSpace) (Ldisc : ℕ → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j, (Ldisc j : Measure intEpiSpace) =
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (n j)))
    (hlim : Tendsto Ldisc atTop (𝓝 L))
    (γ : ℝ) (hγ : |γ| ≤ 1)
    (hsupport : ∀ᵐ E ∂(L : Measure intEpiSpace),
      ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z)
    (M ξ : ℝ) (hM : 10 ≤ M) (hξ : 0 < ξ) (hξ' : ξ ≤ 1 / 6)
    (hnpos : ∀ j, 0 < n j)
    (hcutoff : Tendsto (fun j =>
      (intNomeetCutoff (⟨n j, hnpos j⟩ : ℕ+) ξ : ℝ) / scaleR μ (n j) (t j) ^ 2)
      atTop atTop)
    (I J Y : Set ℝ) (hI : IsCompact I) (hJ : IsCompact J) (hY : IsCompact Y)
    (hneI : I.Nonempty) (hneJ : J.Nonempty) (hneY : Y.Nonempty) :
    ∃ (V : ProbabilityMeasure (EReal × EReal)) (Vdisc : ℕ → ProbabilityMeasure (EReal × EReal)),
      (V : Measure (EReal × EReal)) = (L : Measure intEpiSpace).map
        (fun E => (intZeroSoftValue E I Y hneI hneY γ M, intZeroSoftValue E J Y hneJ hneY γ M)) ∧
      (∀ j, (Vdisc j : Measure (EReal × EReal)) = P.map (fun ω =>
        (intZeroSoftSample μ ⟨n j, hnpos j⟩ (t j) γ ξ M true I Y hneI hneY (hq j) ω,
         intZeroSoftSample μ ⟨n j, hnpos j⟩ (t j) γ ξ M false J Y hneJ hneY (hq j) ω))) ∧
      Tendsto Vdisc atTop (𝓝 V) := by
  exact int_zero_soft_samples_converge_of_inputs (Adm := @UsefulLaw)
    @h_int_cell_deficit_of_useful F hexp hU P hP μ hμ n t hn ht hq K hK hcmp L Ldisc hmap hlim γ hγ
    hsupport M ξ hM hξ hξ' hnpos hcutoff I J Y hI hJ hY hneI hneJ hneY

/-- Conditional (U)-twin of `FPPLattice.int_zero_soft_optimizer_error`
(`Lattice/IntZeroOpt/Finishing.lean`).
-/
theorem int_zero_soft_optimizer_error_of_useful_of_inputs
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
    (L : ProbabilityMeasure intEpiSpace) (Ldisc : ℕ → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j, (Ldisc j : Measure intEpiSpace) =
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (n j)))
    (hlim : Tendsto Ldisc atTop (𝓝 L))
    (γ : ℝ) (hγ : |γ| ≤ 1)
    (hsupport : ∀ᵐ E ∂(L : Measure intEpiSpace),
      ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z)
    (M ξ : ℝ) (hM : 10 ≤ M) (hξ : 0 < ξ) (hξ' : ξ ≤ 1 / 6)
    (hnpos : ∀ j, 0 < n j)
    (hcutoff : Tendsto (fun j =>
      (intNomeetCutoff (⟨n j, hnpos j⟩ : ℕ+) ξ : ℝ) / scaleR μ (n j) (t j) ^ 2)
      atTop atTop)
    (I Y : Set ℝ) (hI : IsCompact I) (hY : IsCompact Y)
    (hneI : I.Nonempty) (hneY : Y.Nonempty) (positive : Bool)
    (g : ℝ) (hg : 0 < g) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      Filter.limsup (fun j =>
        let m : ℕ+ := ⟨n j, hnpos j⟩
        let q := scaleR μ (n j) (t j)
        let w := q ^ 2
        let hw := sq_pos_of_pos (hq j)
        let b := intNomeetTilt μ m (t j) γ
        let N := intNomeetLength m 1
        let e := if positive then intNomeetPerturbation m else -intNomeetPerturbation m
        P {ω |
          let f := intZeroSoftSample μ m (t j) γ ξ M positive I Y hneI hneY (hq j) ω
          f < (δ : EReal) ∧ (f < ((-δ : ℝ) : EReal) ∨
            ¬ ∃ (i y : ℤ) (p : (latticeGraph 1).Walk (vtx 0 i) (vtx N y)),
              |i| ≤ (intNomeetCutoff m ξ : ℤ) ∧
              Metric.infDist (intSpace (t j) w hw 0 i) I < g / 8 ∧
              p.IsPath ∧ IsStripWalk 0 N p ∧
              (intSoftPathCost μ (t j) b q w M e (hq j) hw N I Y hneI hneY ω p : EReal) = f)})
        atTop ≤ ENNReal.ofReal ε := by
  exact int_zero_soft_optimizer_error_of_inputs (Adm := @UsefulLaw)
    @assumptionW_input_of_useful @h_int_cell_deficit_of_useful
    (@int_zero_soft_samples_converge_of_useful_of_inputs h_int_cell_deficit_of_useful)
    F hexp hU P hP μ hμ n t hn ht hq K hK hcmp L Ldisc hmap hlim γ hγ hsupport M ξ hM hξ hξ' hnpos
    hcutoff I Y hI hY hneI hneY positive g hg ε hε

/-- Conditional (U)-twin of `FPPLattice.int_zero_hits_indep` (`Lattice/IntZeroInd/Finishing.lean`).
-/
theorem int_zero_hits_indep_of_useful_of_inputs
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
        StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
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
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (K : ℝ) (hK : 1 ≤ K)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
    (L : ProbabilityMeasure intEpiSpace) (Ldisc : ℕ → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j, (Ldisc j : Measure intEpiSpace) =
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (n j)))
    (hlim : Tendsto Ldisc atTop (𝓝 L)) (γ : ℝ) (hγ : |γ| ≤ 1)
    (hsupport : ∀ᵐ E ∂(L : Measure intEpiSpace),
      ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z) :
    ∀ a b c d e f : ℝ, a ≤ b → b < c → c ≤ d → e ≤ f →
      let A := {E : intEpiSpace | intEpiHit E (Icc a b) (Icc e f) γ 0}
      let B := {E : intEpiSpace | intEpiHit E (Icc c d) (Icc e f) γ 0}
      (L : Measure intEpiSpace) (A ∩ B) = (L : Measure intEpiSpace) A * (L : Measure intEpiSpace) B
        := by
  exact int_zero_hits_indep_of_inputs (Adm := @UsefulLaw)
    (@int_nomeet_of_useful_of_inputs h_secondDiff_le_rpow_input_of_useful
      h_pow_scaleB_le_rpow_input_of_useful h_strictConvex_timeConstant_input_of_useful
      h_slopeCost_deriv_holder_input_of_useful h_isC1HolderOnCircle_input_of_useful
      h_pow_move_save_input_of_useful)
    (@int_zero_soft_optimizer_error_of_useful_of_inputs h_int_cell_deficit_of_useful)
    (@int_zero_soft_samples_converge_of_useful_of_inputs h_int_cell_deficit_of_useful)
    F hexp hU P hP μ hμ K hK n t hn ht hq hcmp L Ldisc hmap hlim γ hγ hsupport

end FPPCurvature
