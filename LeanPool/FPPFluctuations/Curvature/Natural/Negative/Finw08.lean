/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
public import LeanPool.FPPFluctuations.Lattice.IntNomeetFrame
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPFluctuations.Lattice.IntLaws
public import LeanPool.FPPFluctuations.Lattice.IntZeroSoft.Values
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPFluctuations.Lattice.IntChain.Event
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Support
public import LeanPool.FPPFluctuations.Lattice.IntPinLogic
public import LeanPool.FPPFluctuations.Lattice.IntPinSwitch.Costs
public import LeanPool.FPPFluctuations.Lattice.IntEpiProps
public import LeanPool.FPPFluctuations.Lattice.PowCopy.Defs
import LeanPool.FPPFluctuations.Curvature.Natural.Negative.Nomeet
import LeanPool.FPPFluctuations.Curvature.Natural.Inputs.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Negative.Zero
import LeanPool.FPPFluctuations.Curvature.Natural.Windows.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Negative.SupportChains
import LeanPool.FPPFluctuations.Curvature.Natural.Negative.Pin
import LeanPool.FPPFluctuations.Curvature.Natural.Negative.Return

/-! Unconditional exports for CD-NEGFIN. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- (U)-twin of `FPPLattice.int_nomeet_scale_bounds_of_atom_lt_half`
(`Lattice/IntNomeetScale/Finishing.lean`).
-/
theorem int_nomeet_scale_bounds_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c C ξ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
      ∀ n : ℕ+, ∀ t : ℝ, |t| ≤ 1 →
        c * ((n : ℕ) : ℝ) ^ (1 / 6 : ℝ) ≤ scaleR μ (n : ℕ) t ∧
        scaleR μ (n : ℕ) t ≤ C * ((n : ℕ) : ℝ) ^ (1 / 2 - ξ) := by
  exact @int_nomeet_scale_bounds_of_useful_of_inputs
    @secondDiff_le_rpow_input_of_useful
    @pow_scaleB_le_rpow_input_of_useful
    F _ hexp hU P _ hP μ hμ

/-- (U)-twin of `FPPLattice.int_nomeet_ordered_offers_of_atom_lt_half`
(`Lattice/IntNomeetScale/Finishing.lean`).
-/
theorem int_nomeet_ordered_offers_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ η : ℝ, 0 < η →
      ∀ (h M : ℝ), 0 < h → 10 ≤ M →
      ∀ᶠ n : ℕ+ in atTop, ∀ (t γ ξ : ℝ), |t| ≤ 1 → |γ| ≤ 1 →
      ∀ (Y : Set ℝ) (a b d e : ℝ), a ≤ b → b < d → d ≤ e →
        let N := intNomeetLength n h
        let p := intNomeetTilt μ n t γ
        let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) Y
        2 ≤ N ∧ |p| ≤ μ.val (pt2 0 1) - 4 * κ ∧
        |p - deriv (slopeCost μ) t| ≤ η ∧
        (∀ i j : ℤ, |(K.F i + p * i) - (K.F j + p * j)| ≤ η * |(i : ℝ) - j|) ∧
        PowOrderedOffers μ κ K.I₁ K.I₂ K.G₁ K.G₂ K.F := by
  exact @int_nomeet_ordered_offers_of_useful_of_inputs
    @strictConvex_timeConstant_input_of_useful
    @secondDiff_le_rpow_input_of_useful
    @slopeCost_deriv_holder_input_of_useful
    F _ hexp hU P _ hP μ hμ

/-- (U)-twin of `FPPLattice.int_nomeet_ordered_prefixes_of_atom_lt_half`
(`Lattice/IntNomeetSeparation/Finishing.lean`).
-/
theorem int_nomeet_ordered_prefixes_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (ξ h M a b d e u v : ℝ) (hξ : 0 < ξ) (hh : 0 < h) (hM : 10 ≤ M)
    (hab : a ≤ b) (hbd : b < d) (hde : d ≤ e) (huv : u ≤ v) :
    ∃ c₁ c₂ δ₁ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < δ₁ ∧ δ₁ ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ+ in atTop, ∀ (t γ δ : ℝ),
      |t| ≤ 1 → |γ| ≤ 1 → 0 < δ → δ ≤ δ₁ →
      let q := scaleR μ (n : ℕ) t
      let w := q ^ 2
      let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) (Icc u v)
      ∃ H : Set (Config 1), MeasurableSet H ∧ P H ≤ ENNReal.ofReal ε ∧
      ∀ ω ∉ H, ∀ c ∈ intNomeetLagWindow q δ, ∀ j ∈ K.I₂,
        Metric.infDist ((j : ℝ) / w) (Icc d e) < (d - b) / 8 →
        c₁ * q ≤ K.G₁ j - (K.G₂ j + c) ∧
        K.A₂ ω c (vtx 0 j) < K.A₁ ω (vtx 0 j) ∧
        (∀ (z : Vertex 1) (i : ℤ), i ∈ K.I₁ →
          K.A₁ ω z = ((stripTime 0 K.N ω (vtx 0 i) z : EReal) + ↑(K.G₁ i)) →
          K.A₁ ω z < K.A₂ ω c z → c₂ * w ≤ (j : ℝ) - i) := by
  exact @int_nomeet_ordered_prefixes_of_useful_of_inputs
    @secondDiff_le_rpow_input_of_useful
    @pow_scaleB_le_rpow_input_of_useful
    @strictConvex_timeConstant_input_of_useful
    @slopeCost_deriv_holder_input_of_useful
    F _ hexp hU P _ hP μ hμ ξ h M a b d e u v hξ hh hM hab hbd hde huv

/-- (U)-twin of `FPPLattice.int_nomeet_switch_of_atom_lt_half`
(`Lattice/IntNomeetSeparation/Finishing.lean`).
-/
theorem int_nomeet_switch_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (ξ h M a b d e u v : ℝ) (hξ : 0 < ξ) (hh : 0 < h) (hM : 10 ≤ M)
    (hab : a ≤ b) (hbd : b < d) (hde : d ≤ e) (huv : u ≤ v) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε →
      ∀ m : ℕ, ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
      ∀ᶠ n : ℕ+ in atTop, ∀ (t γ : ℝ), |t| ≤ 1 → |γ| ≤ 1 →
        let q := scaleR μ (n : ℕ) t
        let N := intNomeetLength n h
        let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) (Icc u v)
        let E := intNomeetMeet μ n t γ h ξ M δ a b d e u v hab hde huv
        let W := intNomeetLagWitness K E
        W ⊆ intNomeetLagWindow q δ ×ˢ (univ : Set (Config 1)) ∧
        ∃ H : Set (ℝ × Config 1), MeasurableSet H ∧ (volume.prod P) H ≤ ENNReal.ofReal ε ∧
          ∀ z ∈ W \ H, PowSwitch N (4 * m : ℝ) z.2 K.I₁ K.I₂ K.G₁ K.G₂ K.F z.1 := by
  exact @int_nomeet_switch_of_useful_of_inputs
    @secondDiff_le_rpow_input_of_useful
    @pow_scaleB_le_rpow_input_of_useful
    @strictConvex_timeConstant_input_of_useful
    @slopeCost_deriv_holder_input_of_useful
    F _ hexp hU P _ hP μ hμ ξ h M a b d e u v hξ hh hM hab hbd hde huv

/-- (U)-twin of `FPPLattice.int_nomeet_domain_comparison_of_atom_lt_half`
(`Lattice/IntNomeetDomain/Finishing.lean`).
-/
theorem int_nomeet_domain_comparison_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (C ξ : ℝ) (hC : 0 < C) (hξ : 0 < ξ) (hξ' : ξ ≤ 1 / 6)
    (hupper : ∀ n : ℕ+, ∀ t : ℝ, |t| ≤ 1 →
      scaleR μ (n : ℕ) t ≤ C * ((n : ℕ) : ℝ) ^ (1 / 2 - ξ))
    (h M a b d e u v : ℝ) (hh : 0 < h) (hM : 10 ≤ M)
    (hab : a ≤ b) (hbd : b < d) (hde : d ≤ e) (huv : u ≤ v)
    (m k : ℕ) :
    ∀ᶠ n : ℕ+ in atTop, ∀ (t γ δ : ℝ), |t| ≤ 1 → |γ| ≤ 1 → 0 < δ → δ ≤ 1 →
      let q := scaleR μ (n : ℕ) t
      let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) (Icc u v)
      let K' := intNomeetCompetition μ n t γ h ξ M m (Icc a b) (Icc d e) (Icc u v)
      ∀ c ∈ intNomeetLagWindow q δ,
        |intNomeetMean P K' c - intNomeetMean P K c| ≤ (((n : ℕ) : ℝ) ^ k)⁻¹ := by
  exact @int_nomeet_domain_comparison_of_useful_of_inputs
    @strictConvex_timeConstant_input_of_useful
    @isC1HolderOnCircle_input_of_useful
    @secondDiff_le_rpow_input_of_useful
    @slopeCost_deriv_holder_input_of_useful
    F _ hexp hU P _ hP μ hμ C ξ hC hξ hξ' hupper h M a b d e u v hh hM hab hbd hde huv m k

/-- (U)-twin of `FPPLattice.int_nomeet_integrated_saving_of_atom_lt_half`
(`Lattice/IntNomeetSave/Finishing.lean`).
-/
theorem int_nomeet_integrated_saving_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (ξ h M a b d e u v : ℝ) (hξ : 0 < ξ) (hh : 0 < h) (hM : 10 ≤ M)
    (hab : a ≤ b) (hbd : b < d) (hde : d ≤ e) (huv : u ≤ v) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε →
      ∃ s : ℝ, 0 < s ∧ ∀ τ : ℝ, 0 < τ → ∃ m₀ : ℕ, 1 ≤ m₀ ∧
      ∀ m : ℕ, m₀ ≤ m → ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
      ∀ᶠ n : ℕ+ in atTop, ∀ (t γ : ℝ), |t| ≤ 1 → |γ| ≤ 1 →
        let q := scaleR μ (n : ℕ) t
        let N := intNomeetLength n h
        let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) (Icc u v)
        let E := intNomeetMeet μ n t γ h ξ M δ a b d e u v hab hde huv
        let L := intNomeetLagWindow q δ
        ∃ (ℓ : ℝ → ℝ≥0∞) (G : Set (ℝ × Config 1)),
          Measurable ℓ ∧ (∫⁻ c, ℓ c) ≤ ENNReal.ofReal τ ∧
          MeasurableSet G ∧ G ⊆ intNomeetLagWitness K E ∧
          s * ((P E).toReal - ε) ≤ ∫ c in L, s * (P {ω | (c, ω) ∈ G}).toReal ∧
          (∀ᵐ c ∂volume,
            intNomeetShiftedMean P N m K c - intNomeetMean P K c +
              s * (P {ω | (c, ω) ∈ G}).toReal ≤ (ℓ c).toReal) := by
  exact @int_nomeet_integrated_saving_of_useful_of_inputs
    @pow_move_save_input_of_useful
    @strictConvex_timeConstant_input_of_useful
    @secondDiff_le_rpow_input_of_useful
    @slopeCost_deriv_holder_input_of_useful
    @pow_scaleB_le_rpow_input_of_useful
    F _ hexp hU P _ hP μ hμ ξ h M a b d e u v hξ hh hM hab hbd hde huv

/-- (U)-twin of `FPPLattice.int_nomeet_of_atom_lt_half` (`Lattice/IntNomeetFinal/Finishing.lean`).
-/
theorem int_nomeet_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C ξ : ℝ, 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
      (∀ n : ℕ+, ∀ t : ℝ, |t| ≤ 1 →
        scaleR μ (n : ℕ) t ≤ C * ((n : ℕ) : ℝ) ^ (1 / 2 - ξ)) ∧
      ∀ (h M a b d e u v : ℝ), 0 < h → 10 ≤ M →
        ∀ (hab : a ≤ b) (hde : d ≤ e) (huv : u ≤ v), b < d →
        ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧
          ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
          ∀ (t γ : ℕ+ → ℝ), (∀ n, |t n| ≤ 1) → (∀ n, |γ n| ≤ 1) →
          Filter.limsup
            (fun n => P (intNomeetMeet μ n (t n) (γ n) h ξ M δ a b d e u v hab hde huv))
            atTop ≤ ENNReal.ofReal ε := by
  exact @int_nomeet_of_useful_of_inputs
    @secondDiff_le_rpow_input_of_useful
    @pow_scaleB_le_rpow_input_of_useful
    @strictConvex_timeConstant_input_of_useful
    @slopeCost_deriv_holder_input_of_useful
    @isC1HolderOnCircle_input_of_useful
    @pow_move_save_input_of_useful
    F _ hexp hU P _ hP μ hμ

/-- (U)-twin of `FPPLattice.int_zero_soft_samples_converge` (`Lattice/IntZeroSoft/Finishing.lean`).
-/
theorem int_zero_soft_samples_converge_of_useful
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
  exact @int_zero_soft_samples_converge_of_useful_of_inputs
    @int_cell_deficit_of_useful
    F _ hexp hU P _ hP μ hμ n t hn ht hq K hK hcmp L Ldisc hmap hlim γ hγ hsupport M ξ hM hξ hξ'
      hnpos hcutoff I J Y hI hJ hY hneI hneJ hneY

/-- (U)-twin of `FPPLattice.int_zero_soft_optimizer_error` (`Lattice/IntZeroOpt/Finishing.lean`). -/
theorem int_zero_soft_optimizer_error_of_useful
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
  exact @int_zero_soft_optimizer_error_of_useful_of_inputs
    @int_cell_deficit_of_useful
    F _ hexp hU P _ hP μ hμ n t hn ht hq K hK hcmp L Ldisc hmap hlim γ hγ hsupport M ξ hM hξ hξ'
      hnpos hcutoff I Y hI hY hneI hneY positive g hg ε hε

/-- (U)-twin of `FPPLattice.int_zero_hits_indep` (`Lattice/IntZeroInd/Finishing.lean`). -/
theorem int_zero_hits_indep_of_useful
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
  exact @int_zero_hits_indep_of_useful_of_inputs
    @secondDiff_le_rpow_input_of_useful
    @pow_scaleB_le_rpow_input_of_useful
    @strictConvex_timeConstant_input_of_useful
    @slopeCost_deriv_holder_input_of_useful
    @isC1HolderOnCircle_input_of_useful
    @pow_move_save_input_of_useful
    @int_cell_deficit_of_useful
    F _ hexp hU P _ hP μ hμ K hK n t hn ht hq hcmp L Ldisc hmap hlim γ hγ hsupport

/-- (U)-twin of `FPPLattice.int_support_point_connection` (`Lattice/IntSupportJoin/Finishing.lean`).
-/
theorem int_support_point_connection_of_useful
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
    (h : {h : ℚ // 0 < h}) (E : intEpiSpace)
    (hE : E ∈ (L h : Measure intEpiSpace).support)
    (x y z : ℝ) (hreach : intEpiReach E x y z)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ τ : ℚ, 0 < τ ∧ ∃ p : ℝ, 0 < p ∧
      ∀ᶠ j in atTop, ∀ a i : ℤ,
        let m := intDuration (h.val + 2 * τ) (n j)
        let q := scaleR μ (n j) (t j)
        let w := q ^ 2
        let b := symmSecant μ (t j) (w / n j)
        let u := vtx a i
        let v := vtx (a + m) (i + round ((m : ℝ) * t j + (y - x) * w))
        ENNReal.ofReal p ≤ P {ω | intFreeCost μ (t j) b q (hq j) ω u v ≤ z + ε} := by
  exact @int_support_point_connection_of_useful_of_inputs
    @int_free_connect_of_useful
    F _ hexp hU P _ hP μ hμ n t hn ht hq K hK hcmp L Ldisc hmap hlim h E hE x y z hreach ε hε

/-- (U)-twin of `FPPLattice.int_limit_supporting_slope` (`Lattice/IntSupport/Finishing.lean`). -/
theorem int_limit_supporting_slope_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (K : ℝ) (hK : 1 ≤ K)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
    (hneg : intNoNegative P μ n t)
    (L : {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (Ldisc : ℕ → {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j h, (Ldisc j h : Measure intEpiSpace) =
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (intDuration h.val (n j))))
    (hlim : ∀ h, Tendsto (fun j => Ldisc j h) atTop (𝓝 (L h))) :
    ∃ γ : ℝ, |γ| ≤ 1 ∧ ∀ h, ∀ᵐ E ∂(L h : Measure intEpiSpace),
      ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z := by
  exact @int_limit_supporting_slope_of_useful_of_inputs
    @int_free_connect_of_useful
    @int_limit_point_upper_tail_of_useful
    @int_pair_tail_of_useful
    F _ hexp hU P _ hP μ hμ K hK n t hn ht hq hcmp hneg L Ldisc hmap hlim

/-- (U)-twin of `FPPLattice.int_discrete_low_cost_chains`
(`Lattice/IntChainDiscrete/Finishing.lean`).
-/
theorem int_discrete_low_cost_chains_of_useful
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
    (γ : ℝ) (hγ : |γ| ≤ 1) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → Even k →
      ∃ B : ℝ, 0 < B ∧ ∀ᶠ l in atTop,
        let q := scaleR μ (n l) (t l)
        let w := q ^ 2
        let hw := sq_pos_of_pos (hq l)
        let b := symmSecant μ (t l) (w / n l)
        ENNReal.ofReal (3 / 4 : ℝ) ≤ P {ω |
          ∃ (u : Fin (k + 1) → ℤ) (z : Fin k → ℝ) (a : Fin (k + 1) → ℤ),
            let x := fun i : Fin (k + 1) => intSpace (t l) w hw ((i : ℕ) * n l) (u i)
            u 0 = 0 ∧ u (Fin.last k) = round ((k : ℝ) * n l * t l) ∧
            a 0 = 0 ∧ intEpiChainInCells a x ∧ intVariation a ≤ D * k ∧
            (∀ i, |z i| ≤ B ∧ intEpiReach
              (intGridEpi μ (t l) b q w (hq l) hw ((i : ℕ) * n l)
                (((i : ℕ) + 1) * n l) ω)
              (x i.castSucc) (x i.succ) (z i + γ * (x i.succ - x i.castSucc))) ∧
            ∑ i : Fin k, z i ≤ A * Real.sqrt k} := by
  exact @int_discrete_low_cost_chains_of_useful_of_inputs
    @int_pair_tail_of_useful
    @int_cell_deficit_of_useful
    @int_strip_compare_on_window_of_useful
    F _ hexp hU P _ hP μ hμ n t hn ht hq K hK hcmp γ hγ

/-- (U)-twin of `FPPLattice.int_limit_low_cost_chains` (`Lattice/IntChain/Finishing.lean`). -/
theorem int_limit_low_cost_chains_of_useful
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
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → Even k →
      ENNReal.ofReal (1 / 2 : ℝ) ≤
        Measure.pi (fun _ : Fin k => (L : Measure intEpiSpace)) (intEpiChainEvent k γ A D) := by
  exact @int_limit_low_cost_chains_of_useful_of_inputs
    @int_pair_tail_of_useful
    @int_cell_deficit_of_useful
    @int_strip_compare_on_window_of_useful
    F _ hexp hU P _ hP μ hμ K hK n t hn ht hq hcmp L Ldisc hmap hlim γ hγ hsupport

/-- (U)-twin of `FPPLattice.int_pin_switch_lag_mass` (`Lattice/IntPinSwitch/Finishing.lean`). -/
theorem int_pin_switch_lag_mass_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ Λ →
    ∀ (m : ℕ) (n : ℕ → ℕ) (t : ℕ → ℝ), Tendsto n atTop atTop → (∀ j, |t j| ≤ 1) →
    ∀ h : ℚ, 1 ≤ h → h ≤ 2 → ∀ γ : ℝ, |γ| ≤ 1 →
    ∀ r v₀ : ℝ, 0 < r → r < 1 →
    ∀ (H : ℕ → ℝ), Tendsto (fun j => H j / scaleR μ (n j) (t j) ^ 2) atTop (𝓝 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      let N := intDuration h (n j)
      let q := scaleR μ (n j) (t j)
      let p := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
      let W := scaleR μ (n j) (t j) ^ 2
      ∀ i a : ℤ, |(a : ℝ) - t j * N - v₀ * W| ≤ r * W →
        -(r * W / 2) ≤ (i : ℝ) → (i : ℝ) ≤ -(r * W / 4) →
        let C := intPinCompetition μ N (t j) p lam i a
        let E := intPinSmallEvent μ N (t j) p lam (H j) i a ∩
          intPinSmallEvent μ N (t j) p lam (H j) 0 a
        (volume.prod P) {s : ℝ × Config 1 | s ∈ intNomeetLagWitness C E ∧
          ¬ PowSwitch N (4 * m : ℝ) s.2 C.I₁ C.I₂ C.G₁ C.G₂ C.F s.1} ≤ ENNReal.ofReal ε := by
  exact @int_pin_switch_lag_mass_of_useful_of_inputs
    @strictConvex_timeConstant_input_of_useful
    @pow_common_endpoint_input_of_useful
    @pow_scaleR_le_rpow_input_of_useful
    @secondDiff_le_rpow_input_of_useful
    @slopeCost_deriv_holder_input_of_useful
    F _ hexp hU P _ hP μ hμ

/-- (U)-twin of `FPPLattice.int_pin_clipped_gain` (`Lattice/IntPinGain/Finishing.lean`). -/
theorem int_pin_clipped_gain_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ m : ℕ, 0 < m ∧ ∃ bGain Λ : ℝ, 0 < bGain ∧ 0 < Λ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ Λ →
    ∀ (n : ℕ → ℕ) (t : ℕ → ℝ), Tendsto n atTop atTop → (∀ j, |t j| ≤ 1) →
    ∀ h : ℚ, 1 ≤ h → h ≤ 2 → ∀ γ : ℝ, |γ| ≤ 1 →
    ∀ r v₀ : ℝ, 0 < r → r < 1 →
    ∀ (H : ℕ → ℝ), Tendsto H atTop atTop →
    Tendsto (fun j => H j / scaleR μ (n j) (t j) ^ 2) atTop (𝓝 0) →
    (∀ᶠ j in atTop,
      let N := intDuration h (n j)
      let q := scaleR μ (n j) (t j)
      let p := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
      let Fpin := fun i a ω => powPinCost μ N (t j) p lam i a ω
      ∀ i a : ℤ, (i, a) ∈ intPinBox (n j) N μ (t j) r v₀ →
        ENNReal.ofReal (0.95 : ℝ) ≤
          P {ω | Fpin i a ω ∈ Icc ((-(H j) / 4 : ℝ) : EReal) ((H j / 4 : ℝ) : EReal)}) →
    ∀ᶠ j in atTop,
      let N := intDuration h (n j)
      let q := scaleR μ (n j) (t j)
      let p := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
      let Fpin := fun i a ω => powPinCost μ N (t j) p lam i a ω
      let W := scaleR μ (n j) (t j) ^ 2
      ∀ i a : ℤ, |(a : ℝ) - t j * N - v₀ * W| ≤ r * W →
        -(r * W / 2) ≤ (i : ℝ) → (i : ℝ) ≤ -(r * W / 4) →
        (∫ ω, intLagCost (H j) (Fpin (i - (m : ℤ)) (a - (m : ℤ)) ω) (Fpin 0 a ω) ∂P) +
          bGain ≤ ∫ ω, intLagCost (H j) (Fpin i a ω) (Fpin 0 a ω) ∂P := by
  exact @int_pin_clipped_gain_of_useful_of_inputs
    @strictConvex_timeConstant_input_of_useful
    @secondDiff_le_rpow_input_of_useful
    @slopeCost_deriv_holder_input_of_useful
    @pow_common_endpoint_input_of_useful
    @pow_scaleR_le_rpow_input_of_useful
    @pow_move_save_input_of_useful
    F _ hexp hU P _ hP μ hμ

/-- (U)-twin of `FPPLattice.int_pin_of_atom_lt_half` (`Lattice/IntPin/Finishing.lean`). -/
theorem int_pin_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ lam c : ℝ, 0 < lam ∧ 0 < c ∧
    ∀ (n : ℕ → ℕ) (t : ℕ → ℝ), Tendsto n atTop atTop → (∀ j, |t j| ≤ 1) →
    (∀ j, 0 < scaleR μ (n j) (t j)) →
    ∀ h : ℚ, 1 ≤ h → h ≤ 2 → ∀ γ : ℝ, |γ| ≤ 1 →
    ∀ r v₀ : ℝ, 0 < r → r < 1 →
    ∀ (H : ℕ → ℝ), Tendsto H atTop atTop →
    Tendsto (fun j => H j / scaleR μ (n j) (t j) ^ 2) atTop (𝓝 0) →
    (∀ᶠ j in atTop,
      let N := intDuration h (n j)
      let q := scaleR μ (n j) (t j)
      let p := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
      let Fpin := fun i a ω => powPinCost μ N (t j) p lam i a ω
      ∀ i a : ℤ, (i, a) ∈ intPinBox (n j) N μ (t j) r v₀ →
        ENNReal.ofReal (0.95 : ℝ) ≤
          P {ω | Fpin i a ω ∈ Icc ((-(H j) / 4 : ℝ) : EReal) ((H j / 4 : ℝ) : EReal)}) →
    ∀ᶠ j in atTop, c * r * scaleR μ (n j) (t j) ^ 2 ≤ H j ^ 2 := by
  exact @int_pin_of_useful_of_inputs
    @strictConvex_timeConstant_input_of_useful
    @secondDiff_le_rpow_input_of_useful
    @slopeCost_deriv_holder_input_of_useful
    @pow_common_endpoint_input_of_useful
    @pow_scaleR_le_rpow_input_of_useful
    @pow_move_save_input_of_useful
    F _ hexp hU P _ hP μ hμ

/-- (U)-twin of `FPPLattice.int_return_pin_lower_tail` (`Lattice/IntReturnLower/Finishing.lean`). -/
theorem int_return_pin_lower_tail_of_useful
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
    (h : {h : ℚ // 0 < h}) (γ v₀ lam r : ℝ)
    (hγ : |γ| ≤ 1) (hlam : 0 < lam) (hr : 0 < r)
    (hs : ∀ᵐ E ∂(L h : Measure intEpiSpace),
      ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z) :
    Tendsto (fun j =>
      let N := intDuration h.val (n j)
      let q := scaleR μ (n j) (t j)
      let p := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
      P {ω | ∃ i a : ℤ, (i, a) ∈ intPinBox (n j) N μ (t j) r v₀ ∧
        powPinCost μ N (t j) p lam i a ω < ((-r * q : ℝ) : EReal)})
      atTop (𝓝 0) := by
  exact @int_return_pin_lower_tail_of_useful_of_inputs
    @int_cell_deficit_of_useful
    F _ hexp hU P _ hP μ hμ n t hn ht hq K hK hcmp L Ldisc hmap hlim h γ v₀ lam r hγ hlam hr hs

/-- (U)-twin of `FPPLattice.int_return_pin_profile` (`Lattice/IntReturnPin/Finishing.lean`). -/
theorem int_return_pin_profile_of_useful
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
  exact @int_return_pin_profile_of_useful_of_inputs
    @int_free_connect_of_useful
    @int_strip_compare_on_window_of_useful
    @int_cell_deficit_of_useful
    F _ hexp hU P _ hP μ hμ n t hn ht hq K hK hcmp L Ldisc hmap hlim γ v σ C r₀ hγ hσ hC hr₀
      hsupport hmean

/-- (U)-twin of `FPPLattice.int_cheap_subseq_of_envelope_le` (`Lattice/IntReturn/Finishing.lean`).
-/
theorem int_cheap_subseq_of_envelope_le_of_useful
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
  exact @int_cheap_subseq_of_envelope_le_of_useful_of_inputs
    @int_free_connect_of_useful
    @int_limit_point_upper_tail_of_useful
    @int_pair_tail_of_useful
    @secondDiff_le_rpow_input_of_useful
    @pow_scaleB_le_rpow_input_of_useful
    @strictConvex_timeConstant_input_of_useful
    @slopeCost_deriv_holder_input_of_useful
    @isC1HolderOnCircle_input_of_useful
    @pow_move_save_input_of_useful
    @int_cell_deficit_of_useful
    @int_strip_compare_on_window_of_useful
    @int_limit_point_integrable_of_useful
    @pow_common_endpoint_input_of_useful
    @pow_scaleR_le_rpow_input_of_useful
    F _ hexp hU P _ hP μ hμ K hK n t hn ht hcmp

end FPPCurvature
