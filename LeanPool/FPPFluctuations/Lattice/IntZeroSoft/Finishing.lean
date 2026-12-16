/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntZeroSoft.Values
public import LeanPool.FPPFluctuations.Lattice.IntLaws
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
import LeanPool.FPPFluctuations.Lattice.IntZeroSoft
import LeanPool.FPPFluctuations.Lattice.IntCells.Finishing

/-! Unconditional exports for INT-ZERO-SOFT. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

theorem int_zero_soft_samples_converge
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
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
  exact int_zero_soft_samples_converge_of_inputs (Adm := fun F _ => F {minWeight F} < 1 / 2)
    @int_cell_deficit F hexp hatom P hP μ hμ n t hn ht
    hq K hK hcmp L Ldisc hmap hlim γ hγ hsupport M ξ hM hξ hξ' hnpos hcutoff I J Y hI hJ hY hneI
    hneJ hneY

end FPPLattice
