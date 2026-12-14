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
import LeanPool.FPPFluctuations.Lattice.IntZeroOpt
import LeanPool.FPPFluctuations.Lattice.IntCells.Finishing
import LeanPool.FPPFluctuations.Lattice.IntZeroSoft.Finishing
import LeanPool.FPPFluctuations.Lattice.ThmD

/-! Unconditional exports for INT-ZERO-OPT. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

theorem int_zero_soft_optimizer_error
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
  exact int_zero_soft_optimizer_error_of_inputs (Adm := fun F _ => F {minWeight F} < 1 / 2)
    (fun F _ => assumptionW_of_atom_lt_half F) @int_cell_deficit @int_zero_soft_samples_converge F
    hexp hatom P hP μ hμ n t hn ht hq K hK hcmp L Ldisc hmap hlim γ hγ hsupport M ξ hM hξ hξ' hnpos
    hcutoff I Y hI hY hneI hneY positive g hg ε hε

end FPPLattice
