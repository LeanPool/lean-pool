/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
public import LeanPool.FPPFluctuations.Lattice.RegSoft.Defs
public import LeanPool.FPPFluctuations.Lattice.RegStop
import LeanPool.FPPFluctuations.Lattice.IntConnectFin
import LeanPool.FPPFluctuations.Lattice.RegConnection.Finishing
import LeanPool.FPPFluctuations.Lattice.RegLow.Finishing
import LeanPool.FPPFluctuations.Lattice.RegMean.Finishing
import LeanPool.FPPFluctuations.Lattice.RegSoft

/-! Unconditional exports for REG-SOFT. -/

public section

namespace FPPLattice

open CurvatureVariance Filter MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal Topology BigOperators

theorem reg_soft_mean_and_deficit_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ a₀ M c C : ℝ, 0 < a₀ ∧ M > 2 * a₀ + 1 ∧ 0 < c ∧ 0 < C ∧
      ∃ (N : ℕ) (_hN : 2 ≤ N),
      ∀ t : ℝ, |t| ≤ 1 → ∀ (s : ℕ) (_hs : N ≤ s), ∀ h : ℝ, ∀ a a' : ℤ, |a' - a| = s →
        let b := deriv (slopeCost μ) t
        let q := scaleR μ s t
        let hq : 0 < q := (scaleR_spec μ (by exact_mod_cast (show 0 < s by omega)) t).1
        let G := fun ω => (regSoft μ t b M h q hq a a' ω).toReal
        let Z := fun ω => (regDeficit μ t b a₀ h q hq a a' ω).toReal
        (∀ᵐ ω ∂P,
          ⊥ < regSoft μ t b M h q hq a a' ω ∧ regSoft μ t b M h q hq a a' ω < ⊤ ∧
          regDeficit μ t b a₀ h q hq a a' ω < ⊤ ∧ 0 ≤ Z ω ∧ -Z ω ≤ G ω) ∧
        Integrable G P ∧ Integrable (fun ω => (G ω) ^ 2) P ∧
        Integrable (fun ω => Real.exp (c * Z ω)) P ∧
        c ≤ (∫ ω, G ω ∂P) ∧ (∫ ω, (G ω) ^ 2 ∂P) ≤ C ∧
        (∫ ω, Real.exp (c * Z ω) ∂P) ≤ C := by
  exact reg_soft_mean_and_deficit_of_atom_lt_half_of_inputs
    @reg_measure_low_le_of_atom_lt_half @reg_flat_mean_fourth_of_atom_lt_half
    @reg_tangent_connection_of_atom_lt_half @int_scaleR_growth_and_isC1HolderOnCircle F hexp hatom P
    hP μ hμ

end FPPLattice
