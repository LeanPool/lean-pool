/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntNomeetFrame
public import LeanPool.FPPFluctuations.Lattice.IntNomeetSeparation.Prefixes
import LeanPool.FPPFluctuations.Lattice.IntNomeetScale.Finishing
import LeanPool.FPPFluctuations.Lattice.IntNomeetSeparation
import LeanPool.FPPFluctuations.Lattice.ThmD

/-! Unconditional exports for INT-NOMEET-SEPARATION. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

theorem int_nomeet_ordered_prefixes_of_atom_lt_half
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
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
  exact int_nomeet_ordered_prefixes_of_atom_lt_half_of_inputs (Adm := fun F _ => F {minWeight F} <
    1 / 2)
    (fun F _ => assumptionW_of_atom_lt_half F)
    @int_nomeet_scale_bounds_of_atom_lt_half @int_nomeet_ordered_offers_of_atom_lt_half F hexp hatom
    P hP μ hμ ξ h M a b d e u v hξ hh hM hab hbd hde huv

theorem int_nomeet_switch_of_atom_lt_half
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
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
  exact int_nomeet_switch_of_atom_lt_half_of_inputs (Adm := fun F _ => F {minWeight F} < 1 / 2)
    (fun F _ => assumptionW_of_atom_lt_half F) @int_nomeet_scale_bounds_of_atom_lt_half
    @int_nomeet_ordered_offers_of_atom_lt_half F hexp hatom P hP μ hμ ξ h M a b d e u v hξ hh hM hab
    hbd hde huv

end FPPLattice
