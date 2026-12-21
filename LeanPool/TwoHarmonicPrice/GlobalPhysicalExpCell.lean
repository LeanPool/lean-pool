/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.PhysicalExpInitial
public import LeanPool.TwoHarmonicPrice.GlobalPhysicalCell
public import LeanPool.TwoHarmonicPrice.NativeScalarBrownianPathLaw

/-! # The exact C201 mode for a normalized positive periodic cell -/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped NNReal MeasureTheory

namespace C201.AppendixB.PhysicalExp

/-- The checked scalar continuous Brownian law used independently in both
coordinates of the actual product experiment. -/
abbrev scalarDriver (t : ℝ≥0) (w : ScalarBrownianPath) : ℝ :=
  w.1 t

theorem scalarDriver_measurable (t : ℝ≥0) : Measurable (scalarDriver t) :=
  (measurable_pi_apply t).comp measurable_scalarBrownianPathEvaluations

theorem scalarDriver_continuous (w : ScalarBrownianPath) : Continuous (scalarDriver · w) :=
  w.1.continuous

/-- Use the actual constructed global profile and the actual native two
independent Brownian coordinates. The remaining density normalization is the
original one-period mass condition of the Appendix B cell. -/
theorem exists_nativePhysicalExpCell {m b L eps : ℝ} (n : ℤ) (ρ : ℝ → ℝ) (hm : 0 < m)
    (hL : 0 < L) (eps0 : 0 ≤ eps) (ρc : Continuous ρ) (ρper : Periodic ρ L)
    (ρpos : ∀ x ∈ Icc 0 L, 0 < ρ x) (hmass : (∫ y in 0..L, ρ y) = L) :
    ∃ (G : Quasiperiodic.GlobalProfile m b L eps n ρ) (lo hi : ℝ) (lo_pos : 0 < lo) (ρlo :
      ∀ x, lo ≤ ρ x) (ρhi : ∀ x, ρ x ≤ hi),
      (∀ y,
          physicalCorrelation (CellKilling.position scalarDriver m b y)
              (CellKilling.continuous_position_sample scalarDriver_continuous m b y) ρ ρc
              lo_pos ρlo ρhi scalarDriver eps y nativeScalarBrownianPathLaw
              nativeScalarBrownianPathLaw n =
            (G.f y * CellEnergy.phase n (-y)).re) ∧
        initialPhysicalCorrelation scalarDriver scalarDriver_continuous scalarDriver m b eps ρ
            ρc lo_pos ρlo ρhi nativeScalarBrownianPathLaw nativeScalarBrownianPathLaw L n =
          (1 / L) * ∫ y in 0..L, ρ y * (G.f y * CellEnergy.phase n (-y)).re := by
  obtain ⟨G⟩ := Quasiperiodic.exists_global_profile (b := b) n ρ hm hL eps0 ρc ρper ρpos
  obtain ⟨lo, hi, lo_pos, ρlo, ρhi⟩ := Quasiperiodic.density_bounds hL ρc ρper ρpos
  obtain ⟨F, _, C, F0, _, C0, fb, _, f₂b⟩ := G.bounds
  have fixed (y : ℝ) :
    physicalCorrelation (CellKilling.position scalarDriver m b y)
        (CellKilling.continuous_position_sample scalarDriver_continuous m b y) ρ ρc lo_pos ρlo
        ρhi scalarDriver eps y nativeScalarBrownianPathLaw nativeScalarBrownianPathLaw n =
      (G.f y * CellEnergy.phase n (-y)).re :=
    nativePhysicalExpCorrelation nativeScalarBrownianPathLaw_isPreBrownian
      scalarDriver_measurable scalarDriver_continuous
      nativeScalarBrownianPathLaw_isPreBrownian scalarDriver_measurable
      scalarDriver_continuous hm eps0 n ρ ρc lo_pos ρlo ρhi G.f_deriv G.p_deriv F0 fb C0 f₂b
  exact
    ⟨G, lo, hi, lo_pos, ρlo, ρhi, fixed,
      initialPhysicalCorrelation_readback scalarDriver scalarDriver_continuous scalarDriver m
        b eps ρ ρc lo_pos ρlo ρhi nativeScalarBrownianPathLaw nativeScalarBrownianPathLaw
        scalarDriver_measurable scalarDriver_measurable scalarDriver_continuous hL hmass n G.f
        fixed⟩

end C201.AppendixB.PhysicalExp
