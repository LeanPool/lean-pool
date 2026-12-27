/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
/-
Downstream port of gpartin/LeanStressEnergyDerivation at fafdcd9bffcc3a0e0457168619d78bc5fb8c193c.
The MIT source notice is retained in LeanPool/C19StressEnergy.lean.
-/
module

public import LeanPool.C19StressEnergy.EnergyMoment

/-! # Exact centered-update energy-moment balance -/

@[expose] public section

namespace StressEnergy

open BigOperators LeanDirac C19Core.CoarseGraining

noncomputable section

variable {Site Edge Block : Type} [Fintype Site] [Fintype Edge] [Fintype Block]

/-- Spatial first moment of the centered work defect. It is computed from the
same native action and update, with no fitted correction. -/
def centeredMomentDefect (coordinate : Block → ℝ) (p : Partition Site Block)
    (h : ℝ) (old now next : State Site) (bond : Edge → Bond Site) : ℝ :=
  ∑ b, coordinate b * centeredWorkDefect (p.sites b) h old now next bond

/-- Exact finite-step energy transport. The residual is the native centered
work defect; dropping it would assert a false nonlinear conservation law. -/
theorem centered_energy_moment_balance (coordinate : Block → ℝ)
    (p : Partition Site Block) (h : ℝ) (hh : h ≠ 0)
    (old now : State Site) (bond : Edge → Bond Site) :
    let next := LeanGauge.advance h bond old now
    energyMoment coordinate p next (stepVelocity h now next) bond -
      energyMoment coordinate p now (stepVelocity h old now) bond =
        h * energyCurrent coordinate p now (centeredVelocity h old now next) bond +
          centeredMomentDefect coordinate p h old now next bond := by
  dsimp only
  let next := LeanGauge.advance h bond old now
  let vel := centeredVelocity h old now next
  have hb (b : Block) := region_centered_energy_balance (p.sites b) h hh old now bond
  have hsite (b : Block) :
      regionEnergy (p.sites b) next (stepVelocity h now next) bond -
        regionEnergy (p.sites b) now (stepVelocity h old now) bond =
          -h * outwardPower (p.sites b) now vel bond +
            centeredWorkDefect (p.sites b) h old now next bond := by
    simpa only [next, vel] using hb b
  calc
    energyMoment coordinate p next (stepVelocity h now next) bond -
        energyMoment coordinate p now (stepVelocity h old now) bond =
      ∑ b, coordinate b *
        (regionEnergy (p.sites b) next (stepVelocity h now next) bond -
          regionEnergy (p.sites b) now (stepVelocity h old now) bond) := by
        simp only [energyMoment, mul_sub, Finset.sum_sub_distrib]
    _ = ∑ b, coordinate b *
          (-h * outwardPower (p.sites b) now vel bond +
            centeredWorkDefect (p.sites b) h old now next bond) := by
        apply Finset.sum_congr rfl
        intro b _
        rw [hsite b]
    _ = h * energyCurrent coordinate p now vel bond +
          centeredMomentDefect coordinate p h old now next bond := by
        rw [energyCurrent_eq_weighted_outward]
        simp only [centeredMomentDefect, mul_add, Finset.sum_add_distrib]
        rw [mul_neg, Finset.mul_sum]
        congr 1
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro b _
        ring

end
end StressEnergy
