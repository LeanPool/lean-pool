/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.LatticeDiracDerivation.Core.SubstrateAction

/-! Algebraic phase actions on the two native complex fields.  These are
deliberately kept separate from the Noether current until the canonical
momentum pairing is proved. -/

@[expose] public section

namespace LeanNoether

open BigOperators
open LeanDirac
open Complex
noncomputable section

variable {Site : Type} {Edge : Type*}

/-- Scalar multiplication of a complex three-component field. -/
def scaleC3 (z : ℂ) (u : C3) : C3 := fun j => z * u j

/-- Independent phase action on the two field components. -/
def phaseState (zPsi zChi : ℂ) (s : State Site) : State Site where
  psi := fun i => scaleC3 zPsi (s.psi i)
  chi := fun i => scaleC3 zChi (s.chi i)

/-- Independent phase action on the two velocity components. -/
def phaseVelocity (zPsi zChi : ℂ) (v : Velocity Site) : Velocity Site where
  psiDot := fun i => scaleC3 zPsi (v.psiDot i)
  chiDot := fun i => scaleC3 zChi (v.chiDot i)

theorem density_scaleC3 (z : ℂ) (hz : normSq z = 1) (u : C3) :
    density (scaleC3 z u) = density u := by
  simp [density, scaleC3, Complex.normSq_mul, hz]

theorem difference_scaleC3 (z : ℂ) (u v : C3) :
    difference (scaleC3 z u) (scaleC3 z v) = scaleC3 z (difference u v) := by
  funext j
  simp [difference, scaleC3]
  ring

theorem wedge_scaleC3 (zPsi zChi : ℂ) (chi psi : C3) :
    wedge (scaleC3 zChi chi) (scaleC3 zPsi psi) =
      scaleC3 (zChi * zPsi) (wedge chi psi) := by
  funext j
  fin_cases j <;> simp [wedge, scaleC3] <;> ring

theorem substrateC19Potential_phase_invariant
    [Fintype Site] [Fintype Edge]
    (chi0Value : ℝ) (zPsi zChi : ℂ)
    (hzPsi : normSq zPsi = 1) (hzChi : normSq zChi = 1)
    (s : State Site) (bond : Edge → Bond Site) :
    substratePotential chi0Value (phaseState zPsi zChi s) bond =
      substratePotential chi0Value s bond := by
  unfold substratePotential
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro i hi
      simp only [phaseState]
      unfold substrateSitePotential
      rw [density_scaleC3 zPsi hzPsi, density_scaleC3 zChi hzChi]
    · apply Finset.sum_congr rfl
      intro e he
      unfold exteriorAreaBond
      simp only [phaseState]
      simp_rw [wedge_scaleC3]
      rw [difference_scaleC3,
        density_scaleC3 (zChi * zPsi) ?_]
      simp [Complex.normSq_mul, hzChi, hzPsi]
  · apply Finset.sum_congr rfl
    intro e he
    unfold substrateChiSpringBond
    simp only [phaseState]
    rw [difference_scaleC3, density_scaleC3 zChi hzChi]

theorem kinetic_phase_invariant
    [Fintype Site] (B : ℝ) (zPsi zChi : ℂ)
    (hzPsi : normSq zPsi = 1) (hzChi : normSq zChi = 1)
    (v : Velocity Site) :
    kinetic B (phaseVelocity zPsi zChi v) = kinetic B v := by
  unfold kinetic
  rw [show (fun i => density ((phaseVelocity zPsi zChi v).psiDot i)) =
      (fun i => density (v.psiDot i)) by
        funext i; exact density_scaleC3 zPsi hzPsi _]
  rw [show (fun i => density ((phaseVelocity zPsi zChi v).chiDot i)) =
      (fun i => density (v.chiDot i)) by
        funext i; exact density_scaleC3 zChi hzChi _]

theorem substrateC19Lagrangian_phase_invariant
    [Fintype Site] [Fintype Edge]
    (chi0Value B : ℝ) (zPsi zChi : ℂ)
    (hzPsi : normSq zPsi = 1) (hzChi : normSq zChi = 1)
    (s : State Site) (v : Velocity Site) (bond : Edge → Bond Site) :
    substrateLagrangian chi0Value B (phaseState zPsi zChi s)
      (phaseVelocity zPsi zChi v) bond =
      substrateLagrangian chi0Value B s v bond := by
  unfold substrateLagrangian
  rw [kinetic_phase_invariant B zPsi zChi hzPsi hzChi v,
    substrateC19Potential_phase_invariant chi0Value zPsi zChi hzPsi hzChi s bond]

end
end LeanNoether
