/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanLorentzInvariance at commit
d57b98dc2b62998b4b7b140c95c5940babd85f2a.
The upstream MIT notice is included in LeanPool/C19FreeWaveLorentz.lean.
-/

module

public import LeanPool.C19FieldSectors.Stage1.Equations
public import LeanPool.LatticeDiracDerivation.SubstrateAction

/-! # LORENTZ-001

The action is the pinned V3.7 finite C19 action. This stage exposes the position
energy in local terms and connects its two-step action to the unrestricted
centered equations. The tests in the variational statement are independent
complex site fields.
-/

@[expose] public section

namespace LeanLorentz
noncomputable section
open LeanEinstein.V37Substrate
open BigOperators

/-- Cross product components in Cartesian order, as in the framework lock. -/
def cartesianCross (u v : C3) : C3 :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- The ordered minors and Cartesian cross product have identical bond norms,
including for complex data at both endpoints. -/
theorem area_bond_cross_density (u v u' v' : C3) :
    density (difference (wedge u v) (wedge u' v')) =
      density (difference (cartesianCross u v) (cartesianCross u' v')) := by
  simp only [density, Fin.sum_univ_three, difference, wedge, cartesianCross,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [show u' 2 * v' 0 - u' 0 * v' 2 - (u 2 * v 0 - u 0 * v 2) =
    -((u' 0 * v' 2 - u' 2 * v' 0) - (u 0 * v 2 - u 2 * v 0)) by ring]
  rw [Complex.normSq_neg]
  ring

/-- The real-valued V3.7 action for two complex fields on a finite C19 lattice. -/
def canonicalAction [Fintype S] (g : C19Lattice S) (q : State S) (v : Velocity S) :
    ℝ :=
  (∑ i, density (v.psiDot i)) / 2 + (∑ i, density (v.chiDot i)) / 2 -
    ((∑ i, ((density (q.chi i) - 19 ^ 2) ^ 6 / (4 * 19 ^ 8) +
        density (q.chi i) * density (q.psi i) / 2 + density (q.psi i) ^ 2 / 4)) +
      (∑ e : C19Edge S, c19Weight e.2 / (2 * 19 ^ 2) *
        density (difference (wedge (q.chi e.1) (q.psi e.1))
          (wedge (q.chi (g.neighbor e.1 e.2)) (q.psi (g.neighbor e.1 e.2))))) +
      ∑ e : C19Edge S, c19Weight e.2 / 2 *
        density (difference (q.chi e.1) (q.chi (g.neighbor e.1 e.2))))

theorem canonical_action_eq [Fintype S] (g : C19Lattice S) (q : State S)
    (v : Velocity S) : canonicalAction g q v = action g q v := by
  simp only [canonicalAction, action, kinetic, potential, radialWell, chi0, one_mul]

/-- Agreement with the pinned free Dirac project's action, before any
restriction on the fields, velocities, directions or amplitudes. -/
theorem canonical_action_eq_dirac [Fintype S] (g : C19Lattice S) (q : State S)
    (v : Velocity S) :
    canonicalAction g q v =
      LeanDirac.normalizedSubstrateC19Lagrangian ⟨q.psi, q.chi⟩ ⟨v.psiDot, v.chiDot⟩
        ⟨g.neighbor, g.neighbor_reverse⟩ := by
  rw [canonical_action_eq, LeanDirac.normalized_substrate_action_uses_equal_grade_kinetic_weight]
  rfl

/-- The sum of two left-endpoint discrete actions with shared middle state `q`. -/
def canonicalTwoStepAction [Fintype S] (g : C19Lattice S) (dt : ℝ)
    (p q r : State S) : ℝ :=
  dt * canonicalAction g p (Stage1Native.stateDifferenceVelocity dt p q) +
  dt * canonicalAction g q (Stage1Native.stateDifferenceVelocity dt q r)

theorem canonical_two_step_eq [Fintype S] (g : C19Lattice S) (dt : ℝ)
    (p q r : State S) :
    canonicalTwoStepAction g dt p q r = LeanEinstein.Stage1.twoStepAction g dt p q r := by
  simp only [canonicalTwoStepAction, LeanEinstein.Stage1.twoStepAction, canonical_action_eq]

open Stage1Native (stateLine purePsiDirection pureChiDirection
  psiMomentumPair chiMomentumPair centeredSecondDifference
  psiEulerLagrangeForce chiEulerLagrangeForce c19Bond)

/-- The derivative is available for a joint variation before imposing
stationarity. This retains mixed field variations for later stages. -/
theorem canonical_middle_variation [Fintype S] (g : C19Lattice S)
    (dt : ℝ) (p q r u : State S) :
    HasDerivAt (fun t => canonicalTwoStepAction g dt p (stateLine q u t) r)
      (Stage1Native.discreteActionFirstVariation chi0 1 dt p q r u (c19Bond g) -
        dt * LeanEinstein.FlatClock.variationDelta g q u) 0 := by
  have same (p q r : State S) :
      canonicalTwoStepAction g dt p q r = LeanEinstein.FlatClock.twoStepAction g dt p q r :=
    (canonical_two_step_eq g dt p q r).trans rfl
  simpa only [same] using
    LeanEinstein.FlatClock.middle_variation g dt p q r u

/-- V3.7 stationarity in both independent fields is equivalent to the
reciprocal centered equations at any nonzero time step. -/
theorem lorentz_stage1 [Fintype S] (g : C19Lattice S) (dt : ℝ) (hdt : dt ≠ 0)
    (p q r : State S) :
    (∀ e : S → C3,
       HasDerivAt
         (fun t => canonicalTwoStepAction g dt p (stateLine q (purePsiDirection e) t) r) 0 0 ∧
       HasDerivAt
         (fun t => canonicalTwoStepAction g dt p (stateLine q (pureChiDirection e) t) r) 0 0) ↔
    ∀ e : S → C3,
      psiMomentumPair (centeredSecondDifference dt p q r) e =
        psiEulerLagrangeForce chi0 q (c19Bond g) e -
          LeanEinstein.FlatClock.variationDelta g q (purePsiDirection e) ∧
      chiMomentumPair 1 (centeredSecondDifference dt p q r) e =
        chiEulerLagrangeForce chi0 q (c19Bond g) e -
          LeanEinstein.FlatClock.variationDelta g q (pureChiDirection e) := by
  simpa only [canonical_two_step_eq] using
    LeanEinstein.Stage1.equations_of_motion g dt hdt p q r

end
end LeanLorentz
