/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6MergedNativeModel
public import LeanPool.ConservedThermalRegister.C200Jump
public import LeanPool.ConservedThermalRegister.U3.Arithmetic

/-! # storage and readout Kernel Native Readback -/

@[expose] public section

noncomputable section
namespace C200.P6Physical

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace NativeKernel

open C200.Physical.Jump

/-- The proposal law that chooses between a displacement and its negative with equal weight. -/
def pairPMF {X : Type*} [AddCommGroup X] (v : X) : PMF X :=
  ⟨fun z => (2 : ℝ≥0∞)⁻¹ * PMF.pure v z + 2⁻¹ * PMF.pure (-v) z, by
    apply CompleteLattice.summable.hasSum_iff.mpr
    rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    simp only [PMF.tsum_coe, mul_one]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩

/-- Draw a move label from `w` and choose its displacement's sign with equal weight. -/
def signedPMF {I X : Type*} [AddCommGroup X] (w : PMF I) (move : I → X) :=
  w.bind (fun i => pairPMF (move i))

theorem signedProposal_eq {I X : Type*} [AddCommGroup X]
    (w : PMF I) (move : I → X) (z : X) :
    signedProposal (fun i => w i) move z = signedPMF w move z := by
  rw [signedPMF, PMF.bind_apply]
  rfl

theorem metropolis_eq {X : Type*} [AddCommGroup X] (mass : X → ℝ≥0∞)
    (ν : PMF X) (x y : X) :
    metropolis mass (fun z => ν z) x y = row mass ν x y := rfl

theorem tickPower_eq {X : Type*} (K : X → PMF X) (n : ℕ) (x y : X) :
    tickPower (fun a b => K a b) n x y = steps K n x y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
      rw [tickPower, steps, PMF.bind_apply]
      simp only [ih]

theorem heat_eq {X : Type*} (K : X → PMF X) (clock t : ℝ≥0) (x y : X) :
    C200.P6Physical.heat (fun a b => K a b) clock t x y =
      C200.Physical.Jump.heat K clock t x y := by
  rw [C200.P6Physical.heat, C200.Physical.Jump.heat, PMF.bind_apply]
  simp only [tickPower_eq]

theorem scheduledMetropolis_eq {I X : Type*} [AddCommGroup X]
    (mass : X → ℝ≥0∞) (w : PMF I) (move : I → X) (clock t : ℝ≥0) (x y : X) :
    C200.P6Physical.heat (metropolis mass (signedProposal (fun i => w i) move))
      clock t x y =
      C200.Physical.Jump.heat (row mass (signedPMF w move)) clock t x y := by
  have hp : signedProposal (fun i => w i) move = fun z => signedPMF w move z :=
    funext (signedProposal_eq w move)
  have hr : metropolis mass (fun z => signedPMF w move z) =
      fun a b => row mass (signedPMF w move) a b :=
    funext fun a => funext fun b => metropolis_eq _ _ a b
  rw [hp, hr]
  exact heat_eq _ _ _ _ _

/-- The uniform label law for the original `d` triple moves and two anchor moves, before choosing
the sign. -/
def oldPMF (d : ℕ) : PMF (OldLabel d) :=
  PMF.ofFintype oldWeight (by
    classical
    simp [OldLabel, oldWeight, Fintype.card_sum, ENNReal.mul_inv_cancel])

private theorem oldPMF_apply {d : ℕ} (i : OldLabel d) : oldPMF d i = oldWeight i :=
  PMF.ofFintype_apply _ _

/-- The literal old triples and anchors from the public process run through the
original library scheduler with the original per-direction rate one. -/
theorem oldHold_uses_native_clock {d : ℕ} (u T : ℝ) (t : ℝ≥0) (x y : State d) :
    oldHold u T t x y =
      C200.Physical.Jump.heat (row (gibbs u T) (signedPMF (oldPMF d) (oldMove d)))
        ((2 * (d + 2 : ℕ) : ℕ) : ℝ≥0) t x y := by
  rw [oldHold, ← show (fun i : OldLabel d => oldPMF d i) = oldWeight from funext oldPMF_apply]
  exact scheduledMetropolis_eq _ _ _ _ _ _ _

open C200.RegistrySurface

theorem recurrence_eq (n : ℕ) : F n = U3.F n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => rfl
      | succ n =>
          cases n with
          | zero => rfl
          | succ n =>
              rw [show F (n + 2) = F (n + 1) - 4 * F n from rfl,
                show U3.F (n + 2) = U3.F (n + 1) - 4 * U3.F n from rfl,
                ih (n + 1) (by omega), ih n (by omega)]

theorem raw_eq {d : ℕ} (x : Fin d → ℤ) : raw d x = U3.raw d x := by
  induction d with
  | zero => rfl
  | succ d ih =>
      rw [raw, U3.raw, ih, recurrence_eq]

theorem charge_eq {d : ℕ} (x : State d) : charge x = U3.Q (fun i => x i.succ.succ) := by
  unfold charge Q U3.Q
  rw [raw_eq]


end NativeKernel
end C200.P6Physical
