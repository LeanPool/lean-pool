/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6NativeRegisterReadback
public import LeanPool.ConservedThermalRegister.C200NativeReadCode

/-! # storage and readout Native Proposal Readback -/

@[expose] public section

noncomputable section
namespace C200.P6Physical.NativePhysical

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

private theorem proposal_eq {I X : Type*} [AddCommGroup X] (w : PMF I) (move : I → X)
    (z : X) : signedProposal (fun i => w i) move z = C200.Physical.Jump.proposal w move z :=
  by
  rw [C200.Physical.Jump.proposal, PMF.bind_apply]
  rfl

theorem metropolisHeat_eq {I X : Type*} [AddCommGroup X] (mass : X → ℝ≥0∞) (w : PMF I)
    (move : I → X) (clk t : ℝ≥0) (x y : X) :
    heat (metropolis mass (signedProposal (fun i => w i) move)) clk t x y =
      C200.Physical.Jump.heat
        (C200.Physical.Jump.row mass (C200.Physical.Jump.proposal w move)) clk t x y :=
  by
  have hp :
    signedProposal (fun i => w i) move = fun z => C200.Physical.Jump.proposal w move z :=
    funext (proposal_eq w move)
  have hr :
    metropolis mass (fun z => C200.Physical.Jump.proposal w move z) = fun a b =>
      C200.Physical.Jump.row mass (C200.Physical.Jump.proposal w move) a b :=
    funext fun a => funext fun b => NativeKernel.metropolis_eq _ _ a b
  rw [hp, hr]
  exact NativeKernel.heat_eq _ _ _ _ _

/-- The portable stop time is the native deterministic interval with the same
literal rate, exponent-one accuracy budget, and d+2 raw sites. -/
theorem readTime_interval_eq (d m : ℕ) (u T η : ℝ)
    (hγ : 0 < (2 * clockBase d m η) * (readGap d m T η : ℝ) / 2) :
    readTime d m u T η =
      C200.Physical.Jump.interval u T 1 (by norm_num)
        ((2 * clockBase d m η) * (readGap d m T η : ℝ) / 2) hγ (d + 2) :=
  by
  have hp : 0 ≤ readElapsed d m u T η :=
    by
    unfold readElapsed
    change
      0 ≤
        readExponent u T 1 * (d + 2 : ℕ) /
          (2 * ((2 * clockBase d m η) * (readGap d m T η : ℝ) / 2))
    unfold readExponent
    positivity
  apply Subtype.ext
  exact Real.coe_toNNReal _ hp

end C200.P6Physical.NativePhysical
