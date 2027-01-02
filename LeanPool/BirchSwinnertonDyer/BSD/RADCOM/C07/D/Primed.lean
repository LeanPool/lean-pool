/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.NeutralLinear
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.NeutralTensor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.VMark.Valid
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.VMark.Calibration
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Ready
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization

/-! # Primed phase markers -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.PhaseV

/-- Territory reserved for held vertical E axes: a nonempty finite
set with each axis 4 mod 8. -/
structure Axes (y : Finset ℕ) : Prop where
  nonempty : y.Nonempty
  mod : ∀ i ∈ y, i % 8 = 4

variable {T : Tower} [T.CoreBridge] {W : Coh} [W.Coords]
  {P : GoodSet} [W.RRegular P] {G : QGroup}

/-- Ready calibrated E markers for the common rotation system and quaternionic tests. -/
structure Primed (v : PhaseV T W P G) (y : Finset ℕ) (K : ℝ)
    (R : Rotation (W.evalBase P) G) (Y : Tests T W.N) : Prop
    extends v.toVMark.Valid y 1 K, v.Masks y, v.Calibration Y y 1 where
  ready : ∀ ⦃A : HMat ℕ⦄, A.DP y → (v.phase A).Ready R

/-- The supply on all reserved arities, with a uniform bound. -/
structure PrimedAll (Y : Tests T W.N) (K : ℝ) (R : Rotation (W.evalBase P) G) : Prop where
  good : Y.Good
  primed ⦃y⦄ : Axes y → ∃ v, Primed v y K R Y

end OAI.NumberTheory.BSD.RADCOM.PhaseV
