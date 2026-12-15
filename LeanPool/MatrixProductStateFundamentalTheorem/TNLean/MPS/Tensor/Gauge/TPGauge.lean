/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Channel.KrausMap.KrausGauge
public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.Tensor.Defs

/-!
# MPS bridges for Kraus gauges

This file records the genuine `GaugeEquiv` and `SameMPV` consequences of the
generic TP and unital gauge constructions.
-/

@[expose] public section

open MPTensor

open scoped Matrix ComplexOrder MatrixOrder BigOperators

namespace MPSTensor

variable {α : Type*} {D : ℕ}

/-- The TP-gauged family is gauge-equivalent to the original tensor. -/
theorem gaugeEquiv_tpGauge
    (A : MPTensor α (Fin D)) (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef) :
    GaugeEquiv A (Kraus.tpGauge A ρ) := by
  classical
  let X : GL (Fin D) ℂ :=
    Matrix.GeneralLinearGroup.mk'' (CFC.sqrt ρ) (by
      simpa using Matrix.PosDef.isUnit_det_cfc_sqrt hρ)
  refine ⟨X, ?_⟩
  intro i
  simp [Kraus.tpGauge, X]

/-- The unital-gauged family is gauge-equivalent to the original tensor. -/
theorem gaugeEquiv_unitalGauge
    (A : MPTensor α (Fin D)) (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef) :
    GaugeEquiv A (Kraus.unitalGauge A ρ) := by
  classical
  let X : GL (Fin D) ℂ :=
    Matrix.GeneralLinearGroup.mk'' (CFC.sqrt ρ) (by
      simpa using Matrix.PosDef.isUnit_det_cfc_sqrt hρ)
  refine ⟨X⁻¹, ?_⟩
  intro i
  simp [Kraus.unitalGauge, X]

/-- Unital gauging preserves finite-ring MPV coefficients. -/
theorem sameMPV_unitalGauge
    (A : MPTensor α (Fin D)) (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef) :
    SameMPV A (Kraus.unitalGauge A ρ) :=
  GaugeEquiv.sameMPV (gaugeEquiv_unitalGauge A ρ hρ)

end MPSTensor
