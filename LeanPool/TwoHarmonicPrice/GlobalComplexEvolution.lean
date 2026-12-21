/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.GlobalLinearIVP
public import Mathlib.Analysis.Complex.Basic

/-! # The actual complex-linear evolution between the endpoints -/

@[expose] public section

noncomputable section

open Set

namespace C201.AppendixB.GlobalIVP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
variable [IsScalarTower ℝ ℂ E] [CompleteSpace E]

/-- Evaluation of the homogeneous IVP defines a complex-linear operator on the
initial state. The characterization applies to every solution of the native ODE. -/
theorem exists_complex_linear_evolution {L : ℝ} (hL : 0 ≤ L) (A : ℝ → E →L[ℂ] E)
    (hA : ∀ x, ContinuousOn (fun t ↦ A t x) (Icc 0 L)) {t : ℝ} (ht : t ∈ Icc 0 L) :
    ∃ P : E →ₗ[ℂ] E,
      ∀ x (u : ℝ → E),
        Solves (fun s ↦ (A s).restrictScalars ℝ) (fun _ ↦ 0) L x u → P x = u t := by
  let R := fun s ↦ (A s).restrictScalars ℝ
  let b := fun _ : ℝ ↦ (0 : E)
  have hR : ∀ x, ContinuousOn (fun s ↦ R s x) (Icc 0 L) := hA
  have hex (x : E) : ∃ u, Solves R b L x u := by
    obtain ⟨u, hu, _⟩ := exists_global_linear_ivp R b hL hR continuousOn_const x
    exact ⟨u, hu⟩
  choose u hu using hex
  have hadd (x y : E) : Solves R b L (x + y) (fun s ↦ u x s + u y s) := by
    refine ⟨by simp [(hu x).1, (hu y).1], fun s hs ↦ ?_⟩
    simpa only [R, b, ContinuousLinearMap.coe_restrictScalars', map_add, add_zero] using
      ((hu x).2 s hs).fun_add ((hu y).2 s hs)
  have hsmul (c : ℂ) (x : E) : Solves R b L (c • x) (fun s ↦ c • u x s) := by
    refine ⟨by simp [(hu x).1], fun s hs ↦ ?_⟩
    simpa only [R, b, ContinuousLinearMap.coe_restrictScalars', map_smul, add_zero] using
      ((hu x).2 s hs).fun_const_smul c
  let P : E →ₗ[ℂ] E :=
    { toFun := fun x ↦ u x t
      map_add' := fun x y ↦ global_linear_ivp_unique R b hR (hu (x + y)) (hadd x y) ht
      map_smul' := fun c x ↦ global_linear_ivp_unique R b hR (hu (c • x)) (hsmul c x) ht }
  exact ⟨P, fun x v hv ↦ global_linear_ivp_unique R b hR (hu x) hv ht⟩

end C201.AppendixB.GlobalIVP
