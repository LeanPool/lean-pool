/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import LeanPool.LiYau.Rotation.Jordan

/-! # Exponential transport modulo an invariant subspace -/

@[expose] public section

open Set Filter Topology NormedSpace
namespace LiYau
noncomputable section
namespace Rotation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Op" => E →L[ℝ] E
variable {A D S : E →L[ℝ] E} {U W : Submodule ℝ E}

local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

theorem exp_line (D : E →L[ℝ] E) (v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • D) v) (exp (t • D) (D v)) t := by
  simpa using! (hasDerivAt_exp_smul_const D t).clm_apply (hasDerivAt_const t v)

theorem constant_mod {f : ℝ → E} (U : Submodule ℝ E)
    (h : ∀ t, ∃ v ∈ U, HasDerivAt f v t) (t : ℝ) : f t - f 0 ∈ U := by
  let : IsClosed (U : Set E) := U.isClosed_of_finiteDimensional
  let L := U.mkQ.toContinuousLinearMap
  have b (s) : HasDerivAt (L ∘ f) 0 s := by
    obtain ⟨v,j,c⟩ := h s
    have d := HasFDerivAt.comp_hasDerivAt s (L.hasFDerivAt (x := f s)) c
    rwa [show L v = 0 from (Submodule.Quotient.mk_eq_zero U).mpr j] at d
  exact (Submodule.Quotient.eq U).mp
    (isOpen_univ.is_const_of_deriv_eq_zero
      (f := (L ∘ f : ℝ → E ⧸ U)) isPreconnected_univ
      (fun s _ => (b s).differentiableAt.differentiableWithinAt)
      (fun s _ => (b s).deriv) (mem_univ t) (mem_univ 0))

theorem flow_fixed (p : Preserves D U) {v : E} (h : D v ∈ U) (t : ℝ) :
    exp (t • D) v - v ∈ U := by
  have j := constant_mod (f:=fun s => exp (s • D) v) U
    (fun s => ⟨_,p.flow s _ h,exp_line D v s⟩) t
  simpa only [zero_smul,exp_zero] using! j

theorem flow_linear (p : Preserves D U) {v : E} (h : D (D v) ∈ U) (t : ℝ) :
    exp (t • D) v - t • D v - v ∈ U := by
  have j := constant_mod (f:=fun s => exp (s • D) v - s • D v) U
    (fun s => ⟨_,flow_fixed p h s,by
      simpa using! (exp_line D v s).sub ((hasDerivAt_id' s).smul_const (D v))⟩) t
  simpa only [zero_smul,exp_zero,sub_zero] using! j

theorem Split.flow (h : Split A S D) (t : ℝ) :
    exp (t • A) = exp (t • S) * exp (t • D) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Op)
  rw [h.sum,smul_add,exp_add_of_commute ((h.commute.smul_left t).smul_right t)]

theorem Split.same (h : Split A S D) (p : Preserves A U) {v : E} (j : D v ∈ U)
    (t : ℝ) : exp (t • A) v - exp (t • S) v ∈ U := by
  obtain ⟨b,c⟩ := h.stable p
  have g := b.flow t _ (flow_fixed c j t)
  rw [map_sub] at g
  rw [h.flow]
  exact g

end Rotation
end
end LiYau
