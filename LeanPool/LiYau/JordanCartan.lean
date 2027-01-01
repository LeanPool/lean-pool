/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Algebra.Lie.CartanSubalgebra
public import Mathlib.Algebra.Lie.EngelSubalgebra
public import Mathlib.Basic.Real.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-! # Engel complements and nilpotent actions on a Cartan subalgebra -/

@[expose] public section

open Set Polynomial
namespace LiYau
noncomputable section
namespace Jordan
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable {S D : Module.End ℝ E} {T N : Module.End ℝ F}

open LieAlgebra LieSubalgebra

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

theorem engel_cover [FiniteDimensional ℝ L] (x v : L) :
    ∃ w ∈ engel ℝ x, ∃ z, w + ⁅x,z⁆ = v := by
  let f := ad ℝ L x
  have b := LinearMap.isCompl_iSup_ker_pow_iInf_range_pow f
  obtain ⟨w,i,u,j,rfl⟩ := Submodule.mem_sup.mp
    (show v ∈ (⨆ n : ℕ, LinearMap.ker (f^n)) ⊔ ⨅ n : ℕ, LinearMap.range (f^n) by
      rw [b.sup_eq_top];trivial)
  have k : (⨆ n : ℕ, LinearMap.ker (f^n)) ≤ (engel ℝ x).toSubmodule := by
    refine iSup_le (fun n y hy => ?_)
    exact (mem_engel_iff ℝ x y).mpr ⟨n,hy⟩
  have m : u ∈ LinearMap.range (f^1) := (iInf_le (fun n : ℕ => LinearMap.range (f^n)) 1) j
  rw [pow_one] at m
  obtain ⟨z,rfl⟩ := m
  exact ⟨w,k i,z,rfl⟩

theorem cartan_action (H : LieSubalgebra ℝ L) [H.IsCartanSubalgebra]
    {v w : L} (i : v ∈ H) (j : w ∈ H) :
    ∃ n : ℕ, ((ad ℝ L v)^n) w = 0 := by
  let x : H := ⟨v,i⟩
  let y : H := ⟨w,j⟩
  obtain ⟨n,k⟩ := LieModule.isNilpotent_toEnd_of_isNilpotent ℝ H H x
  have b (m : ℕ) : ((ad ℝ L v)^m) w = (((LieModule.toEnd ℝ H H x)^m) y : H).val := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih]
      rfl
  exact ⟨n,by rw [b,k];rfl⟩

end Jordan
end
end LiYau
