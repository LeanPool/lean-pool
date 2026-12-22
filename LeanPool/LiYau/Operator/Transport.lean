/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-! # An intertwining identity for linear operator flows -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff
namespace LiYau.Horizontal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : ℕ → Submodule ℝ E}

open NormedSpace
variable [CompleteSpace E]
local notation "EndE" => E →L[ℝ] E

theorem transport_exp {A B D : (EndE)} {f : ℝ → (EndE)} {S : Set ℝ} {t : ℝ}
    (c : Convex ℝ S) (o : IsOpen S) (i : 0 ∈ S) (j : t ∈ S)
    (b : A * D = D * B) (k : f 0 = 1)
    (h : ∀ s ∈ S, HasDerivAt f (f s * A) s) :
    f t * D = D * exp (t • B) := by
  let g := fun s => f s * D * exp (s • (-B))
  have a (s) (p : s ∈ S) : HasDerivAt g 0 s := by
    have d := ((h s p).mul_const D).mul (hasDerivAt_exp_smul_const' (-B) s)
    convert d using 1
    rw [mul_assoc (f s) A,b,← mul_assoc (f s) D,← mul_assoc _ (-B),mul_neg,neg_mul,
      add_neg_cancel]
  have z := c.is_const_of_fderivWithin_eq_zero
    (fun s p => (a s p).differentiableAt.differentiableWithinAt)
    (fun s p => by
      rw [fderivWithin_of_isOpen o p,(a s p).hasFDerivAt.fderiv]
      ext
      simp) j i
  have l := congrArg (· * exp (t • B)) z
  let := NormedAlgebra.restrictScalars ℚ ℝ (EndE)
  simpa only [g,neg_zero,zero_smul,exp_zero,one_mul,mul_one,k,smul_neg,mul_assoc,
    ← exp_add_of_commute (Commute.neg_left (Commute.refl (t • B))),neg_add_cancel] using l

end
end LiYau.Horizontal
