/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Rotation.Modification
public import LeanPool.LiYau.Rotation.Flow

/-! # Transport of brackets and invariant subspaces along derivation flows -/

@[expose] public section

open Set Filter Topology NormedSpace
namespace LiYau
noncomputable section
namespace Rotation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Op" => E →L[ℝ] E
variable {A D S : E →L[ℝ] E} {U W : Submodule ℝ E}

variable {L R : E →L[ℝ] E →L[ℝ] E}
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

theorem exp_unique {f : ℝ → E} (d : ∀ t, HasDerivAt f (A (f t)) t) (t : ℝ) :
    f t = exp (t • A) (f 0) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Op)
  have e := constant_mod (f:=fun s => exp (s • (-A)) (f s)) ⊥ (fun s => by
    refine ⟨0,Submodule.zero_mem _,?_⟩
    simpa using! (hasDerivAt_exp_smul_const (-A) s).clm_apply (d s)) t
  rw [Submodule.mem_bot,sub_eq_zero,zero_smul,exp_zero] at e
  have g := congrArg (fun x : E => exp (t • A) x) e
  change (exp (t • A) * exp (t • (-A)) : Op) (f t) = _ at g
  rwa [smul_neg,← exp_add_of_commute (Commute.neg_right (Commute.refl _)),
    add_neg_cancel,exp_zero] at g

theorem exp_deriv (A : E →L[ℝ] E) (x : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • A) x) (A (exp (t • A) x)) t := by
  simpa using! (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t x)

theorem Derivation.automorphism (h : Derivation L A) (v w : E) :
    L (exp A v) (exp A w) = exp A (L v w) := by
  have e := exp_unique (A:=A) (f:=fun t => L (exp (t • A) v) (exp (t • A) w)) (fun t => by
    rw [h]
    exact (L.hasFDerivAt.comp_hasDerivAt t
      (exp_deriv A v t)).clm_apply (exp_deriv A w t)) 1
  simpa using! e

theorem exp_on (p : Preserves D W) (h : ∀ w ∈ W, A (S w) = S (D w))
    {w : E} (j : w ∈ W) (t : ℝ) : exp (t • A) (S w) = S (exp (t • D) w) := by
  have e := exp_unique (A:=A) (f:=fun t => S (exp (t • D) w)) (fun t => by
    rw [h _ (p.flow t w j)]
    exact S.hasFDerivAt.comp_hasDerivAt t (exp_deriv D w t)) t
  simpa using! e.symm


theorem Modification.add (h : Modification L R U W) (x y : E) :
    exp (R (x+y)) = exp (R x) * exp (R y) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Op)
  rw [map_add,exp_add_of_commute (h.commute _ _)]

theorem Modification.fix (h : Modification L R U W) (a : E) {v : E} (j : v ∈ U) :
    exp (R a) v = v := by
  have p : Preserves (R a) ⊥ := by simp [Preserves]
  have k := flow_fixed p (v:=v) (by simp [h.fixed _ _ j]) 1
  simpa [sub_eq_zero] using k

theorem Modification.stable (h : Modification L R U W) (a : E) :
    Preserves (exp (R a)) W := by
  have p : Preserves (R a) W := fun v _ => h.image a v
  simpa only [one_smul] using p.flow 1

theorem Modification.ideal_exp (h : Modification L R U W) (a : E)
    {v w : E} (i : v ∈ W) (j : w ∈ W) (t : ℝ) :
    exp (t • L (exp (R a) v)) (exp (R a) w) = exp (R a) (exp (t • shadow L R v) w) := by
  apply exp_on (fun w _ => h.range v w : Preserves (shadow L R v) W) _ j
  intro u k
  rw [(h.deriv a).automorphism,h.ideal v k,h.kills _ i,sub_zero]

theorem Modification.cartan_exp (h : Modification L R U W) (a : E)
    {v : E} (i : v ∈ U) (t : ℝ) (w : E) :
    exp (t • L v) (exp (R a) w) = exp (R (a+t • v)) (exp (t • shadow L R v) w) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Op)
  have e : L v = R v + shadow L R v := by
    ext x
    change L v x = R v x + shadow L R v x
    rw [shadow_apply,h.fixed _ _ i,add_zero,add_sub_cancel]
  have c := (h.deriv a).commutes (h.fixed _ _ i)
  have b := (h.rotation v).commutes (h.fixed _ _ i)
  suffices exp (t • L v) * exp (R a) = exp (R (a+t • v)) * exp (t • shadow L R v) from
    DFunLike.congr_fun this w
  rw [← (c.smul_right t).exp_left.exp_right.eq,h.add,map_smul,mul_assoc,e,smul_add,
    exp_add_of_commute ((b.smul_left t).smul_right t)]

end Rotation
end
end LiYau
