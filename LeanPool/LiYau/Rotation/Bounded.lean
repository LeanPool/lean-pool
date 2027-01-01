/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Rotation.Flow

/-! # The semisimple flow inherits boundedness from the diagonal blocks -/

@[expose] public section

open Set Filter Topology NormedSpace
namespace LiYau
noncomputable section
namespace Rotation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Op" => E →L[ℝ] E
variable {A D S : E →L[ℝ] E} {U W : Submodule ℝ E}

/-- The submodule of vectors whose exponential orbits stay bounded for all real times. -/
def bounded (S : E →L[ℝ] E) : Submodule ℝ E where
  carrier := {v | ∃ C : ℝ, ∀ t : ℝ, ‖exp (t • S) v‖ ≤ C}
  zero_mem' := ⟨0,fun _ => by simp⟩
  add_mem' := by
    rintro u v ⟨B,b⟩ ⟨C,c⟩
    exact ⟨B+C,fun t => by rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (b t) (c t))⟩
  smul_mem' := by
    rintro r v ⟨C,c⟩
    refine ⟨‖r‖*C,fun t => ?_⟩
    rw [map_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (c t) (norm_nonneg _)

omit [FiniteDimensional ℝ E] in
theorem preserve_bounded (c : Commute A S) : Preserves A (bounded S) := by
  rintro v ⟨C,b⟩
  refine ⟨‖A‖*C,fun t => ?_⟩
  have e : exp (t • S) (A v) = A (exp (t • S) v) :=
    DFunLike.congr_fun ((c.smul_right t).exp_right.eq.symm) v
  rw [e]
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (b t) (norm_nonneg _))

theorem Split.promote (h : Split A S D) {v : E} (j : D v ∈ bounded S)
    {C : ℝ} (b : ∀ t : ℝ, ‖(bounded S).mkQ (exp (t • A) v)‖ ≤ C) :
    v ∈ bounded S := by
  let U := bounded S
  have k : Preserves A U := preserve_bounded (by
    rw [h.sum]; exact (Commute.refl _).add_left h.commute.symm)
  obtain ⟨W,a,d⟩ := h.compl (preserve_bounded (Commute.refl _))
  obtain ⟨u,i,w,l,rfl⟩ := Submodule.mem_sup.mp
    (show v ∈ U ⊔ W by rw [d.sup_eq_top];trivial)
  let : IsClosed (U : Set E) := U.isClosed_of_finiteDimensional
  obtain ⟨P,r⟩ := (U.mkQ.comp W.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.mpr (fun z hz => Subtype.ext
      (Submodule.disjoint_def.mp d.disjoint z ((Submodule.Quotient.mk_eq_zero U).mp hz)
        z.property)))
  let Q := P.toContinuousLinearMap
  refine U.add_mem i ?_
  refine ⟨‖Q‖*C,fun t => ?_⟩
  have e : U.mkQ (exp (t • S) w) = U.mkQ (exp (t • A) (u+w)) := by
    symm
    refine ((Submodule.Quotient.eq U).mpr (h.same k j t)).trans ?_
    apply (Submodule.Quotient.eq U).mpr
    rw [map_add,add_sub_cancel_right]
    exact (h.stable k).1.flow t _ i
  have z : Q (U.mkQ (exp (t • S) w)) = ⟨_,a.flow t w l⟩ :=
    DFunLike.congr_fun r (⟨_,a.flow t w l⟩ : W)
  have f := (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left (b t) (norm_nonneg _))
  rw [← e,z] at f
  exact f

end Rotation
end
end LiYau
