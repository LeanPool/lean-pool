/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Levi.Block

/-! # Invariant projections for bounded operator actions -/

@[expose] public section

open Set Filter Topology NormedSpace
namespace LiYau.Levi
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
local notation "Op" => E →L[ℝ] E

variable {S T : Submodule ℝ E} {p : E →L[ℝ] F} {s : F →L[ℝ] E}
variable {A : G →L[ℝ] E →L[ℝ] E} {L : E →L[ℝ] E →L[ℝ] E}
open LiYau.Rotation

variable {ι : Type*} {M : ι → E →L[ℝ] E}

/-- Operators with image in S that vanish on S. -/
def errors (S : Submodule ℝ E) : Submodule ℝ (Op) where
  carrier := {f | (∀ x, f x ∈ S) ∧ ∀ x ∈ S, f x = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨a,b⟩ ⟨c,d⟩
    exact ⟨fun x => S.add_mem (a x) (c x),fun x i => by simp [b x i,d x i]⟩
  smul_mem' := by
    rintro t f ⟨a,b⟩
    exact ⟨fun x => S.smul_mem t (a x),fun x i => by simp [b x i]⟩

theorem Bounded.projection (h : Bounded M) (a : ∀ i, Preserves (M i) S) :
    ∃ P : Op, (∀ v, P v ∈ S) ∧ (∀ v ∈ S, P v = v) ∧ ∀ i v, M i (P v) = P (M i v) := by
  obtain ⟨D,d⟩ := S.exists_isCompl
  let p := S.subtypeL.comp (S.projectionOnto D d).toContinuousLinearMap
  have b (x) : p x ∈ S := (S.projectionOnto D d x).property
  have c (x) (i : x ∈ S) : p x = x :=
    congrArg Subtype.val (Submodule.projectionOnto_apply_left d ⟨x,i⟩)
  have k (i) : Preserves (Levi.hom M M i) (errors S) := by
    rintro f ⟨m,n⟩
    exact ⟨fun x => S.sub_mem (a i _ (m x)) (m _),
      fun x j => by rw [hom_apply,n x j,n _ (a i _ j),map_zero,sub_zero]⟩
  have j (i) : Levi.hom M M i p ∈ errors S := by
    exact ⟨fun x => S.sub_mem (a i _ (b x)) (b _),
      fun x l => by rw [hom_apply,c x l,c _ (a i _ l),sub_self]⟩
  obtain ⟨P,⟨u,v⟩,w⟩ := (h.hom h).reduce (errors S) k j
  refine ⟨P,fun x => ?_,fun x l => ?_,fun i x => sub_eq_zero.mp (DFunLike.congr_fun (w i) x)⟩
  · have g : P x - p x ∈ S := u x
    simpa using S.add_mem g (b x)
  exact (sub_eq_zero.mp (show P x - p x = 0 from v x l)).trans (c x l)

theorem Bounded.complement (h : Bounded M) (a : ∀ i, Preserves (M i) S) :
    ∃ D, IsCompl S D ∧ ∀ i, Preserves (M i) D := by
  obtain ⟨P,u,v,w⟩ := h.projection a
  refine ⟨LinearMap.ker P.toLinearMap,⟨Submodule.disjoint_def.mpr ?_,?_⟩,?_⟩
  · exact fun x i j => (v x i).symm.trans j
  · apply codisjoint_iff.mpr
    apply top_unique
    intro x _
    refine Submodule.mem_sup.mpr ⟨P x,u _,x-P x,?_,by abel⟩
    change P (x-P x) = 0
    rw [map_sub,v _ (u _),sub_self]
  intro i x j
  change P (M i x) = 0
  rw [← w,show P x = 0 from j,map_zero]

end
end LiYau.Levi
