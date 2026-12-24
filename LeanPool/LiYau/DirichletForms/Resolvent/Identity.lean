/-
Copyright (c) 2026 Yuka Ota. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuka Ota
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.DirichletForms.Resolvent.Variational

/-! # Symmetry, positivity and the resolvent identity -/

@[expose] public section

namespace DirichletForms.SymmetricForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (E : SymmetricForm H)

/-- Symmetry of the shifted form, with no sign assumption on the shift. -/
theorem shifted_symm (α : ℝ) (u v : E.domain) :
    E.shifted α u v = E.shifted α v u := by
  unfold shifted
  rw [E.posSemidef.eq u v, real_inner_comm (v : H) (u : H)]

section PositiveShift

variable (α : ℝ) [Fact (0 < α)] (hc : E.IsClosed)

/-- The ambient resolvent is symmetric. -/
theorem resolventMap_inner_symm (f g : H) :
    inner ℝ (E.resolventMap α hc f) g = inner ℝ f (E.resolventMap α hc g) := by
  simp only [E.resolventMap_apply]
  calc
    inner ℝ (E.resolvent α hc f : H) g =
        inner ℝ g (E.resolvent α hc f : H) := real_inner_comm _ _
    _ = E.shifted α (E.resolvent α hc g) (E.resolvent α hc f) :=
      (E.resolvent_isSolution α hc g (E.resolvent α hc f)).symm
    _ = E.shifted α (E.resolvent α hc f) (E.resolvent α hc g) := E.shifted_symm α _ _
    _ = _ := E.resolvent_isSolution α hc f _

/-- Nonnegative in the Hilbert-space sense (not yet order positivity). -/
theorem resolventMap_inner_nonneg (f : H) :
    0 ≤ inner ℝ (E.resolventMap α hc f) f := by
  rw [E.resolventMap_apply, real_inner_comm f (E.resolvent α hc f : H)]
  rw [← E.resolvent_isSolution α hc f (E.resolvent α hc f), E.shifted_alpha_self]
  exact E.energyAlpha_nonneg (Fact.out : 0 < α).le _

/-- The scaled ambient operator Jα = αGα. -/
noncomputable def scaledResolventMap : H →L[ℝ] H :=
  α • E.resolventMap α hc

@[simp] theorem scaledResolventMap_apply (f : H) :
    E.scaledResolventMap α hc f = (E.scaledResolvent α hc f : H) := by
  rw [E.scaledResolvent_coe]
  rfl

theorem scaledResolventMap_inner_symm (f g : H) :
    inner ℝ (E.scaledResolventMap α hc f) g = inner ℝ f (E.scaledResolventMap α hc g) := by
  change inner ℝ (α • E.resolventMap α hc f) g =
    inner ℝ f (α • E.resolventMap α hc g)
  rw [real_inner_smul_left, real_inner_smul_right, E.resolventMap_inner_symm α hc]

theorem scaledResolventMap_norm_apply_le (f : H) :
    ‖E.scaledResolventMap α hc f‖ ≤ ‖f‖ := by
  rw [E.scaledResolventMap_apply, E.scaledResolvent_coe, norm_smul,
    Real.norm_eq_abs, abs_of_pos (Fact.out : 0 < α), E.resolventMap_apply]
  exact E.alpha_mul_norm_resolvent_le α hc f

variable (β : ℝ) [Fact (0 < β)]

/-- The pointwise resolvent identity, derived from uniqueness of weak solutions. -/
theorem resolventMap_identity_apply (f : H) :
    E.resolventMap α hc f - E.resolventMap β hc f =
      (β - α) • E.resolventMap α hc (E.resolventMap β hc f) := by
  let u := E.resolvent α hc f
  let v := E.resolvent β hc f
  have h : E.IsResolventSolution α ((β - α) • (v : H)) (u - v) := by
    intro w
    have hu := E.resolvent_isSolution α hc f w
    have hv := E.resolvent_isSolution β hc f w
    change E.shifted α u w = inner ℝ f (w : H) at hu
    change E.shifted β v w = inner ℝ f (w : H) at hv
    change E.shifted α (u - v) w = inner ℝ ((β - α) • (v : H)) (w : H)
    unfold shifted at hu hv ⊢
    simp only [map_sub, LinearMap.sub_apply, Submodule.coe_sub, inner_sub_left,
      real_inner_smul_left]
    linear_combination hu - hv
  have he := E.eq_resolvent_of_isSolution α hc ((β - α) • (v : H)) (u - v) h
  have he' := congrArg (fun z : E.domain => (z : H)) he
  change (u : H) - (v : H) = (E.resolvent α hc ((β - α) • (v : H)) : H) at he'
  calc
    E.resolventMap α hc f - E.resolventMap β hc f = (u : H) - (v : H) := by
      simp only [E.resolventMap_apply, u, v]
    _ = (E.resolvent α hc ((β - α) • (v : H)) : H) := he'
    _ = (β - α) • E.resolventMap α hc (E.resolventMap β hc f) := by
      calc
        _ = E.resolventMap α hc ((β - α) • (v : H)) :=
          (E.resolventMap_apply α hc _).symm
        _ = _ := by simp only [map_smul, E.resolventMap_apply β hc f, v]

/-- Operator version of the resolvent identity. -/
theorem resolventMap_identity :
    E.resolventMap α hc - E.resolventMap β hc =
      (β - α) • (E.resolventMap α hc).comp (E.resolventMap β hc) := by
  ext f
  exact E.resolventMap_identity_apply α hc β f

/-- Resolvents commute. -/
theorem resolventMap_commute :
    (E.resolventMap α hc).comp (E.resolventMap β hc) =
      (E.resolventMap β hc).comp (E.resolventMap α hc) := by
  by_cases h : α = β
  · subst β
    rfl
  · ext f
    change E.resolventMap α hc (E.resolventMap β hc f) =
      E.resolventMap β hc (E.resolventMap α hc f)
    have he : (β - α) • E.resolventMap α hc (E.resolventMap β hc f) =
        (β - α) • E.resolventMap β hc (E.resolventMap α hc f) := by
      calc
        _ = E.resolventMap α hc f - E.resolventMap β hc f :=
          (E.resolventMap_identity_apply α hc β f).symm
        _ = -(E.resolventMap β hc f - E.resolventMap α hc f) := (neg_sub _ _).symm
        _ = -((α - β) • E.resolventMap β hc (E.resolventMap α hc f)) := by
          rw [E.resolventMap_identity_apply β hc α f]
        _ = _ := by rw [← neg_smul, neg_sub]
    have hz : (β - α) • (E.resolventMap α hc (E.resolventMap β hc f) -
        E.resolventMap β hc (E.resolventMap α hc f)) = 0 := by
      rw [smul_sub, he, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (Ne.symm h)))

end PositiveShift

end DirichletForms.SymmetricForm
