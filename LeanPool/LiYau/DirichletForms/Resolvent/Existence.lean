/-
Copyright (c) 2026 Yuka Ota. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuka Ota
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.Basic
public import LeanPool.LiYau.DirichletForms.Resolvent.Basic
public import LeanPool.LiYau.DirichletForms.Forms.EnergySpaceAlpha

/-!
# Existence of the variational resolvent

Use the Riesz representation theorem on the complete shifted energy space.
No density or completeness assumption on the ambient space is needed.
-/

@[expose] public section

namespace DirichletForms.SymmetricForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section PositiveShift

variable (E : SymmetricForm H) (α : ℝ) [Fact (0 < α)]

/-- The right-hand side of the weak equation, as a continuous functional. -/
noncomputable def resolventFunctional (f : H) : E.EnergySpaceAlpha α →L[ℝ] ℝ :=
  (innerSL ℝ f).comp (E.energyAlphaInclusion α)

@[simp] theorem resolventFunctional_apply (f : H) (v : E.EnergySpaceAlpha α) :
    E.resolventFunctional α f v = inner ℝ f (E.toDomainAlpha α v : H) := by
  rfl

/-- The solution in the shifted Hilbert space, obtained from Riesz representation. -/
noncomputable def resolventEnergy (hc : E.IsClosed) (f : H) : E.EnergySpaceAlpha α := by
  letI : CompleteSpace (E.EnergySpaceAlpha α) := E.completeEnergySpaceAlpha α hc
  exact (InnerProductSpace.toDual ℝ (E.EnergySpaceAlpha α)).symm
    (E.resolventFunctional α f)

theorem resolventEnergy_inner (hc : E.IsClosed) (f : H) (v : E.EnergySpaceAlpha α) :
    inner ℝ (E.resolventEnergy α hc f) v = inner ℝ f (E.toDomainAlpha α v : H) := by
  let : CompleteSpace (E.EnergySpaceAlpha α) := E.completeEnergySpaceAlpha α hc
  calc
    inner ℝ (E.resolventEnergy α hc f) v = E.resolventFunctional α f v := by
      change inner ℝ ((InnerProductSpace.toDual ℝ (E.EnergySpaceAlpha α)).symm
        (E.resolventFunctional α f)) v = _
      exact InnerProductSpace.toDual_symm_apply
    _ = _ := E.resolventFunctional_apply α f v

/-- The resolvent as an element of the original form domain. -/
noncomputable def resolvent (hc : E.IsClosed) (f : H) : E.domain :=
  E.toDomainAlpha α (E.resolventEnergy α hc f)

theorem resolvent_isSolution (hc : E.IsClosed) (f : H) :
    E.IsResolventSolution α f (E.resolvent α hc f) := by
  intro v
  have h := E.resolventEnergy_inner α hc f (E.ofDomainAlpha α v)
  rw [E.energyAlpha_inner α, E.toDomainAlpha_ofDomainAlpha] at h
  exact h

theorem exists_resolventSolution (hc : E.IsClosed) (f : H) :
    ∃ u : E.domain, E.IsResolventSolution α f u :=
  ⟨E.resolvent α hc f, E.resolvent_isSolution α hc f⟩

/-- The Riesz solution is the only solution of the weak equation. -/
theorem eq_resolvent_of_isSolution (hc : E.IsClosed) (f : H) (u : E.domain)
    (hu : E.IsResolventSolution α f u) : u = E.resolvent α hc f := by
  have h : E.ofDomainAlpha α u = E.resolventEnergy α hc f := by
    apply ext_inner_right ℝ
    intro v
    rw [E.resolventEnergy_inner α hc f v, E.energyAlpha_inner α, E.toDomainAlpha_ofDomainAlpha]
    exact hu (E.toDomainAlpha α v)
  change u = E.toDomainAlpha α (E.resolventEnergy α hc f)
  exact (E.toDomainAlpha_ofDomainAlpha α u).symm.trans
    (congrArg (E.toDomainAlpha α) h)

theorem existsUnique_resolventSolution (hc : E.IsClosed) (f : H) :
    ∃! u : E.domain, E.IsResolventSolution α f u :=
  ⟨E.resolvent α hc f, E.resolvent_isSolution α hc f,
    fun u hu => E.eq_resolvent_of_isSolution α hc f u hu⟩

/-- The functional norm bound follows from the ambient inclusion bound. -/
theorem resolventFunctional_norm_le (f : H) :
    ‖E.resolventFunctional α f‖ ≤ (Real.sqrt α)⁻¹ * ‖f‖ := by
  have hs : 0 < Real.sqrt α := Real.sqrt_pos.2 (Fact.out : 0 < α)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (inv_nonneg.mpr hs.le) (norm_nonneg f))
  intro v
  rw [E.resolventFunctional_apply]
  have hv : ‖(E.toDomainAlpha α v : H)‖ ≤ (Real.sqrt α)⁻¹ * ‖v‖ := by
    calc
      ‖(E.toDomainAlpha α v : H)‖ ≤ ‖v‖ / Real.sqrt α :=
        (le_div_iff₀ hs).2 (by
          simpa only [mul_comm] using E.sqrt_alpha_mul_ambient_norm_le α v)
      _ = (Real.sqrt α)⁻¹ * ‖v‖ := by rw [div_eq_mul_inv, mul_comm]
  calc
    ‖inner ℝ f (E.toDomainAlpha α v : H)‖ ≤ ‖f‖ * ‖(E.toDomainAlpha α v : H)‖ :=
      norm_inner_le_norm _ _
    _ ≤ ‖f‖ * ((Real.sqrt α)⁻¹ * ‖v‖) := mul_le_mul_of_nonneg_left hv (norm_nonneg f)
    _ = ((Real.sqrt α)⁻¹ * ‖f‖) * ‖v‖ := by ring

/-- The Riesz map is isometric. -/
theorem resolventEnergy_norm_le (hc : E.IsClosed) (f : H) :
    ‖E.resolventEnergy α hc f‖ ≤ (Real.sqrt α)⁻¹ * ‖f‖ := by
  let : CompleteSpace (E.EnergySpaceAlpha α) := E.completeEnergySpaceAlpha α hc
  calc
    ‖E.resolventEnergy α hc f‖ = ‖E.resolventFunctional α f‖ := by
      change ‖(InnerProductSpace.toDual ℝ (E.EnergySpaceAlpha α)).symm
        (E.resolventFunctional α f)‖ = _
      exact LinearIsometryEquiv.norm_map _ _
    _ ≤ _ := E.resolventFunctional_norm_le α f

/-- The resolvent is a bounded linear map into the shifted energy space. -/
noncomputable def resolventEnergyMap (hc : E.IsClosed) : H →L[ℝ] E.EnergySpaceAlpha α := by
  let L : H →ₗ[ℝ] E.EnergySpaceAlpha α :=
    { toFun := E.resolventEnergy α hc
      map_add' := by
        intro f g
        apply ext_inner_right ℝ
        intro v
        simp only [inner_add_left, E.resolventEnergy_inner α hc]
      map_smul' := by
        intro r f
        apply ext_inner_right ℝ
        intro v
        change inner ℝ (E.resolventEnergy α hc (r • f)) v =
          inner ℝ (r • E.resolventEnergy α hc f) v
        simp only [real_inner_smul_left, E.resolventEnergy_inner α hc] }
  refine L.mkContinuous (Real.sqrt α)⁻¹ ?_
  intro f
  change ‖E.resolventEnergy α hc f‖ ≤ (Real.sqrt α)⁻¹ * ‖f‖
  exact E.resolventEnergy_norm_le α hc f

@[simp] theorem resolventEnergyMap_apply (hc : E.IsClosed) (f : H) :
    E.resolventEnergyMap α hc f = E.resolventEnergy α hc f := rfl

/-- The ambient resolvent, as a continuous linear operator on H. -/
noncomputable def resolventMap (hc : E.IsClosed) : H →L[ℝ] H :=
  (E.energyAlphaInclusion α).comp (E.resolventEnergyMap α hc)

@[simp] theorem resolventMap_apply (hc : E.IsClosed) (f : H) :
    E.resolventMap α hc f = (E.resolvent α hc f : H) := rfl

/-- The sharp pointwise ambient bound. -/
theorem alpha_mul_norm_resolvent_le (hc : E.IsClosed) (f : H) :
    α * ‖(E.resolvent α hc f : H)‖ ≤ ‖f‖ := by
  let u := E.resolvent α hc f
  change α * ‖(u : H)‖ ≤ ‖f‖
  have he := E.resolvent_isSolution α hc f u
  change E.shifted α u u = inner ℝ f (u : H) at he
  rw [E.shifted_alpha_self] at he
  have h := le_trans (E.alpha_mul_norm_sq_le_energyAlpha α u)
    (he.le.trans (real_inner_le_norm f (u : H)))
  by_cases hz : ‖(u : H)‖ = 0
  · rw [hz, mul_zero]
    exact norm_nonneg f
  · have hp : 0 < ‖(u : H)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    apply (mul_le_mul_iff_of_pos_right hp).mp
    calc
      (α * ‖(u : H)‖) * ‖(u : H)‖ = α * ‖(u : H)‖ ^ 2 := by ring
      _ ≤ ‖f‖ * ‖(u : H)‖ := h

/-- The ambient operator norm is at most the reciprocal of the parameter. -/
theorem resolventMap_norm_le (hc : E.IsClosed) : ‖E.resolventMap α hc‖ ≤ α⁻¹ := by
  have hα : 0 < α := Fact.out
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hα.le)
  intro f
  rw [E.resolventMap_apply]
  calc
    ‖(E.resolvent α hc f : H)‖ ≤ ‖f‖ / α :=
      (le_div_iff₀ hα).2 (by simpa only [mul_comm] using E.alpha_mul_norm_resolvent_le α hc f)
    _ = α⁻¹ * ‖f‖ := by rw [div_eq_mul_inv, mul_comm]

end PositiveShift

end DirichletForms.SymmetricForm
