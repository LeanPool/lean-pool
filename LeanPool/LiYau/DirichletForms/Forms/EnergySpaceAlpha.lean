/-
Copyright (c) 2026 Yuka Ota. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuka Ota
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.DirichletForms.Forms.Complete

/-!
# Energy spaces for positive shifts

For a nonnegative symmetric form, the shifted inner product at every positive
parameter is positive definite. Its norm is equivalent to the energy norm
at parameter one. In particular, completeness is independent of the shift.
The original `EnergySpace` and its instances are left unchanged.
-/

@[expose] public section

namespace DirichletForms.SymmetricForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The diagonal of the shifted form at an arbitrary real parameter. -/
noncomputable def energyAlpha (E : SymmetricForm H) (α : ℝ) (u : E.domain) : ℝ :=
  E.energy u + α * ‖(u : H)‖ ^ 2

theorem shifted_alpha_self (E : SymmetricForm H) (α : ℝ) (u : E.domain) :
    E.shifted α u u = E.energyAlpha α u := by
  simp only [shifted, energyAlpha, energy, real_inner_self_eq_norm_sq]

theorem energyAlpha_one (E : SymmetricForm H) (u : E.domain) :
    E.energyAlpha 1 u = E.energyOne u := by
  simp only [energyAlpha, energyOne, one_mul]

theorem alpha_mul_norm_sq_le_energyAlpha (E : SymmetricForm H)
    (α : ℝ) (u : E.domain) :
    α * ‖(u : H)‖ ^ 2 ≤ E.energyAlpha α u := by
  unfold energyAlpha
  linarith [E.energy_nonneg u]

theorem energyAlpha_nonneg (E : SymmetricForm H) {α : ℝ} (hα : 0 ≤ α)
    (u : E.domain) : 0 ≤ E.energyAlpha α u :=
  le_trans (mul_nonneg hα (sq_nonneg _)) (E.alpha_mul_norm_sq_le_energyAlpha α u)

/-- Lower comparison of squared energy norms. -/
theorem min_mul_energyOne_le_energyAlpha (E : SymmetricForm H)
    (α : ℝ) (u : E.domain) :
    min 1 α * E.energyOne u ≤ E.energyAlpha α u := by
  unfold energyOne energyAlpha
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) α) (E.energy_nonneg u)
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) α)
    (sq_nonneg ‖(u : H)‖)
  rw [mul_add]
  simpa only [one_mul] using add_le_add h₁ h₂

/-- Upper comparison of squared energy norms. -/
theorem energyAlpha_le_max_mul_energyOne (E : SymmetricForm H)
    (α : ℝ) (u : E.domain) :
    E.energyAlpha α u ≤ max 1 α * E.energyOne u := by
  unfold energyOne energyAlpha
  have h₁ := mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) α) (E.energy_nonneg u)
  have h₂ := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) α)
    (sq_nonneg ‖(u : H)‖)
  rw [mul_add]
  simpa only [one_mul] using add_le_add h₁ h₂

/-- A type synonym for the domain with the energy norm at parameter `α`.
The norm and inner product instances require `Fact (0 < α)`. -/
def EnergySpaceAlpha (E : SymmetricForm H) (_parameter : ℝ) : Type _ := E.domain

instance (E : SymmetricForm H) (α : ℝ) : AddCommGroup (E.EnergySpaceAlpha α) :=
  inferInstanceAs (AddCommGroup E.domain)

instance (E : SymmetricForm H) (α : ℝ) : Module ℝ (E.EnergySpaceAlpha α) :=
  inferInstanceAs (Module ℝ E.domain)

/-- Forget the shifted energy-space structure. -/
def toDomainAlpha (E : SymmetricForm H) (α : ℝ) (u : E.EnergySpaceAlpha α) :
    E.domain := u

/-- Regard a domain element as an element of the shifted energy space. -/
def ofDomainAlpha (E : SymmetricForm H) (α : ℝ) (u : E.domain) :
    E.EnergySpaceAlpha α := u

@[simp] theorem toDomainAlpha_ofDomainAlpha (E : SymmetricForm H) (α : ℝ)
    (u : E.domain) : E.toDomainAlpha α (E.ofDomainAlpha α u) = u := rfl

@[simp] theorem ofDomainAlpha_toDomainAlpha (E : SymmetricForm H) (α : ℝ)
    (u : E.EnergySpaceAlpha α) : E.ofDomainAlpha α (E.toDomainAlpha α u) = u := rfl

@[simp] theorem toDomainAlpha_sub (E : SymmetricForm H) (α : ℝ)
    (u v : E.EnergySpaceAlpha α) :
    E.toDomainAlpha α (u - v) = E.toDomainAlpha α u - E.toDomainAlpha α v := rfl

section PositiveShift

variable (E : SymmetricForm H) (α : ℝ) [Fact (0 < α)]

/-- The shifted form at a positive parameter is a real inner product. -/
@[instance_reducible]
noncomputable def energyAlphaCore : InnerProductSpace.Core ℝ (E.EnergySpaceAlpha α) where
  inner u v := E.shifted α (E.toDomainAlpha α u) (E.toDomainAlpha α v)
  conj_inner_symm u v := by
    change E.shifted α (E.toDomainAlpha α v) (E.toDomainAlpha α u) =
      E.shifted α (E.toDomainAlpha α u) (E.toDomainAlpha α v)
    unfold shifted
    rw [E.posSemidef.eq (E.toDomainAlpha α v) (E.toDomainAlpha α u),
      real_inner_comm (E.toDomainAlpha α u : H) (E.toDomainAlpha α v : H)]
  re_inner_nonneg u := by
    change 0 ≤ E.shifted α (E.toDomainAlpha α u) (E.toDomainAlpha α u)
    rw [E.shifted_alpha_self]
    exact E.energyAlpha_nonneg (Fact.out : 0 < α).le _
  add_left u v w := by
    change E.shifted α (E.toDomainAlpha α u + E.toDomainAlpha α v) (E.toDomainAlpha α w) =
      E.shifted α (E.toDomainAlpha α u) (E.toDomainAlpha α w) +
        E.shifted α (E.toDomainAlpha α v) (E.toDomainAlpha α w)
    simp only [shifted, map_add, LinearMap.add_apply, Submodule.coe_add, inner_add_left]
    ring
  smul_left u v r := by
    change E.shifted α (r • E.toDomainAlpha α u) (E.toDomainAlpha α v) =
      r * E.shifted α (E.toDomainAlpha α u) (E.toDomainAlpha α v)
    simp only [shifted, map_smul, LinearMap.smul_apply, Submodule.coe_smul,
      real_inner_smul_left, smul_eq_mul]
    ring
  definite u hu := by
    change E.shifted α (E.toDomainAlpha α u) (E.toDomainAlpha α u) = 0 at hu
    rw [E.shifted_alpha_self] at hu
    have hα : 0 < α := Fact.out
    have hle := E.alpha_mul_norm_sq_le_energyAlpha α (E.toDomainAlpha α u)
    rw [hu] at hle
    have hmul : α * ‖(E.toDomainAlpha α u : H)‖ ^ 2 = 0 :=
      le_antisymm hle (mul_nonneg hα.le (sq_nonneg _))
    have hsq : ‖(E.toDomainAlpha α u : H)‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hα.ne'
    have hn : ‖(E.toDomainAlpha α u : H)‖ = 0 := by
      nlinarith only [hsq, norm_nonneg (E.toDomainAlpha α u : H)]
    have hz : E.toDomainAlpha α u = 0 := by
      apply Subtype.ext
      exact norm_eq_zero.mp hn
    change E.toDomainAlpha α u = (0 : E.domain)
    exact hz

noncomputable instance : NormedAddCommGroup (E.EnergySpaceAlpha α) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (E.EnergySpaceAlpha α) _ _ _
    (E.energyAlphaCore α)

noncomputable instance : InnerProductSpace ℝ (E.EnergySpaceAlpha α) := by
  exact InnerProductSpace.ofCore (E.energyAlphaCore α).toCore

/-- The inner product is precisely the shifted form. -/
theorem energyAlpha_inner (u v : E.EnergySpaceAlpha α) :
    inner ℝ u v = E.shifted α (E.toDomainAlpha α u) (E.toDomainAlpha α v) := rfl

/-- The norm squared is the shifted diagonal energy. -/
theorem energyAlpha_norm_sq (u : E.EnergySpaceAlpha α) :
    ‖u‖ ^ 2 = E.energyAlpha α (E.toDomainAlpha α u) := by
  calc
    ‖u‖ ^ 2 = inner ℝ u u := (real_inner_self_eq_norm_sq u).symm
    _ = E.shifted α (E.toDomainAlpha α u) (E.toDomainAlpha α u) :=
      E.energyAlpha_inner α u u
    _ = E.energyAlpha α (E.toDomainAlpha α u) := E.shifted_alpha_self α _

/-- The lower norm comparison, on a common domain element. -/
theorem energyAlpha_norm_ge (u : E.domain) :
    Real.sqrt (min 1 α) * ‖E.ofDomain u‖ ≤ ‖E.ofDomainAlpha α u‖ := by
  have hα : 0 < α := Fact.out
  have hm : 0 ≤ min 1 α := le_min zero_le_one hα.le
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).1
  rw [mul_pow, Real.sq_sqrt hm, E.energySpace_norm_sq, E.energyAlpha_norm_sq,
    E.toDomain_ofDomain, E.toDomainAlpha_ofDomainAlpha]
  exact E.min_mul_energyOne_le_energyAlpha α u

/-- The upper norm comparison, on a common domain element. -/
theorem energyAlpha_norm_le (u : E.domain) :
    ‖E.ofDomainAlpha α u‖ ≤ Real.sqrt (max 1 α) * ‖E.ofDomain u‖ := by
  have hm : 0 ≤ max 1 α := le_trans zero_le_one (le_max_left _ _)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
  rw [mul_pow, Real.sq_sqrt hm, E.energySpace_norm_sq, E.energyAlpha_norm_sq,
    E.toDomain_ofDomain, E.toDomainAlpha_ofDomainAlpha]
  exact E.energyAlpha_le_max_mul_energyOne α u

/-- The identity of the underlying domains, from the shifted space to the
original energy space. -/
def energyAlphaLinearEquiv : E.EnergySpaceAlpha α ≃ₗ[ℝ] E.EnergySpace where
  toFun u := E.ofDomain (E.toDomainAlpha α u)
  invFun u := E.ofDomainAlpha α (E.toDomain u)
  left_inv u := by rfl
  right_inv u := by rfl
  map_add' u v := by rfl
  map_smul' r u := by rfl

/-- The identity on the domain is a continuous linear equivalence, not in
 general an isometry. -/
noncomputable def energyAlphaEquiv : E.EnergySpaceAlpha α ≃L[ℝ] E.EnergySpace := by
  have hα : 0 < α := Fact.out
  have hm : 0 < Real.sqrt (min 1 α) := Real.sqrt_pos.2 (lt_min_iff.2 ⟨zero_lt_one, hα⟩)
  refine (E.energyAlphaLinearEquiv α).toContinuousLinearEquivOfBounds
    (Real.sqrt (min 1 α))⁻¹ (Real.sqrt (max 1 α)) ?_ ?_
  · intro u
    change ‖E.ofDomain (E.toDomainAlpha α u)‖ ≤ (Real.sqrt (min 1 α))⁻¹ * ‖u‖
    have h := E.energyAlpha_norm_ge α (E.toDomainAlpha α u)
    rw [E.ofDomainAlpha_toDomainAlpha] at h
    calc
      ‖E.ofDomain (E.toDomainAlpha α u)‖ ≤ ‖u‖ / Real.sqrt (min 1 α) :=
        (le_div_iff₀ hm).2 (by simpa only [mul_comm] using h)
      _ = (Real.sqrt (min 1 α))⁻¹ * ‖u‖ := by rw [div_eq_mul_inv, mul_comm]
  · intro u
    change ‖E.ofDomainAlpha α (E.toDomain u)‖ ≤ Real.sqrt (max 1 α) * ‖u‖
    simpa only [E.ofDomain_toDomain] using E.energyAlpha_norm_le α (E.toDomain u)

/-- Completeness does not depend on the positive shift. -/
theorem completeEnergySpaceAlpha_iff :
    CompleteSpace (E.EnergySpaceAlpha α) ↔ CompleteSpace E.EnergySpace := by
  let e := E.energyAlphaEquiv α
  exact e.isUniformEmbedding.isUniformInducing.completeSpace_congr e.surjective

/-- A closed form has a complete energy space for every positive shift. -/
theorem completeEnergySpaceAlpha (hc : E.IsClosed) :
    CompleteSpace (E.EnergySpaceAlpha α) :=
  (E.completeEnergySpaceAlpha_iff α).2 (E.completeEnergySpace hc)

/-- Completeness at any positive shift characterizes closedness. -/
theorem isClosed_iff_completeEnergySpaceAlpha :
    E.IsClosed ↔ CompleteSpace (E.EnergySpaceAlpha α) :=
  (E.isClosed_iff_completeEnergySpace).trans (E.completeEnergySpaceAlpha_iff α).symm

/-- The ambient norm is controlled by the shifted energy norm. -/
theorem sqrt_alpha_mul_ambient_norm_le (u : E.EnergySpaceAlpha α) :
    Real.sqrt α * ‖(E.toDomainAlpha α u : H)‖ ≤ ‖u‖ := by
  have hα : 0 < α := Fact.out
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).1
  rw [mul_pow, Real.sq_sqrt hα.le, E.energyAlpha_norm_sq]
  exact E.alpha_mul_norm_sq_le_energyAlpha α (E.toDomainAlpha α u)

/-- The continuous natural inclusion, with the bound `1 / sqrt α`. -/
noncomputable def energyAlphaInclusion : E.EnergySpaceAlpha α →L[ℝ] H := by
  let j : E.EnergySpaceAlpha α →ₗ[ℝ] H :=
    { toFun := fun u => (E.toDomainAlpha α u : H)
      map_add' := by intro u v; rfl
      map_smul' := by intro r u; rfl }
  have hα : 0 < α := Fact.out
  have hs : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  refine j.mkContinuous (Real.sqrt α)⁻¹ ?_
  intro u
  change ‖(E.toDomainAlpha α u : H)‖ ≤ (Real.sqrt α)⁻¹ * ‖u‖
  calc
    ‖(E.toDomainAlpha α u : H)‖ ≤ ‖u‖ / Real.sqrt α :=
      (le_div_iff₀ hs).2 (by simpa only [mul_comm] using E.sqrt_alpha_mul_ambient_norm_le α u)
    _ = (Real.sqrt α)⁻¹ * ‖u‖ := by rw [div_eq_mul_inv, mul_comm]

@[simp] theorem energyAlphaInclusion_apply (u : E.EnergySpaceAlpha α) :
    E.energyAlphaInclusion α u = (E.toDomainAlpha α u : H) := rfl

theorem energyAlphaInclusion_injective : Function.Injective (E.energyAlphaInclusion α) := by
  intro u v huv
  have h : E.toDomainAlpha α u = E.toDomainAlpha α v := by
    apply Subtype.ext
    simpa only [E.energyAlphaInclusion_apply] using huv
  simpa only [E.ofDomainAlpha_toDomainAlpha] using congrArg (E.ofDomainAlpha α) h

end PositiveShift

end DirichletForms.SymmetricForm
