/-
Copyright (c) 2026 Yuka Ota. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuka Ota
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import LeanPool.LiYau.DirichletForms.Forms.Closed

/-!
# The energy inner product space

The form domain has a second norm, induced by the shifted form at α = 1.
A type synonym keeps this norm separate from the ambient norm.
-/

@[expose] public section

namespace DirichletForms.SymmetricForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A copy of the form domain carrying the energy norm. -/
def EnergySpace (E : SymmetricForm H) : Type _ := E.domain

instance (E : SymmetricForm H) : AddCommGroup E.EnergySpace :=
  inferInstanceAs (AddCommGroup E.domain)

instance (E : SymmetricForm H) : Module ℝ E.EnergySpace :=
  inferInstanceAs (Module ℝ E.domain)

/-- Forget the energy-space structure. -/
def toDomain (E : SymmetricForm H) (u : E.EnergySpace) : E.domain := u

/-- Regard a domain element as an element of the energy space. -/
def ofDomain (E : SymmetricForm H) (u : E.domain) : E.EnergySpace := u

@[simp] theorem toDomain_ofDomain (E : SymmetricForm H) (u : E.domain) :
    E.toDomain (E.ofDomain u) = u := rfl

@[simp] theorem ofDomain_toDomain (E : SymmetricForm H) (u : E.EnergySpace) :
    E.ofDomain (E.toDomain u) = u := rfl

@[simp] theorem toDomain_sub (E : SymmetricForm H) (u v : E.EnergySpace) :
    E.toDomain (u - v) = E.toDomain u - E.toDomain v := rfl

/-- The diagonal of the shifted form equals the squared energy norm. -/
theorem shifted_one_self (E : SymmetricForm H) (u : E.domain) :
    E.shifted 1 u u = E.energyOne u := by
  simp only [shifted, energyOne, energy, one_mul, real_inner_self_eq_norm_sq]

/-- The shifted form defines a positive definite real inner product. -/
@[instance_reducible]
noncomputable def energyCore (E : SymmetricForm H) :
    InnerProductSpace.Core ℝ E.EnergySpace where
  inner u v := E.shifted 1 (E.toDomain u) (E.toDomain v)
  conj_inner_symm u v := by
    change E.shifted 1 (E.toDomain v) (E.toDomain u) =
      E.shifted 1 (E.toDomain u) (E.toDomain v)
    unfold shifted
    rw [E.posSemidef.eq (E.toDomain v) (E.toDomain u),
      real_inner_comm (E.toDomain u : H) (E.toDomain v : H)]
  re_inner_nonneg u := by
    change 0 ≤ E.shifted 1 (E.toDomain u) (E.toDomain u)
    rw [E.shifted_one_self]
    exact E.energyOne_nonneg _
  add_left u v w := by
    change E.shifted 1 (E.toDomain u + E.toDomain v) (E.toDomain w) =
      E.shifted 1 (E.toDomain u) (E.toDomain w) +
        E.shifted 1 (E.toDomain v) (E.toDomain w)
    simp only [shifted, map_add, LinearMap.add_apply, Submodule.coe_add,
      inner_add_left, one_mul]; ring
  smul_left u v r := by
    change E.shifted 1 (r • E.toDomain u) (E.toDomain v) =
      r * E.shifted 1 (E.toDomain u) (E.toDomain v)
    simp only [shifted, map_smul, LinearMap.smul_apply, Submodule.coe_smul,
      real_inner_smul_left, smul_eq_mul, one_mul]; ring
  definite u hu := by
    change E.shifted 1 (E.toDomain u) (E.toDomain u) = 0 at hu
    rw [E.shifted_one_self] at hu
    have hle := E.norm_sq_le_energyOne (E.toDomain u)
    have hn : ‖(E.toDomain u : H)‖ = 0 := by
      nlinarith [norm_nonneg (E.toDomain u : H)]
    have hzero : E.toDomain u = 0 := by
      apply Subtype.ext
      exact norm_eq_zero.mp hn
    change E.toDomain u = (0 : E.domain)
    exact hzero

noncomputable instance (E : SymmetricForm H) : NormedAddCommGroup E.EnergySpace :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ E.EnergySpace _ _ _ E.energyCore

noncomputable instance (E : SymmetricForm H) : InnerProductSpace ℝ E.EnergySpace := by
  exact InnerProductSpace.ofCore E.energyCore.toCore

/-- The new inner product is the original form plus the ambient inner product. -/
theorem energySpace_inner (E : SymmetricForm H) (u v : E.EnergySpace) :
    inner ℝ u v = E.shifted 1 (E.toDomain u) (E.toDomain v) := rfl

/-- The energy-space norm has the expected square. -/
theorem energySpace_norm_sq (E : SymmetricForm H) (u : E.EnergySpace) :
    ‖u‖ ^ 2 = E.energyOne (E.toDomain u) := by
  calc
    ‖u‖ ^ 2 = inner ℝ u u := (real_inner_self_eq_norm_sq u).symm
    _ = E.shifted 1 (E.toDomain u) (E.toDomain u) := E.energySpace_inner u u
    _ = E.energyOne (E.toDomain u) := E.shifted_one_self _

/-- The ambient norm is bounded by the energy-space norm. -/
theorem ambient_norm_le (E : SymmetricForm H) (u : E.EnergySpace) :
    ‖(E.toDomain u : H)‖ ≤ ‖u‖ := by
  have h := E.norm_sq_le_energyOne (E.toDomain u)
  rw [← E.energySpace_norm_sq u] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The natural continuous linear inclusion into the ambient space. -/
noncomputable def energyInclusion (E : SymmetricForm H) :
    E.EnergySpace →L[ℝ] H := by
  let j : E.EnergySpace →ₗ[ℝ] H :=
    { toFun := fun u => (E.toDomain u : H)
      map_add' := by intro u v; rfl
      map_smul' := by intro r u; rfl }
  exact j.mkContinuous 1 (by
    intro u
    rw [one_mul]
    change ‖(E.toDomain u : H)‖ ≤ ‖u‖
    exact E.ambient_norm_le u)

end DirichletForms.SymmetricForm
