/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Tactic.TypeStar
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Stage 1, second half: the linear-algebra core of Lemma 3.8 (d / e is a slope).
-/

@[expose] public section

open Module

namespace ExpAlpha

/-- rank–nullity for the restriction of `C` to a subspace `S`. -/
theorem finrank_map_add_finrank_inf_ker {K M E : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup E] [Module K E] [FiniteDimensional K M] (C : M →ₗ[K] E) (S : Submodule K M) :
    finrank K ↥(S.map C) + finrank K ↥(S ⊓ LinearMap.ker C) = finrank K S := by
  have h := LinearMap.finrank_range_add_finrank_ker (C.domRestrict S)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have e := (Submodule.equivMapOfInjective S.subtype (Submodule.injective_subtype S)
      (Submodule.comap S.subtype (LinearMap.ker C))).finrank_eq
  rw [Submodule.map_comap_subtype] at e
  omega

/-- `𝒦` = relations, `ℛ = range C.dualMap` = row space, `Σ = 𝒦.dualCoannihilator`.
Then `dim C(Σ) = dim ℛ - dim (ℛ ⊓ 𝒦)`. -/
theorem finrank_map_coannihilator {K M E : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup E] [Module K E] [FiniteDimensional K M] [FiniteDimensional K E]
    (C : M →ₗ[K] E) (𝒦 : Submodule K (Dual K M)) :
    finrank K ↥((𝒦.dualCoannihilator).map C)
        + finrank K ↥(LinearMap.range C.dualMap ⊓ 𝒦)
      = finrank K ↥(LinearMap.range C.dualMap) := by
  have hker : (LinearMap.range C.dualMap).dualCoannihilator = LinearMap.ker C := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    exact Subspace.dualAnnihilator_dualCoannihilator_eq
  have h1 := finrank_map_add_finrank_inf_ker C 𝒦.dualCoannihilator
  rw [← hker, ← Submodule.dualCoannihilator_sup_eq] at h1
  have h2 := Subspace.finrank_add_finrank_dualCoannihilator_eq 𝒦
  have h3 := Subspace.finrank_add_finrank_dualCoannihilator_eq (𝒦 ⊔ LinearMap.range C.dualMap)
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq 𝒦 (LinearMap.range C.dualMap)
  have hc : LinearMap.range C.dualMap ⊓ 𝒦 = 𝒦 ⊓ LinearMap.range C.dualMap := inf_comm _ _
  rw [hc]
  omega

/-- **Lemma 3.8, abstract form.**  A family of functions is a linear map
`Φ : Dual K M → F` (`κ ↦ ∑ κ_a φ_a`).  Then
`d = dim span {φ_a} = dim range Φ` and `e = dim span {L_A} = dim Φ(row space of C)`
are the dimension and the `C`-rank of one subspace `Σ = (ker Φ).dualCoannihilator` of `M`. -/
theorem slope_of_family {K M E F : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    [FiniteDimensional K M] [FiniteDimensional K E]
    (C : M →ₗ[K] E) (Φ : Dual K M →ₗ[K] F) :
    finrank K ↥(LinearMap.range Φ) = finrank K ↥((LinearMap.ker Φ).dualCoannihilator) ∧
    finrank K ↥((LinearMap.range C.dualMap).map Φ)
      = finrank K ↥(((LinearMap.ker Φ).dualCoannihilator).map C) := by
  constructor
  · have h := LinearMap.finrank_range_add_finrank_ker Φ
    have h2 := Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.ker Φ)
    have h3 : finrank K (Dual K M) = finrank K M := Subspace.dual_finrank_eq
    omega
  · have hA := finrank_map_add_finrank_inf_ker Φ (LinearMap.range C.dualMap)
    have hB := finrank_map_coannihilator C (LinearMap.ker Φ)
    omega

/-- Consequence used in the zero estimate: if every subspace has slope `≤ μ`, then `d ≤ μ e`. -/
theorem d_le_mu_e {K M E F : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    [FiniteDimensional K M] [FiniteDimensional K E]
    (C : M →ₗ[K] E) (Φ : Dual K M →ₗ[K] F) (μ : ℚ)
    (hμ : ∀ S : Submodule K M, (finrank K S : ℚ) ≤ μ * finrank K ↥(S.map C)) :
    (finrank K ↥(LinearMap.range Φ) : ℚ)
      ≤ μ * finrank K ↥((LinearMap.range C.dualMap).map Φ) := by
  obtain ⟨h1, h2⟩ := slope_of_family C Φ
  rw [h1, h2]
  exact hμ _

end ExpAlpha
