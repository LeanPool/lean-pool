/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Projection

/-! # Rank Pair Linear Pivot

Support for the physical clock synchronization theorem. -/

public section

namespace C179Analytic

open Module

variable {K E Q A : Type*} [DivisionRing K]
  [AddCommGroup E] [Module K E] [AddCommGroup Q] [Module K Q]
  [AddCommGroup A] [Module K A]

/-- A fixed projection that preserves the actual derivative rank has
the same kernel as the original host derivative. This is used at every
point in a constant-rank neighborhood of the pivot. -/
theorem projectedRankKer [FiniteDimensional K E] (q : E →ₗ[K] Q) (p : Q →ₗ[K] A)
    (hr : finrank K (LinearMap.range (p.comp q)) = finrank K (LinearMap.range q)) :
    LinearMap.ker (p.comp q) = LinearMap.ker q := by
  have hle : LinearMap.ker q ≤ LinearMap.ker (p.comp q) := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    simp only [LinearMap.comp_apply, hv, map_zero]
  have hq := q.finrank_range_add_finrank_ker
  have hp := (p.comp q).finrank_range_add_finrank_ker
  rw [hr] at hp
  exact (Submodule.eq_of_le_of_finrank_eq hle
    (Nat.add_left_cancel (hq.trans hp.symm))).symm

/-- Equal rank of the actual stacked derivative implies the height
derivative kills every host-vertical tangent. No kernel equality
or derivative vanishing is taken as an extra hypothesis. -/
theorem rankPairEqualKernel [FiniteDimensional K E]
    (q : E →ₗ[K] Q) (t : E →ₗ[K] K)
    (hr : finrank K (LinearMap.range (q.prod t)) = finrank K (LinearMap.range q)) :
    LinearMap.ker q ≤ LinearMap.ker t := by
  have hle : LinearMap.ker (q.prod t) ≤ LinearMap.ker q := by
    rw [LinearMap.ker_prod]
    exact inf_le_left
  have hq := q.finrank_range_add_finrank_ker
  have ht := (q.prod t).finrank_range_add_finrank_ker
  rw [hr] at ht
  have hk : LinearMap.ker (q.prod t) = LinearMap.ker q :=
    Submodule.eq_of_le_of_finrank_eq hle (Nat.add_left_cancel (ht.trans hq.symm))
  rw [← hk, LinearMap.ker_prod]
  exact inf_le_right

/-- Use a fixed linear projection onto the host derivative range at
the actual point, rather than selecting coordinate minors. The
projection never replaces the original host coordinate vector. -/
theorem rankHostProjection (q : E →ₗ[K] Q) :
    ∃ p : Q →ₗ[K] LinearMap.range q, p.comp q = q.rangeRestrict := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range q)
  let p := (LinearMap.range q).projectionOnto C hC
  refine ⟨p, ?_⟩
  apply LinearMap.ext
  intro v
  exact Submodule.projectionOnto_apply_left hC (q.rangeRestrict v)

private theorem rangeRestrictHeightRank [FiniteDimensional K E]
    (q : E →ₗ[K] Q) (t : E →ₗ[K] K) :
    finrank K (LinearMap.range (q.rangeRestrict.prod t)) =
      finrank K (LinearMap.range (q.prod t)) := by
  have hk : LinearMap.ker (q.rangeRestrict.prod t) = LinearMap.ker (q.prod t) := by
    simp only [LinearMap.ker_prod, LinearMap.ker_rangeRestrict]
  have h₁ := (q.rangeRestrict.prod t).finrank_range_add_finrank_ker
  have h₂ := (q.prod t).finrank_range_add_finrank_ker
  rw [hk] at h₁
  exact Nat.add_right_cancel (h₁.trans h₂.symm)

/-- The equal and increment cases exhaust the ranks of the original
host and host-plus-one-height maps. -/
theorem rankPairSplit [FiniteDimensional K E]
    (q : E →ₗ[K] Q) (t : E →ₗ[K] K) :
    finrank K (LinearMap.range (q.prod t)) = finrank K (LinearMap.range q) ∨
    finrank K (LinearMap.range (q.prod t)) = finrank K (LinearMap.range q) + 1 := by
  let g := q.rangeRestrict.prod t
  let pr := (LinearMap.fst K (LinearMap.range q) K).comp (LinearMap.range g).subtype
  have hs : Function.Surjective pr := by
    intro a
    obtain ⟨v, hv⟩ := q.surjective_rangeRestrict a
    exact ⟨⟨g v, ⟨v, rfl⟩⟩, hv⟩
  have hl := LinearMap.finrank_le_finrank_of_surjective hs
  have hu : finrank K (LinearMap.range g) ≤ finrank K (LinearMap.range q) + 1 := by
    simpa only [Module.finrank_prod, Module.finrank_self] using Submodule.finrank_le
      (LinearMap.range g)
  have hg : finrank K (LinearMap.range g) = finrank K (LinearMap.range (q.prod t)) :=
    rangeRestrictHeightRank q t
  rw [hg] at hl hu
  rcases eq_or_lt_of_le hl with he | hlt
  · exact Or.inl he.symm
  · exact Or.inr (le_antisymm hu (Nat.succ_le_of_lt hlt))

/-- Rank increase by one makes the actual height jointly free with
the host derivative-range coordinates. The height component is the
original linear map, not a replacement height coordinate. -/
theorem rankPairRiseSurjective [FiniteDimensional K E]
    (q : E →ₗ[K] Q) (t : E →ₗ[K] K)
    (hr : finrank K (LinearMap.range (q.prod t)) = finrank K (LinearMap.range q) + 1) :
    Function.Surjective (q.rangeRestrict.prod t) := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [rangeRestrictHeightRank, hr, Module.finrank_prod, Module.finrank_self]

/-- Keep a surjective coordinate map as the first coordinates and
complete it with a projection onto its actual kernel. -/
theorem surjectivePivotCompletion (f : E →ₗ[K] A) (hf : Function.Surjective f) :
    ∃ R : E →ₗ[K] LinearMap.ker f, ∃ L : E ≃ₗ[K] A × LinearMap.ker f,
      ∀ v, L v = (f v, R v) := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  let R := (LinearMap.ker f).projectionOnto C hC
  have hr : LinearMap.range R = ⊤ := Submodule.range_projectionOnto hC
  have hk : IsCompl (LinearMap.ker f) (LinearMap.ker R) := by
    rw [show LinearMap.ker R = C from Submodule.ker_projectionOnto hC]
    exact hC
  exact ⟨R, LinearMap.equivProdOfSurjectiveOfIsCompl f R
    (LinearMap.range_eq_top.mpr hf) hr hk, fun _ => rfl⟩

/-- Pointwise equal-rank pivot for the original host derivative,
together with the derived height-kernel identity. -/
theorem rankPairEqualPivot [FiniteDimensional K E]
    (q : E →ₗ[K] Q) (t : E →ₗ[K] K)
    (hr : finrank K (LinearMap.range (q.prod t)) = finrank K (LinearMap.range q)) :
    ∃ p : Q →ₗ[K] LinearMap.range q, ∃ R : E →ₗ[K] LinearMap.ker q.rangeRestrict,
    ∃ L : E ≃ₗ[K] LinearMap.range q × LinearMap.ker q.rangeRestrict,
      p.comp q = q.rangeRestrict ∧ (∀ v, L v = (p (q v), R v)) ∧
      LinearMap.ker q ≤ LinearMap.ker t := by
  obtain ⟨p, hp⟩ := rankHostProjection q
  obtain ⟨R, L, hL⟩ := surjectivePivotCompletion q.rangeRestrict q.surjective_rangeRestrict
  refine ⟨p, R, L, hp, ?_, rankPairEqualKernel q t hr⟩
  intro v
  have hv : p (q v) = q.rangeRestrict v :=
    congrArg (fun f : E →ₗ[K] LinearMap.range q => f v) hp
  rw [hL v, hv]

/-- Pointwise rank-increment pivot. Its second coordinate is exactly
the supplied physical height derivative. -/
theorem rankPairRisePivot [FiniteDimensional K E]
    (q : E →ₗ[K] Q) (t : E →ₗ[K] K)
    (hr : finrank K (LinearMap.range (q.prod t)) = finrank K (LinearMap.range q) + 1) :
    let g := q.rangeRestrict.prod t
    ∃ p : Q →ₗ[K] LinearMap.range q, ∃ R : E →ₗ[K] LinearMap.ker g,
    ∃ L : E ≃ₗ[K] LinearMap.range q × (K × LinearMap.ker g),
      p.comp q = q.rangeRestrict ∧
      ∀ v, L v = (p (q v), (t v, R v)) := by
  let g := q.rangeRestrict.prod t
  obtain ⟨p, hp⟩ := rankHostProjection q
  obtain ⟨R, L, hL⟩ := surjectivePivotCompletion g (rankPairRiseSurjective q t hr)
  let A := LinearEquiv.prodAssoc K (LinearMap.range q) K (LinearMap.ker g)
  refine ⟨p, R, L.trans A, hp, ?_⟩
  intro v
  have hv : p (q v) = q.rangeRestrict v :=
    congrArg (fun f : E →ₗ[K] LinearMap.range q => f v) hp
  rw [LinearEquiv.trans_apply, hL v, hv]
  simp only [A, g, LinearEquiv.prodAssoc_apply, LinearMap.prod_apply]
  rfl

end C179Analytic
