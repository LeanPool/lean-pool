/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.SlopeCore
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar

/-!
# Orthogonal complements in K^ι for the dot product, and the slope identity in that language.
-/

@[expose] public section

open Module

namespace ExpAlpha
variable {K : Type*} [Field K] {ι γ : Type*} [Fintype ι] [Fintype γ]

/-- `κ ↦ (v ↦ ∑ κ_a v_a)` -/
noncomputable def dotL : (ι → K) →ₗ[K] Dual K (ι → K) where
  toFun κ :=
    { toFun := fun v => ∑ a, κ a * v a
      map_add' := by
        intro x y
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp [Finset.mul_sum, mul_left_comm] }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro v
    change ∑ a, (x + y) a * v a = ∑ a, x a * v a + ∑ a, y a * v a
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro v
    change ∑ a, (c • x) a * v a = c * ∑ a, x a * v a
    simp [Finset.mul_sum, mul_assoc]

theorem dotL_apply (κ v : ι → K) : dotL κ v = ∑ a, κ a * v a := rfl

theorem dotL_injective : Function.Injective (dotL : (ι → K) →ₗ[K] Dual K (ι → K)) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro κ h
  funext a
  have h1 := congrArg (fun φ : Dual K (ι → K) => φ (Pi.single a 1)) h
  simpa [dotL_apply, Pi.single_apply] using h1

theorem dotL_surjective : Function.Surjective (dotL : (ι → K) →ₗ[K] Dual K (ι → K)) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := K) (V := ι → K)).symm).mp dotL_injective

/-- orthogonal complement for the dot product -/
noncomputable def perp (N : Submodule K (ι → K)) : Submodule K (ι → K) :=
  (N.map dotL).dualCoannihilator

theorem mem_perp (N : Submodule K (ι → K)) (v : ι → K) :
    v ∈ perp N ↔ ∀ κ ∈ N, ∑ a, κ a * v a = 0 := by
  classical
  unfold perp
  rw [Submodule.mem_dualCoannihilator]
  constructor
  · intro h κ hκ
    exact h (dotL κ) (Submodule.mem_map_of_mem hκ)
  · intro h φ hφ
    obtain ⟨κ, hκ, rfl⟩ := Submodule.mem_map.mp hφ
    exact h κ hκ

theorem finrank_map_dotL (N : Submodule K (ι → K)) : finrank K (N.map dotL) = finrank K N :=
  (Submodule.equivMapOfInjective dotL dotL_injective N).finrank_eq.symm

/-- the span of the rows of a matrix -/
noncomputable def rowSp (Cm : Matrix γ ι K) : Submodule K (ι → K) :=
  LinearMap.range (Cm.transpose.mulVecLin)

theorem dotL_adj (Cm : Matrix γ ι K) (lam : γ → K) (v : ι → K) :
    dotL (Cm.transpose.mulVec lam) v = dotL lam (Cm.mulVec v) := by
  classical
  simp only [dotL_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem range_dualMap_eq (Cm : Matrix γ ι K) :
    LinearMap.range (Cm.mulVecLin).dualMap = (rowSp Cm).map dotL := by
  classical
  ext φ
  constructor
  · rintro ⟨ψ, rfl⟩
    obtain ⟨lam, rfl⟩ := dotL_surjective ψ
    refine ⟨Cm.transpose.mulVec lam, ⟨lam, rfl⟩, ?_⟩
    apply LinearMap.ext
    intro v
    rw [LinearMap.dualMap_apply, Matrix.mulVecLin_apply]
    exact dotL_adj Cm lam v
  · rintro ⟨κ, ⟨lam, rfl⟩, rfl⟩
    refine ⟨dotL lam, ?_⟩
    apply LinearMap.ext
    intro v
    rw [LinearMap.dualMap_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
    exact (dotL_adj Cm lam v).symm

theorem perp_finrank (N : Submodule K (ι → K)) :
    finrank K (perp N) + finrank K N = Fintype.card ι := by
  classical
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq (N.map dotL)
  rw [finrank_map_dotL, Module.finrank_fintype_fun_eq_card] at h
  unfold perp
  omega

/-- `dim C(N^⊥) = dim (rows + N) - dim N` -/
theorem perp_map_finrank (Cm : Matrix γ ι K) (N : Submodule K (ι → K)) :
    finrank K ((perp N).map Cm.mulVecLin) + finrank K N = finrank K ↥(rowSp Cm ⊔ N) := by
  classical
  have h := finrank_map_coannihilator Cm.mulVecLin (N.map dotL)
  rw [range_dualMap_eq, ← Submodule.map_inf dotL dotL_injective, finrank_map_dotL,
    finrank_map_dotL] at h
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (rowSp Cm) N
  unfold perp
  omega

end ExpAlpha
