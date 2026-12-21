/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Progressions.Linear.RationalKernelBudget
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RationalPowerHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A bounded basis of the center and a line in the kernel of a frequency -/

@[expose] public section
open OAI.Erdos3 Module Real Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Terminal.Center

variable {s d : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℚ L]

/-- Matrix of the adjoint map with rows indexed by the input and output coordinates. -/
def adjoint (e : Basis (Fin d) ℚ L) : Matrix (Fin d × Fin d) (Fin d) ℚ :=
  Matrix.of fun jk i => lieStructureConstants e i jk.1 jk.2

theorem adjoint_apply (e : Basis (Fin d) ℚ L) (x : L) (j k : Fin d) :
    (adjoint e).mulVecLin (e.equivFun x) (j, k) = e.repr ⁅x, e j⁆ k := by
  rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  conv_rhs => rw [← e.sum_repr x, sum_lie, map_sum]
  simp only [adjoint, Matrix.of_apply, lieStructureConstants, Basis.equivFun_apply,
    smul_lie, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
      mul_comm]

theorem adjoint_ker (e : Basis (Fin d) ℚ L) (x : L) :
    e.equivFun x ∈ LinearMap.ker (adjoint e).mulVecLin ↔ ∀ y : L, ⁅x, y⁆ = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h y
    have he (j : Fin d) : ⁅x, e j⁆ = 0 := by
      apply e.repr.injective
      ext k
      rw [map_zero, ← adjoint_apply, h]
      rfl
    rw [← e.sum_repr y, lie_sum]
    simp only [lie_smul, he, smul_zero, sum_const_zero]
  · intro h
    funext ⟨j, k⟩
    rw [adjoint_apply, h, map_zero]
    rfl

/-- The kernel of the adjoint representation is computed in the supplied
basis, so the bound is independent of the parameterization of the center. -/
theorem basis (D : RationalFilteredNilmanifold L s d) {p : ℝ} (hp : 1 ≤ p)
    (hD : D.GeometryComplexityLE p) :
    ∃ (r : ℕ) (v : Fin r → L), r ≤ d ∧ (∀ i (w : L), ⁅v i, w⁆ = 0) ∧
      (∀ i j, rationalLogHeight (D.basis.repr (v i) j) ≤ (p + 4) ^ 14) ∧
      (∀ w : L, (∀ y : L, ⁅w, y⁆ = 0) → w ∈ Submodule.span ℚ (Set.range v)) ∧
      LinearIndependent ℚ v := by
  let e := D.basis
  let A := adjoint e
  let K := LinearMap.ker A.mulVecLin
  have hp' : 0 ≤ p := by linarith
  have h₁ : ∀ i j, RationalHeightLE (A i j) ⌈exp p⌉₊ :=
    fun i j => rationalHeightLE_ceil_exp (hD.2.2.1 j i.1 i.2)
  have h₂ : (Fintype.card (Fin d × Fin d) : ℝ) ≤ (p + 1) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← sq]
    exact pow_le_pow_left₀ (by positivity) (by linarith [hD.1]) _
  have h₃ : (⌈exp p⌉₊ : ℝ) ≤ exp ((p + 1) ^ 2) :=
    (ceil_exp_le_exp_add_one hp').trans (exp_le_exp.mpr (by nlinarith))
  obtain ⟨b, hb⟩ := exists_rational_kernel_basis_exp_height A
    (one_le_ceil_exp p) h₁ (by positivity) h₂ h₃
  let f := e.equivFun.symm.toLinearMap.comp K.subtype
  have he (x : K) : e.equivFun (f x) = x.val := e.equivFun.apply_symm_apply _
  have hin : Function.Injective f := e.equivFun.symm.injective.comp K.subtype_injective
  refine ⟨Module.finrank ℚ K, f ∘ b, ?_, ?_, ?_, ?_, b.linearIndependent.map' f
    (LinearMap.ker_eq_bot.mpr hin)⟩
  · simpa only [Module.finrank_pi, Fintype.card_fin] using K.finrank_le
  · intro i
    apply (adjoint_ker e _).mp
    rw [Function.comp_apply, he]
    exact (b i).property
  · intro i j
    change rationalLogHeight (e.equivFun (f (b i)) j) ≤ _
    rw [he]
    refine ((rationalLogHeight_le_iff _ _).mpr (hb i j)).trans ?_
    rw [show 14 = 2 * 7 by decide, pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith
  · intro w hw
    let x : K := ⟨e.equivFun w, (adjoint_ker e w).mpr hw⟩
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq]
    exact ⟨x, Submodule.mem_top, e.equivFun.symm_apply_apply w⟩

end Chowla.Terminal.Center
