/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Summable
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.Measure.HaarModulus
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.Construction.OrthogonalSum
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.Fock.FockVacuum

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q) (known
result; see Lib.Weil.Fock.OscillatorPair).

This file: Cocycle identity for U(p,q): oscillator representation splits, by a complex Gaussian
determinant. -/

@[expose] public section

namespace GRH

open Complex ComplexOrder Matrix U

attribute [local simp] fromBlocks_add fromBlocks_smul mul_assoc realHeis realVac realMultiplier

variable {ι : Type*} [Fintype ι]

/-- For a bijection e: ι₁ ⊔ ι₂ → ι compatible with signs, the isomorphism ℂ^ι₁ × ℂ^ι₂ ≅ ℂ^ι
under which β of ε is the product of those of ε₁, ε₂. -/
noncomputable def realCoordSum {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {ε ε₁ ε₂} {e :
  ι₁ ⊕ ι₂ ≃ ι} (he : ε ∘ e = ε₁ ⊕ᵥ ε₂) : (realHeis ε).OrthogonalSum (realHeis ε₁) (realHeis ε₂)
  realVac := by use { (.funCongrLeft ℂ ℂ e ≪≫ₗ
  .sumArrowLequivProdArrow ..).symm.toContinuousLinearEquiv with toFun x := (x.1 ⊕ᵥ x.2) ∘
  e.symm } <;> simp_all [← exp_add, ← e.sum_comp, funext_iff, dotProduct, signMatrix] <;> grind

@[simp] lemma unitary_smul_eq_mulVec {ε} (g : USign ε) (x : ι → ℂ) : g • x = g.val.val *ᵥ x := rfl

/-- The linear action of U(ε) on ℂ^ι, preserving β and the measure, with multiplier Δ(g) =
conj(det d), d the negative–negative block of g, and trivial cocycle for the Gaussian. -/
noncomputable def realAction ε : (realHeis ε).MultiplierAction (realMeasure ι) realVac (USign ε) :=
  ⟨by simp [↓form_mulVec_mulVec], (⟨by fun_prop, by simp [map_mulVec_haar ·.val.det_ne_zero]⟩),
  realMultiplier, by fun_prop [realMultiplier], by simp, by simp [↓principalMinor_coe_inv],
  fun g h ↦ by
  set k := g * h; let T x := posProj ε + (1 - posProj ε) * x; let J :=
      h.val.val.fromBlocks 0 0 k.val.val
  have := (integral_gauss (A :=
  ofReal 2⁻¹ • (Jᴴ * J + fromBlocks 1 (1 + signMatrix ε) (1 - signMatrix ε) 1)) ?P 0).symm
  focus
    rw [(realCoordSum (e := .refl _) (ε ⊕ᵥ ε).comp_id).integral_eq_integral_prod,
      ← mul_eq_one_iff_inv_eq₀ (IsAccretive.det_ne_zero
      ?P), MeasureTheory.integral_prod _ (.of_integral_ne_zero (by aesop))] at *
    convert! this using 6
    focus
      rw [show _ • _ = ((T h).fromBlocks (1 - posProj ε) 0 (T ↑k⁻¹ * k.val.val))ᴴ *
          (posProj ε).fromBlocks (posProj ε - 1) 1 1 *
          fromBlocks 1 1 (-T h) (-T h + T ↑g⁻¹ * k.val.val) by
          linear_combination (norm := (
            simp +zetaDelta only [ofReal_inv, ofReal_ofNat, Subgroup.coe_mul, Units.val_mul,
              fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_mul,
              fromBlocks_multiply, mul_zero, add_zero, zero_mul, mul_assoc, zero_add,
              signMatrix_eq_posProj_sub, fromBlocks_add, fromBlocks_smul, smul_add, neg_sub,
              smul_zero, sub_mul, one_mul, _root_.mul_inv_rev, InvMemClass.coe_inv, coe_units_inv,
              add_mul, inv_mul_cancel_left_of_invertible, inv_mul_of_invertible, mul_one,
              conjTranspose_add, posProj_mul_self, conjTranspose_sub, conjTranspose_one, sub_self,
              mul_sub, sub_add_cancel_left, zero_sub, neg_add_rev, mul_add, ← mul_assoc (posProj
              _) (posProj _), mul_neg, neg_zero, sub_zero, sub_add_sub_cancel, sub_eq_zero,
              fromBlocks_inj]
            split_ands <;> module))
            congr(ofReal 2⁻¹ • fromBlocks $(h.property) 0 0 (-$(k.property)))]
  all_goals simp only [realMultiplier, ← principalMinor_coe_inv, InvMemClass.coe_inv,
    coe_units_inv, mul_assoc, ↓det_mul, fromBlocks_conjTranspose, conjTranspose_zero,
    conjTranspose_sub, conjTranspose_one, posProj_mul_self, conjTranspose_mul,
    det_fromBlocks_zero₁₂', det_conjTranspose, ← principalMinor_sign_eq_det, RCLike.star_def,
    det_fromBlocks_one₂₂', mul_one, sub_sub_cancel, det_one, neg_add_rev,
    det_fromBlocks_one₁₁', add_sub_cancel_left, fieldEq, conj_mul', U.norm_det, ofReal_one,
    one_pow, T, realVac, unitary_smul_eq_mulVec, star_mulVec_dotProduct, mulVec_mulVec, ←
    exp_add, realHeis, star_add, dotProduct_add, add_dotProduct, realCoordSum, Equiv.refl_symm,
    Equiv.coe_refl, CompTriple.comp_eq, LinearEquiv.funCongrLeft_id, LinearEquiv.refl_trans,
    LinearEquiv.toLinearEquiv_toContinuousLinearEquiv, LinearEquiv.invFun_eq_symm,
    LinearEquiv.symm_symm, ContinuousAddEquiv.coe_mk, AddEquiv.coe_mk, Equiv.coe_fn_mk,
    Function.star_sumElim, ofReal_inv, ofReal_ofNat, fromBlocks_multiply, mul_zero, add_zero,
    zero_mul, zero_add, fromBlocks_add, fromBlocks_smul, smul_add, sub_zero, fromBlocks_mulVec,
    Sum.elim_comp_inl, add_mulVec, smul_mulVec, one_mulVec, Sum.elim_comp_inr, sub_mulVec,
    sumElim_dotProduct_sumElim, dotProduct_smul, smul_eq_mul, dotProduct_sub, J, IsAccretive,
    conjTranspose_smul, star_inv₀, star_ofNat]
  focus ring_nf
  convert (PosDef.conjTranspose_mul_self J ?_).add_posSemidef (.submatrix .one (id ⊕ᵥ id)) <;>
    simp [J, ← ext_iff, mulVec_injective_iff_isUnit]; grind⟩

end GRH
