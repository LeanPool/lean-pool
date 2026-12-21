/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.ThomCutoffNormalization

/-!
# Affine interpolation of Thom tensor symbols

The affine cutoff path remains invertible on the common exterior.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle.ContinuousHermitianMetric

open Bundle
open scoped TensorProduct unitInterval

private theorem thomTensorSymbol_affine {A₀ A₁ V : Type*}
    [AddCommGroup A₀] [Module ℂ A₀] [AddCommGroup A₁] [Module ℂ A₁]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (d₀ d₁ : A₀ →ₗ[ℂ] A₁) (d₀' d₁' : A₁ →ₗ[ℂ] A₀)
    (v : V) (r s : ℂ) (hrs : r + s = 1) :
    thomTensorSymbol (r • d₀ + s • d₁) (r • d₀' + s • d₁') v =
      r • thomTensorSymbol d₀ d₀' v + s • thomTensorSymbol d₁ d₁' v := by
  as_aux_lemma =>
    apply LinearMap.prod_ext <;> apply TensorProduct.ext' <;>
      intro a b <;> apply Prod.ext <;>
      simp only [thomTensorSymbol, LinearMap.coe_comp, LinearMap.coe_inl,
          LinearMap.coe_inr, Function.comp_apply, LinearMap.prod_apply, Function.prod_apply,
          LinearMap.coprod_apply, TensorProduct.map_tmul, LinearMap.add_apply,
          LinearMap.smul_apply, LinearMap.id_coe, id_eq, TensorProduct.add_tmul,
          LinearMap.neg_apply, map_zero, add_zero, zero_add, LinearMap.coe_add,
          LinearMap.coe_smul, Pi.add_apply, Pi.smul_apply, Prod.smul_mk,
          TensorProduct.smul_tmul', Prod.mk_add_mk, neg_add_rev, smul_neg]
    · rw [← TensorProduct.add_tmul, ← add_smul, hrs, one_smul]
    · rw [← neg_add, ← TensorProduct.add_tmul, ← add_smul, hrs, one_smul]
    · exact add_comm _ _

private theorem complex_affine_coefficient {L : Type*} [AddCommGroup L] [Module ℂ L]
    (τ x : ℝ) (w : L) :
    ((1 - τ : ℝ) : ℂ) • (x : ℂ) • w + (τ : ℂ) • w =
      (((1 - τ) * x + τ : ℝ) : ℂ) • w := by
  rw [Complex.ofReal_add, Complex.ofReal_mul, add_smul, smul_smul]

private theorem thomTensorSymbol_cutoff_affine {A B V : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (d : A →ₗ[ℂ] B) (g : B →ₗ[ℂ] A) (a : ℝ) (ψ τ : Set.Icc (0 : ℝ) 1) (v : V) :
    (((1 - (τ : ℝ) : ℝ) : ℂ)) •
        thomTensorSymbol ((ψ : ℂ) • d) ((((ψ : ℝ) / a : ℝ) : ℂ) • (-g)) v +
      ((τ : ℝ) : ℂ) • thomTensorSymbol d (-g) v =
    thomTensorSymbol
      ((((1 - (τ : ℝ)) * (ψ : ℝ) + τ : ℝ) : ℂ) • d)
      ((((1 - (τ : ℝ)) * ((ψ : ℝ) / a) + τ : ℝ) : ℂ) • (-g)) v := by
  have hτ : (((1 - (τ : ℝ) : ℝ) : ℂ)) + ((τ : ℝ) : ℂ) = 1 := by
    push_cast
    ring
  let r : ℂ := ((1 - (τ : ℝ) : ℝ) : ℂ)
  let s : ℂ := τ
  let d₀ : A →ₗ[ℂ] B := (ψ : ℂ) • d
  let g₀ : B →ₗ[ℂ] A := ((((ψ : ℝ) / a : ℝ) : ℂ) • (-g))
  have h := thomTensorSymbol_affine (A₀ := A) (A₁ := B) (V := V) d₀ d g₀ (-g) v r s hτ
  exact h.symm.trans (congrArg₂ (fun k l ↦ thomTensorSymbol (F := A) (G := B) k l v)
    (complex_affine_coefficient τ ψ d) (complex_affine_coefficient τ ((ψ : ℝ) / a) (-g)))

/-- The affine cutoff path of the tensor symbol is bijective on the common exterior. -/
theorem thomTensorSymbol_cutoff_affine_bijective {A : Type _} {B : Type _} {V : Type _}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (d : A →ₗ[ℂ] B) (g : B →ₗ[ℂ] A) (a : ℝ) (ψ τ : Set.Icc (0 : ℝ) 1) (v : V)
    (hnonneg : 0 ≤ a)
    (hsquare₀ : g.comp d = -(a : ℂ) • LinearMap.id)
    (hsquare₁ : d.comp g = -(a : ℂ) • LinearMap.id)
    (hpositive : 0 < (ψ : ℝ) * a + ‖v‖ ^ 2) :
    Function.Bijective
      (((1 - (τ : ℝ) : ℝ) : ℂ) •
          thomTensorSymbol ((ψ : ℂ) • d) ((((ψ : ℝ) / a : ℝ) : ℂ) • (-g)) v +
        ((τ : ℝ) : ℂ) • thomTensorSymbol d (-g) v).toFun := by
  have hscalar₀ : (-g).comp d = (a : ℂ) • LinearMap.id := by
    rw [LinearMap.neg_comp, hsquare₀]
    simp only [neg_smul, neg_neg]
  have hscalar₁ : d.comp (-g) = (a : ℂ) • LinearMap.id := by
    rw [LinearMap.comp_neg, hsquare₁]
    simp only [neg_smul, neg_neg]
  have heq := thomTensorSymbol_cutoff_affine d g a ψ τ v
  have hbij := thomTensorSymbol_cutoff_homotopy_bijective d (-g) a ψ τ v
    hnonneg hscalar₀ hscalar₁ hpositive
  exact (congrArg (fun (L : _ →ₗ[ℂ] _) ↦ Function.Bijective (⇑L)) heq).mpr hbij

end AtiyahSinger.ComplexBundle.ContinuousHermitianMetric
