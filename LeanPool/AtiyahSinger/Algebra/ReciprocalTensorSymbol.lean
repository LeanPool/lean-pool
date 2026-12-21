/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# The graded tensor symbol of two reciprocal pairs

Public module ID: M0049.

Two maps in each direction, with scalar composites, give a tensor symbol on
the original four tensor factors. The even space is (E0 tensor F0) plus
(E1 tensor F1); the odd space is (E1 tensor F0) plus (E0 tensor F1).
The displayed forward and reverse blocks compose to the sum of the two
composite scalars. When that sum is nonzero, the reciprocal scalar times
the actual reverse block is the specified inverse.

Source: Karoubi II.5.21 for the graded product of relative triples. The matrix
display in II.5.22, p.101, has a target-order mismatch and an ill-typed lower-left
entry. We follow II.5.21: the first target summand is E1 tensor F0, and the
lower-left entry is identity tensor the second forward map. These source
corrections are recorded in the accompanying literature review.
The use of reciprocal pairs, later supplied by a boundary isomorphism and its inverse
with one cutoff, is the project's explicit realization of this construction.
It needs neither adjoints nor metrics, finite dimension, or rank equality.
This algebraic module does not supply a topology, cutoff, support, or K class.

The sign convention here gives a positive sum of scalar composites. The earlier
ThomTensorSymbol is fixed to SG's skew exterior symbol and has a negative
sum-of-squares identity; it is retained unchanged. Comparing the two models
requires the corresponding sign change on a tensor summand, not equality of
their block matrices. The present four-fiber construction does not introduce
another exterior symbol. The composite and inverse identities below are proved
for these actual maps and their specified inverse formulas.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open scoped TensorProduct

variable {E₀ E₁ F₀ F₁ : Type*}
  [AddCommGroup E₀] [Module ℂ E₀] [AddCommGroup E₁] [Module ℂ E₁]
  [AddCommGroup F₀] [Module ℂ F₀] [AddCommGroup F₁] [Module ℂ F₁]

/-- The actual even-to-odd tensor block of the two specified reciprocal pairs. -/
def reciprocalTensorSymbol (d : E₀ →ₗ[ℂ] E₁) (d' : E₁ →ₗ[ℂ] E₀)
    (e : F₀ →ₗ[ℂ] F₁) (e' : F₁ →ₗ[ℂ] F₀) :
    ((E₀ ⊗[ℂ] F₀) × (E₁ ⊗[ℂ] F₁)) →ₗ[ℂ]
      ((E₁ ⊗[ℂ] F₀) × (E₀ ⊗[ℂ] F₁)) :=
  ((TensorProduct.map d (LinearMap.id : F₀ →ₗ[ℂ] F₀)).coprod
    (-(TensorProduct.map (LinearMap.id : E₁ →ₗ[ℂ] E₁) e'))).prod
      ((TensorProduct.map (LinearMap.id : E₀ →ₗ[ℂ] E₀) e).coprod
        (TensorProduct.map d' (LinearMap.id : F₁ →ₗ[ℂ] F₁)))

/-- The actual reverse block retains the same four maps and their prescribed signs. -/
def reciprocalTensorSymbolReverse (d : E₀ →ₗ[ℂ] E₁) (d' : E₁ →ₗ[ℂ] E₀)
    (e : F₀ →ₗ[ℂ] F₁) (e' : F₁ →ₗ[ℂ] F₀) :
    ((E₁ ⊗[ℂ] F₀) × (E₀ ⊗[ℂ] F₁)) →ₗ[ℂ]
      ((E₀ ⊗[ℂ] F₀) × (E₁ ⊗[ℂ] F₁)) :=
  ((TensorProduct.map d' (LinearMap.id : F₀ →ₗ[ℂ] F₀)).coprod
    (TensorProduct.map (LinearMap.id : E₀ →ₗ[ℂ] E₀) e')).prod
      ((-(TensorProduct.map (LinearMap.id : E₁ →ₗ[ℂ] E₁) e)).coprod
        (TensorProduct.map d (LinearMap.id : F₁ →ₗ[ℂ] F₁)))

/-- Both tensor block composites are the sum of the two original scalar composites. -/
theorem reciprocalTensorSymbol_square
    (d : E₀ →ₗ[ℂ] E₁) (d' : E₁ →ₗ[ℂ] E₀)
    (e : F₀ →ₗ[ℂ] F₁) (e' : F₁ →ₗ[ℂ] F₀) (r s : ℂ)
    (h₀ : d'.comp d = r • LinearMap.id) (h₁ : d.comp d' = r • LinearMap.id)
    (k₀ : e'.comp e = s • LinearMap.id) (k₁ : e.comp e' = s • LinearMap.id) :
    (reciprocalTensorSymbolReverse d d' e e').comp (reciprocalTensorSymbol d d' e e') =
        (r + s) • LinearMap.id ∧
      (reciprocalTensorSymbol d d' e e').comp (reciprocalTensorSymbolReverse d d' e e') =
        (r + s) • LinearMap.id := by
  /- Stage 1: expand each composite into its four tensor blocks. In the first
  order the diagonal blocks are d'd tensor id plus id tensor e'e, and
  dd' tensor id plus id tensor ee'. The two off-diagonal blocks vanish:
  maps on separate tensor factors commute, with opposite displayed signs.
  Stage 2: in the opposite order the diagonal combinations are dd' with e'e
  and d'd with ee'; the same tensor functoriality cancels both mixed blocks.
  Apply exactly the four supplied reciprocal identities. Scalar linearity
  of the tensor product gives (r+s) times the identity on each summand.
  Stage 3: tensor induction and product extensionality extend the pure-vector
  calculations to all original vectors. No invertibility of the individual
  maps, positivity of r or s, common dimension, basis, or adjoint is needed. -/
  -- The four original reciprocal identities give pointwise scalar composites.
  have hd₀ (x : E₀) : d' (d x) = r • x := LinearMap.congr_fun h₀ x
  have hd₁ (x : E₁) : d (d' x) = r • x := LinearMap.congr_fun h₁ x
  have he₀ (y : F₀) : e' (e y) = s • y := LinearMap.congr_fun k₀ y
  have he₁ (y : F₁) : e (e' y) = s • y := LinearMap.congr_fun k₁ y
  -- Check each product summand on pure tensors; linearity then covers all vectors.
  constructor <;> apply LinearMap.prod_ext <;> apply TensorProduct.ext' <;>
    intro x y <;> apply Prod.ext <;>
    simp [reciprocalTensorSymbol, reciprocalTensorSymbolReverse,
      hd₀, hd₁, he₀, he₁, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
      add_smul, add_comm]

/-- The prescribed inverse formula is the reciprocal scalar times the original reverse block. -/
def reciprocalTensorSymbolInverse (d : E₀ →ₗ[ℂ] E₁) (d' : E₁ →ₗ[ℂ] E₀)
    (e : F₀ →ₗ[ℂ] F₁) (e' : F₁ →ₗ[ℂ] F₀) (r s : ℂ) :
    ((E₁ ⊗[ℂ] F₀) × (E₀ ⊗[ℂ] F₁)) →ₗ[ℂ]
      ((E₀ ⊗[ℂ] F₀) × (E₁ ⊗[ℂ] F₁)) :=
  (r + s)⁻¹ • reciprocalTensorSymbolReverse d d' e e'

/-- Nonvanishing of the summed scalar gives both inverse laws for these exact tensor maps. -/
theorem reciprocalTensorSymbol_inverse_laws
    (d : E₀ →ₗ[ℂ] E₁) (d' : E₁ →ₗ[ℂ] E₀)
    (e : F₀ →ₗ[ℂ] F₁) (e' : F₁ →ₗ[ℂ] F₀) (r s : ℂ)
    (h₀ : d'.comp d = r • LinearMap.id) (h₁ : d.comp d' = r • LinearMap.id)
    (k₀ : e'.comp e = s • LinearMap.id) (k₁ : e.comp e' = s • LinearMap.id)
    (h : r + s ≠ 0) :
    Function.LeftInverse (reciprocalTensorSymbolInverse d d' e e' r s)
        (reciprocalTensorSymbol d d' e e') ∧
      Function.RightInverse (reciprocalTensorSymbolInverse d d' e e' r s)
        (reciprocalTensorSymbol d d' e e') := by
  /- Stage 1: apply the first square identity to an even vector. The actual
  inverse formula scales the result by (r+s) inverse. Since r+s is nonzero,
  its scalar product with r+s is one, giving the original even vector.
  Stage 2: apply the second square identity to an odd vector. Linearity moves
  the same reciprocal scalar through the forward map, and the same nonzero
  hypothesis gives the original odd vector. No alternative inverse is chosen. -/
  obtain ⟨hleft, hright⟩ := reciprocalTensorSymbol_square d d' e e' r s h₀ h₁ k₀ k₁
  -- On even vectors the reverse composite supplies the summed scalar.
  constructor
  · intro x
    change (r + s)⁻¹ •
      ((reciprocalTensorSymbolReverse d d' e e').comp
        (reciprocalTensorSymbol d d' e e')) x = x
    rw [hleft, LinearMap.smul_apply, LinearMap.id_apply, smul_smul,
      inv_mul_cancel₀ h, one_smul]
  · intro y
    -- On odd vectors move the reciprocal scalar through the forward linear map.
    change reciprocalTensorSymbol d d' e e'
      ((r + s)⁻¹ • reciprocalTensorSymbolReverse d d' e e' y) = y
    rw [map_smul]
    change (r + s)⁻¹ •
      ((reciprocalTensorSymbol d d' e e').comp
        (reciprocalTensorSymbolReverse d d' e e')) y = y
    rw [hright, LinearMap.smul_apply, LinearMap.id_apply, smul_smul,
      inv_mul_cancel₀ h, one_smul]

/-- The off-singular tensor equivalence has precisely the displayed forward and inverse blocks. -/
def reciprocalTensorSymbolEquiv (d : E₀ →ₗ[ℂ] E₁) (d' : E₁ →ₗ[ℂ] E₀)
    (e : F₀ →ₗ[ℂ] F₁) (e' : F₁ →ₗ[ℂ] F₀) (r s : ℂ)
    (h₀ : d'.comp d = r • LinearMap.id) (h₁ : d.comp d' = r • LinearMap.id)
    (k₀ : e'.comp e = s • LinearMap.id) (k₁ : e.comp e' = s • LinearMap.id)
    (h : r + s ≠ 0) :
    ((E₀ ⊗[ℂ] F₀) × (E₁ ⊗[ℂ] F₁)) ≃ₗ[ℂ]
      ((E₁ ⊗[ℂ] F₀) × (E₀ ⊗[ℂ] F₁)) where
  toLinearMap := reciprocalTensorSymbol d d' e e'
  invFun := reciprocalTensorSymbolInverse d d' e e' r s
  left_inv := (reciprocalTensorSymbol_inverse_laws d d' e e' r s h₀ h₁ k₀ k₁ h).1
  right_inv := (reciprocalTensorSymbol_inverse_laws d d' e e' r s h₀ h₁ k₀ k₁ h).2

/-- The signed tensor block commutes with four maps intertwining its reciprocal pairs. -/
theorem reciprocalTensorSymbol_natural {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ : Type*}
    [AddCommGroup A₀] [Module ℂ A₀] [AddCommGroup A₁] [Module ℂ A₁]
    [AddCommGroup B₀] [Module ℂ B₀] [AddCommGroup B₁] [Module ℂ B₁]
    [AddCommGroup C₀] [Module ℂ C₀] [AddCommGroup C₁] [Module ℂ C₁]
    [AddCommGroup D₀] [Module ℂ D₀] [AddCommGroup D₁] [Module ℂ D₁]
    (d : A₀ →ₗ[ℂ] A₁) (d' : A₁ →ₗ[ℂ] A₀)
    (e : B₀ →ₗ[ℂ] B₁) (e' : B₁ →ₗ[ℂ] B₀)
    (δ : C₀ →ₗ[ℂ] C₁) (δ' : C₁ →ₗ[ℂ] C₀)
    (ε : D₀ →ₗ[ℂ] D₁) (ε' : D₁ →ₗ[ℂ] D₀)
    (u : A₀ →ₗ[ℂ] C₀) (v : A₁ →ₗ[ℂ] C₁)
    (w : B₀ →ₗ[ℂ] D₀) (z : B₁ →ₗ[ℂ] D₁)
    (hD : ∀ a, v (d a) = δ (u a)) (hD' : ∀ a, u (d' a) = δ' (v a))
    (hE : ∀ b, z (e b) = ε (w b)) (hE' : ∀ b, w (e' b) = ε' (z b)) :
    ((TensorProduct.map v w).prodMap (TensorProduct.map u z)).comp
        (reciprocalTensorSymbol d d' e e') =
      (reciprocalTensorSymbol δ δ' ε ε').comp
        ((TensorProduct.map u w).prodMap (TensorProduct.map v z)) := by
  classical
  apply LinearMap.prod_ext <;> apply TensorProduct.ext' <;>
    intro a b <;> apply Prod.ext <;>
    simp [reciprocalTensorSymbol, hD, hD', hE, hE']

/-- Pointwise naturality of the signed tensor block. -/
theorem reciprocalTensorSymbol_natural_apply {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ : Type*}
    [AddCommGroup A₀] [Module ℂ A₀] [AddCommGroup A₁] [Module ℂ A₁]
    [AddCommGroup B₀] [Module ℂ B₀] [AddCommGroup B₁] [Module ℂ B₁]
    [AddCommGroup C₀] [Module ℂ C₀] [AddCommGroup C₁] [Module ℂ C₁]
    [AddCommGroup D₀] [Module ℂ D₀] [AddCommGroup D₁] [Module ℂ D₁]
    (d : A₀ →ₗ[ℂ] A₁) (d' : A₁ →ₗ[ℂ] A₀)
    (e : B₀ →ₗ[ℂ] B₁) (e' : B₁ →ₗ[ℂ] B₀)
    (δ : C₀ →ₗ[ℂ] C₁) (δ' : C₁ →ₗ[ℂ] C₀)
    (ε : D₀ →ₗ[ℂ] D₁) (ε' : D₁ →ₗ[ℂ] D₀)
    (u : A₀ →ₗ[ℂ] C₀) (v : A₁ →ₗ[ℂ] C₁)
    (w : B₀ →ₗ[ℂ] D₀) (z : B₁ →ₗ[ℂ] D₁)
    (hD : ∀ a, v (d a) = δ (u a)) (hD' : ∀ a, u (d' a) = δ' (v a))
    (hE : ∀ b, z (e b) = ε (w b)) (hE' : ∀ b, w (e' b) = ε' (z b))
    (x : (A₀ ⊗[ℂ] B₀) × (A₁ ⊗[ℂ] B₁)) :
    ((TensorProduct.map v w).prodMap (TensorProduct.map u z))
        (reciprocalTensorSymbol d d' e e' x) =
      reciprocalTensorSymbol δ δ' ε ε'
        (((TensorProduct.map u w).prodMap (TensorProduct.map v z)) x) :=
  LinearMap.congr_fun (reciprocalTensorSymbol_natural d d' e e' δ δ' ε ε' u v w z
    hD hD' hE hE') x

/-- The reciprocal block is linear in the four fiber maps taken together. -/
theorem reciprocalTensorSymbol_linearCombination {A₀ A₁ B₀ B₁ : Type}
    [AddCommGroup A₀] [Module ℂ A₀] [AddCommGroup A₁] [Module ℂ A₁]
    [AddCommGroup B₀] [Module ℂ B₀] [AddCommGroup B₁] [Module ℂ B₁]
    (d₀ d₁ : A₀ →ₗ[ℂ] A₁) (d₀' d₁' : A₁ →ₗ[ℂ] A₀)
    (e₀ e₁ : B₀ →ₗ[ℂ] B₁) (e₀' e₁' : B₁ →ₗ[ℂ] B₀) (r s : ℂ) :
    reciprocalTensorSymbol (r • d₀ + s • d₁) (r • d₀' + s • d₁')
        (r • e₀ + s • e₁) (r • e₀' + s • e₁') =
      r • reciprocalTensorSymbol d₀ d₀' e₀ e₀' +
        s • reciprocalTensorSymbol d₁ d₁' e₁ e₁' := by
  classical
  apply LinearMap.prod_ext <;> apply TensorProduct.ext' <;>
    intro u v <;> apply Prod.ext <;>
    simp [reciprocalTensorSymbol, TensorProduct.add_tmul, TensorProduct.tmul_add,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul, add_comm]

end AtiyahSinger
