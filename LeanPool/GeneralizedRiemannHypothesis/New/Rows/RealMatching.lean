/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.FieldTheory.Finite.Polynomial
public import LeanPool.GeneralizedRiemannHypothesis.New.Rows.StackedDeterminants

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Exchange of theta kernels with explicit determinant polynomials (see New.Rows.Carrier).

This file: Real-place matching of determinant polynomials via invariant functionals on Fock
space. -/

@[expose] public section

namespace GRH

seal Finset.univ Finset.sum Finset.prod

noncomputable section


open NumberField Finset Matrix MvPolynomial Sum Fintype Function Prod Real ComplexOrder
variable {E n m a b p l : Type} [Field E] [NumberField E] [Fintype n] [Fintype m] [Fintype a]
  [Fintype b] [Fintype p] [Fintype l] (f : p ⊕ l ≃ b) (j : m ⊕ l ≃ n) (e : p ⊕ a ≃ m)
  {ι : InfinitePlace E → Type} [∀ τ, Fintype (ι τ)] {γ} (hγ : γ = fun τ ↦ (card l - card (ι τ) : ℤ))
  (τ : InfinitePlace E) (η : ∀ τ, ι τ → _)

/-- For a bijection f : p ⊕ l ≃ b, the sign function on b equal to +1 on the image of p and −1
on the image of l. -/
abbrev blockSigns : b → ℤˣ := (1 ⊕ᵥ -1) ∘ f.symm

/-- The homomorphism, place by place, from the archimedean definite unitary group on m to that
of signs `blockSigns` j, acting on the positive block and trivially on the negative block. -/
@[simps! apply_coe_val] def posBlockEmb : GInf E (1 : m → _) →* GInf E (blockSigns j) :=
  ((U.reindex j (by simp [signMatrix])).toMonoidHom.comp (U.inl 1 (-1))).compLeft _

omit [NumberField E] in
lemma posBlockEmb_spec k : (posBlockEmb j k τ)⁻¹.val.val = posBlockEmb j k⁻¹ τ ∧
    ↑(posBlockEmb j k τ) ∈
  blockDiagAlg (blockSigns j) ∧ principalMinor (posBlockEmb j k τ) (blockSigns j · = 1) =
  (k τ).val.val.det ∧ principalMinor (posBlockEmb j k τ) (blockSigns j · = -1) = 1 := by
  simp [mem_blockDiagAlg, reindex_equiv j, ← principalMinor_submatrix j, principalMinor_fromBlocks]

omit [Fintype p] in
@[simp↓] lemma card_neg_blockSigns [Finite p] : card {i // blockSigns f i = -1} = card l := by
  let _ : Fintype p := Fintype.ofFinite p
  simp [Fintype.card_subtype, card_filter, reindex_equiv f, -sum_boole]

/-- The polynomial ∏_τ (determinant of the negative-negative variable block)^{d_τ+|n|−2|l|} ·
∏_{τ,k} det(η_{τk} y_τ), with d_τ = |ι_τ| and y_τ the positive-positive variable block. -/
def matchedPoly := (∏ τ, letterMinor τ (j ∘ inr) (f ∘ inr) ^
  (card (ι τ) + card n - 2 * card l)) * pairedDetProd (X ⟨·, j <| inl ·, f <| inl ·⟩) η

/-- The linear map renaming a polynomial's m-indexed variables into the positive block of n via
j, then taking its Fock vector for signs `blockSigns` j against a definite space a. -/
abbrev posFockVector := polyVector (realSigns E (homSigns (n' := a) (blockSigns j) 1)) ∘ₗ
  (renameRowsCols id (j ∘ inl)).toLinearMap

include hγ
attribute [local simp↓] mul_pow prod_ne_zero_iff posBlockEmb_spec diagTorus matchedPoly
  pairedDetProd stackedDetProd fst_prod snd_prod fst_sum C_mul' snd_sum smul_smul diagonal_apply
  AlgHom.map_det realPairWeil_polyVector Nat.card_eq_fintype_card val_posBlockEmb_apply_coe
  letterMinor injective_id inl_injective comp_aeval_apply smul_pow prod_smul prod_pair
      _root_.funext_iff

lemma realPairWeil_stackedDetProd k u : realPairWeil γ 0 (posBlockEmb j k,
  u) (posFockVector j (stackedDetProd e fun τ ↦ (η τ · * (k τ).val.val⁻¹ᵀ))) = (∏ τ,
  (k τ).val.val.det ^ card (ι τ))⁻¹ • posFockVector j (stackedDetProd e
  η) := have := congr(posFockVector j $(twoSidedSubst_stackedDetProd e η (u ·) (k⁻¹ ·)))
  by simp_all [rename_eq_aeval, reindex_equiv j]

private lemma realMatching_circle_integral
    (v : PairFock E (blockSigns j) (1 : a → ℤˣ))
    (ℓ : GInf E (blockSigns j) → PairFock E (blockSigns j) 1 →L[ℂ] ℂ)
    (ℓ' : MvPolynomial (InfinitePlace E × n × b) ℂ →ₗ[ℂ] ℂ)
    (equivariance : ∀ g x w, ℓ g (realPairWeil γ 0 x w) = ℓ (g * x.1) w)
    (k : GInf E (1 : m → ℤˣ)) :
    let η (τ : InfinitePlace E) (_ : ι τ) := (1 : Matrix m m ℂ).submatrix (e ∘ inl) id
    let t (z : Circle) : GInf E 1 := fun _ ↦ diagTorus _ fun i ↦ z⁻¹ ^ ite (e.symm i).isLeft 2 1
    let Ω (z : Circle) :=
      let o := diagTorus 1 (const a z⁻¹)
      (∏ τ, o.val.val.det ^ card (ι τ)) • realPairWeil γ 0 (posBlockEmb j (t z), fun _ ↦ o) v
    (∀ x Q, realPairWeil (s := blockSigns f) γ 0 (1, x) (polyVector _ (matchedPoly f j η)) =
      polyVector _ Q → ℓ x v = ℓ' Q) →
    (2 * π)⁻¹ • (∫ θ in 0..2 * π,
      ((∏ τ, (k τ).val.val.det ^ card (ι τ)) • ℓ (posBlockEmb j k)) (Ω (.exp θ))) =
        ℓ' (matchedPoly f j fun τ i ↦ η τ i * (k τ).val.valᵀ) := by
  intro η t Ω hx
  have transport {z} := hx (posBlockEmb j (k * t z)) ((_ : ℂ) • matchedPoly f j fun τ i ↦
    z⁻¹.val ^ 2 • η τ i * (k τ).val.valᵀ) (by
    simp only [Pi.one_apply, OneMemClass.coe_one, Units.val_one, one_classical, one_mem,
      implies_true, ↓posBlockEmb_spec, ↓realPairWeil_polyVector, ne_eq, units_ne_neg_self,
      not_false_eq_true, ↓prod_pair, Pi.mul_apply, Subgroup.coe_mul, Units.val_mul, det_mul,
      ↓Nat.card_eq_fintype_card, ↓card_neg_blockSigns, Function.comp_apply, principalMinor_one,
      Pi.zero_apply, sub_zero, zpow_natCast, one_pow, mul_one, neg_neg, _root_.one_zpow,
      ↓val_posBlockEmb_apply_coe, submatrix_apply, inv_one, Matrix.one_apply, mul_ite, mul_zero,
      Pi.inv_apply, _root_.mul_inv_rev, InvMemClass.coe_inv, coe_units_inv, ite_smul, zero_smul,
      sum_ite_irrel, Finset.sum_ite_eq, mem_univ, ↓reduceIte, Finset.sum_ite_eq', reindex_equiv
      j, Equiv.symm_apply_apply, sum_sum_type, ↓matchedPoly, ↓letterMinor,
      ↓pairedDetProd, Matrix.map, algebraMap_eq, map_mul, map_prod, map_pow, ↓AlgHom.map_det,
      AlgHom.mapMatrix_apply, of_apply, aeval_X, elim_inr, Pi.neg_apply,
      fromBlocks_apply₁₂, Matrix.zero_apply, sum_const_zero, fromBlocks_apply₂₂, one_smul,
      zero_add, Circle.coe_inv, inv_pow, smul_mul, Matrix.smul_apply, smul_eq_mul,
      ↓C_mul', map_smul]; congr!; simp [η, entrywise, t, mul_comm])
  simp [Ω, equivariance, t, reindex_equiv e, Matrix.map_smul] at transport ⊢
  simp [hγ, transport]
  field_simp
  simp [field]

/-- Archimedean step of explicit matching, weights γ_τ = |l| − |ι_τ|. For some polynomial Q₀, each v
has κ such that, if ℓ_g(Ω(x)w) = ℓ_{gx₁}(w) and ℓ_x(v) = ℓ′(Q) whenever Ω(1, x)v_{Q₀} = v_Q, then
κ·ℓ₁(`posFockVector` j (`stackedDetProd` e η)) = ℓ′(`matchedPoly` f j η) for all η. -/
lemma real_matching : ∃ Q₀, ∀ v, ∃ κ, ∀ (ℓ : _ → _ →L[ℂ] ℂ) (ℓ' : _ →ₗ[ℂ] ℂ), (∀ g x w,
  ℓ g (realPairWeil γ 0 x w) = ℓ (g * x.1) w) → (∀ x Q, realPairWeil (s := blockSigns f) γ 0 (1,
  x) (polyVector _ Q₀) = polyVector _ Q → ℓ x v = ℓ' Q) → ∀ η,
  κ * ℓ 1 (posFockVector j (stackedDetProd e η)) = ℓ' (matchedPoly (ι := ι) f j η) := by
  let η τ (_ : ι τ) := (1 : Matrix m m ℂ).submatrix (e ∘ inl) id
  let t z : GInf E 1 := fun _ ↦ diagTorus _ fun i ↦ z⁻¹ ^ ite (e.symm i).isLeft 2 1
  let r := j ∘ inl ∘ e ∘ inr
  let Ω y z := let o := diagTorus 1 (const a z⁻¹)
    (∏ τ, o.val.val.det ^ card (ι τ)) • realPairWeil γ 0 (posBlockEmb j (t z), fun _ ↦ o) y
  have : Continuous (posBlockEmb (E :=
    E) j) := by simp only [continuous_pi_iff, continuous_U_iff_matrix,
      ↓val_posBlockEmb_apply_coe]; fun_prop
  use matchedPoly f j η, (.imp (fun κ hκ ℓ ℓ' equivariance hx ↦ ?_) <|
    isClosed_property denseRange_polyVector
    ((isClosedMap_smul_left fun ℓ : {ℓ : _ →L[ℂ] ℂ // ∀ u w, ℓ (realPairWeil γ 0 (1, u) w) = ℓ w} ↦
    ℓ.val (posFockVector j (stackedDetProd e η))).isClosed_range.preimage (f :=
    fun y ℓ ↦ (2 * π)⁻¹ • ∫ θ in 0..2 * π, ℓ.val (Ω y (.exp θ))) (by fun_prop))
    (fun P ↦ ⟨_, funext fun ⟨ℓ, m⟩ ↦
    (mul_right_comm ..).trans (div_eq_of_eq_mul (fockPairing_star_self_pos (p := ∏ τ,
    letterMinor τ id id ^ card (ι τ)) (by simp [-letterMinor])).ne' (by
    let T (s : ℂ) := ℓ (P.aeval fun x ↦ s ^ extend r 0 1 x.2.2 • X x : MvPolynomial _ ℂ)
    have h z : ℓ (Ω P z) = T z := by
      simp [-diagTorus, Ω, *]; congr
      simp [r, t, extend, reindex_equiv j, reindex_equiv e, inv_diagonal, Ring.inverse,
        Pi.isUnit_iff, sq]
    have D τ k : stackedDet τ (η τ k) e = _ * det (of _) := (congrArg det (by
      ext ⟨⟩ ⟨⟩ <;> simp [η] <;> rfl)).trans (det_fromBlocks_zero₁₂' 1 ..)
    simpa [map_one, circleAverage, circleMap, *, det_apply, ↓det_one, ← (by
      simp only [aeval_def, algebraMap_eq, eval₂_eq, ↓C_mul', ↓smul_pow,
        ↓prod_smul, prod_X_pow_eq_monomial, ↓smul_smul, map_sum, map_smul, smul_eq_mul, T]
      fun_prop : Differentiable ℂ T).diffContOnCl.circleAverage (c := 0) (R := 1)] using!
      fockPairing_polarisation (X ⟨·, ·, r ·⟩) 1 (ℓ.toLinearMap ∘ₗ polyVector _) (P.aeval fun (τ, i,
      k) ↦
      extend r (X ⟨τ, i, ·⟩) 0 k) (T 0 • ∏ τ, letterMinor τ id id ^ card (ι τ)) fun u ↦ by
     unfold T; rw [← m u]
     simp [*, field, RingHom.map_det, Matrix.map]; congr; simp [reindex_equiv j, reindex_equiv e, r,
       extend]))⟩) ·)
  choose Z c hc _ using fun (τ : InfinitePlace E) z ↦ exists_det_fromCols e.symm
    (of (curry (curry z τ)))ᵀ
  have hc τ z η : (stackedDet τ η e).eval z = _ := .trans (by
   rw [stackedDet, ← det_transpose]; simp [← det_reindex_self e.symm, det_apply]) (hc τ z ηᵀ)
  let' M := (κ • (ℓ 1).toLinearMap ∘ₗ posFockVector j ∘ₗ .leftInverse _ ∘ₗ .fst .. - ℓ' ∘ₗ .snd ..)
      ∘ₗ
    .mulLeft ℂ ((∏ τ, c τ · ^ card (ι τ)), _); with_unfolding_all
    have H (y : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ) :
        M (pairedDetProd (fun τ i k ↦ ((Z τ · k i), X (τ, j (inl i), f (inl k)))) y) = 0 ↔
          κ * ℓ 1 (posFockVector j (stackedDetProd e y)) = ℓ' (matchedPoly f j y) := by
      rw [← (MvPolynomial.evalₗ ℂ _).leftInverse_apply_of_inj (bot_unique fun _ ↦
        funext ∘ congrFun) (stackedDetProd ..)]
      simp only [↓pairedDetProd, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
        LinearMap.sub_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
        AlgHom.coe_toLinearMap, LinearMap.coe_fst, fst_mul, ↓fst_prod, fst_det, smul_eq_mul,
        LinearMap.coe_snd, snd_mul, ↓snd_prod, snd_det, sub_eq_zero, ↓stackedDetProd,
        ↓matchedPoly, ↓letterMinor, algebraMap_eq, M]; congr!
      · funext z
        simp only [Pi.mul_apply, Finset.prod_apply, MvPolynomial.evalₗ_apply, map_prod, hc,
            prod_mul_distrib,
          prod_const]
        congr 1
        refine prod_congr rfl fun τ _ ↦ prod_congr rfl fun i _ ↦ ?_
        simp [det_apply', Matrix.mul_apply, Prod.algebraMap_apply]
      · change Matrix.map _ (RingHom.snd _ _) = _
        rw [Matrix.map_mul]
        rfl
    intro y
    refine (H y).1 ((mul_eq_zero_iff_left
      (fockPairing_star_self_pos (by simp [-letterMinor])).ne').1
      (fockPairing_polarisation (r := e ∘ inl) _ _ M _ 0 fun k ↦ .trans ?_ ((H _).2
        (.trans (by simpa [equivariance] using congr(κ * (ℓ (posBlockEmb j k)
          $(realPairWeil_stackedDetProd j e hγ η k⁻¹ 1))))
          (congr($hκ ⟨(_ : ℂ) • _, by simp [equivariance]⟩).trans ?_)))))
    · simp [η, det_apply', Matrix.mul_apply, ← Algebra.smul_def]
    · exact realMatching_circle_integral f j e hγ _ ℓ ℓ' equivariance k hx

end

end GRH
