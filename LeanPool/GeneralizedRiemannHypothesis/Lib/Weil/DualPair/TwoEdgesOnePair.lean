/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.DualPair.Flip
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.Periods.BesselIntegral

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
(known result; see Lib.Weil.MixedModel.ZeroTermLaw).

This file: Heisenberg group law and its normalisation by the dual pair, in rational coordinates.
Parabolic elements act on the zero term along an isotropic subspace; determinant bookkeeping. Tensor
of two Weil representations as one pair via adjoint; theta kernels multiply. -/

@[expose] public section

namespace GRH

seal Finset.univ Finset.sum Finset.prod

lemma x_inv_mulVec_matToVec {E ι ι'} [Field E] [CMType E] [Fintype ι] [Fintype ι'] {ε ε'} {V :
  Space E ι ε} {V' : Space E ι' ε'} w : (V.hom V').x⁻¹.val.mulVec (matToVec w) =
  V.homAtPoint V' w :=
  kronecker_mulVec_eq_matToVec ..

section

open Matrix Kronecker Space Splitting Subtype WeilData MatMul
variable {E n n₀ : Type} [Field E] [CMType E] [Fintype n] [Fintype n₀]
  {t t₀ m g g₀ u N s} {U : Space E n t} {V₀ : Space E n₀ t₀} {wt : n → ℤ}
  (D : U.Splitting V₀ {i // 0 < wt i}) (hD : D.k = inclMatrix E val)

attribute [local simp] ratCoordMatrix_eq map_inclMatrix kAdelic iAdelic HasDegreeGe

@[simp] lemma ratCoordMatrix_onHom : (U.hom V₀).ratCoordMatrix (.onHom (g, g₀)) =
  V₀.ratCoordMatrix g₀ ⊗ₖ (U.ratCoordMatrix g⁻¹)ᵀ := by simp [hom]

lemma pairWeil_homHeisOp [WeilData E] a b w f : pairWeil U _ a b (g, g₀) (homHeisOp w f) =
  homHeisOp (V₀.ratCoordMatrix g₀ * w * U.ratCoordMatrix g⁻¹) (pairWeil U V₀ a b
  (g, g₀) f) := by simp [pairWeil, homHeisOp, ω_ϱ, homAtPoint, ↓G.onHom_mulVec]

lemma det_ratCoordMatrix g : (U.ratCoordMatrix g).det = g.det := det_units_conj ..

lemma det_eq_one_of_hasDegreeGe_one (h : HasDegreeGe wt wt 1 (U.ratCoordMatrix g - 1)) :
  g.det = 1 :=
  Subtype.ext (det_ratCoordMatrix g ▸ det_eq_one_of_unitriangular (lev := -wt) (by simpa using h))

lemma det_inclX (Y : Grading U N n₀ s) : (Y.inclX g).det =
  g.det := by ext1; rw [← det_ratCoordMatrix, Y.ratCoordMatrix_inclX]; simp

include hD

lemma kAdelic_mul_submatrix (B : Matrix n m (𝔸 E)) (h : HasDegreeGe wt 0 1 B) : D.kAdelic *
  B.submatrix val id = U.x⁻¹.val * B := by
  erw [Matrix.mul_assoc, hD, map_inclMatrix, ← (eq_inclMatrix_mul_iff (.subtype _)).2]
  simp_all only [HasDegreeGe, Pi.zero_apply, zero_add, Function.Embedding.coe_subtype,
    range_coe_subtype, Set.mem_ofPred_eq, not_lt]
  bound

lemma kAdelic_mulVec {y} (h : ∀ i, ¬0 < wt i → y i = 0) : D.kAdelic *ᵥ y ∘ val = ↑U.x⁻¹ *ᵥ y :=
  congr(($(kAdelic_mul_submatrix D hD (replicateCol _ y) (by
    simp only [HasDegreeGe, Pi.zero_apply, zero_add, replicateCol_apply, forall_const]
    bound)) · ()))

lemma actsOnFrame_submatrix_ratCoordMatrix (h : ∀ i l, wt i < 1 → 0 < wt l → U.ratCoordMatrix g i
  l = 0) : D.ActsOnFrame g (submatrix (U.ratCoordMatrix g) val val) := by erw [ActsOnFrame,
  kAdelic_mul_submatrix D hD ((U.ratCoordMatrix g).submatrix id _)] <;> simp_all [← mul_inclMatrix]

lemma zeroTerm_omega_of_inclMatrix [WeilData E]
    {C} (h : HasDegreeGe 0 wt 0 (U.ratCoordMatrix g - C)) (h' :
  HasDegreeGe wt (0 ⊓ wt) 1 (C - 1)) (hu : C.det = u.val) (e : HasDegreeGe wt 0 1
  (U.ratCoordMatrix g * D.i.map toAdele - D.i.map toAdele * V₀.ratCoordMatrix g₀)) f :
  D.zeroTerm (U.ω g f) = (upsilonU1.val u).val⁻¹ • V₀.ω g₀ (D.zeroTerm f) := by
  rw [twoBlockTriangular_det₀ _ (0 < wt ·), mul_comm,
    det_eq_one_of_unitriangular (lev := (-wt ·.val))] at hu
  · rcases kAdelic_mul_submatrix D hD _ e ▸ D.coord_mul_frame_mul.1 _,
      D.coord_mul_frame_mul (m := n₀)
    rw [D.zeroTerm_omega g₀ (V₀.x⁻¹.mul_left_inj.1 _) (actsOnFrame_submatrix_ratCoordMatrix D hD _)
      (Unitary.toUnits u)]
    all_goals simp_all [Space.ratMap, submatrix]
    all_goals grind
  all_goals simp_all
  grind

end

open Fintype LinearMap MatMul Matrix Space Submodule TensorProduct Weil WeilData

attribute [local simp ←] smul_eq_diagonal_mul smul_eq_mul_diagonal mul_smul Std.map_ϱ map_inv

variable {E ι ι' ι'' : Type} [Field E] [CMType E] [WeilData E] [Fintype ι] [Fintype ι'] [Fintype
  ι''] {ε ε' ε''} {V : Space E ι ε} {V' : Space E ι' ε'} {V'' : Space E ι'' ε''} (f : 𝒮 (V.hom V'))
  (f' : 𝒮 (V'.hom V'')) (a b : AutChar E) (g) (t :
  (V.hom V').finitePart ⊗[ℂ] (V'.hom V'').finitePart)

/-- For hermitian spaces V and V'', the orthogonal sum V⁻ ⊕ V'' of V with its form negated and
V''. -/
noncomputable abbrev flipSum (V : Space E ι ε) (V'' : Space E _ ε'') := (flipSpace V).sum V''

/-- The bounded bilinear map combining data on Hom(V,V') and Hom(V',V'') into one datum on
Hom(V', V⁻ ⊕ V''), the first being carried to Hom(V', V⁻) by a scaled adjoint. -/
noncomputable def arrowProduct := (V'.hom (flipSum V V'')).boxProd homSigns_sum_target (V₂ := V'.hom
  V'') ∘L (flipCoords star_normNegOne_mul_self rfl).map (V₁ := V.hom V') (V := V'.hom (flipSpace V))

/-- The Weil operator of (g₂, g₁ ⊕ g₃) on Hom(V', V⁻ ⊕ V''), times a_V(det g₂) a_{V'}(det g₁)⁻¹
b_{V'}(det g₃) b_{V''}(det g₂)⁻¹ υ(det g₁)^{rk V'} υ(det g₂)^{−rk V}, where a_V = aυ^⌊rk
V/2⌋. -/
noncomputable def tripleWeil := (pairChar (rankTwist a ι) (rankTwist a ι') (.fst g, g.2.1) *
  pairChar (rankTwist b ι') (rankTwist b ι'') g.2 * pairChar (upsilonU1 ^ card ι') (upsilonU1 ^ card
  ι) (g.2.1, g.1)) • (V'.hom (flipSum V V'')).ω (.onHom (g.2.1, .sum (g.1.neg, g.2.2)))

/-- The linear map induced by `arrowProduct` from the tensor product of the finite parts 𝒲_f of
Hom(V,V') and Hom(V',V'') to the data on Hom(V', V⁻ ⊕ V''). -/
noncomputable def arrowTensor :=
  lift arrowProduct.toLinearMap₁₂ ∘ₗ mapIncl (V.hom V').finitePart (V'.hom V'').finitePart

/-- The Weil representation of the finite adelic U(V) × U(V') ∋ (g, h) on the finite part 𝒲_f of
Hom(V,V'), twisted by (aυ^⌊rk V/2⌋)(det h) (aυ^⌊rk V'/2⌋)(det g)⁻¹. -/
noncomputable abbrev liftWeilFin := pairWeilFinite V V' (rankTwist a ι) (rankTwist a ι')

attribute [local simp] rho_boxProd flipSpace_x arrowTensor arrowProduct tripleWeil

@[simp] lemma ratCoordMatrix_flipSpace g : (flipSpace V).ratCoordMatrix g.neg =
  V.ratCoordMatrix g := by simp [ratCoordMatrix_eq, ← star_mul]

variable (V V' V'') in
lemma theta_arrowProduct : ∃ z ≠ 0, ∀ f f', θ _ (arrowProduct f f') =
  z * ((V.hom V').θ f * (V'.hom V'').θ f') := (exists_pairTheta_flip star_normNegOne_mul_self rfl V
  V' (flipSpace V) 1 (by simp) 1).imp fun _ ↦ .imp (by aesop) fun H f
  _ ↦ by erw [theta_boxProd_target rfl _ rfl]; specialize H 1 f 1 1 1; simp_all [pairTheta, field]

lemma homHeisOp_arrowProduct w w' : homHeisOp (fromRows (V.formAdjoint V' w) w')
  (arrowProduct f f') = arrowProduct (homHeisOp w f) (homHeisOp w' f') := by
  simp only [homHeisOp, homAtPoint, sum, flipSpace_x, ← map_inv, Prod.inv_mk,
    _root_.mul_inv_rev, val_blockGL_apply, Units.val_mul, coe_units_inv,
    GeneralLinearGroup.coe_scalar, Units.coe_star_inv, scalar_apply,
    ← smul_eq_mul_diagonal, Matrix.mul_assoc, AddMonoidHom.mk'_apply, fromRows_mul,
    fromBlocks_mul_fromRows, smul_mul, Matrix.zero_mul, add_zero, zero_add, arrowProduct,
    Equiv.prodCongr_refl_refl, Equiv.trans_refl, ContinuousLinearMap.comp_apply,
    rho_boxProd, ← Std.map_ϱ]
  congr; erw [flipCoords_apply (x := matToVec (toRows₁ _)), vecToMat_matToVec, toRows₁_fromRows]
  simp [formAdjoint, map_J_inv, V'.map_J]

lemma finHeisOp_arrowProduct y : finHeisOp _ y (arrowProduct f f') =
  stdLattice.semichar (fun q ↦ y (.inl q.2, Prod.fst q)) ^ 2 • arrowProduct (finHeisOp _ (fun q ↦
  normNegOne.val.val * star (y (.inl q.2, q.1))) f) (finHeisOp _ (fun q ↦ y (.inr q.1,
      q.2)) f') := by
  simp only [finHeisOp, arrowProduct, Equiv.prodCongr_refl_refl, Equiv.trans_refl,
    ContinuousLinearMap.comp_apply, _root_.smul_apply, rho_boxProd, ← Std.map_ϱ, map_smul,
    ← mul_smul]; erw [Std.apply_finVec]; congr
  simp [stdLattice.semichar, dotProduct, sum_prod_type, sq, ← AddChar.map_add_eq_mul,
    mul_mul_mul_comm _ (y _), Finset.sum_comm (γ := ι)]; grind [-stdLattice.two_mul_half]

@[simp] lemma arrowProduct_vacElem : arrowProduct (V.hom V').vacElem (V'.hom V'').vacElem =
  vacElem _ := by simp

lemma arrowProduct_twistedPairWeil g g' g'' : arrowProduct (twistedPairWeil (rankTwist a) (g, g') f)
  (twistedPairWeil (rankTwist b) (g', g'') f') = tripleWeil a b (g, g', g'')
  (arrowProduct f f') := by
  simp only [arrowProduct, Equiv.prodCongr_refl_refl, Equiv.trans_refl, pairWeil,
    pairChar_apply, MonoidHom.coe_mk, OneHom.coe_mk, _root_.smul_apply, map_smul,
    ContinuousLinearMap.comp_apply, flipCoords_map_omega, SubmonoidClass.coe_pow,
    _root_.pow_apply, Circle.coe_pow, ← mul_smul, tripleWeil]
  rw [omega_boxProd]
  all_goals first | solve | module | aesop

lemma leftInverse_arrowTensor : arrowTensor.leftInverse (arrowTensor t) = t :=
  leftInverse_apply_of_inj (ker_eq_bot'.2 fun t
  ht ↦ tensor_eq_zero_of_separating (f := (θ _ ∘L ϱ _ · |>.toLinearMap.domRestrict _))
      (by aesop) t fun x ↦ by
  obtain ⟨⟨x, ⟨⟩⟩, ⟨⟩⟩ := flipCoords star_normNegOne_mul_self rfl (t := ε) (s := ε').φ.surjective x,
    theta_arrowProduct V V' V''
  ext y; apply_fun (· ((x ⊕ᵥ y) ∘ Equiv.sumProdDistrib ..)) at ht
  rw [← θ_ϱ, t.exists_finset.choose_spec] at *; simp_all [Function.comp_def, ← Finset.mul_sum]) t

lemma range_arrowTensor : arrowTensor.range = (V'.hom (flipSum V V'')).finitePart := by
  simp only [arrowTensor, ← map₂_eq_range_lift_comp_mapIncl, finitePart, map₂_span_span,
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, ← arrowProduct_vacElem,
    finHeisOp_arrowProduct, le_antisymm_iff, span_le, Set.image2_subset_iff,
    Set.mem_range, SetLike.mem_coe, forall_exists_index, forall_apply_eq_imp_iff,
    Set.range_subset_iff, Set.mem_image2, exists_exists_eq_and, exists_apply_eq_apply2,
    mem_span_of_mem, smul_mem, implies_true, and_true]
  exact (starMulAut.toEquiv.trans
      (normNegOne.map (Ô E).subtype.toMonoidHom).mulLeft).surjective.comp_left.forall.2
    ((smul_mem_iff _ (by simp)).1 <| subset_span ⟨matToVec <| flip ·.curry ⊕ᵥ vecToMat ·, rfl⟩)

lemma arrowTensor_map_liftWeilFin p q r : arrowTensor
  (.map (liftWeilFin a (p, q)) (liftWeilFin b (q, r)) t) = tripleWeil a b ((1, p), (1, q), 1, r)
  (arrowTensor t) := by induction t with simp_all [arrowProduct_twistedPairWeil, -arrowProduct]

lemma theta_tripleWeil_rat_mul f : let F x := (V'.hom (flipSum V V'')).θ (tripleWeil a b x f); ∀ γ ∈
    V.Γ, ∀ δ ∈ V'.Γ, ∀ g g' k, F (γ * g, δ * g', k) = F (g, g', k) := fun γ h@⟨_, e⟩ δ k@⟨_, d⟩ g g'
  l ↦ by simpa [pairWeil, ← e, ← d, ← G.sum.map_mul] using (pairThetaKer _ _ 1 1).rat_mul (γ' :=
      .sum
  (γ.neg, 1)) k (by simpa [↓sum_mem_Γ, mem_Gamma_iff_ratCoordMatrix] using h) g' (.sum (g.neg, l)) f

end GRH
