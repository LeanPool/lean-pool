/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Character.KTypeMultiplicity

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Discrete series character on the compact Cartan by orbital integrals; formal degree
(known result; see Lib.DiscreteSeries.Character.FormalDegree).

This file: Haar measure of U(p,q) as the measure of its open orbit on flags. Weyl's dimension
formula for U(n), as the mean square of the highest coefficient. Lower bound for products of
principal minors of conjugated positive diagonal matrices. -/

@[expose] public section

namespace GRH

seal Finset.univ Finset.sum Finset.prod

open Matrix MeasureTheory Complex ComplexOrder Norms.L2Operator LinearMap Finset U
variable {n} [Fintype n] {o : n → ℤ} (ho : o.Injective) (ε : n → _) {b c}

/-- The set of matrices gb with g in U(diag ε) and b invertible and upper triangular for the
order o. -/
def openOrbit o := {y | ∃ g : USign ε, ∃ b, IsBorelMatrix o b ∧ y = g.val.val * b}

include ho

lemma IsBorelMatrix.unitary_eq_of_mul_eq {g g' : USign ε} (hb : IsBorelMatrix o b) (hc :
  IsBorelMatrix o c) : g * b = g' * c ∧ (∀ i, 0 < c i i / b i i) → g = g' := by
  obtain ⟨t, rfl⟩ := mul_left_surjective g' g
  simp only [Subgroup.coe_mul, Units.val_mul, mul_assoc, Units.mul_right_inj, mul_eq_left,
    and_imp]
  rintro rfl p
  cases (by simpa [hb.2] using hc.mul hb.inv :).exists_eq_diagonal_exp ho; ext : 2
  simpa [funext_iff, hb.diag_ne_zero, *] using (eq_coe_norm_of_nonneg <| p · |>.le)

/-- For o injective, b invertible and upper triangular for o with positive diagonal, J = diag ε,
J' = diag ε': the real map y ↦ co(J·lo(bJ'·sk(y)·b⁻¹)), lo = `lowerLiePart` ε 1 o,
co = `skewCoords`, sk = `skewOfReal`, has |det| = ∏
b_ii^{2r_i}, r_i = #{j : o_j < o_i} − #{j : o_i < o_j}. -/
lemma abs_det_lowerLiePart (h : IsBorelMatrix o b) (p : ∀ i, 0 < b i i) ε' :
  |(skewCoords ∘ₗ mulLeft ℝ (signMatrix ε) ∘ₗ lowerLiePart ε 1 o ∘ₗ mulLeftRight ℝ (b,
  b⁻¹) ∘ₗ mulLeft ℝ (signMatrix ε') ∘ₗ skewOfReal).det| = ‖diagChar (twoRho o ⊤) b‖ ^ 2 := by
  let := LinearOrder.lift' (fun (i, j) ↦ [|o i - o j|, o i, o j]) (by aesop_cat)
  choose d u e using (RCLike.pos_iff_exists_ofReal.1 <| p ·); let x i j := ε i * ε' i * d i / d j
  rw [← det_toMatrix (stdBasis ..)]; change ‖(?T : Matrix (n × n) _ ℝ).det‖ = _
  have z i j (y : Matrix n n ℂ) (H : ∀ k l, o i - o j < o k - o l → y k l = 0) : (b * y * b⁻¹) i j =
      b i i * y i j / b j j := by
    simp only [entrywise, sum_mul, ← sum_product', univ_product_univ]
    rw [sum_eq_single (j, i)] <;> grind [h.inv, h.inv_apply_diag, IsBorelMatrix, BlockTriangular]
  have E p q (H : q ≤ p) : ?T p q = ite (p = q) (ite (o p.1 < o p.2) (x p.2 p.1) (x p.1 p.2)) 0 :=
    by
    have near : |o q.1 - o q.2| ≤ |o p.1 - o p.2| := by
      grind [H.imp_right List.head_le_of_lt]
    have upper := (le_abs_self _).trans near
    have lower := (neg_le_neg near).trans (neg_abs_le _)
    simp only [stdBasis, skewCoords, signMatrix, lowerLiePart, lowerMask, entryMask, Pi.one_apply,
      and_true, ContinuousLinearMap.restrictScalars_add,
      ContinuousLinearMap.restrictScalars_smul, ContinuousLinearMap.toLinearMap_mul,
      ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_one,
      ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
      ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.coe_restrictScalars,
      coe_toContinuousLinearMap, ContinuousLinearMap.toLinearMap_smul, toMatrix_apply,
      Module.Basis.map_repr, Module.Basis.map_apply, Module.Basis.coe_reindex,
      Function.comp_apply, Equiv.sigmaEquivProd_symm_apply, Pi.basis_apply, Pi.basisFun_apply,
      coe_ofLinearEquiv, coe_comp, coe_mk, AddHom.coe_mk, FunLike.coe_mul_eq_comp,
      LinearMap.coe_add, coe_restrictScalars, LinearMap.coe_smul, map_comp_add, mulLeft_apply,
      mulLeftRight_apply, Pi.add_apply, LinearMap.sub_apply, one_apply_eq_self,
      mul_apply_eq_comp, LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv,
      starL'_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.mulLeftRight_apply,
      Pi.smul_apply, smul_of, diagonal_mul, Matrix.add_apply, Matrix.sub_apply, of_apply,
      mul_diagonal, star_apply, RCLike.star_def, smul_eq_mul, mul_ite, mul_zero, mul_re,
      intCast_re, add_re, sub_re, conj_re, intCast_im, conj_im, mul_neg, zero_mul, neg_zero,
      sub_zero, mul_im, add_zero, add_im, sub_im, neg_mul, zero_add, sub_neg_eq_add,
      LinearEquiv.trans_apply, coe_ofLinearEquiv_symm, Matrix.symm_of, coe_rowEquiv, row_of,
      Module.Basis.repr_reindex, Finsupp.equivMapDomain_apply, Pi.basis_repr, Pi.basisFun_repr]
    split_ifs <;>
    (try lia) <;> (repeat rw [z]) <;> simp only [
      ← e, coe_algebraMap, skewOfReal, coe_mk, AddHom.coe_mk, of_apply, Pi.single_apply,
      ite_apply, Pi.zero_apply, diagonal_mul, div_ofReal_re, mul_re, ofReal_re, intCast_re,
      sub_re, add_re, one_re, I_re, add_zero, mul_ite, mul_one, mul_zero, add_im, one_im,
      I_im, zero_add, ofReal_im, sub_zero, sub_im, zero_sub, intCast_im, div_ofReal_im,
      mul_im, zero_mul, zero_re, sub_self, zero_im, mul_eq_zero, Int.cast_eq_zero,
      Units.ne_zero, div_eq_zero_iff, sub_eq_zero, ofReal_eq_zero, false_or, Nat.ofNat_nonneg,
      Real.sqrt_eq_zero, OfNat.ofNat_ne_zero, or_false, mul_neg, inv_re, re_ofNat,
      normSq_ofNat, div_self_mul_self', inv_im, im_ofNat, neg_zero, zero_div, div_one] <;> first
      | exact absurd (ho (by omega)) ‹¬p.1 = p.2›
      | (intro k l far
         have direct : ¬(k = q.1 ∧ l = q.2) := by
           rintro ⟨rfl, rfl⟩
           have := abs_cases (o p.1 - o p.2)
           omega
         have reverse : ¬(l = q.1 ∧ k = q.2) := by
           rintro ⟨rfl, rfl⟩
           have := abs_cases (o p.1 - o p.2)
           omega
         left
         split_ifs <;> first
           | exact absurd ⟨‹k = q.1›, ‹l = q.2›⟩ direct
           | exact absurd ⟨‹l = q.1›, ‹k = q.2›⟩ reverse
           | simp)
      | (have root : (√(2 : ℝ))⁻¹ ^ 2 = 2⁻¹ := by rw [inv_pow, Real.sq_sqrt zero_le_two]
         have unit : ((ε p.1 : ℤ) : ℝ) ^ 2 = 1 := by
           rcases Int.units_eq_one_or (ε p.1) with s | s <;> simp [s]
         have pair : p = q ↔ p.1 = q.1 ∧ p.2 = q.2 := Prod.ext_iff
         split_ifs <;> first
           | exact absurd (pair.2 ⟨‹p.1 = q.1›, ‹p.2 = q.2›⟩) ‹¬p = q›
           | exact absurd (pair.2 ⟨‹p.1 = p.2›.trans ‹p.2 = q.1›,
               ‹p.2 = p.1›.trans ‹p.1 = q.2›⟩) ‹¬p = q›
           | exact absurd (pair.1 ‹p = q›).1 ‹¬p.1 = q.1›
           | exact absurd (pair.1 ‹p = q›).2 ‹¬p.2 = q.2›
           | exact absurd (‹p.1 = q.1›.trans ‹p.2 = q.1›.symm) ‹¬p.1 = p.2›
           | exact absurd (‹p.2 = p.1›.trans ‹p.1 = q.1›) ‹¬p.2 = q.1›
           | exact absurd (‹p.1 = p.2›.trans ‹p.2 = q.2›) ‹¬p.1 = q.2›
           | ring1
           | (simp only [x]
              linear_combination 2 * (ε p.1 : ℝ) * d p.1 * ε' p.1 / d p.2 * root)
           | (simp only [x]
              linear_combination 2 * (ε p.1 : ℝ) ^ 2 * d p.2 * ε' p.2 * ε p.2 / d p.1 * root +
                d p.2 * ε' p.2 * ε p.2 / d p.1 * unit)
           | (simp only [x, ← ‹p.1 = p.2›]
              linear_combination d p.1 * ε' p.1 * ε p.1 / d p.1 / 2 * unit))
  rw [det_of_isUpperTriangular fun _ ↦ by grind]
  simp only [Std.le_refl, E, ↓reduceIte, Fintype.prod_prod_type, norm_prod, apply_ite norm,
    norm_div, norm_mul, Real.norm_eq_abs, abs_unit_intCast, mul_one, one_mul, diagChar, ← e,
    coe_algebraMap, twoRho, Pi.top_apply, «Prop».top_eq_true, true_and, ne_eq, zero_lt_real, u,
    ne_of_gt, not_false_eq_true, zpow_sub₀, zpow_natCast, ← prod_const, prod_filter,
    ← prod_div_distrib, norm_real, norm_one, sq, x]
  nth_rw 2 [prod_comm]; simp_rw [← prod_mul_distrib]; rcongr; grind

/-- For o injective, B the o-upper-triangular group, G_ε = U(diag ε): G_ε' ∩ G_εB is open in
G_ε'. If real f satisfies f(yb) = |b^{2ρ}|²f(y) (y invertible, b ∈ B, 2ρ = `twoRho` of o),
then ∫ f⁺ over G_ε' ∩ G_εB is at most that over G_ε ∩ G_ε'B. -/
lemma isOpen_openOrbit_and_lintegral_le ε' : IsOpen {g : USign ε' | ↑g ∈ openOrbit ε o} ∧ ∀ f,
  (∀ (y : GL n ℂ) b, IsBorelMatrix o b → f (y * b) = ‖diagChar (twoRho o ⊤) b‖ ^ 2 * f y) → ∫⁻ g :
  USign ε', (openOrbit ε o).indicator (.ofReal ∘ f)
  g ≤ ∫⁻ g : USign ε, (openOrbit ε' o).indicator (.ofReal ∘ f) g := by
  have ⟨ψ, ⟨d, z⟩, H⟩ := exists_borel_chart 1 o (lowerLiePart ε 1 o) hasStrictFDerivAt_exp_zero
    (by simp [lowerLiePart, signMatrix]; grind)
  choose! Φ B P Q e i using (fun _ ⟨g, b, h, e⟩ ↦ let t := diagTorus ε fun i ↦ ⟨‖b i i‖ / b i i, by
    simp [Submonoid.unitSphere, h.diag_ne_zero ho]⟩; ⟨g * t⁻¹, t * b, .mul ⟨by simp [t, diagTorus],
    by simp⟩ h, by simp [t, diagTorus, h.diag_ne_zero ho], by simp [e, mul_assoc,
              h.2]⟩ : ∀ y ∈ openOrbit ε o, ∃ g : USign ε, ∃ b, IsBorelMatrix o b ∧
    (∀ i, 0 < b i i) ∧ g * b = y ∧ y * b⁻¹ = g)
  let L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := lowerLiePart ε 1 o
  have E (y : Matrix n n ℂ) (hy : y ∈ openOrbit ε o) :
      openOrbit ε o ∈ nhds y ∧ HasFDerivAt (fun x ↦ (Φ x : Matrix n n ℂ))
        ((Φ y : Matrix n n ℂ) • L ∘L
          ContinuousLinearMap.mulLeftRight ℝ _ (Φ y : Matrix n n ℂ)⁻¹ (B y)⁻¹) y := by
    let A : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
      ContinuousLinearMap.mulLeftRight ℝ _ (Φ y : Matrix n n ℂ)⁻¹ (B y)⁻¹
    have Ay : A y = 1 := by
      simpa [A, (P y hy).2] using (congrArg A (e y hy)).symm
    have near : ∀ᶠ x : Matrix n n ℂ in nhds y,
        x ∈ openOrbit ε o ∧ (x ∈ openOrbit ε o →
          (Φ x : Matrix n n ℂ) = Φ y * NormedSpace.exp (L (ψ (A x)))) := by
      have nearAccretive : ∀ᶠ x : Matrix n n ℂ in nhds 1, (1 + ψ x).IsAccretive :=
        d.continuousAt.const_add 1
          (IsAccretive.setOf_mem_nhds (by simp [z, PosDef.one.isAccretive]))
      have nearIdentity := A.cont.tendsto' y 1 Ay
      filter_upwards [nearIdentity.eventually (H.mono fun _ h ↦ h (by simp)),
        nearIdentity.eventually nearAccretive] with x hxChart accretive
      obtain ⟨tri, _, chart⟩ := hxChart
      let g : USign ε := expU ⟨L (ψ (A x)), lowerLiePart_mem_unitaryLie ..⟩
      have hx : x = (Φ y * g : USign ε) * ((1 + (1 - L) (ψ (A x))) * B y) := by
        simpa [A, L, g, mul_assoc, (P y hy).2] using
          congrArg ((Φ y : Matrix n n ℂ) * · * B y) chart
      refine ⟨⟨Φ y * g, _, tri.mul (P y hy), hx⟩, fun hx' ↦ ?_⟩
      have positiveDiagonal (i : n) : 0 < (1 + (1 - L) (ψ (A x))) i i := by
        simpa [L, lowerLiePart, lt_def, ← two_mul, signMatrix, mul_right_comm,
          ← Int.cast_mul] using accretive.diag_pos (i := i)
      have equnitary := (P x hx').unitary_eq_of_mul_eq ho ε (tri.mul (P y hy))
        ⟨(e x hx').trans hx, fun i ↦ by
          rw [tri.mul_apply_diag ho (P y hy)]
          exact div_pos (mul_pos (positiveDiagonal i) (Q y hy i)) (Q x hx' i)⟩
      simpa [g] using congrArg (fun t : USign ε ↦ (t : Matrix n n ℂ)) equnitary
    have exponentialDerivative :
        HasFDerivAt (fun x : Matrix n n ℂ ↦ NormedSpace.exp (L (ψ x))) L (A y) := by
      rw [Ay]
      exact HasFDerivAt.comp 1 (g' := 1) (by simpa [z] using hasFDerivAt_exp_zero)
        (L.hasFDerivAt.comp 1 d)
    exact ⟨near.mono fun _ hx ↦ hx.1, HasFDerivAt.congr_of_eventuallyEq
      ((exponentialDerivative.comp y A.hasFDerivAt).const_mul (Φ y : Matrix n n ℂ))
      (near.mono fun _ hx ↦ hx.2 hx.1)⟩
  refine (fun O ↦ ⟨O, fun F hB ↦ have S := measurable_cayleyChart O.measurableSet; ?_⟩)
    (.preimage_of_continuous (isOpen_iff_mem_nhds.2 (E · · |>.1)))
  have ⟨t, h⟩ := (Haar.lintegral_chart_rotate_le (.refl ..) (.id _) (Φ :=
    (Φ <| cayleyChart (signMatrix ε') ·)) (S.inter (by measurability)) (fun _ ⟨p, u⟩ _ ⟨q, v⟩ _ ↦
    cayleyChart_injOn u v ((P _ p).inv.unitary_eq_of_mul_eq ho ε' (P _
    q).inv (by simp_all [IsBorelMatrix.inv_apply_diag ho]))) fun y ⟨p,
    q⟩ ↦ have ⟨c, j⟩ := abs_det_logDerivU_cayleyChart q; .imp_right (.trans · ((abs_mul ..).trans
      (congrArg₂ _ (abs_det_lowerLiePart ho ε (P _ p) (Q _ p) ε') j))) ?_).exists
  · grw [lintegral_eq_cayleyChart, ← lintegral_mul_left_eq_self _ (circleScalar t)⁻¹, ← h,
      ← setLIntegral_indicator S]
    gcongr; exact Set.le_indicator_apply (fun p ↦ by simp_all [(openOrbit ε' o).indicator_of_mem ⟨_,
      _, (P _ p).inv, (i _ p).symm⟩, mul_left_comm, e _ p ▸ hB .., mul_assoc, ← mul_div]) (by aesop)
  have D := (E _ p).2.comp y c.hasFDerivAt
  use ⟨_, D⟩; erw [← map_mul, logDerivU, D.fderiv]; congr 2 with
  simp [conjTranspose_logDerivU c, ← congr($(i _ p)⁻¹), (P _ p).2, inv_mat]
  simp [logDerivU, L, ← mul_assoc, mem_U.1]

/-- Let o be injective, F continuous on GL_n(ℂ) with F(yb) = |∏ b_ii^{r_i}|²F(y) for o-triangular b,
r_i = #{j : o_j<o_i} − #{j : o_i<o_j}. Then F is integrable on G = U(diag ε), and ∫_G F is ∫_{U(n)}
F minus the part outside `openOrbit ε o`. -/
lemma integral_haar_eq_integral_openOrbit {F : _ → ℂ} (hB : ∀ (y : GL n ℂ) b, IsBorelMatrix o b →
  F (y * b) = ‖diagChar (twoRho o ⊤)
  b‖ ^ 2 * F y) (c : Continuous (F · : GL n ℂ → ℂ)) : Integrable (F · : USign ε → ℂ) ∧ ∫ g :
  USign ε, F g = (∫ k : USign 1, F k.val.val) - ∫ k in {k : USign 1 | k.val.val ∈ openOrbit ε o}ᶜ,
      F k := by
  have ⟨S, L⟩ := (isOpen_openOrbit_and_lintegral_le ho ε 1).imp_left (·.measurableSet)
  have K := integrable_of_compactSpace (X := USign 1) (ν := volume) (c.comp' continuous_subtypeVal)
  have E f h := (((isOpen_openOrbit_and_lintegral_le ho ..).2 f h).antisymm (L f h)).trans
    (lintegral_indicator S _)
  simp only [fun g : USign ε ↦ (exists_orthonormal_mul o ⟨_, g.val.inv_val⟩).elim (b :=
      ↑g ∈ openOrbit 1 o)
    (⟨⟨g * ·, by simp_all [U]⟩, _, .inv ⟨·.1, by simp⟩, by simp⟩),
    Set.indicator_of_mem, Function.comp_apply] at E
  refine (fun i ↦ ⟨i, (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun φ ↦ ?_⟩)
    ⟨c.comp_aestronglyMeasurable (by fun_prop), by simpa [E (‖F ·‖) (by aesop), ← ofReal_norm,
    HasFiniteIntegral] using K.restrict.2⟩
  simp only [← φ.integral_comp_comm, φ.integrable_comp,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part, setIntegral_compl, sub_sub_cancel,
    K.restrict, i, S, K]
  erw [E (φ ∘ F), E (-φ ∘ F)] <;> simp_all [← ofReal_pow, ← real_smul]

omit ho

open Nat Orbital AddCircle HCParam

/-- Weyl's dimension formula for U(n): for a parameter l = 2λ and Λ = λ−ρ, (∏_{i<n} i!) /
∫_{U(n)} |m_Λ(k)|² dk = ∏_{λ_j<λ_i} (λ_i−λ_j), for Haar measure of mass one. -/
lemma weyl_dimension_formula {n} [Fintype n] {l : @HCParam n 1} {h} (hg : l.HasGap h) :
  l.lowestKType.kTypeNormSq⁻¹ = weylDimensionPoly l := by
  have L (a : HCParam 1) := tendsto_finsetProd ⊤ fun i _ ↦ tendsto_finsetProd {j | l j < l i} fun j
    _ ↦ ((AddCircle.hasDerivAt_fourier 1 (a i) 0).sub (AddCircle.hasDerivAt_fourier 1
        (a j) 0)).tendsto_slope_zero
  have E (t : ℝ) :=
      ((weyl_character_kTypeChar hg.injective hg.isKDominant_lowestKType).2 (@toCircle 1 t ^
    l.lowerCount Eq ·)).trans (by rw [torusEval_alternant, ← det_transpose]; simp [weyl_denominator
    hg.injective, torusEval_alternant, transpose, zpow_comm] :
    _ = Orbital.torusEval (@toCircle 1 t ^ (l.lowestKType + l.lowerCount Eq) ·) (l.rootProd Eq))
  simp only [torusEval, Circle.coe_zpow, rootProd, Pi.one_apply, true_and, map_prod, map_sub,
    AddMonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
    Pi.single_apply, pow_ite, zpow_ofNat, pow_one, pow_zero, prod_ite_eq', mem_univ,
    ↓reduceIte, smul_eq_mul, one_mul, Pi.add_apply, top_eq_univ, AddCircle.fourier_apply,
        toCircle_zsmul,
    zero_add, Pi.sub_apply, QuotientAddGroup.mk_zero, toCircle_zero, Circle.coe_one,
    _root_.one_zpow, sub_self, sub_zero, real_smul, ofReal_inv, prod_mul_distrib,
    prod_inv_distrib, prod_const, ofReal_one, div_one, smul_zero, mul_one, ← mul_sub] at E L
  obtain ⟨t, k, e, he⟩ := tendsto_nhds_unique (((L _).mul (by fun_prop : ContinuousWithinAt ..)
    ).congr ((mul_assoc ..).trans <| congrArg _ <| E ·)) (L _), fun a ↦ congr(($(two_mul_lowestKType
    hg a) : ℂ) + $(card_lt_add_card_gt_add_one hg.injective a)),
    exists_equiv_fin_lt_iff hg.injective
  simp only [mul_assoc, lowerCount, Pi.one_apply, true_and, Int.cast_natCast, kTypeChar,
    Subgroup.coe_mul, InvMemClass.coe_inv, Units.val_mul, coe_units_inv,
    QuotientAddGroup.mk_zero, toCircle_zero, zpow_natCast, one_pow, ContinuousMap.coe_mk,
    diagTorus, Circle.coe_one, diagonal_one, IsUnit.unit_one, Units.val_one, one_classical,
    one_mul, isUnit_iff_ne_zero, ne_eq, GeneralLinearGroup.det_ne_zero, not_false_eq_true,
    nonsing_inv_mul, weightMinors_one, integral_const, probReal_univ, one_smul, one_div,
    Int.cast_add, mul_eq_mul_left_iff, prod_eq_zero_iff, mem_univ, pow_eq_zero_iff',
    OfNat.ofNat_ne_zero, ofReal_eq_zero, Real.pi_ne_zero, I_ne_zero, Finset.card_eq_zero,
    filter_eq_empty_iff, not_lt, forall_const, not_forall,
    not_le, false_and, and_false, exists_false, or_false, Int.cast_mul, Int.cast_ofNat,
    cast_add, cast_one, twoRho, not_true_eq_false, filter_false, card_empty,
    CharP.cast_eq_zero, sub_self, add_zero, Int.cast_sub] at t k
  rw [weylDimensionPoly, eq_div_iff (by positivity), ← ofReal_inj, mul_comm]; push_cast
  convert t <;> try grind
  simp_rw [← map_univ_equiv e, filter_map, prod_map, prod_range, ← descFactorial_self,
    descFactorial_eq_prod_range, ← prod_range_natCast_sub]
  simp [he, filter_gt_eq_Iio, ← Iio_eq_range, ← Fin.map_valEmbedding_Iio]

variable {n : _} [Fintype n] (h : ℕ) (u : GL n ℂ) (l f : n → ℤ)

/-- The matrix u*·diag(2^{f_i})·u, for u in GL_n(ℂ) and an integer vector f. -/
@[simp] noncomputable abbrev twoPowDiagConj := u.valᴴ * diagonal ((2 : ℂ) ^ f ·) * u

attribute [local simp] zpow_nonneg prod_eq_zero_iff PosSemidef.conjTranspose_mul_mul_same

/-- Let u be unitary, l, f integer vectors, m an integer, f_a+|m| ≤ f_c whenever l_c < l_a, and
h ≤ |l_i−l_j|, h natural. Then (|u_ij|² 2^m)^h·|m_l(D)| ≤ |m_l(u*Du)|, where D =
diag(2^{f_a}). -/
lemma le_norm_weightMinors_twoPowDiagConj i j m (hu : uᴴ = u.val⁻¹) (k : ∀ a c, l c < l a →
  f a + |m| ≤ f c) (H : h ≤ |l i - l j|) : ‖weightMinors l (twoPowDiagConj 1 f)‖ *
  (‖u i j‖ ^ 2 * 2 ^ m) ^ h ≤ ‖weightMinors l (twoPowDiagConj u f)‖ := by
  have P {f g p} [DecidablePred p] (h : f ≤
    g) : ‖principalMinor (twoPowDiagConj u f) p‖ ≤ ‖principalMinor (twoPowDiagConj u g) p‖ :=
    norm_det_le_norm_det_of_posSemidef (.submatrix (by simp) _) (.submatrix (M :=
    twoPowDiagConj u g - twoPowDiagConj u f) (by simp [← sub_mul, ← mul_sub, h _]) _)
  have V f : (twoPowDiagConj u f)⁻¹ = twoPowDiagConj u (-f) :=
    inv_eq_left_inv (by simp [mul_assoc, hu, ← mul_assoc (diagonal _)])
  wlog H : l j ≤ l i generalizing l f
  · convert V f ▸ this (-l) _
    simp +contextual [↓← weightMinors_neg, add_comm, k]
    grind
  obtain ⟨⟨a, A⟩, b, B⟩ := @Finite.exists_min _ _ _ ⟨i⟩ _ l, Finite.exists_le l
  rw [show h = #(Ioc (l a) b ∩ Ioc (l i - h) (l i)) by simp [Ioc_inter_Ioc]; grind, ← prod_const]
  simp only [twoPowDiagConj, Units.val_one, one_classical, conjTranspose_one, one_mul, mul_one,
    det_diagonal, ne_eq, prod_eq_zero_iff, mem_univ, OfNat.ofNat_ne_zero, not_false_eq_true,
    zpow_ne_zero, and_false, exists_false, and_self, implies_true,
    weightMinors_eq_det_zpow_mul_prod _ (l a) b, Complex.norm_mul, norm_zpow, norm_prod, norm_ofNat,
    ↓← prod_ite_mem, mem_Ioc, det_mul, det_nonsing_inv, Ring.inverse_eq_inv', _root_.mul_eq_zero,
    inv_eq_zero, GeneralLinearGroup.det_ne_zero, or_self, mul_zpow, _root_.inv_zpow',
    _root_.zpow_neg, _root_.norm_inv, fieldLe, ← prod_mul_distrib, ge_iff_le, A, B, hu]
  rw [mul_div_cancel_left₀ _ (zpow_ne_zero _ (norm_ne_zero_iff.mpr
    (GeneralLinearGroup.det_ne_zero u)))]
  gcongr with t; have ⟨c, _⟩ := exists_min_image {k | l k < t} f ⟨a, by grind⟩
  let q k := t ∈ Ioc (l i - h) (l i) ∧ k = j; have := (k · c)
  grw [(?_ : ite .. ≤ ‖principalMinor (twoPowDiagConj 1 (f c)) q‖ * ‖principalMinor (twoPowDiagConj
    u (f ⊓ f c))⁻¹ q‖), jacobi_complementary_minor (by simp), norm_div, fischer_inequality (r :=
    (¬q ·)) (by simp) (fun i ↦ l i < t ∧ ¬q i) (t ≤ l ·), P inf_le_right, P inf_le_left]
  · have products :
        (∏ a : n,
          if l a < t ∧ ¬q a then
            if q a then if t ≤ l a then (2 : ℝ) ^ f a * 2 ^ f c * 2 ^ f c else 2 ^ f c * 2 ^ f c
            else if t ≤ l a then 2 ^ f a * 2 ^ f c else 2 ^ f c
          else if q a then if t ≤ l a then 2 ^ f a * 2 ^ f c else 2 ^ f c
          else if t ≤ l a then 2 ^ f a else 1) = ∏ a : n, (2 : ℝ) ^ min (f a) (f c) := by
      refine prod_congr rfl fun a _ ↦ ?_
      grind
    have bound := mul_le_mul_of_nonneg_right products.le
      (norm_nonneg (principalMinor (twoPowDiagConj u f) (t ≤ l ·)))
    simpa [principalMinor_eq_det, ← diagonal_one, ← smul_eq_mul_diagonal, hu, ← diagonal_smul,
      field, sub_ite, ← prod_mul_distrib, apply_ite norm] using bound
  · grind
  · grind
  have entry :
      principalMinor (twoPowDiagConj u (-(f ⊓ f c))) (· = j) =
        ((∑ a : n, ‖u a j‖ ^ 2 * 2 ^ (-(f ⊓ f c) a) : ℝ) : ℂ) := by
    simp [principalMinor.eq_1, default, Matrix.mul_apply (M := _ * _),
      Matrix.mul_diagonal, ← conj_mul', mul_right_comm, Complex.ofReal_sum]
  nth_grw 3 [← re_le_norm]
  split
  · simp only [V, q, mem_Ioc, ‹l i - ↑h < t ∧ t ≤ l i›, true_and, entry, ofReal_re]
    have diagonalEntry :
        principalMinor (twoPowDiagConj 1 (f c)) (· = j) = (2 : ℂ) ^ f c := by
      simp [principalMinor.eq_1, default]
    rw [diagonalEntry]
    grw [← single_le_sum (fun a _ ↦ by positivity) (mem_univ i)]
    simp only [norm_zpow, norm_ofNat, Pi.inf_apply, Pi.intCast_apply, Int.cast_eq,
      _root_.zpow_neg, fieldLe, mul_assoc, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      ← zpow_add₀]
    gcongr <;> grind
  · rename_i hsep
    let _ : IsEmpty {k // q k} := ⟨fun k ↦ hsep (mem_Ioc.mp k.property.1)⟩
    simp [principalMinor]

end GRH
