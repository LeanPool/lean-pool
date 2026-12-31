/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.MixedModel.EquivariantCoefficients

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Exchange theorem for theta integrals of complementary rank (see
New.Exchange.ExchangeTheorem).

Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
(known result; see Lib.Weil.MixedModel.ZeroTermLaw).

This file: Determinant vectors in Fock space are cone integrals of determinant vectors one floor
up. -/

@[expose] public section

namespace GRH

seal Finset.univ Finset.sum Finset.prod

noncomputable section


attribute [-simp] principalMinor_of_forall principalMinor_of_forall_not
open Matrix MeasureTheory Complex WeilData Space Splitting MvPolynomial Finset Fintype MatMul
  Heisenberg IsVacuum MixedModel Prod
attribute [local simp] div_mul_eq_mul_div slice_vac sum_prod_type fst_sum realVec Splitting.frameAt
  realMatrix negCount zpow_add₀ mul_div mul_pow prod_ne_zero_iff div_pow pairSign
  mul_eq_one_iff_eq_inv integral_smul_const blockDiagonal div_eq_iff
variable {E} [Field E] [CMType E] [WeilData E] {n n' r r'} [Fintype n] [Fintype n'] [Fintype r]
  [Fintype r'] (s : n → ℤˣ) (t : r → ℤˣ) (k) (m : _ → ℕ) (c) (F : Matrix n r (𝔸 E))

/-- The square matrix ζF, where ζ is the real adelic matrix formed from the coordinates of u
that join lines of equal sign. -/
abbrev posCoordMatrix u :=
  atRealPlace (vecToMat (realVec (posProj (realSigns E (homSigns s t)) *ᵥ u)) * F)

/-- c times the Gaussian at u times the conjugate of ∏_w det₊(M_w)^{m_w}·det₋(M_w)^{m_w+2k},
where M = `posCoordMatrix` s t F u and det± are the principal minors on t = ±1. -/
def detVectorFn u := c * realVac u * star (∏ w, let M := posCoordMatrix s t F u w
             principalMinor M (t · = 1) ^ m w * principalMinor M (t · = -1) ^ (m w + 2 * k))

variable {s t k m} {s' t'} {W : Space E n s} {W' : Space E n' s'} {V : Space E r t}
  {V' : Space E r' t'} (A : W'.Splitting W Unit) (X :
  V'.Splitting V Unit) [IsBaseAdapted A] [IsBaseAdapted X] {D : W.Splitting W' r}

/-- Determinant vectors: v is rapid and equals the function `detVectorFn` s t k m c F for some
constant c and matrix F. -/
def detVectors k m :=
  {v : PairFock E s t | IsRapidDatum v ∧ ∃ c F, ∀ u, v u = detVectorFn s t k m c F u}

omit [WeilData E] in
lemma frameAt_real_unitary {t} (h :
  D.IsAdapted 1 t) w : let P := atRealPlace (D.frameAt 1 t) w; (Pᴴ * P = 1 ∧ P * Pᴴ = 1) ∧
    signMatrix s * P = P * fromBlocks (n := r ⊕ r) (fromBlocks 0 1 1 0) 0 0 (signMatrix s') := by
  intro P; have o := (mul_eq_one_comm_of_card_eq _ _ _ (by simp +arith [D.card_eq])).1 (h.1 w)
  erw [h.1, o, ← Matrix.one_mul (_ * P), ← o, P.mul_assoc, ← Pᴴ.mul_assoc, gram_map_real]
  simp [↓gram_frameAt, stdForm, signMatrix]

omit [Fintype n] in
lemma posProj_eq : posProj s =
  (2⁻¹ : ℂ) • (1 + signMatrix s) := by rw [signMatrix_eq_posProj_sub]; module

/-- In the mixed model of a splitting adapted at 1, for all a, u some U has positive part
Iu₊ − La − Ka and (slice a v)(u) = v(U) for every Fock vector v of a polynomial in the positive
coordinates. -/
lemma PositivePart.exists_slice_eq {t} (h : D.IsAdapted 1 t) a u : ∃ U,
  posProj (realSigns E s) *ᵥ U = h.mixedModel.L *ᵥ -a + h.mixedModel.I *ᵥ posProj
  (realSigns E s') *ᵥ u + h.mixedModel.K *ᵥ -a ∧ ∀ P, let v := polyVector _ (rename
    (@Subtype.val _ (realSigns E s · = 1)) P); h.mixedModel.slice a v u = v U := by
  let J a z b := h.mixedModel.L *ᵥ a + h.mixedModel.I *ᵥ z + h.mixedModel.K *ᵥ b
  have q a z b : posProj (realSigns E s) *ᵥ J a z b =
      J (midpoint ℂ a b) (posProj (realSigns E s') *ᵥ z) (midpoint ℂ a b) := by
    ext ⟨w, l⟩; have := congr(($((frameAt_real_unitary h w).2) *ᵥ
      (vecToMat a w ⊕ᵥ vecToMat b w ⊕ᵥ vecToMat z w)) l)
    simp [J, posProj_eq, midpoint_eq_smul_add, signMatrix, ↓mulVec_add, IsAdapted.mixedModel,
      mulVec, dotProduct, vecToMat] at *
    grind
  have n a u c z : star (J a u a) ⬝ᵥ J c z c = 2 * star a ⬝ᵥ c + star u ⬝ᵥ z := by rw [(?_ : J =
    fun a z b ↦ realMatrix (D.frameAt 1 t) *ᵥ fun (w, i) ↦ (vecToMat a w ⊕ᵥ vecToMat b w ⊕ᵥ vecToMat
    z w) i), star_mulVec_dotProduct, mulVec_mulVec, realMatrix_orthonormal _ h] <;> simp [entrywise,
    vecToMat, J, IsAdapted.mixedModel, funext_iff] <;> grind
  have ⟨_, _, _, e⟩ := h.mixedModel.exists_decomp
  have' he : _ ∘ Equiv.sumCompl (realSigns E s · = 1) = _ := Sum.comp_elim ..
  use J (-a) u (-a), by simp [q, J], fun P ↦ sub_eq_zero.1 (.trans
    (by simp [← polyVector_one, realBoxProd_polyVector]; rfl) congr($((hom_ext fun y ↦ ?_ :
    (modelEval u ∘L h.mixedModel.slice a - modelEval _) ∘L (realBoxProd he).flip vacVector = 0)) P))
  simp only [realBoxProd, OrthogonalSum.tmul, Rep.left, ContinuousLinearMap.flip_flip,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.sub_comp,
    sub_apply, Rep.integrated_heisOp, valueAt_apply, heisOp_apply, _root_.zero_apply, sub_eq_zero]
  erw [(realCoordSum he).tmul_vacElem,
    (by ext; simp_all [realCoordSum, posProj] : (realCoordSum he).equiv (y, 0) = posProj (realSigns
    E s) *ᵥ (realCoordSum he).equiv (y, 0)), ← e ((realCoordSum _).equiv _), q, slice_realHeisOp]
  simp [*, realHeis.eq_1, realVac, ← exp_add, signMatrix_eq_posProj_sub, ↓signMatrix_one]; grind

private lemma det_hyperbolic_block (a b : ℂ) :
    (fromBlocks (a • (1 : Matrix Unit Unit ℂ)) (b • (1 : Matrix Unit Unit ℂ))
      (b • (1 : Matrix Unit Unit ℂ)) (a • (1 : Matrix Unit Unit ℂ))).det = a ^ 2 - b ^ 2 := by
  let e : Fin 2 ≃ Unit ⊕ Unit :=
    { toFun := ![Sum.inl (), Sum.inr ()]
      invFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by
        intro i
        rcases i with i | i <;> cases i <;> rfl }
  rw [← det_submatrix_equiv_self e, ← det_classical, det_fin_two]
  simp [e, submatrix, pow_two]

private lemma det_hyperbolic_positive (z : ℂ) :
    let I : Matrix Unit Unit ℂ := 1
    (1 + ((2⁻¹ : ℂ) • diagonal (fun _ : Unit ⊕ Unit ↦ z) +
        (2⁻¹ : ℂ) • (fromBlocks 0 I I 0 * diagonal (fun _ : Unit ⊕ Unit ↦ z)) +
        (fromBlocks 0 (-((2⁻¹ : ℂ) • I)) (-((2⁻¹ : ℂ) • I)) 0 - (2⁻¹ : ℂ) • 1))).det = z := by
  intro I
  calc
    _ = (fromBlocks (((1 + z) / 2) • I) (((z - 1) / 2) • I)
        (((z - 1) / 2) • I) (((1 + z) / 2) • I)).det := by
      apply congrArg (fun M : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ ↦ M.det)
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> cases i <;> cases j <;>
        simp [I, Matrix.mul_apply, Fintype.sum_sum_type] <;> ring
    _ = z := by rw [det_hyperbolic_block]; ring

private lemma det_hyperbolic_negative (z : ℂ) :
    let I : Matrix Unit Unit ℂ := 1
    ((2⁻¹ : ℂ) • 1 + fromBlocks 0 ((2⁻¹ : ℂ) • I) ((2⁻¹ : ℂ) • I) 0 +
      (diagonal (fun _ : Unit ⊕ Unit ↦ z) +
        (-((2⁻¹ : ℂ) • (fromBlocks 0 I I 0 * diagonal (fun _ : Unit ⊕ Unit ↦ z))) -
          (2⁻¹ : ℂ) • diagonal (fun _ : Unit ⊕ Unit ↦ z)))).det = z := by
  intro I
  calc
    _ = (fromBlocks (((1 + z) / 2) • I) (((1 - z) / 2) • I)
        (((1 - z) / 2) • I) (((1 + z) / 2) • I)).det := by
      apply congrArg (fun M : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ ↦ M.det)
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> cases i <;> cases j <;>
        simp [I, Matrix.mul_apply, Fintype.sum_sum_type] <;> ring
    _ = z := by rw [det_hyperbolic_block]; ring

/-- Let W′, V′ be W, V plus a hyperbolic plane, with adapted splittings, z ≥ 1 and rk W′ = 2k +
2·(negative signs of W′). Every determinant vector v (`detVectors` k m) is the cone
integral at z, with weights k + m, of a determinant vector v′. -/
lemma surjOn_cone_integral_detVectors β z (hz : 1 ≤ z) (hn : card n' = 2 * (k + negCount s')) :
  (detVectors k m).SurjOn
  (∫ p, coneIntegrand A X (k + m ·) β z · p ∂.prod .haar .haar) (detVectors k m) := by
  intro v hv
  obtain ⟨_, c, F, e⟩ := hv
  have hy := (tsum_lineTerm A X β).2.choose_spec.choose_spec.2.1
  have l := (tsum_lineTerm A X β).2.choose_spec.choose_spec.2.2
  let G := ((-(scaleIdele E).val.1⁻¹, 0) :
    𝔸 E) • (A.kAdelic * X.kAdelicᴴ + A.lAdelic * X.lAdelicᴴ) + A.iAdelic * F * X.iAdelicᴴ
  let d w σ := det (of fun l i : {i // t' i = σ} ↦ ∑ j, C (star ((scaleIdele E * G j l).1
    w)) * if h : _ = 1 then .X (⟨(w, i, j), h⟩ : {c // realSigns E (homSigns s' t') c = 1}) else 0)
  let R x : PairFock E s' t' :=
    polyVector _ (rename (↑) (C x * ∏ w, d w 1 ^ m w * d w (-1) ^ (m w + 2 * k)))
  have K x g (h : ∀ w, g w ∈ blockDiagAlg t') u :
      realPairWeil (card n' / 2 - (k + m ·) ·) 0 (1, g) (R x) u = detVectorFn s' t' k m x G u := by
    erw [realPairWeil_polyVector _ _ (by simp) h, IsVacuum.smul_apply, polyVector_apply,
      comp_aeval_apply _ (aeval _)]
    set f := fun _ : _ × _ ↦ _
    simp [detVectorFn, pow_add, hn, zpow_sub₀, two_mul k, (by
      simpa [hn, two_mul, ← add_assoc] using negCount_neg_add s' :), fun w σ ↦ show
      eval f (rename (↑) (d w σ)) =
      principalMinor (posCoordMatrix s' t' G u w)ᴴ (t' · = σ) * principalMinor (g w) (t' · = σ) by
      rw [← principalMinor_mul (by
        intro i j k hi hj hk
        exact Or.inr ((mem_blockDiagAlg.1 (h w)) j k (fun eq ↦ hj (eq.trans hk))))]
      simp only [Pi.one_apply, inv_one, OneMemClass.coe_one, Units.val_one, Matrix.one_apply,
        mul_ite, mul_one, mul_zero, InvMemClass.coe_inv, coe_units_inv, ite_smul, zero_smul,
        sum_ite_irrel, Finset.sum_ite_eq, mem_univ, ↓reduceIte, Finset.sum_ite_eq', aeval_eq_eval,
        fst_mul, Pi.mul_apply, star_mul', RCLike.star_def, C_mul, pairSign, one_mul,
        mul_eq_one_iff_eq_inv, Int.units_inv_eq_self, mul_dite, det_classical, eval_rename,
        RingHom.map_det, RingHom.mapMatrix_apply, principalMinor, f, d]
      congr 1
      ext i j
      simp only [Matrix.map_apply, of_apply]
      simp only [holCoord_eq, pairSign, one_mul, mul_eq_one_iff_eq_inv, Int.units_inv_eq_self,
        Pi.star_apply, RCLike.star_def, map_sum, apply_dite (eval _), map_mul, eval_C, eval_X,
        Function.comp_apply, map_zero, dite_eq_ite, posCoordMatrix, vecToMat,
        realVec, posProj, AddMonoidHom.mk'_apply, mulVec_diagonal, ite_mul, zero_mul,
        toBlock_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.map_apply, of_apply,
        fst_sum, fst_mul, Finset.sum_apply, Pi.mul_apply, mul_ite, mul_zero, star_sum, sum_mul,
        @sum_comm n']
      apply Finset.sum_congr rfl
      intro a _
      by_cases sign : t' j = s' a
      · simp only [sign, ite_true, map_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u' _
        by_cases equal : t' u' = t' j
        · simp [equal, sign, map_mul]
          ring
        · have vanish := mem_blockDiagAlg.1 (h w) u' j equal
          simp [vanish]
      · rw [ite_eq_right sign]
        symm
        apply Finset.sum_eq_zero
        intro u' _
        by_cases equal : t' u' = t' j
        · simp [equal, sign]
        · have vanish := mem_blockDiagAlg.1 (h w) u' j equal
          simp [vanish]
    ]
    ring
  have H x := by simpa using K x 1
  suffices Φ : ∀ q, ∃ φ : ℝ, ∀ d : ℝ,
      coneIntegrand A X (k + m ·) β z (R (d * c)) q = φ.exp • d • v by
    choose φ Φ using Φ
    use R ((∫ q, (φ q).exp ∂.prod .haar .haar)⁻¹ * c),
      ⟨(weightedNorm_polyVector_ne_top · _), _, _, H _⟩
    by_cases v = 0 <;> simp [↓Φ, *, fun h ↦ (integral_exp_pos ((integrable_smul_const h).1 (funext
      (Φ · 1) ▸ (integrable_coneIntegrand _ _ _ _ hz (weightedNorm_polyVector_ne_top · _)).1))).ne']
  intro q
  choose y a₁ a₃ using PositivePart.exists_slice_eq hy
    (fun (w, i) ↦ (q.2.val w) * i.isRight.toNat)
  use -∑ w, ‖q.2.val w‖ ^ 2 + .log (ideleAbs (q.2.map (.inl ..)) ^ z *
    ∏ w, normSq (q.2.val w) ^ (k + m w)); intro scalar; ext u
  erw [Real.exp_add, Real.exp_log (by simp [Real.rpow_pos_of_pos, prod_pos]), coneIntegrand, ext
    (K _ _ (mem_maxCompactU.1 <| q.1.property.1 · ⟨⟩) · |>.trans (H ..).symm), lineTermReal,
    IsVacuum.smul_apply]
  have sliceValue : hy.mixedModel.slice (fun (w, i) ↦ (q.2.val w) * i.isRight.toNat)
      (R ((scalar : ℂ) * c)) u = R ((scalar : ℂ) * c) (y u) := by
    exact a₃ u _
  erw [sliceValue, H]
  suffices a : ∀ w σ, principalMinor (posCoordMatrix s' t' G (y u) w) (t' · = σ) =
      q.2.val w * principalMinor (posCoordMatrix s t F u w) (t · = σ) by
    simp [*, ← (by simpa [star_dot_self_eq_sum] using a₃ u 1 :), ← Complex.coe_smul, detVectorFn,
      pow_add, ← conj_mul', normSq_eq_conj_mul_self, _root_.zpow_mul, prod_pow, pow_right_comm _ 2,
      prod_eq_zero_iff]
    ring
  intro w σ
  have := frameAt_real_unitary (by simp [IsAdapted, IsBaseAdapted.isOrthoIntegral] :
    X.IsAdapted 1 1) w; extract_lets P at this
  rw [(?_ : posCoordMatrix _ _ G _ w =
    P * (Matrix.scalar (Unit ⊕ Unit) (q.2.val w)).fromBlocks 0 0 (posCoordMatrix s t F u w) * Pᴴ)]
  · fin_cases σ <;> simp [↓principalMinor_sign_eq_det, principalMinor_eq_det, ← posProj.eq_1,
      posProj_eq, sub_eq_add_neg, this, ← (signMatrix _).mul_assoc P, ← this.1.elim
      det_conj_of_mul_eq_one, ← Pᴴ.mul_assoc P, fromBlocks_add, fromBlocks_neg, fromBlocks_smul] <;>
      ring_nf <;> simp only [one_div]
    all_goals
      simp only [← fromBlocks_one' (m := Unit ⊕ Unit) (n := r), fromBlocks_smul,
        fromBlocks_neg, smul_zero, neg_zero]
      repeat rw [fromBlocks_add]
      simp only [add_zero, det_fromBlocks_zero₂₁', ← sub_eq_add_neg, det_hyperbolic_positive,
        det_hyperbolic_negative]
  · rw [Splitting.frameAt, inv_one, _root_.GRH.G.mat_one, Matrix.one_mul, fromCols_ext_iff] at l
    change atRealPlace
      (vecToMat (realVec (posProj (realSigns E (homSigns s' t')) *ᵥ y u)) * G) w = _
    erw [a₁ u]
    simp only [map_add, IsAdapted.mixedModel, realVec_realMatrix_mulVec, l.2]
    have columns := fromCols_inj l.1
    rw [columns.1, columns.2]
    simp only [fromCols_mulVec]
    let shift : NumberField.InfinitePlace E × ((Unit × (n ⊕ Unit) ⊕ r × Unit) ⊕ Unit × Unit) →
        ℂ := fun (w, i) ↦ q.2.val w * i.isRight.toNat
    have vanish : realVec (-shift) ∘ Sum.inl = 0 := by
      funext i
      apply Prod.ext
      · ext w
        simp [shift, realVec]
      · rfl
    rw [vanish]
    cases β <;>
      simp only [Function.comp_def, Pi.zero_apply, ← Pi.zero_def, mulVec_zero, add_zero,
        cond_eq_ite, Bool.false_eq_true, ↓reduceIte, realVec, AddMonoidHom.mk'_apply,
        Pi.neg_apply, Sum.isRight_inr, Bool.toNat_true, Nat.cast_one, mul_one,
        kronecker_mulVec_eq_matToVec, Matrix.mul_assoc, zero_add, transpose_mul, smul_add,
        Matrix.mul_add, Matrix.mul_smul, scalar_apply, G] <;>
      simp_rw [← matToVec_add, vecToMat_matToVec]
    all_goals
      simp only [← Matrix.mul_assoc, Matrix.add_mul]
      simp only [Matrix.mul_assoc, A.coord_mul_frame, Matrix.mul_zero, Matrix.mul_one, add_zero,
        zero_add, Matrix.zero_mul]
      change Matrix.map _ (evalInf w) = _
      simp only [Matrix.map_add (evalInf w) (map_add (evalInf w)), Matrix.map_mul (f := evalInf w),
        Matrix.map_smul' (evalInf w) _ _ (map_mul (evalInf w))]
      have mapStar {ι κ : Type} (M : Matrix ι κ (𝔸 E)) :
          Mᴴ.map (evalInf w) = (M.map (evalInf w))ᴴ :=
        M.conjTranspose_map (evalInf w) (fun _ ↦ rfl)
      have scalarMatrix : (evalInf w) (-(scaleIdele E).val.1⁻¹, 0) •
          ((vecToMat (fun _ : Unit × Unit ↦ ((scaleIdele E).val.1 * fun x ↦ -q.2.val x, 0)) :
            Matrix Unit Unit (𝔸 E)).map (evalInf w)) = Matrix.scalar Unit (q.2.val w) := by
        ext i j
        cases i
        cases j
        simp [evalInf, vecToMat, field]
      have frame : P = (fromCols
          (fromCols (X.lAdelic.map (evalInf w)) (X.kAdelic.map (evalInf w)))
          (X.iAdelic.map (evalInf w))) := by
        simp [P, Splitting.frameAt, ← fromCols_map]; rfl
      have original : posCoordMatrix s t F u w =
          (vecToMat (realVec (posProj (realSigns E (homSigns s t)) *ᵥ u))).map (evalInf w) *
            F.map (evalInf w) := Matrix.map_mul (f := evalInf w)
      let B : Matrix Unit Unit ℂ :=
        (vecToMat (fun _ : Unit × Unit ↦ ((scaleIdele E).val.1 * fun x ↦ -q.2.val x, 0))).map
          (evalInf w)
      have scalarProduct (M : Matrix r' Unit ℂ) :
          (evalInf w) (-(scaleIdele E).val.1⁻¹, 0) • (M * (B * Mᴴ)) =
            M * (Matrix.scalar Unit (q.2.val w) * Mᴴ) := by
        calc
          _ = M * (((evalInf w) (-(scaleIdele E).val.1⁻¹, 0) • B) * Mᴴ) := by
            rw [Matrix.smul_mul, Matrix.mul_smul]
          _ = _ := congrArg (fun R ↦ M * (R * Mᴴ)) scalarMatrix
      have scalarSplit : diagonal (fun _ : Unit ⊕ Unit ↦ q.2.val w) =
          fromBlocks (Matrix.scalar Unit (q.2.val w)) 0 0 (Matrix.scalar Unit (q.2.val w)) := by
        ext i j
        rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.scalar]
      simp only [mapStar]
      erw [scalarProduct, scalarProduct, frame, scalarSplit, original]
      simp only [conjTranspose_fromCols_eq_fromRows_conjTranspose, ← Matrix.mul_assoc,
        fromCols_mul_fromBlocks, fromCols_mul_fromRows, Matrix.mul_zero, zero_add, add_zero]
      abel

end

end GRH
