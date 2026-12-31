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

This file: Theta integral coefficient vanishes at forms not negative definite, by circle weights. -/

@[expose] public section

namespace GRH

attribute [-simp] map_zero map_neg
open Matrix MatMul MeasureTheory Measure Space Pointwise Pi Fintype MulAction ComplexConjugate
  ComplexOrder MatrixOrder Heisenberg.IsVacuum Finset CStarAlgebra Kronecker
attribute [local simp] neg_eq_iff_eq_neg vecMulVec_mulVec card_subtype_le vecMulVec_apply
  blockDiagonal pairSign sum_prod_type mul_vecMulVec vecMulVec_mul neg_mulVec commute_iff_eq
  star_mulVec rep_apply_apply mulVec Matrix.single_apply negCount RCLike.mul_conj mul_assoc add_mul
  ite_and vecMul mem_blockDiagAlg_iff_commute pairHomInf pairHom holCoord_eq
attribute [local simp ←] dotProduct_mulVec replicateCol_mulVec

private lemma invariant_fock_functional_eq_zero {E a b n : Type} [Field E] [CMType E]
    [Fintype a] [Fintype b] [Fintype n] {s : n → ℤˣ} {t : a → ℤˣ}
    {μ : NumberField.InfinitePlace E → ℤ} {τ : NumberField.InfinitePlace E} {i : n}
    (weight : μ τ < negCount (-t)) (ht' : s i = 1)
    (ht : card b + negCount t = negCount s) (frame : Matrix n b ℂ) {v : b → ℂ}
    (frameBasis : frame *ᵥ v = Pi.single i 1) (l : PairFock E t s →L[ℂ] ℂ)
    (k : ∀ c ∈ maxCompactU s, c.val.val * frame = frame →
      ∀ v, l (realPairWeil μ 0 (1, mulSingle τ c) v) = l v) : l = 0 := by
  obtain ⟨M, hM⟩ := weight.dest
  apply hom_ext
  intro y
  let f := (frame.vecMulLinear.prod (of fun i (j : {j // t j = -1}) ↦ y (τ, i,
    j)).vecMulLinear).prod (.funLeft ℂ ℂ (@Subtype.val _ (s · ≠ -1)))
  have : Nonempty {k // s k ≠ -1} := ⟨⟨i, by simp [ht']⟩⟩
  obtain ⟨r, hr, h1⟩ := herm_represents_one isHermitian_one f.ker fun n ↦ have ⟨r, h⟩ :=
    (f.linearEquivOfInjective (.of_ker f (by simpa [
      (dotProduct_star_self_nonneg _).ge_iff_eq'] using n)) (by simp_all)).surjective (0, 1)
    by simpa [f, frameBasis] using congr($(h).1.1 ⬝ᵥ v - $(h).2 ⟨i, by simp [*]⟩)
  simp only [ne_eq, LinearMap.ker_prod, Submodule.mem_inf, LinearMap.mem_ker,
    LinearMap.flip_apply, vecMulBilin_apply, funext_iff, vecMul, Pi.zero_apply, of_apply,
    Subtype.forall, LinearMap.funLeft_apply, one_mulVec, dotProduct_comm, f] at hr h1
  let z := .single τ τ 1 ⊗ₖ (vecMulVec (star r) r ⊗ₖ diagonal 1) *ᵥ y
  let F (η : ℂ) : PairFock E t s := η ^ M.succ • realHeisOp (y + (conj η - 1) • z) vacVector
  have e (L : _ →L[ℂ] _) {f} (h : ∀ η, η * conj η = 1 → L (F η) = f η) d := (L.integral_comp_comm
    integrable_of_compactSpace).symm.trans (congr(∫ θ, $(h _ (by simp))).trans (@integral_toCircle
    f d))
  refine (e l (fun η h0 ↦ ?_) (differentiableOn_const _)).symm.trans (.trans (congrArg l (ext
    fun w ↦ (e (modelEval w) (fun η h0 ↦ by rw [map_smul, valueAt_apply, heisOp_apply,
    Heisenberg.IsVacuum.vacElem_apply, beta_mul_realVac,
    (by simp only [realVac, diagonal_one', star_add, star_smul, star_sub, RCLike.star_def,
          RingHomCompTriple.comp_apply, RingHom.id_apply, star_one, star_mulVec,
          conjTranspose_kronecker, conjTranspose_single, conjTranspose_vecMulVec, star_star,
          conjTranspose_one, dotProduct_add, add_dotProduct, smul_dotProduct, ← dotProduct_mulVec,
          smul_eq_mul, dotProduct_smul, mulVec_mulVec, ← mul_kronecker_mul,
          single_mul_single_same, mul_one, mul_vecMulVec, vecMulVec_mulVec, MulOpposite.op_one,
          one_smul, neg_add_rev, z, h1];
        clear * - h0; grind : realVac (y + _) = realVac y), map_add,
    (show Function.IsFixedPt (holCoord _) (_ • z) by
         funext p
         by_cases hsign : s p.2.1 = -1
         · simp only [diagonal_one', holCoord_eq, pairSign, mul_neg, mul_one, neg_mul, one_mul,
             neg_eq_iff_eq_neg, Pi.star_apply, Pi.smul_apply, mulVec, dotProduct,
             kroneckerMap_apply, Matrix.single_apply, ite_and, vecMulVec_apply, RCLike.star_def,
             Matrix.one_apply, mul_ite, mul_zero, ite_mul, zero_mul, mul_assoc, sum_prod_type,
             Finset.sum_ite_eq, mem_univ, ↓reduceIte, sum_ite_irrel, ← mul_sum, sum_const_zero,
             smul_eq_mul, ite_eq_right_iff, z, hsign]
           clear * - hr
           grind [dotProduct]
         · simp only [diagonal_one', holCoord_eq, pairSign, one_mul, Pi.star_apply, Pi.smul_apply,
             mulVec, dotProduct, kroneckerMap_apply, Matrix.single_apply, ite_and,
             vecMulVec_apply, hr.2 p.2.1 hsign, star_zero, zero_mul, Matrix.one_apply, mul_ite,
             mul_one, mul_zero, ite_self, sum_const_zero, smul_eq_mul, z])]) (by
      simp only [Nat.succ_eq_add_one, holCoord_eq, pairSign, one_mul, Pi.star_apply,
        RCLike.star_def, star_add, star_smul, star_sub, RingHomCompTriple.comp_apply,
        RingHom.id_apply, star_one, add_dotProduct, smul_dotProduct, smul_eq_mul, mul_assoc,
        abs_one]
      fun_prop)).trans (by simp))) l.map_zero)
  have : posProj s *ᵥ star r = 0 ∧
    r ᵥ* posProj s = 0 := by simp +contextual [funext_iff, posProj, *]
  convert k (U.of IsHermInvolution.isUnit (1 + (conj η - 1) • vecMulVec (star r) r) ?_)
    (ext ?_) ?_ _
  any_goals
    first
    | solve | simp only [conjTranspose_add, conjTranspose_one, conjTranspose_smul, star_sub,
                RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply, star_one,
                conjTranspose_vecMulVec, star_star, signMatrix_eq_posProj_sub, add_mul, one_mul,
                Algebra.smul_mul_assoc, Matrix.mul_sub, vecMulVec_mul, vecMulVec_zero, mul_one,
                sub_zero, zero_sub, smul_neg, Matrix.mul_add, Algebra.mul_smul_comm,
                mul_vecMulVec, sub_mulVec, one_mulVec, neg_vecMulVec, neg_mul, vecMulVec_mulVec,
                MulOpposite.op_one, one_smul, smul_add, neg_add_rev, ← ext_iff, Matrix.add_apply,
                Matrix.sub_apply, Matrix.one_apply, Matrix.neg_apply, Matrix.smul_apply,
                vecMulVec_apply, Pi.star_apply, smul_eq_mul, this, h1]; clear * - h0; grind
    | solve | simp only [Subgroup.subtype_apply, U.val_of_coe, conjTranspose_add,
                conjTranspose_one, conjTranspose_smul, star_sub, RCLike.star_def,
                RingHomCompTriple.comp_apply, RingHom.id_apply, star_one, conjTranspose_vecMulVec,
                star_star, mul_one, add_mul, one_mul, Algebra.smul_mul_assoc, Matrix.mul_add,
                Algebra.mul_smul_comm, mul_vecMulVec, vecMulVec_mulVec, MulOpposite.op_one,
                one_smul, smul_add, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
                vecMulVec_apply, Pi.star_apply, smul_eq_mul, h1]; clear * - h0; grind
    | solve | simp only [U.val_of_coe, Matrix.add_mul, Matrix.one_mul, smul_mul, vecMulVec_mul,
                add_eq_left, smul_eq_zero, sub_eq_zero, ← ext_iff, vecMulVec_apply, Pi.star_apply,
                RCLike.star_def, vecMul, mul_zero, Matrix.zero_apply, implies_true, or_true, hr]
  rw [realPairWeil_apply_apply, weilRep_heisOp, ← map_smul, ← realPairWeil_apply_apply,
    ← vacVector, ← polyVector_one, realPairWeil_polyVector,
    Fintype.prod_eq_single τ, map_smul]
  focus congr! 3
  · simp only [Nat.succ_eq_add_one, eq_inv_of_mul_eq_one_right h0, mulSingle_eq_same,
      U.val_of_coe, principalMinor_eq_det, sub_add_cancel_left, mul_neg, Algebra.mul_smul_comm,
      mul_vecMulVec, sub_neg_eq_add, eq_sub_of_add_eq hM, negCount, Pi.neg_apply,
      neg_eq_iff_eq_neg, neg_neg, Nat.cast_add, Nat.cast_one, Nat.card_eq_fintype_card,
      Pi.one_apply, OneMemClass.coe_one, Units.val_one, one_classical, sub_self, mul_zero,
      sub_zero, det_one, Pi.zero_apply, zpow_natCast, one_pow, mul_one, mem_singleton,
      units_ne_neg_self, not_false_eq_true, prod_insert, ← posProj.eq_1, zero_vecMulVec,
      smul_zero, add_zero, _root_.one_zpow, prod_singleton, sub_sub_cancel_left, neg_add_rev,
      Int.reduceNeg, one_mul, this]
    rw [← smul_vecMulVec, vecMulVec_eq Unit, det_one_add_mul_comm]
    simp +contextual [*, ite_eq_left_iff.2, ← zpow_natCast]
  all_goals
    first
    | solve
      | simp only [pairHomInf, pairHom, MonoidHom.coe_comp, Function.comp_apply,
          unitary_smul_eq_mulVec, val_blockU_apply_coe, blockDiagonal, MonoidHom.pi_apply,
          MonoidHom.coe_prodMap, coe_evalMonoidHom, Prod.map_apply, Function.eval, Pi.one_apply,
          U.val_kron_apply_coe, OneMemClass.coe_one, Units.val_one, one_classical, inv_one,
          transpose_one, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
          funext_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, submatrix_apply, of_apply,
          Prod.snd_swap, Prod.fst_swap, Prod.forall]
        intro w
        by_cases τ = w <;> simp [*, z, dotProduct, mul_sum]
    | simp only [Pi.one_apply, inv_one, OneMemClass.coe_one, Units.val_one, Matrix.one_apply,
        mul_ite, mul_one, mul_zero, InvMemClass.coe_inv, coe_units_inv, ite_smul, zero_smul,
        sum_ite_irrel, Finset.sum_ite_eq, mem_univ, ↓reduceIte, Finset.sum_ite_eq',
        map_one, polyVector_one]
    | solve
      | simp only [mem_blockDiagAlg_iff_commute, commute_iff_eq]
        intro w
        by_cases τ = w <;> simp [*, signMatrix_eq_posProj_sub]

private lemma compact_stabilizer_theta_mean {E a b n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype a] [Finite b] [Fintype n] {s : n → ℤˣ} {t : a → ℤˣ}
    {Y : Space E n s} {Z : Space E a t} {μ : NumberField.InfinitePlace E → ℤ}
    {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} (ν δ : AutChar E) [AutChar.HasWeight ν μ ψ]
    {x' : Matrix n b (𝔸 E)} {τ : NumberField.InfinitePlace E} {u : U (signMatrix s)}
    (κ : Measure ((ConjAct.toConjAct ((mulSingle τ u⁻¹, 1) : G E s) • maxCompact E s).subgroupOf
      (stabilizer (G E s) x'))) [κ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts κ]
    (noInvariant : ∀ l : PairFock E t s →L[ℂ] ℂ, (∀ c ∈ maxCompactU s,
      c.val.val * (u.val.val * atRealPlace x' τ) = u.val.val * atRealPlace x' τ →
        ∀ v, l (realPairWeil μ 0 (1, mulSingle τ c) v) = l v) → l = 0)
    (k : stabilizer (G E s) x') (φ : 𝒮 (Z.hom Y)) :
    ∫ c, θ (Z.hom Y) (pairWeil Z Y ν δ (1, (k : G E s) *
      ((c : G E s) * ((mulSingle τ u⁻¹, 1) : G E s))) φ) ∂κ = 0 := by
  let H := stabilizer (G E s) x'
  let U : G E s := (mulSingle τ u⁻¹, 1)
  let C := (ConjAct.toConjAct U • maxCompact E s).subgroupOf H
  have : IsClosed (H : Set (G E s)) :=
    isClosed_singleton.preimage (f := (G.mat · * x')) (by fun_prop)
  have compact : IsCompact (C : Set H) := (isCompact_maxCompact.smul _).preimage_val
  have : CompactSpace C := compact.compactSpace
  let T (d : C) : 𝒮 (Z.hom Y) →L[ℂ] ℂ :=
    θ _ ∘L pairWeil Z Y ν δ (1, (k : G E s) * ((d : G E s) * U))
  have integralApply (v : 𝒮 (Z.hom Y)) :
      strongIntegral κ T v = ∫ d : C, T d v ∂κ := by
    apply strongIntegral_apply
    intro w
    apply integrable_of_compactSpace
    change Continuous fun d : C ↦ θ (Z.hom Y)
      (pairWeil Z Y ν δ (1, (k : G E s) * ((d : G E s) * U)) w)
    fun_prop
  have vanishes : strongIntegral κ T φ = 0 := by
    refine ext_integrated _ (projOn_empty _ φ) fun P y _ ↦ ?_
    let functional := strongIntegral κ T ∘L (integrated _).flip (finHeisOp _ y (vacElem _))
    apply DFunLike.congr_fun (noInvariant functional ?_) (polyVector _ P)
    intro d hd keeps v
    let p : G E s := U * (mulSingle τ d, 1) * U⁻¹
    have finitePart : p.mat.map (RingHom.snd ..) = 1 := by
      have hp : p.2 = 1 := by simp [p, U]
      apply Matrix.ext
      intro i j
      change (p.mat i j).2 = (1 : Matrix n n (𝔸f E)) i j
      rw [G.mat_snd, hp]
      rfl
    have pH : p ∈ H :=
      matrix_ext_𝔸 (fun place ↦ Matrix.map_mul.trans (show
        (p.1 place).val.val * atRealPlace x' place = atRealPlace x' place by
        by_cases place = τ <;> simp [p, U, *]))
        (Matrix.map_mul.trans (by
          change p.mat.map (RingHom.snd ..) * x'.map (RingHom.snd ..) = _
          rw [finitePart, Matrix.one_mul]))
    have pC : (⟨p, pH⟩ : H) ∈ C := ⟨_, ⟨by simpa, by simp⟩, rfl⟩
    simpa [functional, ← pairWeil_integrated_right ν δ, integralApply, T, p] using
      integral_mul_right_eq_self (T · _) (⟨⟨p, pH⟩, pC⟩ : C)
  exact (integralApply φ).symm.trans vanishes

/-- Let X split over Z along b lines, Y have a positive sign and b more negative signs than Z,
and weights of ν be below the number of positive signs of Z. For integrable terms, the theta
integral with characters νυ^b has coefficient 0 at invertible T with j⁻¹T not totally
negative. -/
lemma centreCoeff_eq_zero_of_not_negative {E} [Field E] [CMType E] [H : WeilData E] {a b m n}
  [Fintype a] [Fintype b] [Fintype m] [Fintype n] {r ν} {X : Space E m r} {s} {Y : Space E n s} {t}
  {Z : Space E a t} {D : X.Splitting Z b} {μ ψ δ f g T} [AutChar.HasWeight ν μ ψ] i (hγ : ∀ τ,
  μ τ < negCount (-t)) (ht' : s i = 1) (ht : card b + negCount t = negCount s) (d : δ =
  ν * H.upsilonU1 ^ card b) (h₀ : IsUnit T) (hR : ¬RepresentedBy (-1) (T.map toAdele)) (hi :
  D.HasIntegrableTerms Y δ δ f g) : D.centreCoeff (H.j • T) (thetaIntegral X Y δ δ f) g = 0 := by
  obtain ⟨⟨τ, hβ⟩, e | ⟨x, rfl⟩⟩ := not_forall.1 hR,
    isEmpty_or_nonempty {x : Matrix n b E | xᴴ * Y.J * x = T}
  · simpa [tsum_empty] using! D.centreCoeff_integral_eq_tsum hi T
  let x' := Y.x⁻¹.val * x.map toAdele
  rw [← gram_at_point_eq_map, ← gram_map_real] at hβ
  set w := atRealPlace x' τ with ← e
  have h := isHermitian_conjTranspose_mul_mul w (posProj_mul_self (ε := s)).2.2
  obtain ⟨v, -, hv⟩ := herm_represents_one h ⊤ fun _ ↦ hβ (by simpa [eq_comm] using! (
    nonneg_iff_eq_star_mul_self.1 (posSemidef_iff_dotProduct_mulVec.2 ⟨h.neg, by simp_all⟩).nonneg))
  have ⟨u, hu⟩ := witt ⟨.I, by simp⟩ (posProj_mul_self (ε := s)).2.2 IsHermInvolution.isUnit
    (.of_ne_zero (x := w *ᵥ v) (by simp [← mulVec_mulVec, ·] at hv))
    (.of_ne_zero ((basisFun ℂ _).ne_zero i)) (by ext; simp_all [← replicateRow_vecMul, signMatrix])
  have normalized : (u.val.val * w) *ᵥ v = Pi.single i 1 := by
    simpa [← mulVec_mulVec] using hu
  have K := invariant_fock_functional_eq_zero (hγ τ) ht' ht (u.val.val * w) normalized
  let H := stabilizer (G E s) x'
  obtain ⟨h : IsClosed H.carrier, I, -, J⟩ := isClosed_singleton.preimage (f := (G.mat · * x'))
    (by fun_prop), D.centreCoeff_eq_integral_stabilizer hi h₀ fun _ ↦ (stabilizer ..).mem_map
  let U : G .. := (mulSingle τ u⁻¹, 1)
  let C := (ConjAct.toConjAct U • maxCompact ..).subgroupOf H
  have c : @IsCompact H _ C := (isCompact_maxCompact.smul _).preimage_val
  obtain ⟨V, A, B⟩ := exists_compact_superset c
  have compactC : CompactSpace C := c.compactSpace
  have closedC : @IsClosed H _ C := c.isClosed
  have law (k : H) (h : G E s) :
      D.sourceTerm Y x' (pairWeil X Y δ δ (g, (k : G E s) * h) f) =
        pairWeil Z Y ν δ (1, (k : G E s)) (D.sourceTerm Y x' (pairWeil X Y δ δ (g, h) f)) := by
    rw [show (g, (k : G E s) * h) = (1, (k : G E s)) * (g, h) from by simp,
      ← rep_apply_apply]
    simpa [← d, -coe_units_inv, (id k⁻¹.property : k.val⁻¹.mat * x' = _)] using
      D.sourceTerm_levi _ ν δ 1 1 k x' (pairWeil _ _ δ δ (g, h) f)
  let κ := (haar (@.univ C))⁻¹ • haar (G := C)
  have : MeasurableConstSMul Cᵐᵒᵖ C := ⟨fun c ↦ measurable_mul_const c.unop⟩
  have : (haar (G := C)).IsMulRightInvariant := inferInstance
  have : κ.IsMulRightInvariant := isMulRightInvariant_smul _
  have : IsFiniteMeasure (haar (G := C)) := ⟨isCompact_univ.measure_lt_top⟩
  have : IsProbabilityMeasure κ := isProbabilityMeasureSMul
  have : IsFiniteMeasure κ := inferInstance
  have : IsFiniteMeasureOnCompacts κ := ⟨fun {_} _ ↦ (measure_ne_top κ _).lt_top⟩
  have preserves (d : C) : (haar (G := H)).map (· * (d : H)) = (1 : NNReal) • haar := by
    let block : TopologicalSpace.PositiveCompacts H := ⟨⟨V * C, A.mul c⟩, (d : H) * d,
      subset_interior_mul_left ⟨_, B d.property, d, d.property, rfl⟩⟩
    have eq : (haar (G := H)).map (· * (d : H)) block = haar (block : Set H) := by
      simp [block, Set.preimage, (measurableEmbedding_mulRight _).map_apply,
        ← QuotientGroup.preimage_image_mk_eq_mul]
    rw [one_smul, haarMeasure_unique (Measure.map _ _) block, eq, ← haarMeasure_unique]
  let term (h : G E s) := D.thetaTerm Y δ δ f g x h
  have meanZero (k : H) (h : G E s) :
      (∫ d : C, term (↑(k * (d : H)) * h) ∂κ) = 0 := by
    let data := pairWeil Z Y ν δ (1, U⁻¹) (D.sourceTerm Y x' (pairWeil X Y δ δ (g, h) f))
    have vanishes := compact_stabilizer_theta_mean ν δ κ K k data
    change (∫ d : C, θ _ (D.sourceTerm Y x' (pairWeil X Y δ δ (g, ↑(k * (d : H)) * h) f))
      ∂κ) = 0
    simp only [law]
    simpa [data, U, rep_apply_apply, mul_assoc] using vanishes
  let Γ := (stabilizer (GRH.U Y.J) x).map Y.ratEmbed
  have : IsClosed H.carrier := h
  have fixedLeft : Γ.FixesLeft term := by simpa only [term, mul_one] using I
  have subgroup : Γ ≤ H := by
    rintro _ ⟨γ, fixes, rfl⟩
    change γ.val.val * x = x at fixes
    change Y.ratMap Y γ.val.val * x' = x'
    have equality := Y.ratMap_mul_toAdele Y γ.val.val x
    rw [← coe_units_inv] at equality
    exact equality.trans (congrArg (fun M : Matrix n b E ↦ Y.x⁻¹.val * M.map toAdele) fixes)
  have continuousTerm : Continuous term := by
    dsimp only [term]
    fun_prop [Splitting.thetaTerm]
  have averageZero : (∫ h, term h ∂Γ.qms volume) = 0 :=
    integral_quotMeasure_eq_zero_of_mean volume fixedLeft continuousTerm subgroup
      κ (fun _ (d : C) ↦ (d : H)) 1 (fun _ ↦ preserves) (a := 0) zero_ne_one
      (fun k a ↦ by simpa only [zero_smul] using meanZero k a)
      (fun _ ↦ measurable_subtypeVal)
  simp only [mul_one] at J
  exact J.trans averageZero

end GRH
