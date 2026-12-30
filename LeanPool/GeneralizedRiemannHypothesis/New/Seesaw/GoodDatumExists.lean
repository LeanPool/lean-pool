/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Seesaw.AdmissibleEvaluation
public import LeanPool.GeneralizedRiemannHypothesis.New.Seesaw.PairTensorData

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).

This file: Constant terms of the chain's finite data are admissible sums with controlled
denominators. An invariant admissible combination yields a good datum computing the definite
chain. -/

@[expose] public section

namespace GRH

seal Finset.univ Finset.sum Finset.prod

open Finset Ideal Matrix Modulus NumberField Space TensorProduct TensorChain Weil

namespace Data

attribute [-simp] coe_algebraMap_Ô

attribute [local simp] lastPair middlePair entrywise inclMatrix

variable {P} (D : Data P) (ϑ : D.Twist)

private lemma chosenIdele_apply_of_not_chosen (w : FinPlace D.E) (h : ¬D.IsChosen w) :
    D.chosenIdele.val w = 1 :=
  (Modulus.generator_spec _).2.1 w (by simpa [places, IsChosen, chosenIdele] using h)

private lemma pairEval_ratio_at_N :
    let δ := star D.chosenIdele⁻¹.val * D.chosenIdele
    ∀ w : FinPlace D.E, (D.N : 𝓞 D.E) ∈ w.asIdeal →
      δ w = 1 ∧ Valued.v (((algebraMap _ (Ô D.E) D.piGBar).val) w) = 1 := by
  dsimp only
  intro w hw
  have first := D.chosenIdele_apply_of_not_chosen w (D.not_isChosen_of_N_mem hw).1
  have other := D.chosenIdele_apply_of_not_chosen (star w) (D.not_isChosen_of_N_mem hw).2
  have inverse : D.chosenIdele⁻¹.val (star w) = 1 := by
    have product : (D.chosenIdele.val * D.chosenIdele⁻¹.val : 𝔸f D.E) (star w) = 1 :=
      congrArg (fun a : 𝔸f D.E ↦ a (star w)) D.chosenIdele.mul_inv
    simpa only [finAdele_mul_apply, other, one_mul] using product
  exact ⟨by rw [finAdele_mul_apply, finAdele_star_apply, inverse, map_one, first, mul_one],
    by rw [← D.v_chosenIdele, first, map_one]⟩

private lemma pairEval_ratio_unitary :
    let δ := star D.chosenIdele⁻¹.val * D.chosenIdele
    δ * star δ = 1 := by
  let a := D.chosenIdele
  have unitary : (star a⁻¹ * a) * star (star a⁻¹ * a) = 1 := by
    calc
      _ = (star a⁻¹ * star a) * (a * a⁻¹) := by
        rw [star_mul, star_star]
        ac_rfl
      _ = _ := by rw [← star_mul, mul_inv_cancel, star_one, one_mul]
  exact congrArg Units.val unitary

private lemma pairEval_ratio_divStar :
    (star WeilData.α * WeilData.α⁻¹).val * (divStar D.ideleA).val =
      star D.chosenIdele⁻¹.val * D.chosenIdele := by
  suffices star D.chosenIdele⁻¹.val *
      (star (WeilData.α.val : 𝔸f D.E) * star (WeilData.α⁻¹.val : 𝔸f D.E)) =
      star D.chosenIdele⁻¹.val by
    simpa [↓coe_divStar, ideleA, division_def, mul_comm, mul_assoc, mul_left_comm] using this
  rw [← star_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, star_one, mul_one]

private lemma isAdmissibleEval_pairEvalY_before (i : ℕ) (before : i < D.ϱ) :
    IsAdmissibleEval D.N D.piPlaces (algebraMap _ _ D.piGBar) (pairEvalY i) := by
  have L {k l} j (e : _ =
    j := by grind) := congr(Grading.SpansLattice _ _ _ (_ ^ $e)).mp (D.spansLattice_gradingY k l)
  let δ := star D.chosenIdele⁻¹.val * D.chosenIdele
  unfold pairEvalY
  rw [dite_eq_left before]
  apply isAdmissibleEval_finEval 1 (L (D.ϱ - i).succ) δ
    D.pairEval_ratio_at_N D.isSplitLevel_piPlaces D.piIdele_spec D.pairEval_ratio_unitary
    (fun x ↦ by
      let β : Ô D.E := algebraMap _ _ D.piGBar
      cases x
      · simpa [selfOrConj, β] using And.intro (star_mem_Ô β.property) β.property
      · simpa [selfOrConj, β] using And.intro (star_mem_Ô β.property) (star_mem_Ô β.property))
    (fun _ ↦ Or.inl rfl)
    D.pairEval_ratio_divStar
  all_goals
    first
    | rintro s t e x c ⟨o, h, k, a, b⟩ _ rfl (j | j)
    | solve
      | simp +contextual [selfOrConj, chosenIdele, ← v_chosenIdele, *]
  all_goals
    first
    | solve
      | simp only [Sum.elim_inl]
        apply inv_xFin_mulVec_mem_of_spansLattice (L (D.ϱ - i).succ) (x ∘ .inl) a
        all_goals (try simp); grind [star_normNegOne_mul_self]
      | simp only [Sum.elim_inr]
        apply inv_xFin_mulVec_mem_of_spansLattice (L (D.ϱ - i)) (x ∘ .inr) b
        all_goals simp; grind [star_normNegOne_mul_self]

private lemma isAdmissibleEval_pairEvalY_last (i : ℕ) (final : D.ϱ = i) :
  IsAdmissibleEval D.N D.piPlaces (algebraMap _ _ D.piGBar) (pairEvalY i) := by
  subst i
  have L {k l} j (e : _ =
    j := by grind) := congr(Grading.SpansLattice _ _ _ (_ ^ $e)).mp (D.spansLattice_gradingY k l)
  let δ := star D.chosenIdele⁻¹.val * D.chosenIdele
  let β : Ô D.E := algebraMap _ (Ô D.E) D.piGBar
  have valuation (w : FinPlace D.E) :
      Valued.v ((star β.val * δ) w) = Valued.v (β.val w) := by
    change Valued.v ((star β.val * (star D.chosenIdele⁻¹.val * D.chosenIdele.val)) w) = _
    rw [← mul_assoc, finAdele_mul_apply, map_mul, finAdele_mul_apply, map_mul,
      v_star_apply, v_star_apply, ← D.v_chosenIdele (star w), ← D.v_chosenIdele w,
      (v_inv (star w) D.chosenIdele).1, map_inv₀, mul_inv_cancel₀, one_mul]
    intro zero
    have inverse := congrArg Valued.v (mul_inv_cancel₀ (v_inv (star w) D.chosenIdele).2)
    simp only [map_mul, zero, zero_mul, map_one, zero_ne_one] at inverse
  have integral : star β.val * δ ∈ Ô D.E :=
    mem_Ô.2 fun w ↦ (valuation w).trans_le (mem_Ô.1 β.property w)
  have mid : ¬D.ϱ < D.ϱ := lt_irrefl _
  unfold pairEvalY
  rw [dite_eq_right mid, dite_eq_left rfl]
  apply isAdmissibleEval_finEval (1 ⊕ᵥ (1 ⊕ᵥ fun _ ↦
    ite (D.ϱ < D.ϱ) 1 δ)) (L (D.ϱ - D.ϱ).succ) δ
    D.pairEval_ratio_at_N D.isSplitLevel_piPlaces D.piIdele_spec D.pairEval_ratio_unitary
    (by
      rintro (a | a | a)
      · simpa only [Sum.elim_inl, selfOrConj, Sum.isLeft_inl, ↓reduceIte, Pi.one_apply, mul_one]
          using And.intro (star_mem_Ô β.property) β.property
      · simpa only [Sum.elim_inr, Sum.elim_inl, selfOrConj, Sum.isLeft_inr,
          Bool.false_eq_true, ↓reduceIte, Pi.one_apply, mul_one] using
          And.intro (star_mem_Ô β.property) (star_mem_Ô β.property)
      · simpa only [Sum.elim_inr, ite_eq_right mid, selfOrConj, Sum.isLeft_inr,
          Bool.false_eq_true, ↓reduceIte] using And.intro integral integral)
    (by rintro (a | a | a) <;> simp) D.pairEval_ratio_divStar
  case hA =>
    rintro (a | a) (b | b | b)
    all_goals
      first
      | solve
        | simp [selfOrConj, lastPair]
      | right
        intro w
        simpa [selfOrConj, lastPair, β, finAdele_mul_apply, map_mul, v_star_apply] using
          (valuation w).symm
  case hM =>
    rintro s t e x c ⟨o, h, k, a, b⟩ _ rfl (j | j)
    · simp only [Sum.elim_inl, Nat.sub_self, ite_eq_right mid]
      apply inv_xFin_mulVec_mem_of_spansLattice (L 1) (x ∘ .inl)
        (add_mem a (mul_mem Weil.normNegOne.val.property b))
      · rw [show 2 * D.ϱ + 1 - 2 * D.ϱ = 1 by omega]
        exact odd_one
      · intro a
        exact h (.inl (.inl a)) (by simp) (by simp)
      · exact k (.inl (.inr ()))
      · rintro ((a | a) | a)
        · simp [univ_eq_empty, ← mul_assoc, e.2]
        · simp [univ_eq_empty, ← mul_assoc, e.2]
        · have az : a.val = 0 := by omega
          have zero : a = ⟨0, by omega⟩ := Fin.ext az
          rw [zero]
          simp only [lastPair, Nat.succ_eq_add_one, zero_add, pow_one, Pi.smul_apply,
            Function.comp_apply, entrywise, map_apply, of_apply, Fintype.sum_sum_type,
            univ_eq_empty,
            Sum.elim_inl, reduceCtorEq, ↓reduceIte, MonoidWithZeroHom.map_ite_one_zero, ite_mul,
            one_mul, zero_mul, sum_empty, Sum.elim_inr, Sum.inr.injEq, Pi.mul_apply, Sum.inl.injEq,
            EmbeddingLike.apply_eq_iff_eq, map_zero, Pi.one_apply, mul_one, sum_const_zero,
            univ_unique, PUnit.default_eq_unit, sum_singleton, smul_eq_mul, add_tsub_cancel_left,
            Nat.add_eq_right, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
          let η : 𝔸f D.E := Weil.normNegOne.val.val
          let π : 𝔸f D.E := D.piIdele⁻¹.val
          let A : 𝔸f D.E := divStar D.ideleA
          let u := x (Sum.inl (Sum.inr ()))
          let v := x (Sum.inr (Sum.inr ()))
          have normη : star η * η = -1 := star_normNegOne_mul_self
          have scale : t * δ = -η * A := by
            linear_combination (t * η) * e.1 - η * A * e.2 + (t * δ) * normη
          change t * (π * (δ * v)) =
            A * (π * u + (c - π * u + η * (star η * c - π * v)))
          linear_combination π * v * scale - A * c * normη
      · omega
    · simp only [Sum.elim_inr, Nat.sub_self, ite_eq_right mid]
      let Y := D.lastGrading D.m_eq_two_mul_varrho_add_two
      obtain ⟨z, rfl⟩ := Y.indexEquiv.surjective j
      have point : (D.spaceY (2 * D.ϱ + 2)).xFin = 1 := by
        have standard : (D.spaceY (2 * D.ϱ + 2)).IsStd :=
          D.m_eq_two_mul_varrho_add_two ▸ D.isStd_spaceY
        simp [xFin, standard.point_eq_one]
      rcases z with z | z
      · simpa [point, Y, entrywise, univ_eq_empty] using
          h (Sum.inr (Sum.inl z)) (by simp) (by simp)
      · exact z.elim0

lemma isAdmissibleEval_pairEvalY i (hi : i ≤ D.ϱ) :
    IsAdmissibleEval D.N D.piPlaces (algebraMap _ _ D.piGBar) (pairEvalY i) := by
  by_cases before : i < D.ϱ
  · exact D.isAdmissibleEval_pairEvalY_before i before
  · exact D.isAdmissibleEval_pairEvalY_last i (by omega)

private lemma norm_pairChar_chain_le_one (ϑ : D.TameChar)
    (y : ∀ k : ℕ, Gf D.E (D.Y k)) (k : ℕ) (σ : ℂ ≃+* ℂ) :
    ‖σ (pairChar (s := (1 : D.Y k → ℤˣ)) (s' := (1 : D.Y (k + 1) → ℤˣ))
      (rankTwist (D.chainChar ϑ (k + 1)) (D.Y k))
      (rankTwist (D.chainChar ϑ (k + 1)) (D.Y (k + 1))) ((1, y k), (1, y (k + 1))))‖ ≤ 1 := by
  have weight := D.hasWeight_liftChar (ϑ := .pow ϑ (k + 1)) (j := k + 1)
  have left := (weight.hasWeight_rankTwist (n := D.Y (k + 1))).norm_map_eq_one
    (G.det (s := (1 : D.Y k → ℤˣ)) (1, y k)) (by ext; simp) σ
  have right := (weight.hasWeight_rankTwist (n := D.Y k)).norm_map_eq_one
    (G.det (s := (1 : D.Y (k + 1) → ℤˣ)) (1, y (k + 1))) (by ext; simp) σ
  simp only [pairChar_apply, map_mul, map_inv₀, Complex.norm_mul, norm_inv, ge_iff_le]
  change ‖σ ((rankTwist (D.chainChar ϑ (k + 1)) (D.Y k)).val
      (G.det (s := (1 : D.Y (k + 1) → ℤˣ)) (1, y (k + 1))) : ℂ)‖ *
    ‖σ ((rankTwist (D.chainChar ϑ (k + 1)) (D.Y (k + 1))).val
      (G.det (s := (1 : D.Y k → ℤˣ)) (1, y k)) : ℂ)‖⁻¹ ≤ 1
  rw [left, right, inv_one, one_mul]

/-- There is a constant C such that, for every tame ϑ (q = ∏_Q Nw) and y integral away from q,
⊗_{i≤ϱ} `Data.evaluatedDatum` ϑ y i is an admissible combination of the C·`Data.reducedVacuum` t, t
in `Data.admissibleTranslations` q, of denominator `Data.cutBound`^{2m} and, if Q = ∅, size 1. -/
lemma exists_isAdmissibleComb_reducedVacuum : ∃ C : ℂ, ∀ ϑ y,
  (∀ k, y k ∈ localLevel _ {w | ϑ.levelNorm ∉ w.asIdeal}) →
  IsAdmissibleComb (C • D.reducedVacuum ·) (admissibleTranslations ϑ.levelNorm) ϑ.levelNorm
  (D.cutBound ^ (2 * D.m)) (ϑ.Q = ∅) 1 (TensorChain.pure (evaluatedDatum ϑ y) _) := by
  choose! C hC using D.isAdmissibleEval_pairEvalY
  let scale (i : ℕ) := P.vacuumScale D.s ^
    ((D.n (2 * i + 1 + 1) - 1 + 1) * (D.n (2 * i + 1) - 1 + 1)) *
    P.vacuumScale D.s ^ ((D.n (2 * i + 1) - 1 + 1) * (D.n (2 * i) - 1 + 1))
  refine ⟨∏ i ∈ range D.ϱ.succ, C i / scale i, ?_⟩
  intro ϑ y hy
  have a {k} : IsAdmissibleComb
      (fun x ↦ (1 : ℂ) • ((D.spaceY k).hom (D.spaceY (k + 1))).finHeisOp x (vacElem _))
      (translations (D.Y (k + 1) × D.Y k) ϑ.levelNorm (star (D.piGBar : 𝔸f D.E))).carrier
      ϑ.levelNorm (absNorm (span {D.piGBar}) ^ Fintype.card (D.Y (k + 1) × D.Y k))
      (ϑ.Q = ∅) 1 (translatedUpsilon ϑ y k).val := by
    refine .smul ?_ ?_ (fun _ σ ↦ norm_pairChar_chain_le_one D ϑ y k σ)
    · refine .bind (.map (isAdmissibleComb_name (g := D.piGBar) (B := 1) _ _ (by
        erw [Nat.cast_prod, ← prod_coe_sort]
        exact mul_mem_mul (span_piGBar D ▸ by simp) (prod_mem_prod fun _ _ ↦ absNorm_mem _)) (by
        simp [ite_mem]) (by erw [Pi.single_comp_equiv (.curry ..)]; simp [apply_ite])
        (projOn_vacElem _)) _) 1 1 (fun x hx ↦ by
        as_aux_lemma =>
          erw [G.onHom_fin]; generalize e : Prod.snd _ = g
          have I : g ∈ localLevel _ {w | ↑ϑ.levelNorm ∉ w.asIdeal} := by simp_all [localLevel, ← e]
          exact isAdmissibleComb_weil_vacElem _ (mul_one _) (fun y hy ↦
            mulVec_eq_sum _ g.val.val ▸ (weightedTranslations ..).sum_mem fun j _ i w h
            ↦ by erw [mul_left_comm, map_mul]; exact mul_le_one ((I w h).isIntMatrix ..) (add_mem
            hx (fun j w _ ↦ mem_Ô.1 (mul_mem (star_mem_Ô (coe_mem_Ô _)) (hy j)) w) j w h))
            (fun _ _ hl ↦ by simp [← Complex.mul_conj', ← finMultiplier_inv,
            Parameters.norm_finMultiplier_eq_one, localLevel_le_integralAbove_of_coprime hl I]) (by
            simp +contextual [finMultiplier_eq_one_of_mem, mem_Kf_iff, I _, one_notMem]))
        (mul_one _).dvd
    · intro l _ hl
      simp [D.hasWeight_liftChar.hasWeight_rankTwist.norm_padic_det,
        localLevel_le_integralAbove_of_coprime hl (hy _)]
  refine .bind (.pure (D.cutBound ^ 4) 1 _ fun i hi ↦ (((a.map_bilinear arrowProduct.toLinearMap₁₂
    a).of_eq_isOfFinOrder_smul fun y hy ↦ ?_).map (D.pairEvalY i)).bind _ _ (hC i (by omega) _ _
    ϑ.coprime.coprime_mul_left) ?_) 1 1 (fun t h ↦ (congrArg _ (pure_smul _ _ _ fun i _ ↦ ?_)).mpr
    (.single t h)) (by rw [m_eq_two_mul_varrho_add_two]; ring_nf; rfl)
  · exact ⟨_, invMonoidHom.isOfFinOrder (isOfFinOrder_ψf _).pow, fun r ↦
      r.1.elim (fun i ↦ -Weil.normNegOne.val.val * star (y.1 (r.2, i))) (y.2 ⟨·, r.2⟩),
      Prod.rec (Sum.rec (fun i l ↦ star_star (_ : 𝔸f D.E) ▸
        star_mem_weightedTranslations (neg_mem Weil.normNegOne.val.property) hy.1 id (l, i))
        fun _ _ ↦ hy.2 _), by simp [eq_inv_smul_iff₀, ← arrowProduct_vacElem,
      finHeisOp_arrowProduct, mul_left_comm Weil.normNegOne.val.val, ← mul_assoc]; rfl⟩
  · simp only [↓absNorm_piGBar, Fintype.card_prod, BlockIndex.card, Fintype.card_sum,
      Fintype.card_fin, Shape.MiddleIndex, ↓card_X, n, zero_mul, add_zero, Fintype.card_unique,
      ← pow_mul, ← pow_add, Nat.card_fun, ↓card_Ohat_quot_span D.piGBar_ne_zero,
      Nat.card_eq_fintype_card, m_eq_two_mul_varrho_add_two]
    gcongr; grw [Nat.le_of_lt_succ hi]; lia
  simp only [pairTranslates,
      (show translateDatum t · = _ from (heisFinPart ..).map_smul _ ⟨_, vacElem_mem_finitePart⟩),
      Fintype.card_prod,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_unique, tmul_smul, ← smul_tmul',
      smul_smul, map_smul]
  congr! 1
  · change C i = C i / scale i * _
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff (by simp [scale])).2
    rfl

lemma projOnFinPart_pairTranslates (ϑ : D.TameChar) {t} (ht : t ∈ D.admissibleTranslations
  ϑ.levelNorm) i : TensorProduct.map (projOnFinPart _ D.piPlaces) (projOnFinPart _ D.piPlaces)
  (D.pairTranslates (D.translateDatum t) i) = D.translateDatum t _ ⊗ₜ D.translateDatum t _ := by
  have {j y} : projOnFinPart _ D.piPlaces (heisFinPart _ y (D.translateDatum t j)) =
    boxIndicator .. • heisFinPart _ y _ := Subtype.ext (projOn_finHeisOp _
    (by exact D.projOn_translateDatum (D.mem_integralAfter ht fun w ↦ by grind
    [not_isChosen_of_N_mem, D.isSplitLevel_piPlaces.natCast_mem_iff, star_star,
    w.isPrime.notMem_of_isCoprime_of_mem ϑ.coprime.coprime_mul_left.cast])) y)
  simp only [pairTranslates, translateSum, LinearMap.coe_sum, Finset.sum_apply,
    map_tmul, map_sum, boxIndicator_apply, ite_smul, one_smul, zero_smul, ite_tmul, this]
  rw [Fintype.sum_eq_single 0 fun y hy ↦ ite_eq_right fun e ↦
    hy (funext fun i ↦ (D.isSplitLevel_piPlaces.reduction_eq_iff.2 (by
    cases i <;> simp_all [mem_integralBox, idem_mul_mem_Ô, or_imp])).symm.trans (map_zero _))]
  simp [← Pi.zero_def, residueOverN, heisFinPart, LinearMap.restrict_apply, finHeisOp,
    stdLattice.semichar]

/-- For t admissible for q, `Data.reducedVacuum` t is an admissible combination of pure tensors of
translated vacua (translations admissible for qN, denominator 1, under p size ≤ N^(f·n_m·(ϱ+1))). -/
lemma isAdmissibleComb_reducedVacuum {q p} ⦃t⦄ (ht : t ∈ D.admissibleTranslations q) :
  IsAdmissibleComb (fun x ↦ pure (fun _ ↦ D.translateDatum x _ ⊗ₜ D.translateDatum x _) _)
  (D.admissibleTranslations (q * D.N)) q (1 ^ D.ϱ.succ) p (|↑(D.N ^ (D.f * D.n D.m))| ^ D.ϱ.succ)
  (D.reducedVacuum t) := by
  apply IsAdmissibleComb.pure (α := (D.X ·.succ × _ → _)) (v := fun i x ↦
    heisFinPart _ x.1 _ ⊗ₜ heisFinPart _ x.2 _)
  simp_intro .. [pairTranslates, translateSum]
  refine .of_eq_isOfFinOrder_smul (congr(∑ _, $(one_smul ..)).subst (.of_sum (by simp) (by
    simp_intro .. [↓card_X, ← pow_mul, card_piPlaces]; gcongr; exacts [D.le_of_hasLogBound,
      D.n_mono (by grind)]))) fun y _ ↦ ⟨_, (isOfFinOrder_ψf _).mul (isOfFinOrder_ψf _), (_, _), ?_,
    .trans (by apply congrArg₂ <;> ext1 <;> apply finHeisOp_finHeisOp) (smul_tmul_smul ..)⟩
  constructor <;> intro i w <;> simp_intro e [w.isPrime.mul_mem_iff_mem_or_mem,
    D.isSplitLevel_piPlaces.natCast_mem_iff] <;> simpa [e, apply_ite, ite_apply] using ht _ i w e.1

attribute [local simp] Finsupp.sum liftInPairs_pure

/-- For a twist ϑ, q = ∏_Q Nv, let w be an admissible combination of the `Data.reducedVacuum` t, t
in `Data.admissibleTranslations` q (denominator 1, size ≤ `Data.cutBound`^{3m} if Q = ∅), fixed by ∏
K_j with last component 1. Then for some good datum Ψ the chain of paired lifts with datum w equals
∑_t Ψ(t)·(chain with data `Data.translateDatum` t) on all smooth forms on X₀. -/
lemma exists_isGoodDatum_of_invariant {w} (hw :
  IsAdmissibleComb D.reducedVacuum (D.admissibleTranslations ϑ.levelNorm) ϑ.levelNorm 1 (ϑ.Q = ∅)
  (↑(D.cutBound ^ (2 * D.m)) * D.cutBound ^ (2 * D.ϱ + 2)) w) (hi : ∀ b : ∀ k, D.columnLevel k,
  b (2 * D.ϱ + 2) = 1 → TensorChain.map (twoKernelAction (D.liftKernel ϑ) (b ·)) _ w = w) : ∃ Ψ,
  IsGoodDatum ϑ Ψ ∧ ∀ φ, TensorChain.lift (TensorChain.liftInPairs (D.liftKernel ϑ · |>.lift)) φ _
  w = chainComb ϑ Ψ D.translateDatum _ φ := let T := TensorChain.lift (TensorChain.liftInPairs (M :=
    (TensorChain _ ·)) fun _ ↦ TensorProduct.mk ..) _ _
  hw.bind _ _ D.isAdmissibleComb_reducedVacuum
    (hB := by simpa using fun _ ↦ Real.le_exp_of_log_le D.le_of_hasLogBound).imp fun Ψ s ↦
  ⟨⟨s.1, @id (_ = 2 * (_ + 1)) D.m_eq_two_mul_varrho_add_two ▸ fun b h β ↦ by simpa [s,
    twoKernelAction, ← ((lift_pure ..).trans (liftInPairs_pure ..) : T _ = TensorChain.pure ..)]
    using (congr(β (T $(hi b (h _ .refl))))), fun φ ↦ by
  simpa [s] using! congrArg (TensorChain.lift (TensorChain.liftInPairs (D.liftKernel ϑ · |>.lift)) φ
    _) (hw.elim fun r e ↦ by simp +contextual [e, reducedVacuum, D.projOnFinPart_pairTranslates ϑ,
    e.1.support_subset, ← pairTranslates.eq_1] : w = TensorChain.map (fun i ↦ translateSum .. ∘ₗ
    TensorProduct.map (projOnFinPart ..) (projOnFinPart ..)) _ w)⟩, by simp [s, chain]⟩

end Data

end GRH
