/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.RealPlace.BandLimits
public import LeanPool.GeneralizedRiemannHypothesis.New.RealPlace.BesselCut
public import LeanPool.GeneralizedRiemannHypothesis.New.Exchange.SteepParameters
public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.ColumnCoords
public import LeanPool.GeneralizedRiemannHypothesis.New.Rows.LineCoordinates

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Band limits, energy and open-cell bound for real-place Bessel integrals. At a real place,
integrals of a Bessel function on an indefinite unitary group against its translates have bounded
energy, Fourier transforms decaying beyond a band and a mean-square bound on the open cell, and they
replace Petersson's J-Bessel kernel in showing that few translates almost span the rows. Rank one is
classical and Bessel kernels are studied for GL(n) and GSp(4). Related work: Petersson, Über die
Entwicklungskoeffizienten der automorphen Formen, 1932; NIST DLMF §10.22; Baruch, Bessel
distributions on the open cell, 2001–2004; Comtat et al., Effective Kuznetsov trace formula for
GSp(4), 2025.

This file: A polynomial identity that splits a product of determinants (used in
New.Rows.Separation). Existence of a Bessel
system with tail, Schur and band bounds for the data. Builds the filling record from the global
data, with chosen Bessel systems. -/

@[expose] public section

namespace GRH

open Matrix MvPolynomial Finset Filling MatrixOrder MeasureTheory Norms.L2Operator NumberField

/-- The product L of the determinants det(η; x), η from `Data.detRows`, equals ∑_l P_l·Q_l, with
P_l the polynomial `letterPoly` of the l-th basis vector in the positive letters of W_j and Q_l
from `Data.linePolyCoords`; columns of W_j are renamed by f, those of L⁺ by g. -/
lemma Data.stdClassSum_carrierXi_eq_lineMultiplier {P} {D : Data P} j i {n} (f g : _ → n) :
  renameRowsCols id (f ∘ D.basisVec ∘ (↑) ⊕ᵥ g) (stackedDetProd (posEquiv j) (detRows j i)) = ∑ l,
  renameRowsCols id f (letterPoly (D.signsW j) (untwistedAuxPair j).ord 1 _ (Pi.single l 1)) *
  renameRowsCols id g ((linePolyCoords j i) l) := by
  rw [(?_ : renameRowsCols .. = (aevalTower (renameRowsCols id g) (renameRowsCols id f <|
    fockLetters _ _ 1 <| .X ·)).comp inFirstCols)]
  · simpa [← toPoly_linePolyCoords, toPoly, letterPoly, entrywise, nablaBasis, tableauPoly, minor,
    smul_eq_C_mul, AlgHom.map_det, Matrix.map,
    Fintype.linearCombination_apply, sum_mul, mul_right_comm _ (rename _ _)] using! sum_comm
  · ext1 ⟨τ, a, s | s⟩
    · simp only [rename_X, Prod.map_apply, id_eq, Sum.elim_inl, Function.comp_apply,
        fockLetters, auxPair, Int.pred_toNat, aeval_X, map_sum, inFirstCols,
        AlgHom.coe_comp, aeval_X, aevalTower_X]
      rw [sum_eq_single] <;> grind [basisVec, D.basisNumber.eq_symm_apply, signsW]
    · simp only [rename_X, Prod.map_apply, id_eq, Sum.elim_inr, fockLetters, auxPair,
      Int.pred_toNat,
        aeval_X, map_sum, inFirstCols, AlgHom.coe_comp,
        Function.comp_apply,
        aeval_X, aevalTower_C]

attribute [local simp] ConjAct.units_smul_def

variable {P} (D : Data P)

lemma Data.card_X₀ : Fintype.card (D.X 0) = D.k := by grind [card_X, n]

/-- An orthonormal frame with the signs of Y₀ (`Data.signsY` 0). -/
noncomputable instance Data.unitarySignFrameY : Frame _ (D.signsY 0 ·) := Nonempty.some <|
  have ⟨_, a, b⟩ := exists_frame_gradedGram D.shape.besselIndexEquiv (.id ℂ) one_pos
    ((D.card_neg_gridSigns false 0 0).trans (by grind)); ⟨@.mk _ _
    ⟨(.mkOfMulEqOne _ _ (b rfl))⁻¹, by convert! a; simp [← ext_iff, gradedGram,
    Shape.besselIndexEquiv, splitGram, middleGram, Fin.rev]; lia⟩ ⟨b rfl, Units.inv_mul _⟩⟩

open scoped ComplexOrder in
private lemma exists_isUnit_eq_star_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosDef) : ∃ B : Matrix n n ℂ, IsUnit B ∧ M = star B * B :=
  CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hM.isStrictlyPositive

/-- For every infinite place v there is a Bessel system on G₁ with the formal degree and the
reproducing property of the parameter ς(v) (doubled: `Data.paramW` v) and the U(X₀)-type with column
numbers `Data.κ` v, in the sense of `Filling.IsBessel`.

Real-place Bessel integrals: band limits, energy and open-cell bound. -/
lemma Data.exists_besselSystem v : ∃ B : BesselSystem _ D.b D.f,
  IsBessel B (D.paramW v) (D.κ v) := by
  let w (_ : Unit) := D.κ v
  obtain ⟨ck : Fintype.card D.shape.κ = _, _, _ : D.k ≤ D.a, b1 : 1 ≤ D.b, u, h⟩ := D.card_X₀,
    @isHermInvolution_J₁ D.shape, D.nat_le_of_hasLogBound, D.le_of_hasLogBound,
    Exists.intro _ (isHCParam_hcParameter D.shape.κ w 0)
  have hL i : |D.paramW v i| ≤ ↑(3 * D.a) :=
    (D.abs_gridParam_le (z := false) v bot_le bot_le i).trans (mod_cast D.nat_le_of_hasLogBound)
  obtain ⟨hg : HCParam.HasLargeGap _ (D.r ^ 7), i, _⟩ := (D.hasGap_signsY_paramW v).mono
    D.le_of_hasLogBound, h.exists_decrPosition_eq () Fintype.card_pos
  have L j : (toHCParam 1 (u ())).lowestKType j = ite (j = i) (D.κ v 1) 0 ∧ |u () j| ≤
    ↑(3 * D.a) := by have := h.eq_hcParameter () j; rw [h.lowestKType_eq, hcParameter,
    diagramWeight_apply, sum_eq_ite 1, Pi.zero_apply] at * <;> grind [κ, (h ()).1, decrPosition]
  obtain ⟨d1, ⟨p, q⟩, ⟨_, ⟨B, rfl⟩, hG⟩, K, ⟨dq⟩, _, _, x, hR, T⟩ := _root_.GRH.formalDegree_pos hg,
    exists_equiv_decrPosition (h ()).1,
    exists_isUnit_eq_star_mul_self (weylGram_posDef (n := D.shape.κ) (κ := w)),
    isIdempotentKernel_psiInFrame (p := D.unitarySignFrameY.toSignFrame) hg,
    Orbital.harish_chandra_degree_and_orbital (hg.mono D.le_of_hasLogBound),
    D.shape.besselGraphMeasure_isMulRightInvariant, D.shape.besselGraphMeasure_finiteOnCompacts,
    ((D.exists_isSteep false).choose_spec v).exists_isTwoFactor_besselPairHom (b :=
    D.b) (.swap (.inr ()) i) (by simpa using (L · |>.1)) D.le_of_hasLogBound
    (by grw [show D.κ .. ≤ D.a by grind [κ]]; use D.le_of_hasLogBound) D.le_of_hasLogBound
  let φ := MulSemiringAction.toAlgEquiv ℂ (type_of% B.val) (ConjAct.toConjAct B)
  -- `rep` is Sym^(κ v 1) in an orthonormal basis for the Gram form
  let rep : U (1 : Matrix D.shape.κ _ ℂ) →* unitaryGroup _ ℂ := .mk' (fun h ↦ ⟨φ (schur w fun _ ↦
    h), by simpa [mem_unitaryGroup_iff', φ, hG, star, ← U.inv_val_eq_conjTranspose,
    conjTranspose_nonsing_inv, mul_assoc]
    using congr(B.valᴴ⁻¹ * $(PolyRep.schur_conjTranspose_weylGram_schur .refl (κ := w) (fun _ ↦
    h.val.val)
             fun _ ↦ h) * B⁻¹)⟩) (by simp [schur_mul_left])
  let : MeasurableMul D.shape.besselGraph :=
    ⟨fun a ↦ (continuous_const_mul a).measurable, fun a ↦ (continuous_mul_const a).measurable⟩
  let : D.shape.besselGraphMeasure.IsMulRightInvariant :=
    D.shape.besselGraphMeasure_isMulRightInvariant
  let : IsFiniteMeasureOnCompacts D.shape.besselGraphMeasure :=
    D.shape.besselGraphMeasure_finiteOnCompacts
  obtain ⟨Y, hS⟩ := exists_isBesselFunction (rep := rep) (by
    simp only [MulSemiringAction.toAlgEquiv_apply, ConjAct.units_smul_def,
      ConjAct.ofConjAct_toConjAct,
    coe_units_inv, MonoidHom.mk'_apply, rep, φ]
    fun_prop) (v :=
    .toLp ..) (fun k ↦ (dotProduct_comm (_ *ᵥ B.val *ᵥ highestVector w u) (star (_ *ᵥ _))).trans (by
    simpa [weylRep, hG, q, rep, φ, ↓star_mulVec, ↓star_highestVector, highestVector,
      dotProduct_mulVec, mul_assoc, dsCoeff_of_mem_maxCompactU (h.hasGap () 0) (k :=
      ⟨k, _⟩) k.property,
      _root_.funext (h.lowestKType_eq _)] using! weylRep_coeff_eq_prod_weightMinors (κ := w) (e :=
      0) (fun _ ↦ p) _)) hg D.le_of_hasLogBound (T.laplace_method (β := D.b ^ 3)
    D.shape.besselGraphMeasure hg (h.hasGap ..)
    D.le_of_hasLogBound hL (L · |>.2) D.le_of_hasLogBound (ck ▸ D.le_of_hasLogBound) (ck ▸
    D.le_of_hasLogBound) (isProperMap_fst_besselPairHom x) (.subtype_mk (by
      simp only [SubmonoidClass.subtype_apply, MonoidHom.coe_snd]
      fun_prop) _) fun s
    _ ↦ (CStarRing.norm_of_mem_unitary (U_one_mem_unitaryGroup s.val.2)).trans_le
    D.le_of_hasLogBound)
  obtain ⟨F, V, fx, t⟩ := (pow_mul D.b .. ▸ hS).exists_cut_isCutPair hg hL D.f hR
    D.le_of_hasLogBound (ck ▸ D.nat_le_of_hasLogBound) D.le_of_hasLogBound D.nat_le_of_hasLogBound
  have s := t.isBesselFunction .full
  have k B := t.lintegral_sq_full_eq ▸ s.hasSchurBound_of_convolve_eq hg hL t.integrable B fx
  use ⟨_, _, _, d1, _, t, fun M H ↦ (scalar_of_commute_schur fun g a ↦ by
    simpa [rep] using! (H (U.of isUnit_one (g ()) (by simp [a]))).map φ.symm).imp (φ.commutes · ▸
    φ.eq_symm_apply.1 ·), (k · ∘ D.le_of_hasLogBound.trans), D.le_of_hasLogBound, _,
    (hasBandLimits_of_isCutBessel ⟨t, rfl, D.le_of_hasLogBound.trans (le_self_pow₀ b1 nofun),
    (Nat.sub_add_cancel (m := _ + 2) (ck.ge.trans' D.nat_le_of_hasLogBound)).symm,
    lt_tsub_iff_right.2 (ck.ge.trans_lt' D.nat_lt_of_hasLogBound),
    ck.ge.trans' D.nat_le_of_hasLogBound, D.nat_le_of_hasLogBound, D.le_of_hasLogBound⟩ d1 ((k _
    le_rfl).elim fun _ j ↦ by simpa [j] using (j.2 []).2.2) ?_).choose_spec⟩, dq, ⟨star B, (star
    B)⁻¹.val, by simp [s.map_H, rep, φ, w, ← mul_assoc, hG ▸ weylGram_mul_schur _, ← star_mul]⟩,
    fun y i ↦ by
      simpa [← integral_comp_frameEquiv (p := D.unitarySignFrameY.toSignFrame),
        K.apply_inv] using!
      (eval_integral_piLp (s.integrable_smul K.integrable.comp_inv y).eval_piLp i).symm.trans
        congr($fx y i)
  rify at hL
  simp only [dq, Shape.bandConst, volU, ck, sphereDensity, add_tsub_cancel_right, one_pow, mul_one,
    prod_div_distrib, ↓card_rowIndex]; rw [weylDimensionPoly,
    card_rowIndex]; field_simp
  grw [le_abs_self (∏ _, _), abs_prod, (abs_prod ..).le, (abs_div ..).le, abs_sub, hL, hL, abs_two,
    (D.le_of_hasLogBound : _ / 2 ≤ D.b ^ 3), filter_subset, ← Nat.factorial_le bot_le,
    (D.nat_le_of_hasLogBound : _ * _ ≤ D.r ^ 2), k_le_r]
  · simp only [prod_const, card_univ, ↓card_rowIndex, prod_mul_distrib, card_range, Nat.bot_eq_zero,
      Nat.factorial_zero, Nat.cast_one, fieldLe]
    grw [(D.le_of_hasLogBound : .pi ≤ D.b)]
    ring_nf
    repeat bound [Real.two_le_pi]
  all_goals repeat bound [Real.two_le_pi]

variable {P : _} (D : Data P)

instance Data.instLbHPowRealNatOfNatϱHMulLb : D.HasLogLower (ofNat(2) ^ D.ϱ) (10 * D.logB) := ⟨by
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.ofNat_pos, pow_pos,
    ← Real.le_log_iff_exp_le, Real.log_pow]
  grw [← Real.log_two_gt_d9]
  norm_num
  use D.le_of_hasLogBound⟩

private lemma chosen_dvd_iff (r : Ô D.E) : ↑(D.g 0 * D.g 1) ∣ r ↔
    ∀ p : Σ i, D.ChosenPlace i, reduceAt p.2 r = 0 ∧ reduceAt p.2.val (star r) = 0 := by
  rw [Sigma.forall]
  have primeDivisor (i : Fin 2) : ↑(D.g i) ∣ r ↔
      ∀ p : D.ChosenPlace i, reduceAt p r = 0 ∧ reduceAt (p : FinPlace D.E) (star r) = 0 := by
    rw [← map_natCast (algebraMap (𝓞 D.E) (Ô D.E))]
    rw [dvd_iff_reduceAt_eq_zero (a := (D.g i : 𝓞 D.E))
      (Parameters.intValuation_p · (Parameters.not_dvd_N₁_mul_d_of_modEq_one (D.g_modEq_one i)))]
    have starAbove (w : FinPlace D.E) (hw : ↑(D.g i) ∈ w.asIdeal) : ↑(D.g i) ∈
        (star w).asIdeal := by
      simpa using hw
    constructor
    · intro h p
      exact ⟨h p.val p.property.2, by simpa using h (star p.val) (starAbove p.val p.property.2)⟩
    · intro h w hw
      by_cases chosen : D.IsChosen w
      · exact (h ⟨w, chosen, hw⟩).1
      · have hz := (h ⟨star w, (D.isChosen_star_iff hw).2 chosen, starAbove w hw⟩).2
        apply reduceAt_eq_zero.2
        exact (star_star w) ▸ (by simpa using hz : Valued.v (r.val (star (star w))) < 1)
  have coprime : (D.g 0).Coprime (D.g 1) := by
    rw [Nat.coprime_primes (D.g_prime _) (D.g_prime _)]
    exact D.g_injective.ne (by omega)
  rw [Fin.forall_fin_two, ← primeDivisor, ← primeDivisor, Nat.cast_mul]
  exact ⟨fun h ↦ ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
    fun h ↦ coprime.cast.mul_dvd h.1 h.2⟩

/-- The filling data `Filling` attached to the admissible data D: its level N with πBar, primes
g₀, g₁ with chosen places, ϖ, and Bessel systems chosen from `Data.exists_besselSystem`. -/
noncomputable def Data.filling : Filling D.E D.shape := by
  refine {
    N := D.N
    levelPrime := D.g
    piBar := D.piIdele
    ϖ := P.ϖ D.s
    b := D.b
    chosenPlaces := fun i ↦ {w : FinPlace D.E | D.piGBar ∈ w.asIdeal ∧ (D.g i : 𝓞 D.E) ∈ w.asIdeal}
    fintypeChosen := fun i ↦ inferInstanceAs (Fintype (D.ChosenPlace i))
    columnLevel := D.columnLevel 0
    aut_columnLevel := D.classAut_columnLevel_eq_bot
    besselSys := fun v ↦ (D.exists_besselSystem v).choose
    piBar_mul_star := (by exact_mod_cast D.piIdele_spec.1.symm)
    N_prime := D.N_prime
    N_split := by grind [D.piIdele_spec.2, D.isSplitLevel_piPlaces.q_eq]
    piBar_mem := coe_mem_Ô _
    levelPrime_prime := fun i ↦ ⟨D.g_prime i, (show D.g i < D.N from D.nat_lt_of_hasLogBound).ne⟩
    le_levelPrime := fun i ↦ (D.g_mem i).1
    levelPrime_le := fun i ↦ (D.g_mem i).2
    chosenPlaces_q := fun _ _ hw ↦ D.q_eq_g hw.2
    chosenPlaces_injective := by
      change Function.Injective D.chosen
      exact D.isConjApart_chosen.injective
    star_notMem_chosenPlaces := fun h h' ↦ IsChosen.not_star h.1 h'.1
    g_dvd_iff := by exact chosen_dvd_iff D
    card_chosenPlaces := fun i ↦ by
      change Fintype.card (D.ChosenPlace i) = D.f
      exact D.card_chosenPlace i
    star_ϖ := P.star_ϖ
    span_ϖ := P.different_eq_span_varpi ..
    ϱ_le := ?_
    pow_six_le := ?_
    degree_le := ?_
    pow_le_k := ?_
    ϱ_le_k := ?_
    k_le_f := ?_
    size_le := ?_
    f_le_b := ?_
    k_le_b := ?_
    rd_le_b := ?_
    succ_le_b := ?_
    thousand_le_b := ?_
    one_le_b := ?_
    g_le_b_pow := ?_
    le_g := ?_
    le_N := ?_
    pow_chain := ?_ } <;> and_intros <;>
    (try rify [Shape.k, card_X₀, finrank_eq_two_mul_card_infinitePlace, inv_pow, pow_mul']) <;>
    exact D.le_of_hasLogBound

/-- The level group `Data.columnLevel` on X₀ is the preimage of the principal congruence subgroup
K(g) under the embedding of the finite adelic points of U(X₀) in those of U(Y₀). -/
lemma Data.columnLevel_zero_eq_comap : D.columnLevel 0 =
  D.filling.principalLevel.comap D.filling.inclHFin := by
  ext; simp only [columnLevel, levelOf, MonoidHom.comap_bot, Subgroup.mem_inf, Subgroup.mem_map,
    MonoidHom.mem_ker,
    _root_.funext_iff, Pi.one_apply, Sigma.forall, Fin.forall_fin_two, Fin.isValue,
      Subgroup.subtype_apply,
    Subtype.exists, exists_and_right, exists_eq_right, Filling.principalLevel, Subgroup.mem_comap,
    D.filling.reduction_inclHFin_eq_one_iff, D.filling.inclHFin_mem_latStabilizer]
  use by tauto, fun ⟨c, b⟩ ↦ ⟨⟨c.1, b⟩, c⟩

end GRH
