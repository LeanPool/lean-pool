/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Exchange.ExchangeDifference
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.MixedModel.EquivariantCoefficients

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Exchange theorem for theta integrals of complementary rank (see
New.Exchange.ExchangeTheorem).

This file: If coefficients at unimodular indices vanish, all standard ramified data are killed. -/

@[expose] public section

namespace GRH

open G Gf MatMul Matrix RingHom SemilocalField WeilData Space.Splitting

attribute [local simp] conjTranspose_nonsing_inv isUnit_iff_isUnit_det Matrix.map_neg map_smul'
  Units.smul_def add_mul mul_add mul_assoc mul_sub smul_smul star_idem star_invDifferentIdele_inv

open scoped Pointwise in
private lemma star_idem_adele_support {E : Type} [Field E] [CMType E] (S : Set (FinPlace E)) :
    star (idemAdele S : 𝔸 E) = idemAdele (star S) := by
  simp only [idemAdele, Prod.star_def, star_zero, star_idem, Set.star_preimage]

open scoped Pointwise in
private lemma idem_adele_star_star {E : Type} [Field E] [CMType E] (S : Set (FinPlace E)) :
    (idemAdele (star (star S)) : 𝔸 E) = idemAdele S := by
  rw [star_star]

private lemma trace_upper_block_mul {R U B : Type} [CommRing R] [Fintype U] [Fintype B]
    (P : Matrix (U ⊕ B) (U ⊕ B) R) (Z : Matrix U B R)
    (lowerLeft : ∀ i j, P (.inr i) (.inl j) = 0) :
    (P * fromBlocks 0 Z 0 0).trace = 0 := by
  rw [Matrix.trace]
  apply Finset.sum_eq_zero
  rintro (i | i) _
  · simp [Matrix.diag, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [Matrix.diag, Matrix.mul_apply, Fintype.sum_sum_type, lowerLeft]

private lemma integral_adelic_patch {E b : Type} [Field E] [CMType E]
    {μ : NumberField.InfinitePlace E → ℤ} (character : SplitTameChar E μ) {M N : Matrix b b (𝔸 E)}
    (hN : Nᴴ = N) (a : IsIntMatrix (closureIntegers (Set.conjClosure character.S)ᶜ) M)
    (c : IsIntMatrix O (N.map (componentsAt character))) :
    let e : 𝔸 E := idemAdele (Set.conjClosure character.S)ᶜ.conjClosure
    IsIntMatrix (Ô E) ((e • M + (1 - e) • N).map Prod.snd) :=
  fun i j ↦ add_mem (a i j) (by
    simpa [← idem_compl, idem_mul_mem_Ô] using (fun v h _ ↦ by
      rcases h with hv | hs
      · exact c i j ⟨v, hv⟩ ⟨⟩
      · exact hN ▸ (v_star_apply ..).trans_le (c j i ⟨_, hs⟩ ⟨⟩)))

private lemma conjTranspose_eq_neg_of_trace_character {E b : Type}
    [Field E] [CMType E] [Fintype b] {T : Matrix b b E}
    (test : ∀ X : Matrix b b (𝔸 E), (stdAddChar E (T.map toAdele * (Xᴴ + X)).trace : ℂ) = 1) :
    Tᴴ = -T :=
  eq_neg_of_add_eq_zero_left (isDualFamily_ratMatrices.eq_zero_of_forall_eq_one (Tᴴ + T) fun X ↦ by
    simpa [↓isDualFamily_ratMatrices.add_left, ↓isDualFamily_ratMatrices.add_right,
      ← stdAddChar_half (trace _), ← trace_conjTranspose, add_comm,
      X.trace_mul_comm, Xᴴ.trace_mul_comm] using test X)

/-- Assume `IsEquivariantLift` for M, 𝒟, nested adapted splittings, the standard Ψ of the frame in
M, and that jT-coefficients of 𝒟Ψ vanish on the parabolic for T = J_{V′} at unimodular
lattices and for invertible T off the real class of V′. Then 𝒟 kills every standard datum of
an integral z. -/
lemma IsEquivariantLift.apply_stdColDatum_eq_zero {E} [Field E] [CMType E] [H : WeilData E] {n a b
  m} [Fintype n] [Fintype a] [Fintype b] [Fintype m] {s t r μ} {𝔠 : SplitTameChar E μ} {ρ} {X :
  Space E m r} {W₁ : Space E n s} {W : Space E a t} {M 𝒟} (h : IsEquivariantLift 𝔠 X ρ M 𝒟) (D :
  X.Splitting W₁ b) (D₁ : W₁.Splitting W Unit) [IsBaseAdapted D] [IsBaseAdapted D₁] {t'} (V' : Space
  E b t') (h₀ : ∀ T c z q g, (∃ Y, ∃ k ∈ intGL b (Ô E), scaleIdele E • V'.x * Y = q ∧ Y.map (.snd
  ..) * k ∈ U 1 ∧ V'.J = T) ∨ IsUnit T ∧ ¬RepresentedBy t' (T.map toAdele) → D.centreCoeff (H.j • T)
  (𝒟 (stdColDatum 𝔠.χ (adaptedFrame 𝔠.readsAt D).L')) (D.radicalElt c z * D.levi (q, g)) = 0) (hΨ :
  stdColDatum 𝔠.χ (adaptedFrame 𝔠.readsAt D).L' ∈ M) (σ : b ⊕ b ⊕ n ≃ m) {z} (i : IsIntMatrix O z) :
  𝒟 (stdColDatum 𝔠.χ z) = 0 := ((adaptedFrame 𝔠.readsAt D.symm).partner_mem_of_unimodular_vanishing
  h.comp_mul_mem_ker (fun _ ↦ (h.le_schwartzBruhat ·.1)) (stdColDatum_mem_schwartzBruhat _ i).1
  (isPartner_stdRowDatum_stdColDatum σ i) 𝔠.readsAt.hasIntegralConductor_psi
  (by simpa using! ((h.exists_linear_centreCoeff D 0 1).choose_spec _ hΨ).2 · |>.1) fun Ψ w c ↦
  have k := h.isAutFunction w; ⟨w, funext ((X.weak_approximation 𝔠.S.finite_toSet).eq (fun ⟨γ, g,
    hg⟩ ↦ .trans (by simp [k.2]) (IsDualFamily.eq_zero_of_coeff (D.isContPeriodic_radicalCentre k
    (1, g)) (fun T p ↦ (h.exists_linear_centreCoeff ..).elim fun _ L ↦ (L _ w).1.symm.trans
    (c _ _ (by simpa [-map_smul', atPlaces_of_mem_trivialOn hg, fun x ↦ (id rfl : (mat x).map
    (componentsAt 𝔠) = (atPlaces _ _).val)] using! (L _ hΨ).2 · |>.2) fun P ↦ (L _ hΨ).1.trans (by
have hT := conjTranspose_eq_neg_of_trace_character fun X ↦
  p (Xᴴ + X) 1 (by
    intro
    simp only [one_mul]
    congr! 2
    exact ext_mat (by simp [add_sub_add_comm]))
obtain ⟨a, d, A, _, e', -⟩ := h.isAutFunction hΨ, (by simpa [← mapMatrix_apply,
  ← map_det, ·] using (isPrimitiveMatrix_iff_isIntegralUnit_det.1 P).2 : T.det ≠ 0),
  exists_isBaseAdapted_stage (D.comp D₁) (.sumComm ..)
refine freitag (supportedOn_compl.substr (h.law_off _ hΨ)) a A _
  congr(toCols₂ $(congr(_ * ($e').map _).symm.trans (comp_kAdelic ..))) d
  (.star 𝔠.nonempty) (fun A e g w border ν shear correction p q ↦
  (h.exists_linear_centreCoeff ..).elim fun _ l ↦ have k : (adaptedFrame 𝔠.readsAt D).L' =
    ((removePlanes b W).lCoord * A.iCoord * (ν * g).mat).map (componentsAt 𝔠) := ?_; .trans (l _
    hΨ).1.symm ((h.centreCoeff_shear _ _ hΨ (ν := ν) (B := correction)
      (by
        change ν.mat = 1 + ((idemAdele (𝔠.S : Set (FinPlace E))) • (A.kAdelic * shear) -
          star (idemAdele (𝔠.S : Set (FinPlace E))) • correction)
        rw [star_idem_adele_support]
        rw [star_idem_adele_support, idem_adele_star_star] at q
        exact q) p _).elim fun a c
  ↦ shear_invariant (adaptedFrame _ D).blocks_spec.1 ?_ h.le_schwartzBruhat (fun Ψ a z ↦ ?_) hΨ a ▸
    (l _ a).1 ▸ c.trans (by simp))) (fun x γ
  v ⟨y, _, y', _⟩ ↦ ?_) (by clear * -; aesop (add simp idem_apply)) (supportedOn_compl.ge hg)
· funext i j ⟨u, h⟩
  simpa [lCoord.eq_1 D, componentsAt, adaptedFrame, 𝔠.star_notMem, *, ↓mat_preserves_stdForm] using
    congr((($wᴴ * stdForm E r * g.mat) i j).2 u)
· simp [*, ← Matrix.map_mul, ← mat_mul, ← (mat _).mul_assoc]
· have block : ((fromCols 0 z).fromRows 0 : Matrix (Unit ⊕ b) (Unit ⊕ b) _) =
      fromBlocks 0 z 0 0 := by
    ext (_ | _) (_ | _) <;> rfl
  have traceZero :
      ((((invDifferentIdele E)⁻¹.val • (border.fromRows (fromCols 0 T)).map toAdele).map
        (componentsAt 𝔠)) * fromBlocks 0 z 0 0).trace = 0 :=
    trace_upper_block_mul _ _ (by
      intro i j
      simp only [Matrix.map_apply, Matrix.smul_apply, fromRows_apply_inr, fromCols_apply_inl,
        Matrix.zero_apply, map_zero, smul_zero])
  have transferred := ((l _ a).2 ((fromCols 0 z).fromRows 0)).2
  rw [block, traceZero, AddChar.map_zero_eq_one, one_smul] at transferred
  simpa only [k, comp_kAdelic, comp_lCoord, fromRows_mul, fromRows_map, fromCols_map, mul_fromCols,
    fromCols_mul_fromBlocks, fromCols_mul_fromRows, Matrix.mul_zero, Matrix.zero_mul,
    zero_add, add_zero, ← Matrix.mul_assoc] using transferred
· let τ := (invDifferentIdele E)⁻¹ • (GeneralLinearGroup.mkOfDetNeZero T d).map toAdele
  obtain ⟨hτ, l, z, q, g, rfl, o⟩ :=
    (by simp [*, τ] : τ.valᴴ = τ), D.exists_eq_radicalElt_mul_levi v
  have ⟨k, K, e⟩ := exists_orthonormal_Ô ⟨by simp [← conjTranspose_map _ Prod.snd_star,
    siegelBracket, *], isPrimitiveMatrix_iff.1 ⟨integral_adelic_patch 𝔠 hτ y P.1, _,
    integral_adelic_patch 𝔠 ?_ y'
      ((isPrimitiveMatrix_iff_mem_intGL (τ.map _)).1 P).isIntMatrix_inv, ?_⟩⟩
  · rw [show _ + _ = siegelBracket T q.val by simp [o, siegelBracket, τ, mul_comm],
      siegelBracket] at e
    obtain ⟨⟨β, rfl⟩, q, rfl⟩ := MulAction.surjective₀ H.j_ne_zero T,
      MulAction.surjective (scaleIdele E) q
    have scale : scaleIdele E * (toAdele H.j * star (scaleIdele E).val) = invDifferentIdele E :=
      by simp [invDifferentIdele, mul_left_comm]
    simp only [det_smul_of_tower, smul_eq_mul, mul_eq_zero, pow_eq_zero_iff', j_ne_zero, ne_eq,
      false_and, false_or, imp_false, Units.val_smul, Units.smul_def, conjTranspose_smul, map_mul,
      implies_true, map_smul', Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, mul_assoc,
      scale, Units.inv_mul, one_smul] at d e ⊢
    by_cases R : RepresentedBy t' (β.map toAdele)
    · obtain ⟨c, w, rfl : _ = β, f, -⟩ := V'.exists_eq_move
        ⟨β, _, gram_mkAdelicGL (b := q.map (.snd ..) * k)
          (fun v ↦ gram_inv_of_gram_eq (x := (isUnit_of_mul_isUnit_right ((R v).choose_spec.substr
        (.map (mapMatrix _) (by simpa)))).unit) (R v).choose_spec) (by simpa [← coe_snd] using! e)⟩
      rw [← smul_mul, ← mul_smul_comm, ← centreCoeff_rat_mul _ a _ (levi_mem_Γ _ _ (one_mem _)) _
        (levi_mul_kAdelic ..), ← mul_assoc, levi_conj_radicalElt, mul_assoc, ← map_mul, h₀]
      refine .inl ⟨V'.x⁻¹ * (c.map toAdele * q), _, K, Units.ext (by simp), ?_, rfl⟩
      convert w.2.property; simpa using! congr($(inv_mul_eq_of_eq_mul f).map _)
    · simp [*]
  all_goals simp [← coe_snd, ← Matrix.map_mul, sub_mul, *]))) 0)) k.1)⟩).2

end GRH
