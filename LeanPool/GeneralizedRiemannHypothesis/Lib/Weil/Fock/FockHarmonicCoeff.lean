/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import LeanPool.GeneralizedRiemannHypothesis.Lib.GLn.SchurModule.Nabla
public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.CuspKernel.CircleMean
public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Theta.OscillatorDefs
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.Fock.MixedFockModel

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q) (known
result; see Lib.Weil.Fock.OscillatorPair).

This file: Functional bounded by its small-shift differences decays as any power of the shift. Fock
inner product equals Fischer product; polynomials dense; intertwining relations for coefficients.
Matrix coefficients of the oscillator representation between harmonic polynomials. -/

@[expose] public section

namespace GRH

open Complex ComplexConjugate Finset Matrix MvPolynomial Sgn Heisenberg.IsVacuum

variable {ι} [Fintype ι] {ε : ι → _} (u : USign ε) (P Q : MvPolynomial ι ℂ) {κ : Sort*}

/-- For each N some C gives ‖ℓ v‖ₑ ≤ C‖ℓ‖tᴺ·weightedNorm N v for all v in 𝓕, t ≥ 0 and bounded
functionals ℓ such that, if t < 1, |ℓw| ≤ sup over ‖y‖ ≤ t of |ℓw − ℓ(ϱ(y)w)| for every w. -/
lemma exists_enorm_le_mul_weightedNorm_of_sub N : ∃ C : NNReal, ∀ t (ℓ : @fockSpace ι _ ε →L[ℂ] ℂ)
  {v}, 0 ≤ t → (t < 1 → ∀ v B, (∀ y, ‖y‖ ≤ t → ‖ℓ v - ℓ (realHeisOp y v)‖ ≤ B) → ‖ℓ v‖ ≤
  B) → ‖ℓ v‖ₑ ≤ .ofReal (C * ‖ℓ‖ * t ^ N) * weightedNorm N v := by
  let u | (y, w) => (vacVector : fockSpace ε) + -(realHeis ε).β w 1 ^ 2 • realHeisOp y vacVector
  have ⟨n, _, H⟩ := Metric.nhds_basis_closedBall_inv_nat_pos.mem_iff.1 ((by fun_prop : ContinuousAt
    (fun p ↦ ENNReal.ofNNReal (‖u p‖₊ * ((1 + (1 + ‖p.1‖₊) ^ (2 * N)) * (weightedNorm (2 * N)
    (vacVector : fockSpace ε)).toNNReal))) 0).eventually_lt_const (u := 2⁻¹ ^ 2) (by simp [u, sq]))
  refine ⟨‖(vacVector : fockSpace ε)‖₊ * n ^ N, fun t ℓ _ _ hL ↦ norm_le_weightedNorm N
    (le_of_halving (by grw [ℓ.le_opNorm, Heisenberg.Rep.norm_map _ ·]; bound) (by bound) fun M hM h
    z ↦ (lt_or_ge t (n * (1 + ‖z‖))⁻¹).imp (fun l ↦ (div_le_iff₀ (by positivity)).2 (hL
    (l.trans_le (by bound)) _ _ fun y hy ↦ ?_)) (by grw [ℓ.le_opNorm, ← ·]; simp [field, mul_pow]))⟩
  convert ENNReal.toReal_mono (by finiteness) (le_mul_of_le_mul_left (norm_le_weightedNorm N h)
    (le_mul_of_le_mul_left (weightedNorm_realHeisOp_le N (u (y, y * Star.star z)) z)
    (lt_of_pow_lt_pow_left' 2
    ((@H (y, y * Star.star z) (by
      simp only [one_div, Metric.mem_closedBall, dist_zero_right, Prod.norm_mk, sup_le_iff]
      grw [norm_mul_le, hy, l]
      simp [field])).trans_le' _)).le))
  focus
    simp only [Heisenberg.Rep.mul, realHeis, dotProduct, Pi.star_apply, RCLike.star_def,
      signMatrix, mulVec_diagonal, map_smul, smul_eq_mul, Pi.one_apply, map_one, one_mul, mul_one,
      sq, ← exp_add, add_halves, neg_smul, Pi.mul_apply, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply, map_add, map_neg, smul_smul, toReal_eNorm, u]
    ac_nf
    ring_nf
  repeat simp only [ENNReal.toReal_mul, hM, ENNReal.toReal_ofReal, ENNReal.toReal_pow, ne_eq,
    ENNReal.one_ne_top, not_false_eq_true, eNorm_ne_top, ENNReal.toReal_add, ENNReal.toReal_one,
    toReal_eNorm, ENNReal.toReal_inv, ENNReal.toReal_ofNat, fieldEq, add_mul, one_mul,
    ENNReal.coe_mul, ← eNorm_eq_nnNorm, ENNReal.coe_add, isRapidDatum_vacVector _,
    ENNReal.coe_toNNReal, ENNReal.coe_pow, ENNReal.coe_one]
  focus
    grw [← weightedNorm_realHeisOp_le, ← weightedNorm_zero]
    focus
      erw [← MeasureTheory.lintegral_add_left]
    focus
      apply sq_lintegral_le
  any_goals fun_prop
  intro
  simp only [sq, Heisenberg.IsVacuum.add_apply, vacElem_apply, Heisenberg.IsVacuum.smul_apply,
    heisOp_apply, neg_mul, pow_zero, one_mul, eNorm_mul, u]
  nth_grw 1 [eNorm_add_le]
  simp [← ofReal_norm]
  ring_nf
  rfl

@[simp] lemma realWeil_vacVector_zero : realWeil u vacVector 0 = (principalMinor u (ε · =
  -1))⁻¹ := by erw [eq_inv_of_mul_eq_one_right (conj_delta_mul_weilRep_vacElem ..), conj_conj]

/-- The matrix coefficient ⟨v_P, ω₀(u)v_Q⟩ on Fock space, conjugate-linear in P, for u in U(ε)
and complex polynomials P, Q with Fock vectors v_P, v_Q (`polyVector`). -/
@[simp] noncomputable abbrev fockMatrixCoeff := realInner P (realWeil u Q)

lemma fockMatrixCoeff_raiseOp_lowerOp j : fockMatrixCoeff u Q (raiseOp ε j P) = ∑ i,
  u.1 i j * ε i * fockMatrixCoeff u (lowerOp ε i Q) P ∧ ε j * fockMatrixCoeff u Q
  (lowerOp ε j P) = ∑ i, conj (u.1 i j) * fockMatrixCoeff u (raiseOp ε i Q) P := by
  have h (c : ℂ) :=
    (((realInner Q ∘L realWeil u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_realHeisOp (Pi.single j c) P)).unique (by
      convert (((modelInner _).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_realHeisOp (-c • col u j) Q)).star
      · simp only [ContinuousLinearMap.coe_restrictScalars', Function.comp_apply,
          ContinuousLinearMap.comp_apply, weilRep_heisOp, unitary_smul_eq_mulVec, mulVec_smul,
          mulVec_single, op_smul_eq_smul, neg_smul, smul_neg, RCLike.star_def, conj_modelInner]
        convert modelInner_heisOp ..; simp)
  simp_all [heisDeriv, conj_modelInner, apply_ite, mul_assoc, ← mul_sum]
  grind [I_sq, h 1, conj_I]

lemma realInner_X_mul i : realInner (polyVector ε (X i * P)) Q =
  realInner (polyVector ε P) (pderiv i Q) :=
  (fockMatrixCoeff_raiseOp_lowerOp (ε := ε) 1 Q P i).elim (by aesop (add simp [raiseOp, lowerOp]))

/-- For polynomials P, Q, the inner product ⟨v_P, v_Q⟩ equals (PBar(∂)Q)(0), where PBar has the
complex conjugate coefficients of P. -/
lemma realInner_polyVector {ι} [Fintype ι] {ε : ι → ℤˣ} (P : MvPolynomial ι ℂ) :
    ∀ Q, realInner P (polyVector ε Q) = fockPairing ℂ (map conj P) Q := by apply P.induction_on <;>
                    simp_all [fockPairing_C, realVac, congr(polyVector _ $C_eq_smul_one),
  ← fockPairing_mul_X, mul_comm _ (X _), realInner_X_mul]

/-- The vectors v_P = P(ζ)·exp(−|x|²/2), P a complex polynomial, are dense in the Fock space 𝓕. -/
lemma denseRange_polyVector : DenseRange (polyVector ε) := let V := (polyVector ε).range.closure
  have := V.2; (V.ker_mkQ.le congr($((hom_ext fun _ ↦
    V.ker_mkQ.ge ((exists_tendsto_weightedNorm fun _ ↦ ENNReal.mul_ne_top (by simp)
    (isRapidDatum_vacVector _) ∘ eq_top_mono (weightedNorm_realHeisOp_le ..)).elim fun _ h ↦
  mem_closure_of_tendsto (by simpa [weightedNorm_zero, eNorm_sub_rev,
    tendsto_iff_eNorm_sub_tendsto_zero] using h 0) (by simp)) : V.mkQL = 0)) ·))


/-- For u in U(diag ε) with positive block a and negative block d, the block diagonal matrix
with blocks a and the entrywise conjugate of d. -/
noncomputable def complexLinearPart :=
  posProj ε * u * posProj ε + posProj (-ε) * u.1.1ᴴᵀ * posProj (-ε)

attribute [local simp] mul_sum sum_mul C_eq_smul_one coeff_homogeneousComponent coeff_pderiv
  complexLinearPart realInner_X_mul linSubst neg_eq_iff_eq_neg raiseOp lowerOp posProj realVac

noncomputable instance : Invertible (complexLinearPart u) :=
  invertibleOfIsUnitDet _ <| have := (realAction ε).7 u u
  by rw [twoBlockTriangular_det₀ _ (ε · = -1), (_ : _ * _ = realMultiplier u * principalMinor u
    (¬ε · = -1)), U.principalMinor_compl] <;> aesop (add simp [toSquareBlockProp, principalMinor,
    realMultiplier, RingHom.map_det, realAction, (u.1.det_ne_zero)], 1% congr)

omit [Fintype ι] in
lemma harmonic_induction [Finite ι] {r : Rel ι ι} (S : Submodule ℂ (MvPolynomial ι ℂ))
    (h1 : 1 ∈ S) (h : ∀ j, ∀ P ∈ S, (∀ i, r i j → pderiv i P = 0) → X j * P ∈ S)
    P (hP : ∀ i j, r i j → pderiv i (pderiv j P) = 0) : P ∈ S := by
  let := Fintype.ofFinite ι
  suffices ∀ n : ℕ, homogeneousComponent n P ∈ S by
    rw [← P.sum_homogeneousComponent]
    exact sum_mem fun n _ ↦ this n
  intro n
  induction n generalizing P with
  | zero => aesop
  | succ n inductionHypothesis =>
    rw_mod_cast [← S.smul_mem_iff (NeZero.natCast_ne n.succ ℂ),
      ← (homogeneousComponent_mem ..).sum_X_mul_pderiv]
    convert sum_mem (fun j _ ↦ h j _ (inductionHypothesis (P.pderiv j)
      (by grind [_root_.GRH.pderiv_comm])) _) <;> simp_all [MvPolynomial.ext_iff]

attribute [local instance] Prop.linearOrder in
/-- Let u in U(ε) be block diagonal for labels d, A = (`complexLinearPart` u)⁻¹. If ∂_iQ = 0 for
all i with d_i = d_j, ε_i ≠ ε_j, then ⟨v_{X_jQ}, ω₀(u)v_P⟩ = ∑_i conj(A_ij) ⟨v_Q,
ω₀(u)v_{∂_iP}⟩. -/
lemma fockMatrixCoeff_X_mul {d : ι → κ} (hd : ∀ i j, d i ≠ d j → u.1 i j = 0) P {Q j}
    (h : ∀ i, d i = d j ∧ ε i ≠ ε j → pderiv i Q = 0) : fockMatrixCoeff u (X j * Q) P = ∑ i,
  (complexLinearPart u)ᴴ⁻¹ j i * fockMatrixCoeff u Q (pderiv i P) := by apply
                          (congrFun (inv_mulVec_eq_vec rfl) j).symm.trans (sum_congr rfl fun i _ ↦
  mul_eq_mul_left_iff.2 ((em' _).imp (fun _ ↦ (fockMatrixCoeff_raiseOp_lowerOp u P Q i).elim
  (by
    cases Int.units_eq_one_or (ε j)
    · simp_all only [ne_eq, Int.units_ne_iff_eq_neg, and_imp, mem_univ, and_self, not_lt,
        le_Prop_eq, forall_const, fockMatrixCoeff, raiseOp, ↓reduceIte, LinearMap.mulLeft_apply,
        lowerOp, Units.val_one, Int.cast_one, Derivation.coeFn_coe, one_mul, mulVec, dotProduct,
        complexLinearPart, posProj, Pi.neg_apply, neg_eq_iff_eq_neg, conjTranspose_apply,
        Matrix.add_apply, mul_diagonal, diagonal_mul, ite_mul, zero_mul, mul_one, transpose_apply,
        RCLike.star_def, units_ne_neg_self, mul_zero, add_zero]
      congr! 1; by_cases d ‹_› = d j <;> aesop
    · simp_all only [ne_eq, Int.units_ne_iff_eq_neg, neg_neg, and_imp, mem_univ, and_self, not_lt,
        le_Prop_eq, forall_const, fockMatrixCoeff, raiseOp, neg_eq_iff_eq_neg, units_ne_neg_self,
        ↓reduceIte, LinearMap.neg_apply, Derivation.coeFn_coe, map_neg, lowerOp, ← sum_neg_distrib,
        Units.val_neg, Units.val_one, Int.reduceNeg, Int.cast_neg, Int.cast_one,
        LinearMap.mulLeft_apply, neg_mul, one_mul, mulVec, dotProduct, complexLinearPart, posProj,
        Pi.neg_apply, conjTranspose_apply, Matrix.add_apply, mul_diagonal, diagonal_mul, ite_mul,
        zero_mul, mul_zero, transpose_apply, RCLike.star_def, mul_one, zero_add]
      congr! 1; by_cases d ‹_› = d j <;> aesop))
  (blockTriangular_inv_of_blockTriangular (b := fun i ↦ d i = d j ∧ ε i = ε j) (by aesop_cat) ·)))

variable {ι : Type} [Fintype ι] {ε : ι → _} (u : USign ε)

/-- Let u in U(ε) be block diagonal for labels d, and ∂_i∂_j kill P, Q whenever d_i = d_j, ε_i ≠
ε_j. Then ⟨v_Q, ω₀(u)v_P⟩ = (det u₋)⁻¹⟨v_Q′, v_P⟩, u₋ the negative block, Q′ = Q under X_j ↦
∑_i A_ij X_i, A = (`complexLinearPart` u)⁻¹.

Known result: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q). -/
lemma fockMatrixCoeff_eq_realInner {κ} {d : ι → κ} (hd : ∀ i j, d i ≠ d j → u.1 i j = 0)
    : let K := {P | ∀ i j, d i = d j ∧ ε i ≠ ε j → pderiv i (pderiv j P) = 0}
  ∀ Q ∈ K, ∀ P ∈ K, fockMatrixCoeff u Q P = (principalMinor u (ε · = -1))⁻¹ * realInner
    (polyVector ε (linSubst (complexLinearPart u)⁻¹ Q)) P := by
  refine harmonic_induction ⟨⟨⟨{Q | _}, ?_⟩, ?_⟩, ?_⟩ (harmonic_induction ⟨⟨⟨{P | _}, ?_⟩, ?_⟩, ?_⟩
    ?_ fun _ _ _ h ↦ star_inj.1 (by simpa [conj_modelInner, -polyVector_one, rep_apply_apply] using
    (modelInner_weilRep (realAction ε) u ..).trans (fockMatrixCoeff_X_mul u⁻¹ (by
    simp [↓U.coe_inv IsHermInvolution.mul_self, signMatrix]; tauto) 1 h))) ?_
  · simp_all only [ne_eq, Int.units_ne_iff_eq_neg, and_imp, Set.mem_ofPred_eq, fockMatrixCoeff,
      linSubst, complexLinearPart, posProj, Pi.neg_apply, neg_eq_iff_eq_neg, aeval_eq_bind₁,
      map_add, _root_.add_apply, implies_true]
    clear * -
    grind [_root_.GRH.pderiv_comm]
  · simp_all only [ne_eq, Int.units_ne_iff_eq_neg, and_imp, Set.mem_ofPred_eq, fockMatrixCoeff,
      linSubst, complexLinearPart, posProj, Pi.neg_apply, neg_eq_iff_eq_neg, aeval_eq_bind₁,
      map_zero, _root_.zero_apply, mul_zero, implies_true]
  · simp_all only [ne_eq, Int.units_ne_iff_eq_neg, and_imp, Set.mem_ofPred_eq, fockMatrixCoeff,
      linSubst, complexLinearPart, posProj, Pi.neg_apply, neg_eq_iff_eq_neg, aeval_eq_bind₁,
      map_smul, ContinuousLinearMap.map_smulₛₗ, _root_.smul_apply, implies_true, smul_eq_mul]
    clear * -
    grind [_root_.GRH.pderiv_comm]
  · simp_all only [ne_eq, fockMatrixCoeff, polyVector_one, modelInner_vacElem, linSubst,
      complexLinearPart, posProj, Pi.neg_apply, neg_eq_iff_eq_neg, aeval_eq_bind₁, map_one,
      polyVector_apply, map_zero, eval_zero, realVac, star_zero, dotProduct_zero, neg_zero,
      zero_div, exp_zero, mul_one, Set.mem_ofPred_eq, map_add, Heisenberg.IsVacuum.add_apply]
    clear * -
    grind [_root_.GRH.pderiv_comm]
  · simp_all only [fockMatrixCoeff, polyVector_one, modelInner_vacElem, linSubst,
      complexLinearPart, posProj, Pi.neg_apply, neg_eq_iff_eq_neg, aeval_eq_bind₁, map_one,
      polyVector_apply, map_zero, eval_zero, realVac, star_zero, dotProduct_zero, neg_zero,
      zero_div, exp_zero, mul_one, Set.mem_ofPred_eq, Heisenberg.IsVacuum.zero_apply, mul_zero]
  · simp_all only [fockMatrixCoeff, polyVector_one, modelInner_vacElem, linSubst,
      complexLinearPart, posProj, Pi.neg_apply, neg_eq_iff_eq_neg, aeval_eq_bind₁, map_one,
      polyVector_apply, map_zero, eval_zero, realVac, star_zero, dotProduct_zero, neg_zero,
      zero_div, exp_zero, mul_one, Set.mem_ofPred_eq, map_smul, Heisenberg.IsVacuum.smul_apply,
      constantCoeff_smul, smul_eq_mul]
    clear * -
    grind [_root_.GRH.pderiv_comm]
  · simp_all only [fockMatrixCoeff, polyVector_one, modelInner_vacElem, linSubst,
      complexLinearPart, posProj, Pi.neg_apply, neg_eq_iff_eq_neg, aeval_eq_bind₁, map_one,
      polyVector_apply, map_zero, eval_zero, realVac, star_zero, dotProduct_zero, neg_zero,
      zero_div, exp_zero, mul_one, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, realWeil_vacVector_zero]
  · simp_all only [ne_eq, Int.units_ne_iff_eq_neg, and_imp, Set.mem_ofPred_eq, fockMatrixCoeff,
      linSubst, complexLinearPart, posProj, Pi.neg_apply, neg_eq_iff_eq_neg, aeval_eq_bind₁,
      Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, implies_true,
      fockMatrixCoeff_X_mul u hd, ↓← conjTranspose_nonsing_inv, conjTranspose_apply,
      RCLike.star_def, map_mul, bind₁_X_right, sum_mul, Algebra.smul_mul_assoc, map_sum, map_smul,
      ContinuousLinearMap.map_smulₛₗ, sum_apply, _root_.smul_apply, realInner_X_mul, smul_eq_mul,
      mul_sum]
    clear * -
    grind [_root_.GRH.pderiv_comm]

end GRH
