/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.Fock.FockHarmonicCoeff
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.DualPair.Kronecker
public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Rigidity.AnalyticVectors

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: the Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q). The
space here is the L¹ (Feichtinger) space of vacuum coefficients instead of the Hilbert Fock space.
No kernel formula is proved, only the derivative and coefficients between harmonic polynomials, with
weighted moments in place of Schwartz seminorms. Source: M. G. Davidson, The harmonic representation
of U(p,q) and its connection with the generalized unit disk, Pacific J. Math. 129 (1987), §1 and
Prop. 2.2; G. B. Folland, Harmonic Analysis in Phase Space (1989), ch. 1, 4; H. Reiter, Metaplectic
Groups and Segal Algebras, LNM 1382 (1989).

This file: Derivative of oscillator representation on polynomial vectors is the quadratic
creation-annihilation operator. Real unitary dual pair on Fock space: unitarity, derivative,
positivity on harmonics. -/

@[expose] public section

namespace GRH

open Finset Matrix Heisenberg.IsVacuum Norms.L2Operator

/-- If γ is a curve in U(ε) with γ(0) = 1 whose matrix has derivative Y at 0, then t ↦
ω₀(γ(t))v_P has derivative v_Q in 𝓕 at 0, where Q is the polynomial `weilDeriv` ε Y P.

Known result: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q). -/
lemma hasDerivAt_realWeil {ι : Type} [Fintype ι] {ε : ι → _} {γ : ℝ → _} {Y} (h0 : γ 0 = 1) (h :
    HasDerivAt (γ · |>.val.val) Y 0) P :
  HasDerivAt (fun t ↦ realWeil (γ t) (polyVector ε P)) (weilDeriv ε Y P) 0 := by
  obtain ⟨hd, hi, hY⟩ := hasDerivAt_det (by simp [*]) ((h.const_mul (1 - posProj ε)).const_add
    (posProj ε)), h.differentiableAt.inverse (by simp),
    ((h.star.mul_const (diagonal _)).mul h).unique (funext (γ · |>.property) ▸ hasDerivAt_const ..)
  have hD P : DifferentiableAt ℝ (fun t ↦ realWeil (γ t) (polyVector ε P)) 0 := by
    have' := hd.differentiableAt.star.smul (((differentiableAt_superposition ε P (fun (a, b) (_,
      y) ↦ (a *ᵥ y + posProj ε *ᵥ (star y ᵥ* b - a *ᵥ y), -(star y ᵥ* b ⬝ᵥ a *ᵥ y) / 2))
      ..).restrictScalars ℝ).comp 0 (hi.prodMk hi.star))
    · simpa [star_mulVec, weilRep_eq_integral, ← principalMinor_sign_eq_det, holCoord, realVac]
        using! this
    all_goals first
      | fun_prop [mulVec, vecMul, dotProduct]
      | simp [star_trivial, *, smul_vecMul, field, ← smul_sub, holCoord]
  let B := (modelInner.toLinearMap₁₂ ∘ₛₗ polyVector ε).compl₂ (⟨⟨fun P ↦ deriv ((realWeil ∘
    γ) · P) 0, by simp [*]⟩, by simp [*, deriv_fun_const_smul]⟩ - polyVector ε ∘ₗ weilDeriv ε Y)
  have hB Q P := HasDerivAt.map_clm (hD P).hasDerivAt (modelInner (polyVector ε Q))
  have : B 1 1 = 0 := by
    have := (hB 1 1).unique (by simpa [principalMinor_sign_eq_det, *] using! hd.inv)
    simp_all only [posProj, trace, diag_apply, Ring.inverse_invertible, invOf_units, coe_units_inv,
      OneMemClass.coe_one, Units.val_one, one_classical, mul_one, star_one, one_mul, polyVector_one,
      modelInner_vacElem, ← valueAt_apply, ← sum_neg_distrib, Function.comp_apply, weilDeriv, glOp,
      LinearMap.coe_sum, LinearMap.coe_smulRight, entryLinearMap_apply, Finset.sum_apply,
      LinearMap.compl₂_apply, LinearMap.coe_comp, LinearMap.sub_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.coe_smul, FunLike.coe_mul_eq_comp, Pi.smul_apply, map_sum, map_smul,
      ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, map_sub, smul_eq_mul, sub_eq_zero, B]
    congr! 2
    clear * -
    rename_i x
    by_cases hx : ε x = 1
    · simp [hx, sub_mul, diagonal_mul, raiseOp, lowerOp, realVac]
    · simp only [sub_mul, one_mul, Matrix.sub_apply, diagonal_mul, hx, ↓reduceIte, zero_mul,
        sub_zero, raiseOp, lowerOp, LinearMap.neg_apply, Derivation.coeFn_coe, map_neg,
        valueAt_apply]
      rw [Finset.sum_eq_single x]
      · simp [hx, vacVector, realVac]
      · intro j _ hj
        by_cases sign : ε j = 1 <;> simp [sign, hj]
      · simp
  have e j P Q : B Q (raiseOp ε j P) = ε j * B (lowerOp ε j Q) P ∧
      ε j * B Q (lowerOp ε j P) = B (raiseOp ε j Q) P := by
    obtain ⟨hγ, a⟩ := (hasDerivAt_pi.1 <| hasDerivAt_pi.1 h ·),
      fockMatrixCoeff_raiseOp_lowerOp (γ 0)
    have := ((hB Q _).prodMk ((hB ..).const_mul _)).unique ((funext fun t ↦ Prod.mk_inj.2
      (fockMatrixCoeff_raiseOp_lowerOp (γ t) ..)) ▸ (HasDerivAt.fun_sum fun _ _ ↦
      ((hγ _ j).mul_const _).mul (hB _ P)).prodMk (.fun_sum fun _ _ ↦ (hγ ..).star.mul (hB ..)))
    simp [h0, add_eq_zero_iff_eq_neg, ← ext_iff, forall_and] at *
    simp [B, canonical_commutation, this, hY, weilDeriv, glOp, DFunLike.ite_apply,
      apply_ite (DFunLike.coe _), mul_add, a.1, ← a.2, mul_sub, ← mul_assoc, mul_sum]; ring_nf; simp
  refine sub_eq_zero.1 (eq_zero_of_modelInner_self (isClosed_property denseRange_polyVector
    (modelInner.flip _).isClosed_ker (?_ : ∀ Q, B Q P = 0) _)) ▸ (hD P).hasDerivAt
  apply P.induction_on <;> intros
  focus
    induction ‹_› using MvPolynomial.induction_on
  all_goals (try specialize e ‹_›; have := e 1; cases Int.units_eq_one_or (ε ‹_›)) <;> simp_all
    [MvPolynomial.C_eq_smul_one, -mul_eq_zero, mul_add, raiseOp, lowerOp, mul_comm, @eq_comm ℂ 0]

open MvPolynomial ComplexOrder Kronecker MatrixOrder Fintype Algebra.TensorProduct
  NonUnitalStarAlgHom
variable {R C : Type} [Fintype R] [Fintype C] (ε : R → _) (ε' : C → _)

/-- The homomorphism (g, h) ↦ h ⊗ (g⁻¹)ᵀ, that is x ↦ hxg⁻¹ on R×C matrices, from U(ε′) × U(ε)
to the unitary group of the signs ε_rε′_c. -/
noncomputable def pairHom : USign ε' × USign ε →* USign (pairSign 1 ε ε') :=
  U.kron IsHermInvolution.mul_self (by simp [signMatrix, pairSign, diagonal]; aesop)

attribute [local simp] pairHom pairSign smul_smul kroneckerBilinear canonical_commutation

/-- For g in U(ε′) and h in U(ε), the ℓ² operator norm of the matrix of x ↦ hxg⁻¹ is at most
‖g‖·‖h‖. -/
lemma norm_pairHom_le g h : ‖(pairHom ε ε' (g, h)).val.val‖ ≤ ‖g.val.val‖ * ‖h.val.val‖ := by
  let k := (kroneckerStarAlgEquiv R C ℂ).toStarAlgHom
  let left : Matrix R R ℂ →⋆ₐ[ℂ] Matrix (R × C) (R × C) ℂ := k.comp ⟨includeLeft, by simp⟩
  let right : (Matrix C C ℂ)ᵐᵒᵖ →⋆ₐ[ℂ] Matrix (R × C) (R × C) ℂ :=
    k.comp ⟨includeRight.comp (transposeAlgEquiv C ℂ ℂ).symm.toAlgHom, fun x ↦ by
      simp [star_eq_conjTranspose, conjTranspose, transpose_map]⟩
  have factor : (pairHom ε ε' (g, h)).val.val = right (.op (g⁻¹ : USign ε').val.val) *
      left h.val.val := by
    change _ = (1 ⊗ₖ (g⁻¹ : USign ε').val.valᵀ) * (h.val.val ⊗ₖ 1)
    simp [← mul_kronecker_mul]
  calc
    _ ≤ ‖right (.op (g⁻¹ : USign ε').val.val)‖ * ‖left h.val.val‖ := by grw [factor, norm_mul_le]
    _ ≤ ‖g.val.val‖ * ‖h.val.val‖ := by
      grw [norm_apply_le right, norm_apply_le left, MulOpposite.norm_op, U.norm_inv]

private lemma continuous_pairHom : Continuous (pairHom ε ε') := by
  rw [continuous_U_iff_matrix]
  change Continuous (fun p : USign ε' × USign ε ↦ p.2.val.val ⊗ₖ (p.1⁻¹).val.valᵀ)
  fun_prop [kroneckerMap]

variable {ε ε'} (f : USign ε →* USign ε') (γ : ℤ)

/-- For a homomorphism f: U(ε) → U(ε′) and an integer γ, the representation g ↦ det(g)^γ
ω₀(f(g)) of U(ε) on the Fock space of ε′. -/
@[simps] noncomputable def detTwist := MonoidHom.mk ⟨fun g ↦
  g.val.val.det ^ γ • realWeil (f g), by simp⟩ (by simp [mul_zpow, mul_comm])

variable {f γ}

/-- For a continuous homomorphism f: U(ε) → U(ε′) with ‖f(g)‖ ≤ a‖g‖, ε′ indexed by C, the Fock
representation g ↦ det(g)^γ ω(f(g)) is strongly continuous, of norm O(‖g‖^{|C|}), and
preserves the positive definite hermitian form ∫ cBarc′. -/
lemma isUnitaryRep_detTwist {a} (hn : ∀ {g}, ‖(f g).val.val‖ ≤ a *
    ‖g.val.val‖) (hf : Continuous f := by
  rw [continuous_U_iff_matrix]; fun_prop [kroneckerMap]) : IsUnitaryRep (Fintype.card C) (detTwist f
  γ) realInner := ⟨by simp only [detTwist_apply, _root_.smul_apply]; fun_prop (disch := simp),
  by simp [field, ← mul_zpow, RCLike.mul_conj],
  conj_modelInner, fun _ ↦ by simp_intro _ [modelInner_self]; positivity ∘ mt
  eq_zero_of_modelInner_self, _, fun _ ↦ by
    simp only [detTwist_apply, weilRep, MonoidHom.coe_mk, OneHom.coe_mk, weilOp, smul_smul,
      norm_smul, Complex.norm_mul, norm_zpow, U.norm_det, _root_.one_zpow, one_mul]
    grw [norm_integrated_flip_le,
  mul_comm, realAction, norm_realMultiplier_le, hn, mul_pow, mul_assoc]⟩

lemma isDerivedAction_detTwist {ρ} F (c : ℤˣ) (hρ : ρ.ρ =
  weilDeriv ε' ∘ₗ F + (γ : ℂ) • (traceLinearMap ..).smulRight 1) (h : ∀ Y, f (expU Y) =
  c • F (NormedSpace.exp (c • Y.val))) : IsDerivedAction (detTwist f γ) (polyVector ε') ρ :=
  by
    intro Y P
    have derivative : HasDerivAt (fun t : ℝ ↦ (f (expU (t • Y))).val.val) (F Y.val) 0 := by
      have curve :
          HasDerivAt (fun t : ℝ ↦ c • F (NormedSpace.exp (t • c • Y.val))) (F Y.val) 0 := by
        refine (HasDerivAt.map_clm (hasDerivAt_exp_smul_const (c • Y.val) (0 : ℝ))
          ⟨c • F, (c • F).continuous_of_finiteDimensional⟩).congr_deriv ?_
        simp [smul_smul]
      simpa [h, smul_comm c] using curve
    have exponential : expU ((0 : ℝ) • Y) = 1 := Subtype.ext (Units.ext (by simp))
    have weil := hasDerivAt_realWeil (by rw [exponential, map_one]) derivative P
    have determinant := hasDerivAt_det (by simp) (hasDerivAt_exp_smul_const Y.val (0 : ℝ))
    exact (((hasDerivAt_zpow γ _ (by simp)).comp 0 determinant).smul weil).congr_deriv
      (by simp [hρ, smul_smul])

/-- Suppose z and f(z) are positive definite, diag(d) commutes with f(z), and P ≠ 0 is killed by
∂_i∂_j whenever d_i = d_j and ε′_i ≠ ε′_j. Then ⟨v_P, π(z)v_P⟩ is a positive real, π being
the twisted action `detTwist` f γ. -/
lemma realInner_detTwist_pos {κ} (d : C → κ) {P z} : P ≠ 0 ∧ z.val.val.PosDef ∧
    (f z).val.val.PosDef ∧ (∀ i
  j, d i ≠ d j → (f z).val i j = 0) ∧ (∀ i j, d i = d j ∧ ε' i ≠ ε' j → pderiv i (pderiv j P) = 0) →
  0 < realInner (polyVector _ P) (detTwist f γ z P) := fun ⟨_, hz, hu, hd, hP⟩ ↦ by
  simp only [detTwist_apply, _root_.smul_apply, map_smul, smul_eq_mul]
  apply mul_pos (zpow_pos hz.det_pos _)
  have ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.1 (by simp [complexLinearPart,
    add_nonneg, apply_ite, conjugate_nonneg_of_nonneg, le_iff, hu.posSemidef, posProj] :
    0 ≤ complexLinearPart (f z)).posSemidef.inv.nonneg
  erw [← fockMatrixCoeff, fockMatrixCoeff_eq_realInner _ hd P hP P hP, hb, linSubst_mul,
    realInner_polyVector, map_linSubst, ← fockPairing_linSubst]
  exact mul_pos (inv_pos.2 (hu.submatrix (by simp)).det_pos) (fockPairing_star_self_pos ((congrArg
    (linSubst (complexLinearPart (f z)) ∘ linSubst b)).mt (by simpa [← linSubst_mul, ← hb])))

variable {ι} [Fintype ι] {η : ι → _} (T : FockDualPair ε ε' ι) (π :
  USign ε →* fockSpace η →L[ℂ] fockSpace η)

/-- π is a continuous unitary representation of U(ε) on Fock space, of norm O(‖g‖^{|R||C|}),
with derivative `oscRows` on polynomials, and ⟨v_P, π(z)v_P⟩ > 0 for z positive definite, P
≠ 0 satisfying `IsHarmonic`. -/
structure OscillatorRep where
  unitary_rep : IsUnitaryRep (Fintype.card ι) π realInner
  derives : IsDerivedAction π (polyVector η) T.oscRows
  inner_pos P z : P ≠ 0 → T.IsHarmonic P → z.val.val.PosDef → 0 < realInner P (π z P)

/-- Commuting representations π of U(ε) and π′ of U(ε′) on one Fock space, each a `OscillatorRep`:
π for the rows of T, π′ for the columns (`FockDualPair.swap`). -/
structure OscillatorPair π' extends OscillatorRep T π where
  column_rep : OscillatorRep T.swap π'
  commute g h : Commute (π g) (π' h)

/-- On the Fock space of R×C matrices with signs ε_rε′_c, the representations h ↦ (det h)^γ
ω(x ↦ hx) of U(ε) and g ↦ (det g)^γ′ ω(x ↦ xg⁻¹) of U(ε′) form a `OscillatorPair` with σ = 1 and
constants γ, γ′ + |R| (`FockDualPair.std`). -/
lemma oscillatorPair_detTwist {γ'} : OscillatorPair (.std ε ε' γ γ') (detTwist ((pairHom ..).comp
  (.inr ..)) γ) (detTwist ((pairHom ..).comp (.inl ..)) γ') := by use ⟨isUnitaryRep_detTwist
  (norm_pairHom_le ..)
    ((continuous_pairHom ε ε').comp (continuous_const.prodMk continuous_id)),
  isDerivedAction_detTwist (kroneckerBilinear.flip 1) 1 (ext_linearMap _ ?_)
  ?_, fun _ _ _ _ _ ↦ realInner_detTwist_pos (·.2) ?_⟩, ⟨isUnitaryRep_detTwist ((norm_pairHom_le
  ..).trans_eq (by ring))
    ((continuous_pairHom ε ε').comp (continuous_id.prodMk continuous_const)),
  isDerivedAction_detTwist (-kroneckerBilinear 1 ∘ₗ (transposeLinearEquiv
  ..).toLinearMap) (-1) (ext_linearMap _ ?_) ?_, fun _ _ _ _ _ ↦ realInner_detTwist_pos (·.1) ?_⟩
  <;> simp_all
  [swap_oscRows_E, weilDeriv, LinearMap.ext_ring_iff, commute_iff_eq, mul_comm, ← map_mul, exp_neg,
  PosDef.kronecker, PosDef.one, sum_prod_type, single_apply, ite_and] <;> aesop (add simp [oscRows,
  add_comm, DFunLike.ext_iff, smul_eq_C_mul])

lemma principalMinor_kronecker_one g p [@DecidablePred (R × C) p] : principalMinor (g ⊗ₖ 1) p = ∏ c,
  principalMinor g (p ⟨·, c⟩) := by
  erw [kronecker_one, ← principalMinor_submatrix (.prodComm ..), principalMinor_blockDiagonal]; rfl

end GRH
