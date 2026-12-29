/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Character.LaurentAlternants
public import LeanPool.GeneralizedRiemannHypothesis.Lib.GLn.SchurModule.SchurOrthogonality

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: Weyl character and dimension formulas for U(n) and products of unitary groups. The
character formula is stated for Schur modules of products of general linear groups at elements with
distinct eigenvalues, then carried by Schur's lemma to characters of U(p)×U(q) defined as means of
products of principal minors. The dimension is obtained as a limit at 1. Source: H. Weyl, The
Classical Groups (1939), ch. VII; Fulton and Harris, Representation Theory (1991), Lectures 24-25.

Part of: Discrete series character on the compact Cartan by orbital integrals; formal degree (known
result; see Lib.DiscreteSeries.Character.FormalDegree).

This file: Weyl character and denominator formulas for U(p)×U(q); conjugacy into the torus. K-type
multiplicities of discrete series: integer, one at lowest type, supported in cone. -/

@[expose] public section

namespace GRH

open scoped WithCStarModule

open Finset Complex Equiv HCParam Matrix
variable {n} [Fintype n] {ε} {l ν : @HCParam n ε} (k : maxCompactU ε)

/-- The continuous class function χ_ν(g) = c_ν⁻¹ ∫_K m_ν(y⁻¹gy) dy on K = U(diag ε) ∩ U(n), with
c_ν = ∫_K |m_ν|². -/
noncomputable def HCParam.kTypeChar (ν : HCParam ε) : C(maxCompactU ε, ℂ) := ⟨fun g ↦
  (∫ y, weightMinors ν (y⁻¹ * g * y).val ∂haarK ε) /
  ν.kTypeNormSq, (haarK ε).restrict_univ ▸ (continuous_parametric_integral_of_continuous
  (by fun_prop (disch := simp)) isCompact_univ).div_const _⟩

attribute [local simp] kTypeChar BlockTriangular blockDiagonal'_apply toBilin'_apply'
  toSquareBlock_def Orbital.torusEval Units.smul_def blockHom mem_maxCompactU mem_blockDiagAlg
  weylRep diagTorus zpow_add₀

lemma Orbital.exists_maxCompactU_of_blocks [DecidableEq ℤˣ] (g : ∀ _, Matrix _ _ ℂ) (h : ∀ τ,
  (g τ)ᴴ * g τ = 1) : let e := sigmaFiberEquiv ε
  ∃ y : maxCompactU ε, y = reindex e e (blockDiagonal' g) ∧ y.val.val.val.toSquareBlock ε = g := by
  intro e; set y := reindex e e _; have m : y ∈ blockDiagAlg ε := by aesop
  use ⟨U.of IsHermInvolution.isUnit y ?_, mem_maxCompactU.2 m⟩, rfl,
    (by aesop : (y.submatrix e e).blockDiag' = _)
  simp [↓Commute.right_comm (m _ rfl), y, ← blockDiagonal'_mul, h, ← Pi.one_def]

/-- Weyl's character formula for K. For l injective, ν K-dominant for the order −l, χ_ν =
`HCParam.kTypeChar` on the diagonal torus is a Laurent polynomial and ∏(x_a−x_b)·χ_ν(x) = Σ_{w∈W_K}
sgn(w) x^{(ν+δ)∘w}; product over ε_a = ε_b, l_b < l_a, δ_a counting such b.

Known result: Weyl character and dimension formulas for U(n) and products of unitary groups. -/
lemma Orbital.weyl_character_kTypeChar (hl : l.Injective) (hν : IsKDominant ε (-l) ν) :
  (∃ P, ∀ x, ν.kTypeChar (diagTorusK x) = torusEval x P) ∧ ∀ x, torusEval x (l.rootProd Eq) *
  ν.kTypeChar (diagTorusK x) = torusEval x (alternant ε (ν + l.lowerCount Eq)) := by
  let := Classical.decEq ℤˣ; let m τ := {i // ε i = τ}
  choose q hq using fun τ ↦
    exists_equiv_fin_lt_iff (l := fun i : m τ ↦ l i.val) (hl.comp Subtype.val_injective)
  let p τ := (q τ).symm.trans Fin.revPerm
  let g τ := ((List.ofFn (ν <| q τ ·.rev)).getD · 0)
  let κ τ k := (g τ (k - 1) - g τ k).toNat; let e τ := g τ 0 - diagramWeight (rankAt m) κ (τ, 0)
  have h τ : ∀ i, ν i.val = e τ + diagramWeight (rankAt m) κ (τ, p τ i) :=
    (reindex_equiv (p τ).symm).1.2 fun ⟨k, o⟩ ↦ by
    simp only [IsKDominant, Pi.neg_apply, neg_lt_neg_iff, symm_trans, Fin.revPerm_symm,
    symm_symm, trans_apply,
        Fin.revPerm_apply, symm_apply_apply, Fin.rev_rev, p] at *
    induction k with grind [hq τ (.rev ⟨_, o⟩) (.rev ⟨_ - 1, tsub_lt_of_lt o⟩)]
  let incl : maxCompactU ε →* parabolic (R := ℂ) ε := .mk' (fun k ↦ ⟨k.val.val, by
    intro i j hij
    exact mem_blockDiagAlg.1 (mem_maxCompactU.1 k.property) i j hij.ne'⟩) (fun _ _ ↦
    Subtype.ext rfl)
  let b : maxCompactU ε →* ∀ τ, GL (m τ) ℂ := .pi (fun τ ↦ (blockHom ε τ).comp incl)
  let R := (weylRep κ e).comp b
  have ⟨v, w, M⟩ : ∃ v w, ∀ k, w ⬝ᵥ R k *ᵥ v = weightMinors ν k := ⟨_, _, fun k ↦ by
    erw [← dotProduct_mulVec (weylEval m κ _), weylRep_coeff_eq_prod_weightMinors p,
      weightMinors_eq_det_zpow_mul_prod (by simp) _ _ (neg_sum_abs_le_and_le_sum_abs _)]
    simp_rw [← h, weightMinors_eq_det_zpow_mul_prod (b k _).det_ne_zero _ _
      (neg_sum_abs_le_and_le_sum_abs ν ·), principalMinor_eq_det]
    rw [prod_mul_distrib, prod_zpow, prod_comm]; clear * -
    congr! <;> rw [BlockTriangular.det_fintype (b := ε)] <;> aesop (add 1% congr)⟩
  have : Continuous (R ·) := by
    simp only [weylRep, UnitsInt.univ, mem_singleton, units_ne_neg_self, not_false_eq_true,
    prod_insert,
        prod_singleton, Units.smul_def, Units.val_mul, Units.val_zpow_eq_zpow_val,
        GeneralLinearGroup.val_det_apply,
        blockHom, toSquareBlock_def, MonoidHom.coe_comp, MonoidHom.coe_mk, OneHom.coe_mk,
        Function.comp_apply,
        MonoidHom.pi_apply, MonoidHom.mk'_apply, MonoidHom.coe_toHomUnits, R, b, incl]; fun_prop
        (disch := try exact (.inl <| b · _ |>.det_ne_zero))
  have ⟨B, hB, hL⟩ := exists_intertwining_mean (haarK ε) R R (vecMulVec v w)
  obtain ⟨a, d, z, ⟨⟩⟩ := fun k ↦ hL (traceLinearMap .. ∘ₗ .mulRight ℂ (R k)),
      hL ((toBilin'.toLinearMap.flip
    w).flip v), scalar_of_commute_schur
    (exists_maxCompactU_of_blocks · · |>.elim fun y e ↦ by simpa [R, ← e] using! hB y)
  simp only [mul_vecMulVec, vecMulVec_mul, LinearMap.coe_comp, Function.comp_apply,
  LinearMap.mulRight_apply,
      vecMul_vecMul, ← map_mul, traceLinearMap_apply, trace_vecMulVec, dotProduct_comm (_ *ᵥ _),
      ← dotProduct_mulVec,
      mulVec_mulVec, M, Subgroup.coe_mul, InvMemClass.coe_inv, Units.val_mul,
      coe_units_inv,
      scalar_apply,
      ← smul_one_eq_diagonal, map_smul, one_mul, smul_eq_mul, Subtype.forall,
      LinearMap.flip_apply, LinearEquiv.coe_toLinearMap,
      toBilin'_apply', vecMulVec_mulVec, weightMinors_unitary_inv, op_smul_eq_smul,
      dotProduct_smul, conj_mul',
      one_mulVec, by simpa using M 1, mul_one] at a d
  simp only [kTypeChar, Subgroup.coe_mul, InvMemClass.coe_inv, Units.val_mul,
      coe_units_inv,
  SetLike.coe_mem,
      Subtype.coe_eta, a, ← (mod_cast d : ν.kTypeNormSq = z), weylRep, Units.smul_def,
      Units.coe_prod,
      Units.val_zpow_eq_zpow_val, GeneralLinearGroup.val_det_apply, blockHom,
      MonoidHom.coe_comp,
      MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply, MonoidHom.pi_apply, MonoidHom.mk'_apply,
      MonoidHom.coe_toHomUnits, trace_smul, smul_eq_mul, ne_eq, ofReal_eq_zero, kTypeNormSq_pos,
      ne_of_gt,
      not_false_eq_true, mul_div_cancel_left₀, ContinuousMap.coe_mk, diagTorus,
      IsUnit.unit_spec, submatrix.eq_1, diagonal_apply,
      Subtype.val_inj, ← diagonal.eq_1, det_diagonal, ← prod_zpow, torusEval, rootProd,
      map_prod, map_sub,
      AddMonoidAlgebra.lift_single, toAdd_ofAdd, Pi.single_apply, pow_ite, zpow_ofNat, pow_one,
      pow_zero, prod_ite_eq',
      mem_univ, ↓reduceIte, one_mul, ↓torusEval_alternant, Pi.add_apply, Circle.coe_ne_zero,
      zpow_add₀, R, b, incl]
  use ⟨∑ i : WeylIndexFam m κ, ∏ τ, ∏ a, .single (Pi.single a.val
    (e τ + tableauWeight i τ a)) 1, by simp [mul_sum, schur_diagonal, -UnitsInt.univ]⟩, fun x ↦ ?_
  have F τ j : ({b | τ = _ ∧ l b < l (q τ j)} : Finset n) = (Iio j).map (q τ).asEmbedding :=
    ext (by simp [← hq, reindex_equiv (q τ).symm, m]; tauto)
  rw [← Fintype.prod_fiberwise ε, Fintype.prod_congr, mul_rotate', weyl_character q,
    ← prod_mul_distrib, BlockTriangular.det_fintype (by
      simp only [BlockTriangular, of_apply, ite_eq_right_iff, mul_eq_zero, ne_eq,
        Circle.coe_ne_zero, not_false_eq_true, zpow_ne_zero, or_self, imp_false]
      order)]
  · simp_rw [det_classical, ← fun τ ↦ det_submatrix_equiv_self (R := ℂ) (q τ),
      reindex_equiv (q _), ← det_mul_column]
    rcongr
    simp [(q _ _).property, lowerCount, F, h, pow_add, p, field]
  simpa [reindex_equiv (q _), (q _ _).property, F, m,
      (det_classical _).symm.trans (det_vandermonde _)]
    using fun _ ↦ prod_comm' (by simp)

/-- Weyl's denominator formula for K: for l injective, the product of x_a − x_b over ε_a = ε_b,
l_b < l_a, is the sum of sgn(w) x^{δ∘w} over permutations w preserving ε, where δ_a counts
such b. -/
lemma Orbital.weyl_denominator (h : l.Injective) : l.rootProd Eq = alternant ε (l.lowerCount Eq) :=
  eq_of_torusEval_eq (by simpa [kTypeNormSq, Pi.zero_def, ↓zero_add] using
  (weyl_character_kTypeChar h (ν := 0) (by tauto)).2)

lemma Orbital.exists_conj_diagTorusK : ∃ y x, y * diagTorusK x * y⁻¹ =
  k := have ⟨X, e, _⟩ := exists_expU_eq_maxCompactU k
  have h t : ((-Complex.I • X.val).toSquareBlock ε t).IsHermitian := by
    ext ⟨i⟩ ⟨j⟩; simpa [*, signMatrix, add_eq_zero_iff_eq_neg, field] using congr($(X.property) i j)
  (exists_maxCompactU_of_blocks _ (h · |>.eigenvectorUnitary.property.1)).imp fun _ m ↦ ⟨.exp ∘
      _, by
    symm
    ext : 3
    simp only [← e, val_expU_coe, Subgroup.coe_mul, diagTorus, Function.comp_apply, Circle.coe_exp,
      exp_eq_exp_ℂ, ← Pi.exp_def, ← exp_diagonal, InvMemClass.coe_inv, Units.val_mul,
      IsUnit.unit_spec, coe_units_inv, Units.isUnit, ← Matrix.exp_conj]
    convert congr(NormedSpace.exp (Complex.I • (blockDiagonal'
      $(funext (h · |>.spectral_theorem))).reindexRingEquiv ℂ (sigmaFiberEquiv _)))
    · simp_all [← ext_iff, sigmaFiberEquiv]
      grind [Subtype.heq_iff_coe_eq, I_sq]
    simp [m, ↓maxCompactU.coe_inv, map_mul, ← diagonal_mul_diagonal, ← smul_eq_mul_diagonal]; rfl⟩

open ComplexConjugate GlModule InnerProductSpace MeasureTheory Norms.L2Operator

attribute [local simp] IsKHighest inner_sub_left mul_assoc ne_of_gt rep_apply_apply

variable {n : Type} [Fintype n] {ε : _} {ν : @HCParam n ε} {A} {l : HCParam ε}

lemma Orbital.integral_mul_conj_kTypeChar {f : maxCompactU ε → _} (hf :
  Continuous f := by fun_prop) : ∫ k, f k * conj (ν.kTypeChar k) ∂haarK ε = ∫ y, (∫ k, conj
  (weightMinors ν k.val) * f (y * k * y⁻¹) ∂haarK ε) / ν.kTypeNormSq ∂haarK ε := by
  simpa [kTypeChar,
  ← integral_conj, integral_div, mul_div, mul_comm] using (integral_skew_product (fun y ↦
  ((measurePreserving_mul_left _ y⁻¹).mul_right _ y).map_eq) (integrable_of_compactSpace (f :=
  (fun y k ↦ f (y * k * y⁻¹) * conj (weightMinors ν k)).uncurry))).2

lemma Orbital.integral_conj_kTypeChar : ∫ k, 1 * conj (ν.kTypeChar k) ∂haarK ε = ite (ν = 0) 1 0 :=
  .trans integral_mul_conj_kTypeChar (by
  split_ifs with h
  · simp [*, kTypeNormSq, Pi.zero_def]
  simp only [mul_one, integral_const, probReal_univ, one_smul, div_eq_zero_iff, ofReal_eq_zero,
    kTypeNormSq_pos, ne_of_gt, or_false]
  by_contra integralConjNonzero
  have integralNonzero : (∫ k : maxCompactU ε, weightMinors ν k.val ∂haarK ε) ≠ 0 := by
    intro integralZero
    apply integralConjNonzero
    exact (integral_conj (f := fun k : maxCompactU ε ↦ weightMinors ν k.val)
      (μ := haarK ε)).trans (by simp [integralZero])
  apply h
  apply AddMonoidAlgebra.single_left_injective integralConjNonzero
  apply eq_of_torusEval_eq
  intro t
  apply mul_right_cancel₀ integralNonzero
  simpa [torusEval, diagTorus, integralNonzero, integralConjNonzero] using
    (integral_mul_left_eq_self (μ := haarK ε)
    (weightMinors ν ·) (diagTorusK t)))

private lemma mixedKTypeCoeffMap_isKHighest [Nonempty n] [hg : l.HasLargeGap A]
    (hν : IsKDominant ε (-l) ν) (x : USign ε) (t : ℕ) :
    let T := innerSL ℂ (hg.toL2 dsGenerator) ∘L rightRegularL2 x
    let φ := strongIntegral (haarK ε) fun k ↦ conj (weightMinors ν k) • T ∘L rightRegularL2 k
    let W := l.dsAction.filtration ε dsGenerator
    haveI := (isKHighest_dsGenerator hg).finite_filtration hg.isUnitaryCasimirGe_dsAction.1 t
    let z := ((φ.toLinearMap ∘ₗ hg.toL2).domRestrict (W t)).adjoint 1
    l.IsKHighest l.dsAction ν z.val := by
  intro T φ W z
  have continuity := (@isUnitaryRep_rightRegularL2 _ _ ε).continuous
  have : Module.Finite ℂ (W t) :=
    (isKHighest_dsGenerator hg).finite_filtration hg.isUnitaryCasimirGe_dsAction.1 t
  obtain ⟨d, k, _⟩ := hg.toL2_spec
  have hi := hg.isUnitaryCasimirGe_dsAction.1
  have F : ∀ w, φ w = _ :=
    strongIntegral_apply _ _ fun _ ↦ by simpa using integrable_of_compactSpace
  have H {s y} hy (o : s ≤ t) : ⟪z.val, y⟫_ℂ = φ (hg.toL2 y) :=
    (LinearMap.adjoint_inner_left _ (⟨y, filtration_mono o hy⟩ : W t) 1).trans (by simp)
  exact .of_E_eq_smul fun f c e h ↦
    Subtype.mk.inj (ext_inner_right ℂ (x :=
    ⟨_, E_mem_filtration z.property e⟩) (y := (_ : ℂ) • z) fun ⟨y, hy⟩ ↦ by
    let Φ b := ∫ k, weightMinors ν (b * k⁻¹) * y.val.val (x * k) ∂haarK ε
    have a : HasFDerivAt Φ _ 1 := (IsAnalyticFamily.analyticAt_integral _
      (by apply IsAnalyticFamily.of_analyticAt (.prodMk ..) (fun (b, p, q) ↦
      weightMinors ν (b * p) * q) <;> fun_prop (disch := simp))).differentiableAt.hasFDerivAt
    have u (j : maxCompactU ε) : φ (rightRegularL2 j (hg.toL2 y)) = Φ j := .trans (by simp [F,
      ← weightMinors_unitary_inv, T, -map_mul, k]) (integral_mul_right_eq_self _ j)
    simpa +contextual [hi.1 f, e, H (E_mem_filtration hy e.symm), ↓inner_smul_left, H hy,
      @eq_comm _ c, apply_ite conj, by simpa using u 1] using (fderiv_eq_on_blockDiagAlg a
      (φ.toLinearMap ∘ₗ hg.toL2 ∘ₗ dsAction.ρ.flip y) (fun Y h ↦ by
        have path :
            (fun t : ℝ ↦ φ (rightRegularL2 (expU (t • Y)) (hg.toL2 y))) =
              fun t ↦ Φ (NormedSpace.exp (t • Y.val)) := funext fun t ↦ u ⟨_, h t⟩
        change deriv _ 0 = φ (hg.toL2 (dsAction.ρ Y.val y))
        rw [← path]
        have derivative := ((φ.restrictScalars ℝ).hasFDerivAt.comp 0 (d Y y)).hasDerivAt.deriv
        change deriv _ 0 = (φ.restrictScalars ℝ) ((ContinuousLinearMap.toSpanSingleton ℝ _) 1)
          at derivative
        simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.toSpanSingleton_apply_one] using derivative)
      (by clear * - e; grind [mem_blockDiagAlg])
      ).symm.trans <| fderiv_eq_of_borel_equivariant ε a (o := -l) (by simpa) e.symm id (by
      simp +contextual [Φ, hν.weightMinors_oppBorel_mul hg.neg.injective]))

private lemma kType_multiplicity_of_character_expansion [Nonempty n] [hg : l.HasLargeGap A]
    (hν : IsKDominant ε (-l) ν) {ι : Type} [Fintype ι] {V : Submodule ℂ l.DsModule}
    (b : OrthonormalBasis ι ℂ V)
    (key : ∀ x : USign ε, (ν.kTypeNormSq : ℂ)⁻¹ *
      (∫ k : maxCompactU ε, conj (weightMinors ν k.val) * l.dsCoeff (x * k * x⁻¹ :) ∂haarK ε) =
        ∑ i, (b i).val.val.val x * conj ((b i).val.val.val x)) :
    let R (g : USign ε) := ∫ k : maxCompactU ε,
      l.dsCoeff (g⁻¹ * k * g :) * conj (ν.kTypeChar k) ∂haarK ε
    Integrable R ∧ ∃ m : ℕ, l.formalDegree * ∫ g, R g = m ∧
      (ν = l.lowestKType → m = 1) ∧ (m ≠ 0 → ν - l.lowestKType ∈ l.rootCone) := by
  obtain ⟨_, _, j⟩ := hg.toL2_spec
  have I y := by simpa [Pi.mul_def] using (hg.memLp y).integrable_mul (hg.memLp y).star
  have M := by simpa [← mul_sum, ← integral_finsetSum, I, show ∀ a, ‖hg.toL2 (b a)‖ = 1 from
    b.norm_eq_one] using congr(∑ i, $(j (b i) (b i) 1))
  intro R
  have characterExpansion : R = fun g ↦ ∫ k : maxCompactU ε,
      ∑ i, (b i).val.val.val (g⁻¹ * k) * conj ((b i).val.val.val (g⁻¹ * k)) ∂haarK ε := by
    funext g
    have continuousCoeff : Continuous fun k : maxCompactU ε ↦ l.dsCoeff (g⁻¹ * k * g :) :=
      continuous_dsCoeff l ((continuous_const.mul continuous_subtypeVal).mul continuous_const)
    change (∫ k : maxCompactU ε, l.dsCoeff (g⁻¹ * k * g :) * conj (ν.kTypeChar k) ∂haarK ε) = _
    rw [Orbital.integral_mul_conj_kTypeChar continuousCoeff]
    apply integral_congr_ae
    filter_upwards [] with k
    simpa only [mul_assoc, Subgroup.coe_mul, InvMemClass.coe_inv, Units.val_mul,
      coe_units_inv,
      div_eq_inv_mul, _root_.mul_inv_rev, inv_inv] using key (g⁻¹ * k)
  let summand (x : USign ε) := ∑ i, (b i).val.val.val x * conj ((b i).val.val.val x)
  let shift (k : maxCompactU ε) (g : USign ε) := ((k.val⁻¹ : USign ε) * g)⁻¹
  have integrableSummand : Integrable summand := integrable_finsetSum Finset.univ fun i _ ↦ I (b i)
  have preserve (k : maxCompactU ε) : volume.map (shift k) = volume :=
    Measure.map_mul_right_inv_eq_self volume k.val⁻¹
  have measurableShift : Measurable shift.uncurry := by
    change Measurable (fun p : maxCompactU ε × USign ε ↦ ((p.1.val⁻¹ : USign ε) * p.2)⁻¹)
    fun_prop
  have ⟨integrableShifted, integrateShifted⟩ :=
    integral_skew_product preserve (integrableSummand.comp_snd (haarK ε)) measurableShift
  have shifted : R = fun g ↦ ∫ k, summand (shift k g) ∂haarK ε := by
    simpa only [summand, shift, _root_.mul_inv_rev, inv_inv] using characterExpansion
  have N q x := by
    simpa [↓dsCoeff_inv] using integral_conj_weightMinors_mul_dsCoeff hg x x⁻¹ hν q
  refine ⟨shifted.symm ▸ integrableShifted, Fintype.card ι, ?_, ?_, ?_⟩
  · rw [shifted, integrateShifted]
    simpa using M.symm
  · rintro rfl
    simpa [← key, N, by simpa using dsCoeff_schur_orthogonality hg 1 1] using M
  · apply Function.mtr
    intro q
    simpa [← key, N, q, (mt (by simp [·, rootCone]) q : ν ≠ l.lowestKType)] using M

/-- Multiplicity of a K-type. Let l = 2λ have gap 500n³+A, n ≥ 1, ν be K-dominant. Then g ↦ ∫_K
χBar_ν(k)ψ_λ(g⁻¹kg)dk is integrable, and deg_λ times its integral is some m∈ℕ; m = 1 for ν =
Λ = `HCParam.lowestKType` l, and m ≠ 0 forces ν−Λ∈`HCParam.rootCone` l. -/
lemma Orbital.exists_kType_multiplicity [Nonempty n] [hg : l.HasLargeGap A] (hν :
  IsKDominant ε (-l) ν) : let R (g : USign ε) := (∫ k : maxCompactU ε, l.dsCoeff
    (g⁻¹ * k * g :) * conj (ν.kTypeChar k) ∂haarK ε); Integrable R ∧ ∃ m : ℕ, l.formalDegree *
    ∫ g, R g = m ∧ (ν = l.lowestKType → m = 1) ∧ (m ≠ 0 → ν - l.lowestKType ∈ l.rootCone) := by
  obtain ⟨⟨d, k, _⟩, _, hw, hi, s, hs⟩ := hg.toL2_spec,
      (@isUnitaryRep_rightRegularL2 _ _ ε).continuous,
    isKHighest_dsGenerator hg, hg.isUnitaryCasimirGe_dsAction.1,
    exists_nat_ge (l.casimirKValue ν - l.casimirKValue l.lowestKType : ℝ)
  have := hw.finite_filtration hi; let W := l.dsAction.filtration ε dsGenerator
  let V := .ofLinearComb {v | l.IsKHighest dsAction ν v} ⟨0, by simp⟩ (by
    simp +contextual [smul_smul, mul_comm]) ⊓ W s; let b := stdOrthonormalBasis ℂ V
  -- `key x`: `ν.kTypeNormSq⁻¹ * ∫ k, conj (weightMinors ν k) * l.dsCoeff (x * k * x⁻¹) = ∑ i, |b i
  -- x| ^ 2`
  have key (x : USign ε) :
      (ν.kTypeNormSq : ℂ)⁻¹ *
        (∫ k : maxCompactU ε, conj (weightMinors ν k.val) * l.dsCoeff (x * k * x⁻¹ :) ∂haarK ε) =
      ∑ i, (b i).val.val.val x * conj ((b i).val.val.val x) := by
    let T := innerSL ℂ (hg.toL2 dsGenerator) ∘L rightRegularL2 x
    let φ := strongIntegral (haarK ε) fun k ↦ conj (weightMinors ν k) • T ∘L rightRegularL2 k
    have F : ∀ w, φ w = _ :=
      strongIntegral_apply _ _ fun _ ↦ by simpa using integrable_of_compactSpace
    let z t := ((φ.toLinearMap ∘ₗ hg.toL2).domRestrict (W t)).adjoint 1
    have H {s t y} hy (o : s ≤ t) : ⟪(z t).val, y⟫_ℂ = φ (hg.toL2 y) :=
      (LinearMap.adjoint_inner_left _ (⟨y, filtration_mono o hy⟩ : W t) 1).trans (by simp)
    have hZ t : l.IsKHighest _ ν (z t).val := mixedKTypeCoeffMap_isKHighest hν x t
    have vanishing (t : ℕ) (a : l.DsModule) (o : a ∈ W t) :
        ⟪(z s).val, a⟫_ℂ = φ (hg.toL2 a) := by
      have orthogonal := mem_orthogonal_filtration_of_casimirK s hi hw (z (s ⊔ t) - z s)
        (by simp only [map_sub, (hZ _).casimirK_eq_smul, smul_sub, ofReal_intCast]) hs
        (by
          rw [Submodule.mem_orthogonal']
          intro u hu
          simp only [inner_sub_left, H hu le_sup_left, H hu le_rfl, sub_self]) t
      have innerDifference := (Submodule.mem_orthogonal' _ _).1 orthogonal a o
      exact (sub_eq_zero.mp (by simpa only [inner_sub_left] using innerDifference)).symm.trans
        (H o le_sup_right)
    simpa only [← congr(hg.toL2 $(b.sum_repr' ⟨_, hZ s, (z s).property⟩)), Submodule.coe_inner,
      AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, map_sum, map_smul,
      ContinuousLinearMap.map_smulₛₗ,
      inner_conj_symm, Std.le_refl, H (b _).property.2,
      ↓fun i ↦ (F _).trans ((b i).property.1.integral_conj_weightMinors_smul
        isUnitaryRep_rightRegularL2 d hν T),
      ContinuousLinearMap.comp_apply, coe_innerSL_apply, k, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_comp,
      ContinuousLinearMap.toLinearMap_sum,
      ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_innerSL_apply,
      LinearMap.coe_comp,
      Function.comp_apply, LinearMap.sub_apply, ContinuousLinearMap.coe_coe, F, smul_apply,
      rep_apply_apply,
      dsGenerator_coe, dsCoeffSmooth_coe, Subgroup.coe_mul, InvMemClass.coe_inv, Units.val_mul,
      coe_units_inv,
      smul_eq_mul, LinearMap.coe_sum, LinearMap.coe_smul, coe_innerₛₗ_apply, Finset.sum_apply,
      Pi.smul_apply,
      by simpa using isUnitaryRep_rightRegularL2.form_apply_eq_form_inv_apply x⁻¹, Subtype.coe_eta,
      ← inner_conj_symm (rightRegularL2 x _), mul_assoc, ← mul_sum, sub_eq_zero, ne_eq,
      ofReal_eq_zero, kTypeNormSq_pos, T,
      ne_of_gt, not_false_eq_true, ← inv_mul_eq_iff_eq_mul₀] using
      hw.coeffMap_eq_zero hi (d.isCoeffMap (φ - innerSL ℂ (hg.toL2 (z s))))
        (fun g a ↦ (φ - _).le_opNorm_of_le (by simp [rightRegularL2]; rfl))
        (fun t a o ↦ by
          simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.coe_comp, Function.comp_apply,
            ContinuousLinearMap.coe_coe, map_one, one_apply_eq_self, sub_apply, coe_innerSL_apply]
          exact sub_eq_zero.mpr (vanishing t a o).symm)
        x⁻¹
  exact kType_multiplicity_of_character_expansion hν b key


end GRH
