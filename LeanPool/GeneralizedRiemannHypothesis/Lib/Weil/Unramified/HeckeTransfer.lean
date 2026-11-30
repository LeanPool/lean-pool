/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.Unramified.UniformiserScalar
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.DualPair.PairSumNegation
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.Lift.Arrow

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Commutativity of the spherical Hecke algebra of GL_n; Eichler commutation relation
(known result; see Lib.General.LinearAlgebra.ColumnLattices).

This file: Eichler commutation relation of Hecke polynomials through theta lifts at split places. -/

@[expose] public section

namespace GRH

open Matrix Fintype WeilData AutChar HeckeChar Valued Space G CharUnramifiedAt
open Finset hiding card

/-- Maximum principle: if v is bounded above, ∑|a_i| < l, and l·v(g) ≤ ∑|a_i|·v(r g i) for all g
(a finite sum), then v ≤ 0 everywhere. -/
lemma maximum_principle {G ι : Type*} [Fintype ι] {v} (hb : BddAbove (.range v)) {l} (a :
  ι → ℂ) (r : G → ι → G) (hl : ∑ i, ‖a i‖ < l) (h : ∀ g, l * v g ≤ ∑ i, ‖a i‖ * v (r g i)) g : v g ≤
  0 := by nlinarith [le_ciSup hb g, Real.mul_iSup_of_nonneg (hl.le.trans' (by positivity)) v ▸
  @ciSup_le _ _ _ ⟨g⟩ _ _ (by grw [h ·, le_ciSup hb, ← sum_mul])]

variable {E n m W Z : Type} [Field E] [CMType E] [Fintype n] [Fintype m] {w} [AddCommGroup W]
  [Module ℂ W] [AddCommGroup Z] [Module ℂ Z] {π : Representation ℂ (Gf E n) W} {a b : AutChar E} {k}
  (hk : card m = card n + k) (ha : CharUnramifiedAt a.baseChange.finPart w) (hb :
  CharUnramifiedAt b.baseChange.finPart w) (hw : w.IsSplit)

lemma FinPlace.q_eq_sqrt_sq : (w.q : ℂ) = √w.q ^ 2 := mod_cast by simp

lemma CharUnramifiedAt.apply_locFullIdele {χ} (h : CharUnramifiedAt (finPart χ) w) x :
  χ.1 (locFullIdele w x) =
  χ.atUnif w ^ (-(v x.1).log) := by simpa using! congr($(h.apply_locIdele_eq_zpow x).1)

lemma heckePolyOp_eq_sum {v} (hv : v ∈ sphericalAt π w) X : heckePolyOp π hw X v = ∑ U,
  heckePolyCoeff X U • π (atSplit hw (transposeGL (basicCosetRep U))) v ∧
  heckePolyOp π hw.star X v = ∑ U, heckePolyCoeff X U • π (atSplit hw (basicCosetRep U)⁻¹)
  v := by simp [heckePolyOp, heckePolyEval, ↓← mem_sphericalAt_iff, heckeSplit_star, *,
  heckeFun_basicDoubleCoset_inv, heckeSplit.eq_1 _ hw, heckeGL_eq_sum, sum_filter, smul_sum,
  sum_comm, heckePolyCoeff, card_ResField, le_card_of_mem_basicDoubleCoset (basicCosetRep_spec _).1]

@[simp] lemma HeckeChar.norm_atUnif (χ : HeckeChar E) w : ‖χ.atUnif w‖ = 1 := Circle.norm_coe _

/-- At a split place w of norm q, a vector fixed by the finite adelic unitary group of rank n is
spherical, and the Hecke polynomial acts on it by ∏_{l<n}(1 − q^l X). -/
lemma isSphericalWith_trivialHecke {v} (hv : ∀ g, π g v = v) : IsSphericalWith π hw
  (trivialHecke w.q (card n)) v := by simp [IsSphericalWith, heckePolyOp_eq_sum, *,
  ← sum_smul, by simpa [card_ResField] using q_binomial_submodule n (ResField w) ⊤]

include ha hw

lemma CharUnramifiedAt.det_maxCompactAt_eq_one {g s} (hg : g ∈ maxCompactAt n w) :
  a.1 (detFin s g) = 1 := by ext; erw [det_of_supportedOn, detOn_eq_prod, prod_singleton,
  ha.apply_locFullIdele] <;> simp_all [mem_intGL_iff_det.1 (mem_Kf_iff.1 ..)]


omit [Field E] [CMType E] ha hw in
private lemma transpose_inv_transposeGL {R n : Type*} [CommRing R] [Fintype n] (g : GL n R) :
    ((↑(transposeGL g)⁻¹ : Matrix n n R)ᵀ) = (↑g⁻¹ : Matrix n n R) :=
  Matrix.transpose_transpose _

omit ha hw in
private lemma sum_integral_transposeCosets (z : Matrix m n (LocField w))
    (weight : Submodule (ResField w) (m → ResField w) → ℂ) :
    (∑ U, if ∀ i j, v ((zᵀ * ((↑(transposeGL (basicCosetRep U))⁻¹ :
        Matrix m m (LocField w))ᵀ)) i j) ≤ 1 then weight U else 0) =
      if ∀ i j, z j i ∈ LocInt w then
        ∑ U, if U ≤ ((z.map residueOrZero)ᵀ).mulVecLin.ker then weight U else 0
      else 0 := by
  classical
  have criterion (U : Submodule (ResField w) (m → ResField w)) :
      (∀ i j, v ((zᵀ * (↑(basicCosetRep U)⁻¹ : Matrix m m (LocField w))) i j) ≤ 1) ↔
        (∀ i j, z j i ∈ LocInt w) ∧ U ≤ ((z.map residueOrZero)ᵀ).mulVecLin.ker := by
    simpa only [transpose_apply, mem_LocInt, (basicCosetRep_spec U).2, residueKer, transpose_map]
      using (v_mul_inv_le_one_iff (z := zᵀ) (basicCosetRep_spec U).1)
  simp only [transpose_inv_transposeGL, criterion]
  split_ifs with hz <;> simp [hz]

variable [WeilData E] {s t} {S : Space E n s} {T : Space E m t} {f p}
  (hf : (S.hom T).projOn {w} f = f)
include hb hf

/-- Let w be split, f vacuum at w, a, b unramified there. The Hecke sum at X of U(T), or U(S),
sends f to f named at w by `trivialHecke`(d − rk(x mod w), νX) on integral x; (d, ν) = (m,
a.frobValue n w), or (n, b.frobValue m w) (`AutChar.frobValue`). -/
lemma sum_heckePolyCoeff_smul_pairWeil X : let N d c :=
    (name _ {w} (residueDatum (fun _ ↦ w) fun x ↦ trivialHecke w.q (d - (x ()).rank)
    (X * c)) f); ∑ U, heckePolyCoeff X U • pairWeil S T a b ((1, 1), 1, atSplit hw (transposeGL
    (basicCosetRep U))) f = N (card m) (a.frobValue n w) ∧ ∑ U, heckePolyCoeff X U • pairWeil S T a
    b ((1, atSplit hw (basicCosetRep U)⁻¹), 1, 1) f = N (card n) (b.frobValue m w) := by
  nth_rw 2 3 [← hf]
  simp (disch := simp [*]) only [← name_boxIndicator, pairWeil_name_on, smul_name,
    ← _root_.sum_apply, ← map_sum, ← coe_singleton, detOn_eq_prod, frobValue, AutChar.spaceChar]
  constructor
  · congr with
    simp only [inv_pow, Subgroup.coe_mul, InvMemClass.coe_inv,
      SubmonoidClass.coe_pow, Gf.atPlace, atSplit, map_inv, star_inv, MonoidHom.mk'_apply,
      MonoidHom.coe_comp, Function.comp_apply, Gf.subtype_apply, map_mul, prod_mul_distrib,
      prod_singleton, evalAt_locGL, prod_inv_distrib, ne_eq, not_false_eq_true, evalAt_star_locGL,
      map_one, inv_one, mul_one, ContinuousMonoidHom.mul_apply, circleChar_inv_apply,
      ContinuousMonoidHom.pow_apply, Circle.coe_mul, apply_locFullIdele, atUnif,
      GeneralLinearGroup.val_det_apply, val_transposeGL, det_transpose, (basicCosetRep_spec _).1.2,
      WithZero.log_exp, neg_neg, zpow_natCast, Circle.coe_inv, Circle.coe_pow,
      charUnramifiedAt_upsilon, OneMemClass.coe_one, prod_const_one,
      one_pow, Circle.coe_one, div_one, Real.sqrt_eq_rpow, one_div, Real.one_rpow,
      Complex.ofReal_one, ideleAbs_locFullIdele, GeneralLinearGroup.det_ne_zero,
      norm_locField_eq_q_zpow, ← card_ResField, _root_.zpow_neg, Nat.cast_nonneg, pow_nonneg,
      Real.inv_rpow, ← Real.rpow_pow_comm, Complex.ofReal_inv, Complex.ofReal_pow, div_inv_eq_mul,
      coe_singleton, Gf.coe_inv, _root_.mul_inv_rev, inv_inv, Units.val_mul, Units.val_one,
      one_classical, Matrix.mul_one, boxIndicator_apply, mem_integralBox, matToVec, idem_mul_mem_Ô,
      Set.mem_singleton_iff, ← evalAt_apply, RingHom.map_matrix_mul, Matrix.map_mul,
      ← GeneralLinearGroup.val_map_apply, ← transpose_apply (_ * Matrix.map _ _), transpose_mul,
      forall_eq, transpose_one, Prod.forall, @forall_comm m, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_ite, mul_zero, residueDatum, forall_const, trivialHecke,
      ← rank_transpose (.map _ _), ↓card_sub_rank, map_pow, MonoidHom.mul_apply,
      MonoidHom.inv_apply, MonoidHom.pow_apply, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      ← q_binomial_submodule, sum_filter, hw, ha]
    case e_6 x =>
      let z : Matrix m n (LocField w) := (vecToMat x).map (evalAt w)
      let coefficient : ℂ :=
        (↑((finPart (baseChange a)) ((locIdele w) (uniformizer w))) : ℂ) *
          ((↑((finPart υ) ((locIdele w) (uniformizer w))) : ℂ) ^ card n)⁻¹ *
          (↑((Nat.card (ResField w) : ℝ) ^ (1 / 2 : ℝ)) : ℂ) ^ card n
      let weight (U : Submodule (ResField w) (m → ResField w)) := heckePolyCoeff (X * coefficient) U
      trans (∑ U, if ∀ i j, v ((zᵀ * ((↑(transposeGL (basicCosetRep U))⁻¹ :
          Matrix m m (LocField w))ᵀ)) i j) ≤ 1 then weight U else 0)
      · refine sum_congr rfl fun U _ ↦ ?_
        split_ifs <;> simp [weight, coefficient, heckePolyCoeff, ← pow_mul]
        ring
      · convert sum_integral_transposeCosets z weight using 1
        simp [z, coefficient, weight, vecToMat, Matrix.map_map, Matrix.map_apply, one_div]
  · congr with
    simp only [inv_pow, Subgroup.coe_mul, InvMemClass.coe_inv,
      SubmonoidClass.coe_pow, Gf.atPlace, MonoidHom.coe_comp, Function.comp_apply,
      Gf.subtype_apply, OneMemClass.coe_one, map_one, prod_const_one,
      ContinuousMonoidHom.mul_apply, circleChar_inv_apply, ContinuousMonoidHom.pow_apply, one_pow,
      inv_one, mul_one, Circle.coe_one, atSplit, map_inv, star_inv, MonoidHom.mk'_apply, inv_inv,
      map_mul, prod_mul_distrib, prod_inv_distrib, prod_singleton, evalAt_locGL, ne_eq,
      not_false_eq_true, evalAt_star_locGL, Circle.coe_mul, Circle.coe_inv, apply_locFullIdele,
      atUnif, GeneralLinearGroup.val_det_apply, (basicCosetRep_spec _).1.2, WithZero.log_exp,
      neg_neg, zpow_natCast, Circle.coe_pow, charUnramifiedAt_upsilon, one_div, _root_.mul_inv_rev,
      ideleAbs_locFullIdele, GeneralLinearGroup.det_ne_zero, norm_locField_eq_q_zpow,
      ← card_ResField, _root_.zpow_neg, Real.sqrt_eq_rpow,
      Real.one_rpow, Complex.ofReal_one, div_one, coe_singleton, Units.val_one,
      one_classical, Matrix.one_mul, Units.val_mul, boxIndicator_apply, mem_integralBox, matToVec,
      idem_mul_mem_Ô, Set.mem_singleton_iff, ← evalAt_apply, RingHom.map_matrix_mul,
      ← GeneralLinearGroup.val_map_apply, forall_eq, Prod.forall,
      @forall_comm m,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero,
      residueDatum, forall_const, trivialHecke, ↓card_sub_rank, map_pow,
      MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.pow_apply, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val, ← q_binomial_submodule, sum_filter, hw, hb]
    case e_6 x =>
      have localAction (U : Submodule (ResField w) (n → ResField w)) :
          GeneralLinearGroup.map (evalAt w) (↑(atSplit hw (basicCosetRep U))⁻¹ :
            GL n (𝔸f E)) = (basicCosetRep U)⁻¹ := by
        change (Gf.atPlace w) ((atSplit hw (basicCosetRep U))⁻¹) = (basicCosetRep U)⁻¹
        rw [map_inv, atPlace_atSplit]
      simp only [atSplit, MonoidHom.mk'_apply, map_inv, star_inv] at localAction
      simp only [localAction]
      let coefficient : ℂ :=
        (↑((finPart (baseChange b)) ((locIdele w) (uniformizer w))) : ℂ) *
          ((↑((finPart υ) ((locIdele w) (uniformizer w))) : ℂ) ^ card m)⁻¹ *
          (↑((Nat.card (ResField w) : ℝ) ^ (1 / 2 : ℝ)) : ℂ) ^ card m
      let z : Matrix m n (LocField w) := (vecToMat x).map (evalAt w)
      let weight (U : Submodule (ResField w) (n → ResField w)) := heckePolyCoeff (X * coefficient) U
      trans (∑ U, if ∀ i j, v ((z * (↑(basicCosetRep U)⁻¹ :
        Matrix n n (LocField w))) j i) ≤ 1 then weight U else 0)
      · refine sum_congr rfl fun U _ ↦ ?_
        split_ifs <;>
          simp [weight, coefficient, heckePolyCoeff, ← Real.rpow_pow_comm, ← pow_mul]
        ring
      · convert sum_integral_transposeCosets zᵀ weight using 1
        · simp [z, coefficient, weight, vecToMat, one_div, @forall_comm m]
        · simp [z, coefficient, weight, vecToMat, Matrix.map_map, Matrix.map_apply,
            one_div, ← transpose_map, @forall_comm m]
          rfl

include hk

/-- Hecke transfer: w split, ranks n of S, n + k of T, a, b unramified and f the vacuum at w, Λ
linear, Λ(ω(g,h)f) = π(g)ρ(h)Λf for finite g, h. Then Λf is K_w-fixed for π and ρ, and
P_w^ρ(X)Λf = ∏_{l<k}(1 − q^{l+n/2}χ_S(w)X)·P_{wBar}^π(q^{k/2}χ_Sχ_T⁻¹(w)X)Λf.

Known result: Commutativity of the spherical Hecke algebra of GL_n; Eichler commutation relation. -/
lemma hecke_transfer_of_equivariant (Λ : _ →ₗ[ℂ] W) π ρ (hΛ : ∀ g h,
  Λ (pairWeil S T a b ((1, g), 1, h) f) = π g (ρ h (Λ f))) : Λ f ∈ sphericalAt π w ∧
  Λ f ∈ sphericalAt ρ w ∧ ∀ X, heckePolyOp ρ hw X (Λ f) = trivialHecke w.q k (a.frobValue n w * X) •
  heckePolyOp π hw.star (w.q ^ k * a.frobValue n w / b.frobValue m w * X) (Λ f) := by
  simp only [mem_levelSpace, ← by simpa using And.intro (hΛ · 1) (hΛ 1), ← Prod.mk_one_one,
    SetLike.coe_mem, one_mem, pairWeil_eq_smul_of_projOn_eq {w}, detFin,
    det_maxCompactAt_eq_one _ hw, inv_one, mul_one, Circle.coe_one, one_smul,
    MonoidHom.one_apply, ← LinearMap.map_smul_of_tower, implies_true, heckePolyOp_eq_sum,
    ← map_sum, sum_heckePolyCoeff_smul_pairWeil, trivialHecke, ne_eq, not_false_eq_true,
    smul_name, true_and, hf, ha, hb, hk, hw]
  congr!
  simp only [add_comm, rank_le_card_width, Nat.add_sub_assoc, prod_range_add, funext_iff,
    residueDatum, Prod.forall, forall_const, Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero]
  have sqrtNonzero : (√(w.q : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.2 (Nat.cast_pos.mpr w.q_bounds.2.2.2))
  congr! 4 <;> simp [frobValue, atUnif, field, pow_add]

/-- Let w be split, ranks n of S, n + k of T, a, b unramified and f the vacuum at w, B bilinear,
ρ(h)B(f,v) = B(ω(g,h)f, π(g)v) for finite g, h, and v K_w-fixed. Then B(f,v) is K_w-fixed
and P_w^ρ(X)B(f,v) = ∏_{l<k}(1 − q^{l+n/2}χ_S(w)X)·B(f, P_w^π(q^{k/2}χ_Sχ_T⁻¹(w)X)v). -/
lemma hecke_transfer_of_pairing {ρ} {M : Submodule ℂ _} (B : M →ₗ[ℂ] W →ₗ[ℂ] Z) o (hB : ∀ g h v,
  ∃ Ψ, Ψ.1 = pairWeil S T a b ((1, g), 1, h) f ∧ ρ h (B ⟨f, o⟩ v) = B Ψ (π g v)) {v} (hv :
  v ∈ sphericalAt π w) : B ⟨f, o⟩ v ∈ sphericalAt ρ w ∧ ∀ X, heckePolyOp ρ hw X (B ⟨f, o⟩ v) =
  trivialHecke w.q k (a.frobValue n w * X) • B ⟨f, o⟩ (heckePolyOp π hw
  (w.q ^ k * a.frobValue n w / b.frobValue m w * X) v) := by
  obtain ⟨B, ⟨⟩⟩ := B.exists_extend
  have ⟨h, K, H⟩ := hecke_transfer_of_equivariant hk ha hb hw hf B (π.linHom 1) (.linHom 1 ρ)
    (by simp [DFunLike.ext_iff, by simpa using hB ·])
  use (congr($(K ·) v)), (by erw [← map_heckePolyOp (.applyₗ v) _ ?_, H ·,
    heckePolyOp_adjoint _ .applyₗ hv h] <;> simp)

/-- Let w be split, ranks n of S, n + k of T, a, b unramified and f the vacuum at w, f an arrow
e → e' (`IsArrow`). If y is spherical at w with Hecke eigenvalue p(X), so is its lift, with
∏_{l<k}(1 − q^{l+n/2}χ_S(w)X)·p(q^{k/2}χ_Sχ_T⁻¹(w)X). -/
lemma isSphericalWith_formLift {e e' y} (A : IsArrow (pairThetaKer S T a b) e e' f) (h :
  IsSphericalWith (S.formRep e) hw p y) : IsSphericalWith (T.formRep e') hw (fun X ↦ trivialHecke
  w.q k (a.frobValue n w * X) * p (w.q ^ k * a.frobValue n w / b.frobValue m w * X)) (formLift
  (pairThetaKer S T a b) e _ f y) := (hecke_transfer_of_pairing hk ha hb hw hf (.domRestrict _ ⊤) ⟨⟩
  (by simp [← A.formRep_formLift]) h.1).imp_right (by simp [h.2, mul_smul])

end GRH
