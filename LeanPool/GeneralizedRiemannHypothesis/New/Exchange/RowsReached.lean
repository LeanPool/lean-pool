/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Exchange.SteepParameters
public import LeanPool.GeneralizedRiemannHypothesis.New.Exchange.TriangleArrows

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Every row pairs with a restriction of explicit level. Every nonzero form of level g on the
indefinite U(Y_0) pairs nontrivially with the restriction of a real translate of a form on a unitary
group of rank one more, descended from a definite group at a principal level of explicit depth, so
the construction of crude rows reaches all rows. Nonvanishing periods via Poincaré series of deep
level and restriction results of Burger–Sarnak type are known. Related work: Prasad–Schulze-Pillot,
Generalised form of a conjecture of Jacquet, 2008; Harris, Testing rationality of coherent
cohomology of Shimura varieties, 2014; Muić, Fourier coefficients of automorphic forms and
integrable discrete series, 2015.

This file: Descent chain is the transpose of the lift chain, hence onto. Form orthogonal to
restrictions of explicit deep level from rank one more vanishes. -/

@[expose] public section

namespace GRH

open ComplexConjugate Finset Matrix MeasureTheory Space Submodule U

/-- For i ≤ m, let U be the lift of y from node (0, 0) to (0, i), each step weighted by
`Data.triangleOrder`, and ι_b = `Data.iotaPlus`. Then ∫ι_iφ·U = ∫ι₀φ·y for all φ; if i ≠ 0, U and
all ι_{i−1}φ have principal level `Data.triangleModulus`. -/
lemma Data.iotaPlus_adjoint_weightedChain {P} (D : Data P) z ϑ {i} (h : i ≤ D.m) y
    : let U := weightedChain (triangleOrder z) (D.triLift z) ϑ 0 i y; let ι := iotaPlus ϑ z
    (i ≠ 0 → (∀ φ u, (triangleModulus z ϑ).reductionK₀ u = 1 → formRep _ _ u.val (ι (i - 1) φ) = ι _
      φ) ∧ ∀ u, (triangleModulus z ϑ).reductionK₀ u = 1 → formRep _ _ u.val U = U) ∧ ∀ φ, ∫ g, ι i φ
      g * U g ∂(D.gridSpace ..).quotMeasure = ∫ g, ι 0 φ g * y g ∂(D.gridSpace ..).quotMeasure := by
  induction i with
  | zero => tauto
  | succ i ih =>
    have e := isEdgeFamily_grid id false (z := z) rfl bot_le
    simp only [(iotaPlus.eq_1 ..).trans (ite_eq_left h), i.succ_sub_one, ← ih (by omega)]
    refine ⟨fun _ ↦ ⟨fun _ u k ↦ ?_, fun u k ↦ ?_⟩, fun _ ↦ by
      erw [LinearMap.smul_apply, ← map_smul,
        e.isArrow_modDatum.1.integral_mul_formLift_swap e.isArrow_modDatum.2]
      congr! 2
      apply mul_right_comm⟩ <;> erw [LinearMap.map_smul]
      <;> [erw [e.isArrow_modDatum.2.formRep_formLift_of_eq_smul (pairWeil_modDatum_Kf _ _ _ _ _
      u 1 ..)]; erw [e.isArrow_modDatum.1.formRep_formLift_of_eq_smul (pairWeil_modDatum_Kf (k := 1)
      ..)]]
    · simp only [Nat.bot_eq_zero, id_eq, detFin, OneMemClass.coe_one, Prod.mk_one_one, map_one,
        one_mul, Circle.coe_inv, inv_one, Units.val_one, one_classical, Matrix.one_mul,
        one_apply_eq_self, LinearMap.coe_comp, Function.comp_apply]
      erw [(gridChar_hasWeight ..).apply_det_eq_charOfTamePart _, k] <;>
        cases z <;>
        simp only [Bool.not_false, Bool.not_true, Nat.add_one_sub_one, Units.val_one,
          one_classical, det_one, map_one, inv_one, Bool.toNat_false, Nat.add_zero, Nat.sub_zero,
          Matrix.mul_one, one_smul, Bool.toNat_true] <;>
        first | rfl | exact fun j hj ↦ (auxPair ..).tame_eq_one j (places_levelModulus.ge.mt hj)
    · simp only [Nat.bot_eq_zero, id_eq, detFin, OneMemClass.coe_one, Prod.mk_one_one, map_one,
        inv_one, mul_one, coe_units_inv, Units.val_one, one_classical, Matrix.mul_one,
        FunLike.coe_one_eq_id]
      erw [(gridChar_hasWeight ..).apply_det_eq_charOfTamePart _, k] <;>
        cases z <;>
        simp only [Bool.not_false, Bool.not_true, Nat.bot_eq_zero, Units.val_one, one_classical,
          det_one, map_one, Bool.toNat_false, Nat.add_zero, Nat.sub_zero, inv_one, Matrix.one_mul,
          one_smul, Bool.toNat_true] <;>
        first | rfl | exact fun j hj ↦ (auxPair ..).tame_eq_one j (places_levelModulus.ge.mt hj)

/-- The untwisted descent `Data.iotaPlus` from Z_{m,0} to Z_{0,0} (nodes (0, m) and (0, 0) of the
grid Z, `Data.gridSpace`) is onto on forms of principal level
`Data.gridLevelGen`. -/
lemma Data.gridLevelForms_eq_map_iotaPlus {P} (D : Data P) : D.gridLevelForms 0 = (D.gridLevelForms
  _).map (D.iotaPlus 1 _ 0) := have : Module.Finite ℂ (D.gridLevelForms D.m) := (finite_levelSpace
    (isConjKernelPair_gridKernel (by simp) _).1 ⟨_, isOpen_principalLevel Fact.out⟩)
  (sup_orthogonal_inf_of_hasOrthogonalProjection
    (K₁ := (D.gridLevelForms _).map (D.iotaPlus 1 _ 0)) (K₂ := D.gridLevelForms 0)
    (map_le_iff_le_comap.2 fun _ _ ⟨k, h⟩ ↦
    (((D.iotaPlus_adjoint_weightedChain _ 1 D.nat_le_of_hasLogBound 0).1 one_ne_zero).1 _ ⟨k,
    h.1⟩ ((Modulus.mem_principalLevel_iff gridModulus_one_ideal _).1 h)).trans
    (by simp))).symm.trans (sup_of_le_left (bot_le.trans' fun z ⟨hz, hy⟩ ↦ by
    let y : triBase .. := ⟨conjForm (isConjKernelPair_gridKernel (by simp) true).2 z,
      mem_levelSpace_formRep_iff.2 (by simp [mem_levelSpace_formRep_iff.1 hy · ·])⟩; have ⟨L, H⟩ :=
      D.iotaPlus_adjoint_weightedChain true 1 le_rfl y; rw [iotaPlus] at H; simp only
        [lt_self_iff_false, ↓reduceIte, Pi.single_eq_same, LinearMap.id_coe, id_eq] at H
    exact Subtype.ext (star_eq_zero.1
      congr($((exists_isTriangle ..).choose_spec.eq_zero_of_weightedChain _ 0 (by omega) y
      (inner_self_eq_zero.1 ((H (conjForm (isConjKernelPair_gridKernel (by simp) false).2 _)).trans
      (congr(integral _ $(mul_comm ..)).trans (inner_eq_zero_symm.1 (hz _ ⟨_,
      mem_levelSpace_formRep_iff.2 fun k h g ↦ congrArg (star <| · g) ((L NeZero.out).2 ⟨k,
      h.1⟩ ((Modulus.mem_principalLevel_iff gridModulus_one_ideal _).1 h)), rfl⟩)))))).val))))

open Norms.L2Operator

attribute [-simp] MulMemClass.coe_mul Subgroup.coe_mul

attribute [local simp] prod_eq_zero_iff prod_pos dsKernel abs_of_pos typeKernel mul_assoc ne_of_gt

private lemma norm_le_half_of_period_zero {P : Parameters} {D : Data P} (n : Type)
    [Fintype n] [Nonempty n] {s : n → ℤˣ} {V : Space D.E n s}
    (A : ℕ) {N : ℕ} (β : ℝ) {m : ℝ} {l : NumberField.InfinitePlace D.E → HCParam s}
    (hA : 8 * (Fintype.card n + 1) ^ 2 < A) (hA' : 2 * D.f * (Fintype.card n + 1) + 2 ≤ A)
    (hc : ↑D.gProd * cuspConst D.E n D.cycloConductor ^ 2 ≤ β) (fβ : ↑D.f ≤ β)
    (hR : ∀ w, m ^ (3 * Fintype.card n + 2) ≤ ‖Φ w D.gridLevelGen.val‖)
    (ω : GInf D.E (s ⊕ᵥ 1)) (c : ∀ w, ‖(ω w).val.val‖ ^ 2 ≤ β)
    (b : 16 ≤ β) (ke : IsCuspKernel (4 * A) (typeKernel l s))
    (hg : ∀ w, (l w).HasLargeGap (4 * A))
    {l' : NumberField.InfinitePlace D.E → HCParam (s ⊕ᵥ 1)}
    (hg' : ∀ w, (l' w).HasLargeGap (2 * A))
    (H : ∀ w, volume.real {r : USign s | ‖r.val.val - 1‖ ≤ 1} ≤
      β ^ N * ‖∫ r : USign s, (l w).dsCoeff r *
        conj ((toHCParam (s ⊕ᵥ 1) (l' w)).dsCoeff ((ω w)⁻¹ * inl s 1 r * ω w).val.val)‖)
    (bm : β ≤ m)
    (p : ∀ (w : NumberField.InfinitePlace D.E) (g : USign s),
      ‖(l w).dsCoeff g‖ ≤ (2 / ‖g.val.val‖) ^ (4 * A))
    (I : Integrable (fun x : GInf D.E s ↦ ∏ i, (l i).formalDegree * (2 / ‖(x i).val.val‖) ^ (2 *
        A)))
    (J : (∫ x : GInf D.E s, ∏ i, (l i).formalDegree * (2 / ‖(x i).val.val‖) ^ (2 * A)) ≤
      m / (16 * β) / (β ^ N * (2 * β) ^ (3 * A)) ^ D.f)
    (y : G D.E s → ℂ) (hy : V.IsForm (typeKernel l s) y)
    (h0 : ∀ φ ∈ levelSpace ((V.sum (signedSpace (n := Unit) D.E 1)).formRep
      (typeKernel (E := D.E) l' (s ⊕ᵥ 1))) (principalLevel (n ⊕ Unit) D.gridLevelGen),
      V.petersson y (fun x ↦ φ (G.sum (x, 1) * (ω, 1))) = 0)
    (k : ∀ a, D.piGBar ∣ a → ∀ t ∈ principalLevel n a, ∀ g : G D.E s,
      y (g * (1, t)) = y g)
    (S : ℝ) (hS : ∀ x, ‖y x‖ ≤ S) (x : G D.E s)
    (z : (m⁻¹ ^ 2 / (↑D.gProd * cuspConst D.E n D.cycloConductor ^ 2)) ^ Fintype.card n ≤
      (V.move x).firstMinimum) :
    ‖y x‖ ≤ S / 2 := by
  let v := (volume : Measure (USign s)).real {r | ‖r.val.val - 1‖ ≤ 1}
  have vPositive : 0 < v := ENNReal.toReal_pos
    (measure_sublevel_ne_zero (ν := volume) (f := fun r : USign s ↦ ‖r.val.val - 1‖))
    (measure_ball_ne_top_of_isProperMap volume (j := MonoidHom.id (USign s)) isProperMap_id 1)
  have r : 2 ≤ β := by linarith only [b]
  have sixteen : 16 ≤ m := b.trans bm
  have sNonneg : 0 ≤ S := (norm_nonneg _).trans (hS x)
  have F α := (norm_poincare_period_sub_le hy.toIsAutomorphic hS Fact.out
      (k _ D.piGBar_dvd_gridLevelGen) hR hA'
    hA hg' (by bound) x (by
    grw [← z, hc, bm] <;> simp [field, div_pow, NeZero.pos, (one_le_cuspConst ..).trans_lt']
    ring_nf; rfl) (fβ.trans bm) (by bound) ω α).imp_right (·.trans_eq' (congrArg (‖· - _‖)
    ((exists_kernel_form _ (isCuspKernel_typeKernel hg') (G.sum (x, 1) * (α, 1))⁻¹ _).elim fun Q
    hQ ↦ by simpa [↓conj_petersson, hQ, petersson, tsum_mul_left, ↓tsum_mul_right] using!
    congrArg conj (h0 _ Q.property))))
  have T := (congrArg _ (integral_mul_realConv hy.isBoundedMeasurable (F ω).1
      ke.toIsIdempotentKernel.integrable
    (x * ⟨·, 1⟩))).ge.trans (norm_integral_le_of_norm_le
    (I.mul_const (((2 * β) ^ (3 * A) * v) ^ D.f * S * 10 / m)) (.of_forall fun u ↦ ?_))
  · simp_rw [hy.realConv_translate ke, ← mul_assoc, integral_mul_const, norm_mul] at T
    have integralProduct :
        (∫ x : GInf D.E s,
          (∏ w, conj ((l' w).dsCoeff ((ω w)⁻¹ *
            inl s 1 (x w) * ω w).val.val)) *
            (conj (typeKernel l s x) / typeKernel l s 1)) =
        ∏ w, ∫ r : USign s, (l w).dsCoeff r *
          conj ((toHCParam (s ⊕ᵥ 1) (l' w)).dsCoeff ((ω w)⁻¹ * inl s 1 r * ω w).val.val) := by
      rw [← integral_fintype_prod_volume_eq_prod]
      congr 1
      funext x
      simp [field]
    have T := T.trans (mul_le_mul_of_nonneg_right J (by positivity))
    simp only [Pi.mul_apply, Function.comp_apply, Pi.one_apply, one_mul] at T
    rw [integralProduct] at T
    have βPositive : 0 < β := lt_of_lt_of_le (by norm_num) b
    grw [norm_prod, ← (div_le_iff₀' (pow_pos βPositive _)).2 (H _)] at T
    simp only [fieldLe, prod_div_distrib, prod_const, card_univ, mul_pow, mul_assoc] at T
    apply (le_div_iff₀ (by norm_num)).2
    calc
      ‖y x‖ * 2 ≤ ‖y x‖ * (16 * β / 10) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ (by norm_num)).2 (by
          calc
            (2 : ℝ) * 10 ≤ 16 * 16 := by norm_num
            _ ≤ 16 * β := mul_le_mul_of_nonneg_left b (by norm_num))) (norm_nonneg _)
      _ = (‖y x‖ * 16 * β) / 10 := by ring
      _ ≤ S := (div_le_iff₀ (by norm_num)).2 (by simpa [mul_comm] using T)
  obtain ⟨F, _⟩ := (F (inl .. ∘ u * ω)).2, (le_prod_opNorm u).1
  rw [realConv, ← integral_mul_left_eq_self _ u] at F
  simp only [Pi.mul_apply, Function.comp_apply, _root_.mul_inv_rev, map_comp_mul, Pi.one_apply,
    one_mul, mul_assoc, inv_mul_cancel_left, Subgroup.coe_mul, InvMemClass.coe_inv, Units.val_mul,
    coe_units_inv, val_inl_apply_coe, Complex.real_smul, zero_sub, norm_neg, Complex.norm_mul,
    Complex.norm_real, Real.norm_eq_abs, measureReal_nonneg, abs_of_nonneg, prod_mul_distrib,
    prod_const, card_univ, measureReal_pos_of_isLevel, mul_le_mul_iff_right₀, typeKernel, dsKernel,
    realConv, Prod.mk_mul_mk, mul_one, norm_prod, formalDegree_pos, abs_of_pos, RCLike.norm_conj,
    mem_univ, imp_self, implies_true, prod_pos] at F ⊢
  grw [F, p, b, norm_mul_le]; simp only [norm_fromBlocks, norm_one, mul_assoc, ← sq]; grw [c]
  simp [field, div_pow, prod_pow, one_le_norm]
  ring_nf
  exact le_of_eq (by dsimp [v]; ac_rfl)

private lemma norm_sub_le_half_of_near_identity {P : Parameters} {D : Data P} (n : Type)
    [Fintype n] [Nonempty n] {s : n → ℤˣ} {V : Space D.E n s}
    (A : ℕ) {L N : ℕ} (β : ℝ) {m : ℝ} {l : NumberField.InfinitePlace D.E → HCParam s}
    (hl : ∀ w i, |l w i| ≤ L) (hβ : 2000 * (↑(Fintype.card n) + ↑L + 1) ^ 6 ≤ β)
    (fβ : ↑D.f ≤ β) (b : 16 ≤ β) (bm : β ≤ m) (ke : IsCuspKernel (4 * A) (typeKernel l s))
    (hg : ∀ w, (l w).HasLargeGap (4 * A))
    (p : ∀ (w : NumberField.InfinitePlace D.E) (g : USign s),
      ‖(l w).dsCoeff g‖ ≤ (2 / ‖g.val.val‖) ^ (4 * A))
    (I : Integrable (fun x : GInf D.E s ↦ ∏ i, (l i).formalDegree * (2 / ‖(x i).val.val‖) ^ (2 *
        A)))
    (J : (∫ x : GInf D.E s, ∏ i, (l i).formalDegree * (2 / ‖(x i).val.val‖) ^ (2 * A)) ≤
      m / (16 * β) / (β ^ N * (2 * β) ^ (3 * A)) ^ D.f)
    (y : G D.E s → ℂ) (hy : V.IsForm (typeKernel l s) y)
    (S : ℝ) (hS : ∀ x, ‖y x‖ ≤ S) (x : G D.E s) (u : GInf D.E s) (h : dist u 1 ≤ m⁻¹ ^ 2) :
    ‖y (x * (u, 1)) - y x‖ ≤ S / 2 := by
  have r : 2 ≤ β := by linarith
  have sixteen : 16 ≤ m := b.trans bm
  have sNonneg : 0 ≤ S := (norm_nonneg _).trans (hS x)
  have j g := hy.isBoundedMeasurable.integrable_mul_comp ke.toIsIdempotentKernel.integrable (g *
      ⟨·, 1⟩)
  grw [← hy.realConv_eq ke.toIsIdempotentKernel.integrable, realConv, realConv,
      ← integral_mul_left_eq_self _ u⁻¹, ← integral_sub
    ((j _).comp_mul_left _) (j _), norm_integral_le_of_norm_le (((I.comp_mul_left u⁻¹).add
    I).mul_const (β / m * S)) (.of_forall fun r ↦ ?_), integral_mul_const, integral_add'
    (I.comp_mul_left _) I, (integral_mul_left_eq_self ..).trans_le J, J, div_le_self]
  on_goal 1 => field_simp; linarith
  any_goals bound
  on_goal 1 =>
    simp only [typeKernel, dsKernel, Pi.mul_apply, Pi.inv_apply, prod_mul_distrib, mul_assoc,
      Prod.mk_mul_mk, mul_inv_cancel_left, mul_one, ← mul_sub, ← sub_mul, Complex.norm_mul,
      norm_prod, Complex.norm_real, Real.norm_eq_abs, formalDegree_pos, abs_of_pos, Pi.add_apply,
      ← mul_add, mem_univ, imp_self, implies_true, prod_pos, mul_le_mul_iff_right₀]
    grw [hS, ← mul_assoc]; gcongr
    nth_grw 1 [← sq_le_sq₀, sq, (?_ : ‖_‖ ≤ β * (β * m⁻¹ ^ 2)), norm_sub_le]
    on_goal 1 =>
      simp only [inv_pow, norm_prod, RCLike.norm_conj, mul_assoc]
      grw [p, p, ← sub_nonneg]; simp_rw [prod_pow]; ring_nf
  all_goals try positivity
  apply ((ContinuousMultilinearMap.mkPiAlgebra ℂ _ ℂ).norm_image_sub_le ..).trans
  gcongr
  on_goal 1 =>
    grw [fβ, pow_le_one₀] <;> simp [pi_norm_le_iff_of_nonempty, norm_dsCoeff_le_one]
  simp_rw [pi_norm_le_iff_of_nonempty, Pi.sub_apply, ← dsCoeff_inv, _root_.mul_inv_rev, inv_inv]
  intro
  grw [norm_dsCoeff_sub_le (hl _), ← dist_eq_norm, ← hβ, ← h, ← dist_le_pi_dist u 1 ‹_›]; bound

/-- Under gap, size and matrix coefficient bounds there is a real g such that a form y of type l,
principal level `Data.chosenLevel`, on V vanishes if orthogonal to x ↦ φ((x⊕1)g) for all φ of type
l′, level K(`Data.gridLevelGen`), on V ⊕ ⟨1⟩. -/
lemma eq_zero_of_petersson_restrict_eq_zero {P : Parameters} {D : Data P} (n : Type) [Fintype n]
  [Nonempty n] {s : n → ℤˣ} {V : Space D.E n s} (A : ℕ) {L N : ℕ} (β : ℝ) {m : ℝ} {t :
  n ⊕ Unit → ℤˣ} {l : _ → HCParam s} {l' : _ → HCParam t} {e : s ⊕ᵥ 1 = t} (hg : ∀ w,
  (l w).HasLargeGap (4 * A)) (hg' : ∀ w, (l' w).HasLargeGap (2 * A)) (hl : ∀ w i, |l w i| ≤ L)
  (hA : 8 * (Fintype.card n + 1) ^ 2 < A) (hN : N < A) (hA' : 2 * D.f * (Fintype.card n + 1) + 2 ≤
  A) (hc : D.gProd * cuspConst D.E n D.cycloConductor ^ 2 ≤ β) (hβ : 2000 *
  (Fintype.card n + L + 1) ^ 6 ≤ β) (fβ : D.f ≤ β) (hm : β ^ (20 * A * (D.f + 1)) ≤ m) (hR : ∀ w,
  m ^ (3 * Fintype.card n + 2) ≤ ‖Φ w D.gridLevelGen.val‖) (H : ∀ w, ∃ ω : USign _,
  ‖ω.val.val‖ ^ 2 ≤ β
  ∧ volume.real {r : USign s | ‖r.val.val - 1‖ ≤ 1} ≤ β ^ N * ‖∫ r : USign s, (l w).dsCoeff r * conj
  ((toHCParam (s ⊕ᵥ 1) (l' w)).dsCoeff (ω⁻¹ * inl s 1 r * ω).val.val)‖) : ∃ g, ∀ y ∈ levelSpace
  (V.formRep (typeKernel l s)) D.chosenLevel, (∀ φ ∈ levelSpace (((V.sum (signedSpace ..)).reindex
  (.refl _) e).formRep (typeKernel l' t)) (principalLevel _ D.gridLevelGen), V.petersson y
  (fun x ↦ φ (G.reindex (.refl _) e (.sum (x, 1)) * (g, 1))) = 0) → y.val = 0 := by
  choose ω c H using H
  obtain ⟨rfl, b : 16 ≤ β, ke⟩ := e, hβ.trans' (mod_cast by lia), isCuspKernel_typeKernel hg
  obtain ⟨bm : β ≤ m, r : 2 ≤ β⟩ := by grw [← hm]; bound, by bound
  let v := (volume : Measure (USign s)).real {r | ‖r.val.val - 1‖ ≤ 1}
  choose p I J using fun w ↦ And.intro (norm_dsCoeff_le_pow (hg w) (by bound))
    (integral_tail_le (hl w) (2 * A) (by lia))
  have sixteen : 16 ≤ m := b.trans bm
  have vPositive : 0 < v := ENNReal.toReal_pos
    (measure_sublevel_ne_zero (ν := volume) (f := fun r : USign s ↦ ‖r.val.val - 1‖))
    (measure_ball_ne_top_of_isProperMap volume (j := MonoidHom.id (USign s)) isProperMap_id 1)
  have I : Integrable _ volume := .fintype_prod I
  have J := (integral_fintype_prod_volume_eq_prod _).trans_le
    (prod_le_prod₀ (by delta formalDegree; positivity [·, ·]) fun w _ ↦ J w)
  have powerBound :
      (∏ _w : NumberField.InfinitePlace D.E,
        (8 : ℝ) * (2000 * ((Fintype.card n : ℝ) + L + 1) ^ 6) ^
          (2 * Fintype.card n ^ 2) *
          2 ^ (2 * A)) ≤
          m / (16 * β) / (β ^ N * (2 * β) ^ (3 * A)) ^ D.f := by
    as_aux_lemma =>
      grw [← hm, hβ, b, (by bound : 8 ≤ β), r]
      simp only [← pow_succ', ← pow_add, prod_const, card_univ, ← pow_mul, mul_assoc, ← sq, fieldLe]
      gcongr <;> nlinarith
  have J := J.trans powerBound
  refine ⟨ω, fun ⟨y, hy⟩ hK h0 ↦ have k a (h : _ ∣ a) :=
      (mem_levelSpace_formRep_iff.1 hK · <| D.principalLevel_le_chosenLevel h ·)
    funext (norm_le_zero_iff.1 <| le_of_halving hy.bounded.choose_spec le_rfl (fun S _ hS x ↦ .inl
    ((le_or_gt ..).elim (fun z ↦ ?_)
      (IsForm.norm_le_of_firstMinimum_lt hy ke P.cycloConductor_mem_different NeZero.out (k _ ⟨_,
    D.piGBar_mul_star.symm⟩) (δ := m⁻¹ ^ 2) (by bound) (by bound) · fun u h ↦ ?_))) ·)⟩
  · exact norm_le_half_of_period_zero n A β hA hA' hc fβ hR ω c b ke hg hg' H bm
      (fun w g ↦ p w g) I J y hy h0 k S hS x z
  · exact norm_sub_le_half_of_near_identity n A β hl hβ fβ b bm ke hg
      (fun w g ↦ p w g) I J y hy S hS x u h

private lemma card_grid_row {P} (D : Data P) : Fintype.card (D.Y 0) = D.r := by
  rw [BlockIndex.card, zero_mul, add_zero, D.card_rowIndex]

private lemma grid_level_norm_bound {P} (D : Data P) (w : NumberField.InfinitePlace D.E) :
    ((√(D.gProd : ℝ) ^ ⌈D.x⌉₊) ^ (20 * D.r ^ 4 * (D.f + 1))) ^
      (3 * Fintype.card (D.Y 0) + 2) ≤ ‖Φ w D.gridLevelGen.val‖ := by
  have square : ‖Φ w (D.piGBar : D.E)‖ ^ 2 = (D.gProd : ℝ) := by
    have h := congrArg (fun x : NumberField.RingOfIntegers D.E ↦ ‖Φ w (x : D.E)‖)
      D.piGBar_mul_star
    simpa [map_mul, norm_mul, sq] using h
  have normValue := congrArg Real.sqrt square
  rw [Real.sqrt_sq (norm_nonneg _)] at normValue
  change _ ≤ ‖Φ w ((D.piGBar : D.E) ^ D.b₁)‖
  rw [map_pow, norm_pow, normValue, ← pow_mul, ← pow_mul]
  apply pow_le_pow_right₀ D.le_of_hasLogBound
  rw [card_grid_row]
  simpa only [Nat.mul_assoc] using
    (D.nat_le_of_hasLogBound : ⌈D.x⌉₊ * (20 * D.r ^ 4 * (D.f + 1)) * (3 * D.r + 2) ≤ D.b₁)

private lemma grid_restriction_norm_bound {P} (D : Data P) (w : NumberField.InfinitePlace D.E) :
    ((Fintype.card (D.Y 0 ⊕ Unit) : ℝ) ^ 2 *
      (6 * (D.w 0 w : ℝ)) ^ (2 * D.ϱ + 2 + false.toNat + (2 * D.ϱ + 2 + false.toNat + 1))) ^ 2 ≤
        √(D.gProd : ℝ) ^ ⌈D.x⌉₊ := by
  have o := pow_right_mono₀ (D.le_of_hasLogBound : 1 ≤ √D.gProd)
  have index : 10 * D.m ≤ ⌈D.x⌉₊ := D.nat_le_of_hasLogBound
  have largeScale := D.hasLogLower_of_le (o index)
  simp only [Fintype.card_sum, Fintype.card_unit, card_grid_row, Bool.toNat_false,
    add_zero, ← D.m_eq_two_mul_varrho_add_two]
  refine D.le_of_hasLogBound ?_
  have xPositive : 0 < D.logX := by nlinarith [(Data.c_ge (P := P)).1, D.scale.1, D.scale.2.1]
  have xOnePositive : 0 < D.logX₁ := by linarith [D.scale.2.2.1]
  have logPositive : 0 < D.logB := by linarith [D.scale.2.2.2.1]
  have logLarge : 100 ≤ D.logB := by
    nlinarith [(Data.c_ge (P := P)).1, D.scale.1, Real.log_le_sub_one_of_pos logPositive]
  have small : 5 * D.logX + 3 ≤ D.logB := by
    linarith [D.scale.2.2.1, D.scale.2.2.2.1]
  have mLarge : (1 : ℝ) ≤ D.m := by exact_mod_cast (show 1 ≤ D.m from by have := D.le_m; omega)
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat]
  grw [max_le small (show (1 : ℝ) ≤ D.logB by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.2 mLarge) logPositive.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) D.m) (sub_nonneg.2 logLarge)]

private lemma grid_row_gap_bounds {P} (D : Data P) :
    gapThreshold (D.Y 0) (4 * D.r ^ 4) ≤ D.h ∧
      gapThreshold (D.Y 0 ⊕ Unit) (2 * D.r ^ 4) ≤ D.h ∧
      gapThreshold (D.Y 0) (D.r ^ 7) ≤ D.h ∧
      gapThreshold (D.Y 0 ⊕ Unit) (D.r ^ 7) ≤ D.h := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp only [gapThreshold, Fintype.card_sum, Fintype.card_unit, card_grid_row,
      Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    exact D.le_of_hasLogBound

private lemma grid_row_rank_bounds {P} (D : Data P) :
    8 * (Fintype.card (D.Y 0) + 1) ^ 2 < D.r ^ 4 ∧
      20 * (Fintype.card (D.Y 0) + Fintype.card (D.Y 0 ⊕ Unit)) ^ 2 < D.r ^ 4 ∧
      2 * D.f * (Fintype.card (D.Y 0) + 1) + 2 ≤ D.r ^ 4 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals simp only [card_grid_row, Fintype.card_sum, Fintype.card_unit]
  · exact D.nat_lt_of_hasLogBound
  · exact D.nat_lt_of_hasLogBound
  · exact D.nat_le_of_hasLogBound

private lemma grid_row_cusp_bound {P} (D : Data P) :
    (D.gProd : ℝ) * cuspConst D.E (D.Y 0) D.cycloConductor ^ 2 ≤
      √(D.gProd : ℝ) ^ ⌈D.x⌉₊ := by
  have mono := pow_right_mono₀ (D.le_of_hasLogBound : 1 ≤ √D.gProd)
  have := D.hasLogLower_of_le (mono (D.nat_le_of_hasLogBound : 3 ≤ ⌈D.x⌉₊))
  simp only [cuspConst, card_grid_row]
  exact D.le_of_hasLogBound

private lemma grid_row_scale_bounds {P} (D : Data P) :
    let b := √(D.gProd : ℝ) ^ ⌈D.x⌉₊
    2000 * ((Fintype.card (D.Y 0) : ℝ) + ↑⌈20 * D.b⌉₊ + 1) ^ 6 ≤ b ∧
      (D.f : ℝ) ≤ b ∧ (10 : ℝ) ^ 12 ≤ b ∧
      (Fintype.card (D.Y 0) : ℝ) + Fintype.card (D.Y 0 ⊕ Unit) + ↑⌈20 * D.b⌉₊ ≤ b := by
  let mono := pow_right_mono₀ (D.le_of_hasLogBound : 1 ≤ √D.gProd)
  have := D.hasLogLower_of_le (mono (D.nat_le_of_hasLogBound : 3 ≤ ⌈D.x⌉₊))
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [card_grid_row]
    exact D.le_of_hasLogBound
  · exact D.le_of_hasLogBound
  · exact D.le_of_hasLogBound
  · simp only [Fintype.card_sum, card_grid_row, Fintype.card_unit, Nat.cast_add, Nat.cast_one]
    exact D.le_of_hasLogBound

private lemma grid_row_laplace_scale {P} (D : Data P) :
    (10 : ℝ) ^ 30 * (((Fintype.card (D.Y 0) : ℝ) + Fintype.card (D.Y 0 ⊕ Unit)) ^ 2 *
      Real.log (√(D.gProd : ℝ) ^ ⌈D.x⌉₊)) ^ 3 ≤ (D.r ^ 7 : ℕ) := by
  simp only [Fintype.card_sum, Fintype.card_unit, card_grid_row, Nat.cast_add, Nat.cast_one]
  exact D.le_of_hasLogBound

/-- There is a real point g of U(Z_{0,0}) such that a form y of level g₀g₁ on Y₀ vanishes if it is
orthogonal to x ↦ φ((x ⊕ 1)g) for all forms φ of principal level `Data.gridLevelGen` on
Z_{0,0} = Y₀ ⊕ ⟨1⟩.

Every row pairs with a restriction of explicit level. -/
lemma Data.eq_zero_of_orthogonal_gridLevelForms {P} (D : Data P) : ∃ g,
  ∀ y ∈ D.principalForms (D.spaceY 0), (∀ φ ∈ D.gridLevelForms 0, (spaceY ..).petersson y (fun x ↦
  φ (G.reindex (.refl _) D.gridSigns_zero.symm (.sum (x, 1)) * (g, 1))) = 0) → y.val = 0 := by
  choose e S using D.exists_isSteep
  obtain ⟨o, a⟩ := pow_right_mono₀ (D.le_of_hasLogBound : 1 ≤ √D.gProd),
    (D.abs_gridParam_le (z := ·) · bot_le bot_le)
  have := D.hasLogLower_of_le (o (D.nat_le_of_hasLogBound : 3 ≤ ⌈D.x⌉₊))
  obtain ⟨rowGap, restrictionGap, rowLaplaceGap, restrictionLaplaceGap⟩ := grid_row_gap_bounds D
  obtain ⟨rowRank, restrictionRank, rankPlaces⟩ := grid_row_rank_bounds D
  obtain ⟨scaleRank, scalePlaces, scaleConstant, scaleRestriction⟩ := grid_row_scale_bounds D
  refine eq_zero_of_petersson_restrict_eq_zero (D.Y 0) (D.r ^ 4) (√D.gProd ^ ⌈D.x⌉₊)
    (D.hasGap_signsY_paramW · |>.mono ?rowGap)
    (D.hasGap_gridParam · .. |>.neg.mono ?restrictionGap) (a false)
    ?rowRank ?restrictionRank ?rankPlaces ?cuspBound ?scaleRank ?scalePlaces le_rfl
    ?levelBound fun w ↦ .imp (fun ω ⟨c, T, A⟩ ↦
      have b := le_trans (by grw [c]) ?restrictionNorm
      ⟨b, (T.laplace_method (h := D.r ^ 7) _ ((hasGap_gridParam ..).mono ?rowLaplaceGap)
        ((D.gridSigns_zero ▸ hasGap_gridParam ..).neg.mono ?restrictionLaplaceGap)
        D.le_of_hasLogBound
        (a false w) ((abs_neg _).trans_le <| a true w ·) ?scaleConstant ?scaleRestriction
        ?laplaceScale isProperMap_id ?continuity fun s o ↦ by
          grw [eq_add_of_sub_eq (A s), norm_add_le, norm_mul₃_le, ← b, U.norm_inv,
            norm_fromBlocks, o]
          simp [sq]).trans_eq congr(_ * ‖$(?integral)‖)⟩)
    ((S _ w).exists_isTwoFactor_restriction (by grind)
      (D.gridSigns_zero ▸ S ..) (D.gridSigns_zero ▸ hasGap_gridParam ..) D.le_of_hasLogBound)
  case rowGap => exact rowGap
  case restrictionGap => exact restrictionGap
  case rowRank => exact rowRank
  case restrictionRank => exact restrictionRank
  case rankPlaces => exact rankPlaces
  case cuspBound => exact grid_row_cusp_bound D
  case scaleRank => exact scaleRank
  case scalePlaces => exact scalePlaces
  case levelBound => exact grid_level_norm_bound D
  case restrictionNorm => exact grid_restriction_norm_bound D _
  case rowLaplaceGap => exact rowLaplaceGap
  case scaleConstant => exact scaleConstant
  case scaleRestriction => exact scaleRestriction
  case laplaceScale => exact grid_row_laplace_scale D
  case continuity =>
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.prod_apply, MonoidHom.id_apply,
      MonoidHom.coe_comp, MonoidHom.coe_ofClass, Function.comp_apply, MulAut.conj_symm_apply,
      mul_assoc]
    fun_prop
  case integral =>
    simp only [HCParam.laplaceIntegrand, MulEquiv.toMonoidHom_eq_coe, MonoidHom.prod_apply,
      MonoidHom.id_apply, MonoidHom.coe_comp, MonoidHom.coe_ofClass, Function.comp_apply,
      MulAut.conj_symm_apply, mul_assoc, Pi.zero_apply, neg_zero, Complex.exp_zero, mul_one,
      cond_eq_ite, ↓reduceIte, Pi.neg_apply]
    rfl
  case restrictionLaplaceGap => exact restrictionLaplaceGap

end GRH
