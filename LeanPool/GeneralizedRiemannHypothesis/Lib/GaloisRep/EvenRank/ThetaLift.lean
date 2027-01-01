/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.LocalGL.Tadic.ChainLemma
public import LeanPool.GeneralizedRiemannHypothesis.Lib.GaloisRep.LocalGlobal.LocalTranslates
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.CompactLift.RallisFormula

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: the theta lift to larger rank, the step that reduces even rank to odd rank. Here a
non-zero theta lift in the convergent range from definite U(n) to U(n+s), s > n, replaces endoscopic
transfer. It keeps spherical places, and its Hecke polynomials are twisted and gain the string of a
character of U(1). Source: Blasius, Rogawski, Motives for Hilbert modular forms, Invent. Math. 114
(1993) and Shin, Ann. of Math. 173 (2011) for the idea (endoscopic transfer to odd rank); Harris,
Soudry, Taylor, Invent. Math. 112 (1993) for theta lifts with a varying character.

This file: Nonzero theta lift to larger rank; Hecke polynomials twisted and gaining a string. -/

@[expose] public section

namespace GRH

seal Finset.univ Finset.sum Finset.prod

open AutChar Algebra Filter Fintype G Gf Matrix Polynomial Set Space Valued

attribute [local simp] onHom_snd stdLattice.mem_stdLattice mul_mem projOn_finHeisOp
  dataInner_finHeisOp finHeisOp_finHeisOp add_mem_cancel_right
  ite_mem mem_integralBox sum_mem matToVec

private lemma exists_sharp_theta_lift {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [Nonempty n] {s : ℕ} (hs : card n < s)
    {b : AutChar E} {c : NumberField.InfinitePlace E → ℤ} (hb : b.HasWeight c 1)
    (H : OpenSubgroup (Gf E n)) :
    ∃ z : 𝔸f E, (∀ w, maxCompactAt n w ≤ H.toSubgroup → ¬1 < v (z w)) ∧
      ∃ (F : 𝒮 ((stdSpace E n).hom (stdSpace E (Fin (card n + s)))))
        (J : Subgroup (Gf E n)) (mass : ℂ),
        IsSharp (S := stdSpace E n) (T := stdSpace E (Fin (card n + s))) b
          {w | 1 < v (z w)} F (H.toSubgroup ⊓ J) mass := by
  let W := stdSpace E (Fin (card n + s))
  obtain ⟨⟨x, hx, hxIso, ρ, hρ⟩, ⟨B, o, h₂⟩, N, hN, h₃⟩ :=
    @exists_integral_isotropic_frame E n (Fin (card n + s)) _ _ _ _ _ (by simp; lia),
    exists_inf_trivialOn_le H.isOpen', exists_principalLevel_subset H.mem_nhds_one
  let z := (N : E)⁻¹ • idem (SetLike.coe B).conjClosure
  refine ⟨z, fun w hw ↦ ?_, ?_⟩
  · simp [z, smul_def, o w hw]
  · refine ⟨_, (MulAction.stabilizer ..).comap ((pairWeil (stdSpace ..) W ..).comp (.prod (.inr ..)
      1)).toHomUnits, _, by simp,
      finHeisOp_mem_finitePart (matToVec (z • x)) vacElem_mem_finitePart, fun A _ a ↦ by
      simp [← mul_assoc, *, (@idem_mul_mem_Ô _ _ _ A.conjClosure z).2 (by
      rintro _ (h | h) <;> simpa [← v_star_apply, z] using a.le_compl_left h)],
      fun g c ↦ .symm (ite_eq_iff'.2 ⟨(congrArg _ ·.1.2.symm), fun r ↦ ?_⟩), rfl, by tauto⟩
    let D : Matrix n n (𝔸f E) := g⁻¹.val.val - 1
    have e : (↑↑g : Matrix n n (𝔸f E))⁻¹ = D + 1 := by simp [D]
    erw [weilMatrixCoeff, pairWeil_apply, onHom_fin, omega_finHeisOp, omega_vacElem,
      ← dataInner_finHeisOp _ (-matToVec (z • x))]
    simp only [matToVec_smul, finHeisOp_finHeisOp, star_smul, dotProduct_neg, dotProduct_smul,
      smul_dotProduct, star_dot_matToVec, smul_eq_mul, mul_neg, neg_add_cancel, zero_mem,
      finHeisOp_vacElem, ContinuousLinearMap.map_smulₛₗ, pairChar_apply, OneMemClass.coe_one,
      map_one, Circle.coe_one, one_mul, Prod.mk_one_one,
      onHom_snd, Prod.snd_one, Units.val_one, one_classical, coe_inv, coe_units_inv,
      mulVec_smul, map_smul, _root_.smul_apply, zero_eq_mul, inv_eq_zero, Circle.coe_ne_zero,
      mul_eq_zero, map_eq_zero, false_or]
    erw [← projOn_vacElem, dataInner_projOn, map_projOn_eq_const _ (projOn _ ⊤ ∘L finHeisOp .. ∘L
      _), map_zero] <;> first
    | (solve | simp only [or_true])
    | simp only [
        stdLattice.mem_stdLattice, Prod.forall, top_eq_univ, projOn_vacElem,
        ContinuousLinearMap.comp_apply, omega_finHeisOp, onHom_snd, Prod.snd_one,
        OneMemClass.coe_one, Units.val_one, one_classical, coe_inv, coe_units_inv, mulVec_smul,
        rep_apply_apply, Prod.mk_mul_mk, mul_one, mul_inv_cancel, Prod.mk_one_one, map_one,
        one_apply_eq_self, finHeisOp_finHeisOp, star_smul, star_idem_conjClosure, dotProduct_add,
        dotProduct_neg, dotProduct_smul, smul_dotProduct, smul_eq_mul, map_smul,
        projOn_finHeisOp, boxIndicator_apply, mem_integralBox, Pi.add_apply, Pi.neg_apply,
        Pi.smul_apply, matToVec, ite_smul, one_smul, zero_smul, smul_ite, smul_zero,
        ite_eq_right_iff, smul_eq_zero]
    intro u hu q
    have q p := q (ρ p)
    have fullClosure : (univ : Set (FinPlace E)).conjClosure = univ := by
      simp [Set.conjClosure]
    replace q (p j : n) : z * D p j + ∑ k : n, u (ρ p, k) * D k j ∈ Ô E := by
      simpa [fullClosure, hρ, e, hu, mulVec_eq_sum, sum_prod_type, mul_add,
        ← add_assoc, Pi.single_apply, Matrix.one_apply, Finset.sum_add_distrib,
        add_mem_cancel_right] using q p j
    have K (i j : n) : D i j ∈ Ô E := by
      refine mem_Ô.2 fun w ↦ ?_
      obtain ⟨p, maxEntry⟩ := Finite.exists_max fun i' : n ↦ v (D i' j w)
      refine (maxEntry i).trans (le_of_not_gt fun large ↦ ?_)
      let O := (v.comap (evalAt w)).leAddSubgroup (v (D p j w))
      have integralSum : ∑ k : n, u (ρ p, k) * D k j ∈ O := by
        apply sum_mem
        intro k _
        change v ((u (ρ p, k) * D k j) w) ≤ v (D p j w)
        rw [show (u (ρ p, k) * D k j) w = u (ρ p, k) w * D k j w from rfl, map_mul]
        exact mul_le_of_le_one_of_le (mem_Ô.1 (hu (ρ p) k) w) (maxEntry k)
      have integralPair : z * D p j + ∑ k : n, u (ρ p, k) * D k j ∈ O :=
        (mem_Ô.1 (q p j) w).trans large.le
      have integralProduct : z * D p j ∈ O := (O.add_mem_cancel_right integralSum).1 integralPair
      have atGood : w ∈ {w : FinPlace E | 1 < v (z w)}ᶜ := by
        simpa [O, large.pos] using integralProduct
      have integralOne : (1 : Matrix n n (𝔸f E)) p j ∈ Ô E := by
        simp [Matrix.one_apply, ite_mem]
      exact large.not_ge (v.map_sub_le ((c w atGood).isIntMatrix_inv p j)
        (mem_Ô.1 integralOne w))
    have integralShift (p j : n) : z * D p j ∈ Ô E := by
      have integralSum : ∑ k : n, u (ρ p, k) * D k j ∈ Ô E :=
        sum_mem fun k _ ↦ mul_mem (hu (ρ p) k) (K k j)
      exact ((Ô E).toAddSubgroup.add_mem_cancel_right integralSum).1 (q p j)
    have k := inv_mem_iff (x := g).1 (mem_Kf.2 (by simp [e, K]))
    have trivialPart : (componentOn n (B : Set (FinPlace E)) g⁻¹) * g ∈ trivialOn n ↑B := by
      refine Gf.mem_trivialOn.2 fun w hw ↦ ?_
      simp [Set.conjClosure, hw]
    cases r ⟨⟨(mul_mem_cancel_left (h₃ ⟨componentOn_mem_Kf (inv_mem k), (⟨_, integralShift · ·, by
      erw [← smul_def (N : E)]
      simp [z, hN, e, componentOn, U.cutAt, cutGL, sub_smul]⟩)⟩)).1
      (h₂ ⟨mul_mem (componentOn_mem_Kf (inv_mem k)) k, trivialPart⟩),
      (pairWeil_apply ..).trans (.trans (by
      erw [omega_finHeisOp, ← map_smul, kronecker_mulVec_eq_matToVec, ← pairWeil_apply,
        pairWeil_eq_smul_of_projOn_eq ⊤] <;> simp [hb.apply_det_eq_one, *,
      x.mul_add, Dᴴ.mul_assoc, ↓vecToMat_matToVec, add_comm, W])
      (congrArg _ (finHeisOp_vacElem (y :=
      matToVec (x * z • D)) fun index ↦ by
        rw [matToVec, Matrix.mul_apply]
        exact sum_mem fun c _ ↦ mul_mem (hx _ _) (integralShift c _))))⟩, k⟩

/-- Theta lift: for f ≠ 0 of rank n ≥ 1, weight (κ, e), s > n, b unramified of weight c ≤ e,
some F ≠ 0 of weight κ' on I_{n+s} is spherical where f is; its rescaled Hecke polynomial is
P·∏_{l<s}(X − θ_l(ϖ)), with θ_l given by `AutChar.HasWeight.toAlgebraic`.

Known result: Theta lift to larger rank, the step that reduces even rank to odd rank. -/
lemma exists_theta_lift_heckePoly {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
    [Nonempty n] {κ κ' : NumberField.InfinitePlace E → ℕ → ℕ}
    {e c : NumberField.InfinitePlace E → ℤ} {s : ℕ}
    {b : AutChar E} (hb : b.HasWeight c 1) (hc : c ≤ e)
    (hκ : κ' = fun v h ↦ if h < card n then κ v h else if h = card n then (e v - c v).toNat else 0)
    (f : AlgForm n κ e) (h₀ : f.val ≠ 0) (hs : card n < s) :
    ∃ F ∈ (stdSpace E (Fin (card n + s))).forms (κ', 0), F ≠ 0 ∧ ∀ {w : FinPlace E},
      f.val ∈ sphericalAt (rightRegular ℂ (Gf E n) (WeylIndex n κ → ℂ)) w →
      F ∈ sphericalAt (rightRegular ℂ (Gf E (Fin (card n + s)))
        (WeylIndex (Fin (card n + s)) κ' → ℂ)) w ∧ ∀ {hw : star w ≠ w} {P : ℂ[X]},
      HasHeckePolyAt f.val w hw P → ∃ Q : ℂ[X], HasHeckePolyAt F w hw Q ∧
        Q.scaleRoots (heckeCoeff (hb.toAlgebraic s s).val.1 ∅ w) =
          P * ∏ l : Fin s,
              (X - C (heckeCoeff (hb.toAlgebraic (card n + s) (s - l)).val.1 ∅ w)) := by
  let W := stdSpace E (Fin (card n + s))
  let H : OpenSubgroup _ := ⟨rightStab f.val, f.property.1⟩
  obtain ⟨z, avoids, F, J, mass, L⟩ := exists_sharp_theta_lift hs hb H
  obtain ⟨⟨_, h⟩, g⟩ := Exists.intro _ (isHCParam_hcParameter n κ e),
    isHCParam_hcParameter (Fin (card n + s)) κ' 0
  have p := ((IsHCParam.paramsCorrespond_iff (eb :=
    c) (by delta IsHCParam hcParameter diagramWeight at *; convert h <;> grind
    [Pi.le_def]) ⟨by grind [card_fin], by simp [hs.pos], rfl⟩).2 g).isEdge_jointHarmonic
  obtain ⟨A, y, rfl⟩ := (p.isArrow 1 b L.mem_finitePart).1, (toAlgForm (stdSpace ..) h).surjective f
  refine have Z z := h₀ (by simp [((rallis_inner_product_euler p (by simp; omega)).choose_spec.2 1 b
      L y fun _ ↦ (by simp [← ofAlgForm_toAlgForm h, algFormCoeff, ·.1 _])).1 (by aesop)]); ⟨_,
      (toAlgForm _ g _).property, Z, fun {w}
      W ↦ have K := L.vacuum_off {w} _ (Set.disjoint_singleton_right.mpr
        (avoids w (by simpa [funext_iff, LE.le, H] using W)));
        ⟨fun k ↦ congr($(toAlgForm_formRep ..).val).symm.trans (by
    rw [A.formRep_formLift 1, pairWeil_eq_smul_of_projOn_eq _ K] <;> simp),
        fun ⟨_, r, e, u⟩ ↦ have G := (isSphericalWith_toAlgForm_iff ..).2 (isSphericalWith_formLift
          (card_fin _) (by simp [CharUnramifiedAt]) (hb.charUnramifiedAt rfl rfl) ‹_› K A
          ((isSphericalWith_toAlgForm_iff ..).1 (isSphericalWith_of_heckeSplit W
          u))); have a := (exists_heckeSplit_eq_smul ..).choose_spec _ G; (fun K ↦
            ⟨_, K, eq_of_infinite_eval_eq _ _ (infinite_of_finite_compl
            ((eventually_cofinite_ne 0).mono fun x z ↦ ?_))⟩) ⟨G.1, _, rfl, a⟩⟩⟩
  have sqrtNonzero : (↑√(w.q : ℝ) : ℂ) ≠ 0 := by
    have positive : (0 : ℝ) < (w.q : ℝ) := by
      exact_mod_cast w.q_bounds.2.2.2
    exact_mod_cast (Real.sqrt_pos.2 positive).ne'
  rw [e, eval_mul, eval_heckePoly, ← mul_div_cancel₀ x, scaleRoots_eval_mul, (K.isMonicOfDegree
    Z).natDegree_eq, eval_heckePoly, ← mul_assoc, ← mul_pow,
    ((smul_left_inj Z).1 ((isSphericalWith_of_heckeSplit G.1 a).2 _ ▸ G.2 _ :)).trans (mul_comm ..),
    eval_prod, card_fin, pow_add, ← Fin.prod_const s, trivialHecke, mul_mul_mul_comm,
    Finset.prod_range, ← Finset.prod_mul_distrib] <;> congr! 3 <;> simp only [
      w.q_eq_sqrt_sq, frobValue, HeckeChar.atUnif, spaceChar, map_one, inv_pow, one_mul, map_inv,
      map_pow, MonoidHom.inv_apply, MonoidHom.pow_apply, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val, card_fin, map_mul, MonoidHom.mul_apply, Units.val_mul,
      heckeCoeff, compl_empty, HasWeight.toAlgebraic, zpow_natCast,
      IsHeckeOfType.toAlgebraic_locIdele, v_uniformizer, Int.reduceNeg, WithZero.log_exp,
      mul_neg, mul_one, neg_sub, mem_univ, indicator_of_mem, inv_div, _root_.mul_inv_rev,
      inv_inv, fieldEq, map_zpow, MonoidHom.zpow_apply, Units.val_zpow_eq_zpow_val, ne_eq,
      Units.ne_zero, not_false_eq_true, zpow_add₀, eval_sub, eval_X, eval_mul, eval_C,
      sub_right_inj, div_eq_zero_iff, z, mul_eq_zero, inv_eq_zero, pow_eq_zero_iff', false_and,
      or_self, false_or]
  all_goals
    have difference : (s : ℤ) - 2 * s = -s := by omega
    try
      solve
      | simp [difference, _root_.zpow_neg, _root_.zpow_mul, zpow_add₀ sqrtNonzero,
          zpow_sub₀ sqrtNonzero, sqrtNonzero, field]
  · simp [_root_.zpow_neg, field, pow_add, ← pow_mul, two_mul]
  · rename_i l hl
    let qRoot : ℂ := ↑√(w.q : ℝ)
    have rootPower : (qRoot ^ 2) ^ l.val * (qRoot ^ 2) ^ ((s : ℤ) - l.val) = (qRoot ^ s) ^ 2 := by
      rw [← zpow_natCast _ l.val, ← zpow_add₀ (pow_ne_zero 2 sqrtNonzero)]
      rw [show (l.val : ℤ) + ((s : ℤ) - l.val) = s by omega]
      simp only [zpow_natCast, ← pow_mul, Nat.mul_comm 2]
      rfl
    simpa [difference, _root_.zpow_neg, _root_.zpow_mul, zpow_add₀ sqrtNonzero,
      zpow_sub₀ sqrtNonzero, sqrtNonzero, field] using rootPower

end GRH
