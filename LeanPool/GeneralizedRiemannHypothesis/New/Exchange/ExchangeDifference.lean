/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Exchange.StableSpaces
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.DualPair.ThetaIntegralLaws

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Exchange theorem for theta integrals of complementary rank (see
New.Exchange.ExchangeTheorem).

This file: Difference of both theta integrals is an equivariant functional of one partner datum. -/

@[expose] public section

namespace GRH

open RingHom Matrix Pi WeilData SemilocalField Fintype SplitTameChar GeneralLinearGroup
variable {E} [Field E] [CMType E] [WeilData E] {n a b} [Fintype n] [Fintype a] [Fintype b]
  {s t t' μ} (W : Space E n s) (V : Space E a t) (V' : Space E b t') (𝔠 : SplitTameChar E μ)

/-- The theta integral over [U(V)], characters νυ^⌊rk W/2⌋ and υ^{rk V}, of the datum with real
part v and y ↦ Ψ(yᵀ), read through conjugation at the places conjugate to 𝔠.S;
υ = `WeilData.upsilonU1`. -/
noncomputable abbrev thetaSmall v (Ψ : _ → ℂ) :=
  thetaIntegral W V (rankTwist 𝔠.ν n) (upsilonU1 ^ card a) (localDatum W V v (Ψ ·ᵀ) 𝔠.readsAt.star)

attribute [local simp] atPlaces_star atPlaces_of_mem_trivialOn nu_det_of_mem_Kf
  MulChar.inv_apply_eq_inv'

private noncomputable def localDatumLinearMap {F C : Type} [CommRing F]
    (v : fockSpace (realSigns E (homSigns s t))) (P : Set (FinPlace E)) (π : 𝔸f E →+* F)
    (read : Matrix a n F → C) : (C → ℂ) →ₗ[ℂ] 𝒮 (W.hom V) :=
  ((W.hom V).integrated v).toLinearMap ∘ₗ
    (ContinuousLinearMap.apply ℂ _ (W.hom V).vacElem).toLinearMap ∘ₗ (W.hom V).name P ∘ₗ
    LinearMap.funLeft ℂ ℂ (fun x ↦ read ((vecToMat x).map π))

/-- For W of even rank, rapid v, v′ and c ∈ ℂ, there are a space M of data and a linear 𝒟
satisfying `IsEquivariantLift` such that for integral partners Φ, Ψ with Ψ locally constant, Ψ
∈ M and 𝒟Ψ = `thetaLarge` Φ − c·`thetaSmall` Ψ. -/
lemma exists_isEquivariantLift σ (hn : 2 ∣ card n) {v v'} (hv : IsRapidDatum v) (hv' :
  IsRapidDatum v') (c : ℂ) : ∃ M 𝒟, IsEquivariantLift
  𝔠 W (localChar _ (υ ^ card b) (card b))⁻¹ M 𝒟 ∧ ∀ {Φ Ψ}, IsLocallyConstant Ψ →
  IsPartner O σ 𝔠.χ Φ Ψ → Ψ ∈ M ∧ 𝒟 Ψ = thetaLarge W V 𝔠 v Φ - c • thetaSmall W V' 𝔠 v' Ψ := by
  obtain ⟨⟨Λ, H⟩, ⟨Λ', H'⟩, r, r'⟩ :=
    exists_linear_thetaIntegral W V (rankTwist 𝔠.ν⁻¹ n) (rankTwist 𝔠.ν⁻¹ n),
    exists_linear_thetaIntegral W V' (rankTwist 𝔠.ν n) (upsilonU1 ^ card b),
    𝔠.readsAt, 𝔠.readsAt.star
  have e := matchingPairs.exists_linear_factor _ σ (𝔠.tameLocalChar (card n))
    (Λ ∘ₗ localDatumLinearMap W V v (𝔠.S : Set _) (evalPlaces 𝔠.S) id) (fun g Φ hΦ ↦ by
      ext x; obtain ⟨⟨k, _, rfl⟩, d, _⟩ := 𝔠.exists_atPlaces_eq g, r.isTargetBounded hv hΦ,
        r.isSchwartzBruhat hΦ
      erw [H d, ← mul_one x, ← thetaIntegral_pairWeil (1, ↑k⁻¹),
        ← H (Exists₂.imp (by simp_all [pairTheta, pairWeil, rep_apply_apply, ← map_mul]) d),
        pairWeil_integrated_fin, pairWeil_name_on] <;> simp_all [r.1, spaceChar_rankTwist]
      rfl)
  let l := e.choose - c • Λ' ∘ₗ localDatumLinearMap W V' v' (star ⁻¹' (𝔠.S : Set _))
    ((evalPlaces 𝔠.S).comp (starRingEnd _)) transpose
  have e {p} m : l _ = _ := congr($((e.choose_spec p m).trans (H (r.isTargetBounded hv m.1.1) :)) -
    c • $(H' (r'.isTargetBounded hv' (Membership.mem.transpose_mem_schwartzBruhat m.1.2))))
  refine ⟨.map (.snd ..) _, _, ⟨fun _ ⟨_, m, e⟩ ↦ e ▸ m.1.2, ?_, ?_, ?_⟩, fun h ⟨p, q, _⟩ ↦ (fun m ↦
    ⟨⟨_, m, rfl⟩, e m⟩) (IsPartner.mem_matchingPairs (𝔠.tameLocalChar _) ⟨p, q, by simp_all [intGL,
    localChar_apply_of_isUnit, ← val_det_apply, GeneralLinearGroup.map_det]⟩ h)⟩ <;> rintro _ ⟨p, m,
    rfl⟩ <;> erw [e m]
  · have transposeDatum := Membership.mem.transpose_mem_schwartzBruhat m.1.2
    simpa using (Space.Splitting.centreCoeff_sub (W₀ := W) (p := n)
      (r.isTargetBounded hv m.1.1).isAutFunction_thetaIntegral
      (r'.isTargetBounded hv' transposeDatum).isAutFunction_thetaIntegral c 1).1
  · intro g hg; have q := matchingPairs.translate_mem _ σ m (atPlaces _ g⁻¹); use ⟨_, q,
      rfl⟩; erw [e q]
    simp only [sub_def, Pi.smul_apply, ← thetaIntegral_pairWeil (_, 1, 1)]
    simp +contextual only [↓pairWeil_integrated_fin, Gf.mem_supportedOn, SetLike.mem_coe,
    not_false_eq_true,
      Gf.mem_supportedOn.1 hg, implies_true, one_mem, ↓pairWeil_name_on r.1 (hΨ :=
      r.isSchwartzBruhat q.1.1),
      AutChar.spaceChar, eq_mul_inv_of_mul_eq (spaceChar_rankTwist hn), map_inv, inv_pow,
      inv_inv, mul_inv_cancel_right,
      InvMemClass.coe_inv, OneMemClass.coe_one, map_one, circleChar_inv_apply, inv_one,
      Circle.coe_one, Subgroup.coe_mul,
      SubmonoidClass.coe_pow, ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.pow_apply,
      Circle.coe_mul,
      Circle.coe_inv, Circle.coe_pow, one_div, _root_.mul_inv_rev, Real.sqrt_one,
      Complex.ofReal_one, one_pow, div_one,
      ↓localChar_det, Gf.coe_inv, Real.sqrt_inv, Complex.ofReal_inv, zpow_natCast,
      coe_units_inv, Units.val_one,
      one_classical, Matrix.one_mul, vecToMat_matToVec, Matrix.map_mul, atPlaces_star,
      Pi.smul_apply, isUnits_det_units,
      mul_nonsing_inv_cancel_right, ← Pi.smul_def, map_smul, smul_apply, Set.star_preimage,
      Set.mem_star, star_star,
      ↓pairWeil_name_on r'.1 (hΨ := r'.isSchwartzBruhat
      (Membership.mem.transpose_mem_schwartzBruhat q.1.2)), ↓detOn_star,
      star_one, map_pow, baseChange_upsilonU1, star_inv, υ_star, ideleAbs_star, transpose_mul,
      mul_nonsing_inv_cancel_left, MulChar.inv_apply_eq_inv', localDatum, LinearMap.coe_comp,
      Function.comp_apply,
      Prod.forall]
    simp only [thetaIntegral, pairTheta, ← card_congr σ, card_sum, pow_add, _root_.mul_inv_rev,
      map_smul, Space.θ_apply, smul_eq_mul, MeasureTheory.integral_const_mul, sq, mul_pow, ne_eq,
      pow_eq_zero_iff', Circle.coe_ne_zero, false_and, not_false_eq_true, inv_mul_cancel_right₀,
      coe_comp, fieldEq]
    simp_all only [rankTwist, LinearMap.coe_comp, Function.comp_apply, Prod.forall,
    Set.star_preimage,
      SetLike.mem_coe, Gf.mem_supportedOn, map_inv, coe_units_inv, det_nonsing_inv, inv_inv, ne_eq,
      pow_eq_zero_iff', Complex.ofReal_eq_zero, ideleAbs_nonneg_and_ne_zero, Real.sqrt_eq_zero,
      false_and, not_false_eq_true, mul_div_cancel_left₀, div_left_inj₀, sub_right_inj,
      mul_eq_mul_left_iff]
    intro a b
    left
    simp [namedVector, RingHom.coe_comp]
  · simp only [sub_def, Pi.smul_apply, ← thetaIntegral_pairWeil (_, 1, 1)]
    simp only [Subgroup.mem_inf, Gf.mem_trivialOn, SetLike.mem_coe, Prod.mk_one_one, localDatum,
      Set.star_preimage, LinearMap.coe_comp, Function.comp_apply, Prod.forall, and_imp]
    intro k hk hkTrivial
    have levelTrivial : k ∈ Gf.trivialOn n 𝔠.S := Gf.mem_trivialOn.mpr hkTrivial
    have levelTrivialInv : k⁻¹ ∈ Gf.trivialOn n 𝔠.S := inv_mem levelTrivial
    have kMatrix : k.1.1.map (evalPlaces 𝔠.S) = 1 :=
      congrArg (fun u : GL n (LocProd 𝔠.S) ↦ u.1) (atPlaces_of_mem_trivialOn levelTrivial)
    have kStarMatrix : k.1.1.map ((evalPlaces 𝔠.S).comp (starRingEnd _)) = 1 := by
      rw [← Matrix.transpose_inj, (atPlaces_star k).1, Matrix.transpose_one]
      exact congrArg (fun u : GL n (LocProd 𝔠.S) ↦ u.1)
        (atPlaces_of_mem_trivialOn levelTrivialInv)
    have fixed := r.pairWeil_localDatum_of_mem_Kf (S := W) (T := V) (α := rankTwist 𝔠.ν⁻¹ n)
      (β := rankTwist 𝔠.ν⁻¹ n) (v := v) m.1.1 hk (one_mem (Kf E a))
    have fixed' := r'.pairWeil_localDatum_of_mem_Kf (S := W) (T := V') (α := rankTwist 𝔠.ν n)
      (β := upsilonU1 ^ card b) (v := v') (Membership.mem.transpose_mem_schwartzBruhat m.1.2)
      hk (one_mem (Kf E b))
    simp only [rankTwist, Prod.mk_one_one, Subgroup.coe_mul, InvMemClass.coe_inv,
    SubmonoidClass.coe_pow, detFin,
      map_one, ContinuousMonoidHom.mul_apply, circleChar_inv_apply, inv_one,
      ContinuousMonoidHom.pow_apply, one_pow,
      mul_one, hk, upsilonU1_det_of_mem_Kf, inv_inv, one_mul, nu_det_of_mem_Kf, localChar_det,
      zpow_ofNat, pow_zero,
      OneMemClass.coe_one, Units.val_one, one_classical, map_zero, Matrix.map_one,
      Matrix.one_mul, kMatrix,
      Matrix.mul_one] at fixed
    simp only [rankTwist, Prod.mk_one_one, Set.star_preimage, Subgroup.coe_mul,
    SubmonoidClass.coe_pow, detFin,
      map_one, ContinuousMonoidHom.pow_apply, one_pow, mul_one, hk,
      upsilonU1_det_of_mem_Kf, inv_one, Circle.coe_one, OneMemClass.coe_one, Units.val_one,
      one_classical, coe_comp,
      Function.comp_apply, map_zero, Matrix.map_one, Matrix.one_mul, transpose_mul,
      one_smul] at fixed'
    intro x y
    simp only [localDatum] at fixed fixed'
    have determinant : detOn (𝔠.S : Set _) k.1 = 1 := by
      rw [detOn_eq_prod k 𝔠.S]
      exact Finset.prod_eq_one fun w hw ↦ by simp [hkTrivial w hw]
    erw [fixed, fixed']
    simp [determinant, ← RingHom.coe_comp, kStarMatrix]

end GRH
