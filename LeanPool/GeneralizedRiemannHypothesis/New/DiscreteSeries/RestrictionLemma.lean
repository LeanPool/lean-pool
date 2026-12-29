/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Data.Rat.Cast.OfScientific
public import LeanPool.GeneralizedRiemannHypothesis.New.DiscreteSeries.TwoFactorSetup
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.DualPair.ModularDataDecay

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Discrete series coefficients near 1 and explicitly large Bessel functions. Near 1 a discrete
series coefficient of U(p,q) is an explicit phase times a real factor in [0,1], with uniform error,
and Laplace's method then gives Bessel functions and restriction periods that are explicitly large
at points of controlled size. The integral formula for coefficients, non-vanishing of periods and
fixed-rank asymptotics for coherent states are known. Related work: Nelson–Venkatesh, The orbit
method and analysis of automorphic forms, 2021; H. He, On the Gan–Gross–Prasad conjecture for
U(p,q), 2017; B. Sun, Matrix coefficients of cohomologically induced representations, 2007.

Part of: Every row pairs with a restriction of explicit level (see New.Exchange.RowsReached).

This file: Period of deep-level Poincaré series equals main term up to explicit error. Explicit
lower bound for oscillating integral of two coefficients over a subgroup. Cauchy matrix of
controlled size at which the phases of a restriction period cancel. -/

@[expose] public section

namespace GRH

open MeasureTheory Matrix Space G EuclideanSpace Fintype Set Measure Subtype U Norms.L2Operator
  ComplexConjugate

private lemma integrable_restriction_and_decay {E n s} [Field E] [CMType E] [Fintype n]
    {l : NumberField.InfinitePlace E → @HCParam (n ⊕ Unit) (s ⊕ᵥ 1)}
    {A : ℕ} (hB : 8 * (card n + 1) ^ 2 < A) (hg : ∀ w, (l w).HasLargeGap (2 * A))
    (ω α : GInf E (s ⊕ᵥ 1)) :
    let φ (g : GInf E (s ⊕ᵥ 1)) :=
      ∏ w, conj ((l w).dsCoeff ((α w)⁻¹ * g w * ω w).val.val)
    let ψ g (r : GInf E s) := φ (g * inl s _ ∘ r)
    let L := ∏ w, (2 * (‖(α w).val.val‖ * ‖(ω w).val.val‖) ^ 2) ^ A *
      (16 ^ A * volume.real {r : USign s | ‖r.val.val - 1‖ ≤ 1})
    ∀ (g : GInf E (s ⊕ᵥ 1)) (t : ℝ), 0 < t →
      (∀ r : GInf E s, t ≤ ∏ w, ‖(g w * inl s _ (r w)).val.val‖) →
      Integrable (ψ g) ∧ ∫ r, ‖ψ g r‖ ≤ L * t⁻¹ ^ A := open Finset in by
  intro φ ψ L g t h e
  have k w := integral_decay_le volume isProperMap_inl (by simpa) (g w)⁻¹
  refine have i := (Integrable.fintype_prod (k · |>.1.comp_inv.const_mul _)).mul_const _
    have N := ae_of_all _ fun r ↦ ?_; ⟨i.mono' (Continuous.aestronglyMeasurable (by fun_prop)) N,
    (integral_mono_of_nonneg (.of_forall (by simp)) i N).trans <| by
    simp_rw [integral_mul_const, L, prod_mul_distrib, integral_const_mul]; gcongr
    simpa [← fromBlocks_one', -Matrix.fromBlocks_one, sub_eq_add_neg, fromBlocks_neg,
      fromBlocks_add, mul_pow] using
      (integral_fintype_prod_eq_prod _).trans_le (prod_le_prod₀ (by positivity [·, ·]) fun w _ ↦
      (integral_inv_eq_self ..).trans_le (k w).2)⟩
  grw [e r, ← prod_inv_distrib, ← Finset.prod_pow, ← prod_mul_distrib, norm_prod]; gcongr
  nth_grw 1 [Complex.norm_conj, norm_dsCoeff_le_pow (hg _) (by bound), pow_mul, ← mul_pow,
    ← mul_pow, map_inv, ← _root_.mul_inv_rev, U.norm_inv, ← U.norm_inv (ω _)]
  gcongr; have (x : type_of% (α ‹_›).val) := x.norm_pos; simp only [field, *]
  grw [← mul_pow, ← mul_pow, mul_comm ‖_‖, ← norm_mul₃_le]; simp [mul_assoc]

/-- For F automorphic of level K(a), |F| ≤ S, |a| ≥ R at infinity, max(f, 10) ≤ d, d² ≤ Rλ(x),
gap bounds, φ = conj ψ_l(α⁻¹·ω): φ is integrable on U(V)_∞, and the period of F against ∑_γ
(φ ⊗ 1_{K(a)})(x⁻¹γh), γ rational on V ⊕ ⟨1⟩, is vR(φ)F(x) up to 10vLS/d, v = vol K(a);
λ(x) = `firstMinimum` of V moved by x, and L is the product named in the statement. -/
lemma norm_poincare_period_sub_le {E n s} [Field E] [CMType E] [Fintype n] {V : Space E n s}
  [StablyUnram E] {F S a R A d} (hF : V.IsAutomorphic F) (hS : ∀ g, ‖F g‖ ≤ S) (ha : a ≠ 0) {l : _ →
    @HCParam (n ⊕ Unit) (s ⊕ᵥ 1)} (hl : HasLevel F (principalLevel n a)) (hR : ∀ w,
  R ≤ ‖Φ w a.val‖) (hA : 2 * numInfPlaces E * (card n + 1) + 2 ≤
  A) (hB : 8 * (card n + 1) ^ 2 < A) (hg : ∀ w, (l w).HasLargeGap (2 * A)) (R0 : 0 ≤ R) x (hx :
  d ^ 2 ≤ R * (V.move x).firstMinimum) (hd : numInfPlaces E ≤ d) (hD : 10 ≤ d)
  (ω α : GInf ..) : let φ (g : GInf ..) := ∏ w, conj ((l w).dsCoeff ((α w)⁻¹ * g w * ω w :))
  let ψ g (r : GInf E s) := φ (g * inl s _ ∘ r)
  let L := ∏ w, (2 * (‖(α w).val.val‖ * ‖(ω w).val.val‖) ^ 2) ^ A *
    (16 ^ A * volume.real {r : USign s | ‖r.val.val - 1‖ ≤ 1})
  let Z := V.sum (signedSpace (n := Unit) E 1); let i := sum.comp (.inl ..)
    let v :=
      volume.real (SetLike.coe (principalLevel n a)); let X (γ : Z.Γ) h := (i x)⁻¹ * γ.val * i h
      let K γ h := φ (X γ h).1 * indicator (principalLevel (n ⊕ Unit) a) 1 (X γ h).2
      Integrable (ψ 1) ∧ ‖∫ h, ∑' γ, K γ h * F h ∂V.quotMeasure - v • realConv (ψ 1) F x‖ ≤
        v * L * S * (10 / d) := by
  intro φ ψ L Z j v X K
  have hL g t h e : Integrable (ψ g) ∧ ∫ r, ‖ψ g r‖ ≤ L * t⁻¹ ^ A :=
    integrable_restriction_and_decay hB hg ω α g t h e
  have H g := (hL g 1 one_pos (by simp [↓le_prod_opNorm])).1; use H 1
  choose y hy using
    (fun ⟨_, g, rfl⟩ ↦ ⟨g.val.val *ᵥ (0 ⊕ᵥ 1), by
        simp [↓move_vecAtPoint, ↓← ratEmbed_mulVec_vecAtPoint,
    funext_iff, Z, j, ↓sum_vecAtPoint, Space.vecAtPoint, signedSpace, entrywise]⟩ :
    ∀ γ : Z.Γ, ∃ y, ∀ k u, (Z.move u).vecAtPoint y = (u⁻¹ * γ * j k).mat *ᵥ Pi.single (.inr ()) 1)
  have ⟨C, hC, h1⟩ := (j.range.subgroupOf Z.Γ).exists_isComplement_left 1
  let W := {γ : C | ∃ k, (X γ k).2 ∈ principalLevel _ a}
  have key {u k} (hu : (X u k).2 ∈ principalLevel _ a) h :
      K u (k * h) = ψ (X u k).1 h.1 * indicator (principalLevel n a) 1 h.2 := by
    simp only [Prod.fst_mul, Prod.fst_inv, indicator, Prod.snd_mul, Prod.snd_inv,
      SetLike.mem_coe, Pi.one_apply, mul_ite, mul_one, mul_zero, map_mul, ← mul_assoc, K, X]; congr!
    erw [mul_mem_cancel_left hu]; simp [principalLevel, mem_Kf, ← mat_snd, j,
      (show ∃ y ∈ Ô E, 0 = · * y by use 0; simp)]
  have M {W} [RCLike W] {f : _ → W} hf := ((measurePreserving_orbitMeasure.comp
    (measurePreserving_swap (ν := V.quotMeasure))).fubini (f := f) hf).elim fun i e ↦
    And.intro i.prod_right_ae (e ▸ hasSum_integral_measure i.integral_prod_left)
  let f (γ : W) := (Z.move (j x)).archCoords (y γ); let o : W := ⟨⟨_, h1⟩, x, by simp [X]⟩
  choose k h using @mem _ W
  have sep : Pairwise (d ^ 2 ≤ ‖f · - f ·‖) := fun γ γ' ne ↦ by
    obtain ⟨w, hw⟩ := MulAction.surjective₀ (a.ext.mt ha) (y γ - y γ')
    grw [← map_sub, ← hw, hx, ((le_inf le_rfl (by grw [← one_le_firstMinimum]; simp)).trans
      inf_le_firstMinimum_sum).trans ((Z.move (j x)).firstMinimum_le (fun i ↦ ?_) fun e ↦
      ne (val_injective (hC.leftQuotientEquiv.symm.injective (QuotientGroup.eq.2 ((((mem_range_sum
      stdForm_sum).1 (by simp)).2 ?_).imp' toUnitary.symm fun _ ↦ (toUnitary.injective <| .trans (by
      ext : 2; exact (mat_sum _).trans (by simp; rfl)) ·)))))), ← norm_smul_of_nonneg R0]
    focus
      simp only [archCoords, AddMonoidHom.mk'_apply, norm_eq, PiLp.smul_apply, Complex.real_smul,
        Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        LinearMap.map_smulₛₗ, Pi.smul_apply, smul_eq_mul, Prod.fst_mul, Pi.mul_apply,
        toAdele_apply_fst]
      grw [← hR]
    focus
      choose t ht e using (h · |>.2 i (.inr ())); convert sub_mem (ht γ) (ht γ')
      use (isUnit_algebraMap_finAdele ha).mul_left_cancel (by
        simpa [mul_sub, ← e, fun γ ↦ hy γ.val (k γ), X,
                          -mat_mul, ↓map_smulₛₗ] using! congr(((Z.move _).vecAtPoint $hw i).2))
    simpa [mat, ← ext_iff, hy _ 1, e, eq_sub_iff_add_eq, Unique.forall_iff] using
      (congr((Z.move γ).vecAtPoint $hw ·))
  obtain ⟨m, _, _, O : ‖f o‖ ≤ d⟩ := (isOpen_principalLevel (n := n) ha).measurableSet,
    C.to_countable.to_subtype, (norm_nonneg _).trans (hS x), by simp [hd.trans', hy _ x, o, f,
    archCoords, -mat_mul, sum_prod_type, norm_eq, NeZero.one_le]
  have N (γ : Elem {o}ᶜ) : d ^ 2 / 2 ≤ ‖f γ‖ := by
      nlinarith [(sep γ.property).trans (norm_sub_le ..)]
  have T := tsum_inv_pow_le_of_separated (by bound) (by nlinarith [@sep · · <| coe_ne_coe.2 ·]) N
    (by simpa [← mul_assoc])
  have J γ := ((integrable_congr (ae_of_all volume (key (h γ)))).2 ((H _).mul_prod (((
    integrableOn_const (by simp)).mono_set principalLevel_le_Kf).integrable_indicator
    m))).comp_mul_left (k γ)⁻¹
  simp only [Subgroup.smul_def, smul_eq_mul, Function.comp_apply, Prod.swap_prod_mk,
    ae_count_iff, integral_dirac, mul_inv_cancel_left] at M J
  have I γ := (J γ).mul_bdd hF.continuous.aestronglyMeasurable (.of_forall hS)
  have b (γ : Elem {o}ᶜ) : _ ≤ v * L * S * d ^ A * ‖f γ‖⁻¹ ^ A := (integral_mono (I γ).norm
    ((J γ).norm.mul_const S) (by grw [norm_mul, hS ·])).trans <| by
    rw [integral_mul_const, ← integral_mul_left_eq_self _ (k γ)]
    simp only [volume_eq_prod, h, key, Complex.norm_mul, norm_indicator_eq_indicator_norm,
      Pi.one_apply, norm_one, inv_pow]
    grw [integral_prod_mul (‖ψ _ ·‖), (hL _ (‖f γ‖ / d) (by grw [← N]; bound) fun r ↦ by
      grw [(mem_and_norm_le_of_vecAtPoint _ _ _ (X γ (k γ * (r, 1))).mat 1
        (le_prod_opNorm (X γ _).1).2 _).2,
        O] <;> simp [hy 1 x, hy γ (k γ * (r, 1)), X, o, -mulVec_single, mul_assoc, field]
      rfl).2] <;> simp [m]; linear_combination
  convert! (((hasSum_singleton ..).hasSum_iff_compl.1 ((hasSum_integral_of_summable_integral_norm
    (fun p : _ × _ ↦ (M (I p.1)).1 p.2) ((summable_prod_of_nonneg (by positivity [·])).2 ⟨(I ·
    |>.norm |> M |>.2.summable), .compl_add (.of_nonneg_of_le (by
      simp only [Complex.norm_mul, Function.comp_apply]
      positivity [·])
    ((M (I _).norm).2.tsum_eq.trans_le <| b ·) (T.1.mul_left _)) .of_finite⟩)).prod_fiberwise
    (I · |> M |>.2))).norm_le_of_bounded (T.1.hasSum.mul_left _) (b · |>.trans'
    (norm_integral_le_integral_norm _))).trans _ with h
  focus
    rw [← (hC.1.comp (val_injective.prodMap (g := fun δ : V.Γ ↦
      ⟨⟨_, by simp [Z, sum_mem_Γ]⟩, δ, rfl⟩) _)).tsum_eq (hC.2.forall.2 _)]
  focus
    simp [hF.rat_mul, K, X, mul_assoc]; rfl
  focus
    simp_intro _ [isClosedEmbedding_sum.toIsEmbedding.injective.eq_iff]
  focus
    rintro ⟨σ, ⟨_, e⟩, δ, ⟨⟩⟩ m; exists ⟨⟨σ, δ * h, by
      simp [K, X, mul_assoc] at m ⊢; tauto⟩, δ, ((sum_mem_Γ ..).1 e).1⟩
  focus
    erw [← integral_mul_left_eq_self _ x, ← mul_smul_one, ← integral_indicator_const _ m,
      ← integral_prod_mul]
    simp only [indicator, SetLike.mem_coe, mul_ite, mul_one, mul_zero, OneMemClass.coe_one,
      inv_mul_cancel, Prod.snd_one, one_mem, key, Prod.fst_one, Pi.one_apply, ite_mul, zero_mul,
      X, o]; congr! 3
    simp [← hl _ ‹_› (x * (_, 1)), mul_assoc]
  grw [mul_assoc, T.2, ← mul_pow, pow_le_of_le_one _ _ (by omega)] <;> field_simp <;> linarith

open Complex Real HCParam

/-- Laplace's method. Assume `IsTwoFactor`, large gaps h and the stated bounds on B, L, β, h; let
j = (j₁, j₂) have j₁ proper, j₂ continuous, ‖j₂(s)‖ ≤ β+1 if ‖j₁(s)−1‖ ≤ 1, and ν be right
invariant, finite on compacts. Then ν{‖j₁(s)−1‖ ≤ 1} ≤ β^{20(n+m)²}|∫ θ dν|,
θ = `HCParam.laplaceIntegrand`.

Discrete series coefficients near 1 and explicitly large Bessel functions. -/
lemma IsTwoFactor.laplace_method {n m X S} [Fintype n] [Fintype m] [Fintype X] [Group S]
  [TopologicalSpace S] [MeasurableSpace S] [MeasurableMul S] [BorelSpace S] (ν : Measure S)
  [ν.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ν] {ε l η k τ} {B β : ℝ} {L M h : ℕ} [Nonempty
  n] [Nonempty m] {e : X ⊕ Fin M ≃ n} {j : S →* USign ε × _} {φ} (H : IsTwoFactor l k j τ B e φ)
  (hg : l.HasLargeGap h) (hg' : @HasLargeGap m _ η k h) (hB : 1 ≤ B) (hL : ∀ a, |l a| ≤ L) (hK :
  ∀ a, |k a| ≤ L) (hβ : 10 ^ 12 ≤ β) (hn : card n + card m + L ≤ β) (hh : 10 ^ 30 * ((card n + card
  m) ^ 2 * β.log) ^ 3 ≤ h) (hj : IsProperMap (j · |>.1)) (hj' : Continuous (j · |>.2)) (lip :
  ∀ s, ‖(subOnePair j s).1‖ ≤ 1 → ‖(j s).2.val.val‖ ≤ β + 1) : ν.real {s | ‖(subOnePair j s).1‖ ≤
  1} ≤
  β ^ (20 * (card n + card m) ^ 2) * ‖∫ s, l.laplaceIntegrand k j φ s ∂ν‖ := by
  obtain ⟨b : 16 ≤ β, a : 1 ≤ β.log⟩ := by bound,
    by grind [le_log_iff_exp_le, exp_one_lt_d9], hj.toContinuous, one_le_cast_card n,
        one_le_cast_card m
  have hb := measure_ball_le_covering ν ((U.sum (signMatrix_sum ..)).comp j) 1 (by bound :
    _ ≤ 200 * β ^ 5) (by bound : _ ≤ β + 1) (by field_simp; nlinarith : _ ≤ β ^ 8)
  simp only [U.sum, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.codRestrict_apply,
    MonoidHom.coe_prodMap, Subgroup.coe_subtype, mul_one, val_blockGL_apply, Prod.map_fst,
    Prod.map_snd, norm_fromBlocks, sup_le_iff, card_sum, ← fromBlocks_one', sub_eq_add_neg,
    fromBlocks_neg, neg_zero, fromBlocks_add, add_zero] at hb
  set N : ℕ := _ ^ 2; let g s := 2 / ‖(j s * 1).1.val.val‖
  have p c (_ : c ≤ 18 * N) s : ‖l.laplaceIntegrand k j φ s‖ ≤ g s ^ c := by
    simp only [laplaceIntegrand, Complex.norm_mul, RCLike.norm_conj, norm_exp, neg_re,
      H.re_phase, neg_zero, Real.exp_zero, mul_one, g]; grw [norm_dsCoeff_le_one hg', mul_one,
      norm_dsCoeff_le_pow hg]
    grw [gapThreshold, ← hh, ← a]; norm_cast; grind [Nat.le_self_pow]
  -- The cone: near `U(X)` both factors are Gaussians with one phase; far from it `laplaceIntegrand`
  -- is tiny.
  have A s : 4 * ‖l.laplaceIntegrand k j φ s‖ ≤ 8 *
    ((l.laplaceIntegrand k j φ s).re + 16 * β⁻¹ ^ (50 * N) * g s ^ (8 * N)) := by
    obtain e | e := le_total _ (β⁻¹ ^ _) <;> grw [mul_assoc, ← e, ← pow_add]
    · grind [abs_re_le_norm]
    set T := _ * β.log with hT
    rw [← (_ ^ _ : ℝ).exp_log (by bound), (by simp [N]; ring : Real.log _ = -100 * T)]
    obtain ⟨t : 1 ≤ T, e, e1⟩ := by bound, mul_left_surjective₀ (by positivity : T ≠ 0) 1e-13
    have f : e ≤ 100⁻¹ := by nlinarith
    obtain ⟨r, z, w, v⟩ | o := (le_total ..).imp_left (H.exists_near_one e hB (by nlinarith) f s)
    · obtain ⟨⟨a, ⟨u, i⟩, b⟩, c, o, d⟩ := dsCoeff_gaussian_shape hg hL w t,
        dsCoeff_gaussian_shape hg'.neg (by simpa) v t
      set x : ℂ := _ - a; set y : ℂ := _ - c; set E := rexp _
      grw [z.trans (by simp [y, HCParam.laplaceIntegrand, ↓← H.phase_logOneAdd r (by bound)
        (by bound), phase, ← diagonal_neg,
        Complex.exp_sub, Complex.exp_neg]; field : _ = a * c - (-x * c + -x * y + -a * y)), sub_re,
        re_le_norm, norm_sub_le, norm_add₃_le]; clear * - u i o b d t; simp_all only [mem_Icc,
          Complex.norm_mul, norm_real, norm_eq_abs, abs_of_nonneg, neg_mul, norm_neg, mul_re,
          ofReal_re, ofReal_im, mul_zero, sub_zero]
      grw [d]; nlinarith [(by bound : 0 < E), (by simp [E]; grind : E ≤ 1)]
    focus
      grw [← (?_ : ‖l.laplaceIntegrand k j φ s‖ ≤ rexp _)]
      · clear * -
        grind [abs_re_le_norm]
    focus
      simp only [laplaceIntegrand, Complex.norm_mul, RCLike.norm_conj, norm_exp, neg_re,
        H.re_phase, neg_zero, Real.exp_zero, mul_one, neg_mul]
      grw [← pow_le_pow_iff_left₀, mul_pow, norm_dsCoeff_pow_four_le, norm_dsCoeff_pow_four_le,
        ← mul_pow, ← mul_inv, ← (?_ : 1 + e ^ 2 ≤ _ * _), ← log_le_log_iff] <;> try positivity
    focus
      simp only [inv_pow, Real.log_inv, log_pow, Nat.cast_ofNat, Real.log_exp, mul_neg,
        neg_le_neg_iff]; grw [← le_log_one_add_of_nonneg, ← hh]
      all_goals (field_simp; nlinarith only [e1, f, t, o])
    have nonnegative : 0 ≤ ‖(j s).1.val.val - blockDiagPart ε (j s).1.val.val‖ ^ 2 *
        ‖(j s).2.val.val - blockDiagPart η (j s).2.val.val‖ ^ 2 := by positivity
    nlinarith [nonnegative]
  have ⟨I, hw⟩ := integral_decay_le ν (j := .comp (.fst ..) j) hj (by rify [N]; bound : _ < 8 * N) 1
  have T := I.mono' (by cases funext H.phase_eq; fun_prop [HCParam.laplaceIntegrand, phase] :
    Continuous _).aestronglyMeasurable (.of_forall (p _ (by omega)))
  grw [((T.re.add (I.const_mul _)).const_mul 8).measure_le_integral (.of_forall (A · |>.trans' ?_))
    fun s o ↦ (A s).trans' (by simp only [laplaceIntegrand, Complex.norm_mul, RCLike.norm_conj,
      norm_exp, neg_re, H.re_phase, neg_zero, Real.exp_zero, mul_one]; grw
    [← half_le_norm_dsCoeff hL _ o.1, ← half_le_norm_dsCoeff hK _ o.2] <;> linarith),
    integral_const_mul, integral_add' T.re (by fun_prop),
    integral_const_mul, integral_re T, hw, ← ENNReal.ofReal_mul, RCLike.re_le_norm, (?_ : _ ^ _ ≤
    β ^ (20 * N) / 16), ← mul_assoc (16 * _), (?_ : _ * 16 ^ _ ≤ (β ^ (20 * N))⁻¹)] at hb
  · have contained : {s | ‖(subOnePair j s).1‖ ≤ 1} ⊆
        {s | ‖(j s).1.val.val‖ ≤ β + 1 ∧ ‖(j s).2.val.val‖ ≤ β + 1} := by
      intro s hs
      refine ⟨?_, lip s hs⟩
      change ‖(j s).1.val.val - 1‖ ≤ 1 at hs
      grw [norm_le_insert' _ 1, hs]
      simp
      linarith
    have := ENNReal.toReal_le_of_le_ofReal (by bound) ((ν.mono contained).trans hb)
    field_simp at this; linarith!
  all_goals repeat grw [b]
  · simp only [inv_pow, fieldLe, ← pow_succ', ← pow_add]
    bound [N.pos_of_neZero]
  · simp only [← pow_mul, fieldLe, ← pow_succ]
    bound [N.pos_of_neZero]
  · simp only [← pow_mul, fieldLe]
    bound [N.pos_of_neZero]
  · simp only [Pi.zero_apply, Nat.ofNat_pos, mul_nonneg_iff_of_pos_left, norm_nonneg]

open Finset Lagrange

private lemma gram_diagonal_entry {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι κ ℂ) (d : ι → ℂ) (i j : κ) :
    (Matrix.conjTranspose C * (diagonal d * C : Matrix ι κ ℂ) : Matrix κ κ ℂ) i j =
      ∑ k, star (C k i) * (d k * C k j) := by
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ congrArg (star (C k i) * ·) (Matrix.diagonal_mul d C k j)

private lemma lagrange_restriction_coefficients {M : ℕ} (x : Fin (M + 1 + M) → ℤ)
    (c : Fin (M + 1 + M) → ℝ) (c1 : ∀ k, 1 ≤ c k ∧
      c k ^ 2 = (-1) ^ k.val * ∏ j ∈ @Finset.erase _ (instDecidableEqFin _) univ k, (x k - x j : ℝ))
    (hc : ∀ P : Polynomial ℝ, P.degree < (M + 1 + M : ℕ) →
      P.coeff (M + 1 + M - 1) = ∑ k, (-1) ^ k.val * (P.eval (x k : ℝ) / c k ^ 2)) :
    let r {n} (g : Fin n → Fin (M + 1 + M)) s y := (∏ j ∈ s, (x y - x (g j) : ℝ)) / c y
    let d (a : Fin (M + 1)) := r (.natAdd _) univ (.castAdd _ a) * (-1) ^ a.val
    let R y a := d a * r (.castAdd _) (univ.erase a) y
    (∀ a b, R (.castAdd _ b) a = ite (a = b) 1 0) ∧
      ∀ a b, (∑ y, R y a * (-1) ^ y.val * R y b) = d a * d b := by
  intro r d R
  have E a b : R (.castAdd _ b) a = ite (a = b) 1 0 := (c1 (a.castAdd _)).elim (by
    simp_rw [R, r, ← filter_ne', prod_filter]
    grind (splits := 20) [prod_eq_zero_iff, Fin.prod_univ_add])
  refine ⟨E, fun a b ↦ ?_⟩
  let P := nodal (disjSum (univ.erase a) (univ.erase b))
    (fun k ↦ (x (.castAdd _ (k.elim id id)) : ℝ))
  trans ∑ y, (-1 : ℝ) ^ y.val * (P.eval (x y : ℝ) / c y ^ 2) * (d a * d b)
  · simp [P, R, r, eval_nodal]
    grind
  · have degree : P.natDegree = M + 1 + M - 1 := by simp [P, natDegree_nodal]
    have coeff : P.coeff (M + 1 + M - 1) = 1 :=
      (congrArg P.coeff degree.symm).trans nodal_monic
    rw [← sum_mul, ← hc _ (by simp [P, degree_nodal, -Nat.cast_add]), coeff, one_mul]

/-- Let l, l' satisfy `IsSteep` for X, B ≥ 1 and M, M+1, with M even and l' of some gap. Some
ω in U(diag(ε) ⊕ 1) has ‖ω‖ ≤ (n+1)²(6B)^{2M+1}, and j(r) = (r, ω⁻¹(r ⊕ 1)ω) satisfies
`IsTwoFactor` for l, −l', with phase `HCParam.phase` zero and second component of j(r) − 1 equal
to ω⁻¹((r−1) ⊕ 0)ω. -/
lemma IsSteep.exists_isTwoFactor_restriction {n X} [Fintype n] [Fintype X] {ε B h l l' M} {e :
  X ⊕ Fin M ≃ n} {e' : X ⊕ Fin (M + 1) ≃ n ⊕ Unit} (hM : Even M) (H : IsSteep l B e) (H' :
  IsSteep l' B e') (hg : l'.HasGap h) (hB : 1 ≤ B) : ∃ ω : USign (ε ⊕ᵥ 1),
  let j := (MonoidHom.id _).prod ((MulAut.conj ω).symm.toMonoidHom.comp (U.inl ..))
  ‖ω.val.val‖ ≤ card (n ⊕ Unit) ^ 2 * (6 * B) ^ (M + (M + 1)) ∧ IsTwoFactor l (-l') j (e' ∘ .inl) B
    e 0 ∧ ∀ s, (subOnePair j s).2 = ω⁻¹.val.val * (subOnePair j s).1.fromBlocks 0 0 0 * ω.val.val :=
  let x := Fin.append (-l'.lowestKType <| e' <| .inr ·.rev) (l.lowestKType ∘ e ∘ .inr)
  have o : ∀ i j, _ ∧ |(x i - x j : ℝ)| ≤ 6 * B := by
    simp only [Pi.neg_apply, @Fin.forall_fin_add (_ + 1), Fin.append_left, Int.cast_neg,
      sub_neg_eq_add, Fin.append_right, Function.comp_apply, neg_lt_neg_iff,
      H'.weight_strictAnti.lt_iff_gt, Fin.rev_lt_rev, Fin.natAdd_lt_natAdd_iff,
      H.weight_strictAnti.lt_iff_gt, imp_self, true_and, x]
    rify
    grind [IsSteep]
  have ⟨c, c1, hc⟩ := @exists_lagrange_weights _ x (o · · |>.1)
  let r {n} (g : Fin n → _) s y := (∏ j ∈ s, (x y - x (g j) : ℝ)) / c y
  let d a := r (.natAdd _) Finset.univ (.castAdd _ a) * (-1) ^ a.val
  let R y a := d a * r (.castAdd _) (Finset.univ.erase a) y
  have coefficients := lagrange_restriction_coefficients x c c1 hc
  have E (a b : Fin (M + 1)) : R (.castAdd _ b) a = ite (a = b) 1 0 := coefficients.1 a b
  have pairing (a b : Fin (M + 1)) : (∑ y, R y a * (-1) ^ y.val * R y b) = d a * d b :=
    coefficients.2 a b
  let f := e.sumCongr 1
  let C : Matrix ((X ⊕ Fin M) ⊕ Unit) (X ⊕ Fin (M + 1)) ℂ :=
    fromRows (fromBlocks 1 0 0 (Matrix.of fun k a ↦ R (.natAdd _ k) a.rev))
      (Matrix.of fun () ↦ 0 ⊕ᵥ (d ·.rev))
  have diagonalTransport {α β : Type} (g : α ≃ β) (signs : β → ℤˣ) :
      Matrix.reindex g g (signMatrix (signs ∘ g)) = signMatrix signs := by
    ext a b
    by_cases h : a = b <;> simp [signMatrix, Matrix.reindex_apply, h]
  have reverseSign (a : Fin (M + 1)) : (-1 : ℂ) ^ a.rev.val = (-1 : ℂ) ^ a.val := by
    have sum : a.rev.val + a.val = M := by simp [Fin.val_rev]; omega
    have cancel : (-1 : ℂ) ^ a.rev.val * (-1) ^ a.val = 1 := by
      rw [← pow_add, sum, hM.neg_one_pow]
    calc
      (-1 : ℂ) ^ a.rev.val = (-1) ^ a.rev.val * ((-1) ^ a.val * (-1) ^ a.val) := by
        rw [← pow_add, ← two_mul, pow_mul]
        simp
      _ = (-1) ^ a.val := by rw [← mul_assoc, cancel, one_mul]
  have hC : Matrix.conjTranspose C *
      (signMatrix ((ε ⊕ᵥ 1) ∘ f) * C : Matrix ((X ⊕ Fin M) ⊕ Unit) (X ⊕ Fin (M + 1)) ℂ) =
      signMatrix ((ε ⊕ᵥ 1) ∘ e') := by
    have k (a b : Fin (M + 1)) := congrArg Complex.ofReal
      ((Fin.sum_univ_add fun y ↦ R y a * (-1) ^ y.val * R y b).symm.trans (pairing a b))
    simp only [Fin.val_natAdd, Fin.val_castAdd, E, pow_add] at k
    ext a b
    rw [signMatrix]
    erw [gram_diagonal_entry C (fun t ↦ (((ε ⊕ᵥ 1) ∘ f) t : ℂ)) a b]
    cases a <;> cases b <;>
      simp only [RCLike.star_def, Function.comp_apply, Equiv.sumCongr_apply, Equiv.Perm.coe_one,
        sum_sum_type, fromRows_apply_inl, Sum.map_inl, Sum.elim_inl, fromBlocks_apply₁₁,
        Matrix.one_apply, @eq_comm X, apply_ite, map_one, map_zero, H.sign_inl, Units.val_one,
        Int.cast_one, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        fromBlocks_apply₂₁, Matrix.zero_apply, H.sign_inr, Units.val_pow_eq_pow_val,
        Units.val_neg, Int.reduceNeg, Int.cast_pow, Int.cast_neg, sum_const_zero, add_zero,
        Finset.univ_unique, PUnit.default_eq_unit, fromRows_apply_inr, of_apply, Pi.zero_apply,
        Sum.map_inr, id_eq, Sum.elim_inr, Pi.one_apply, signMatrix, Matrix.diagonal,
        Sum.inl.injEq, H'.sign_inl, ite_eq_left_iff, zero_ne_one, imp_false, Decidable.not_not,
        ite_eq_right_iff, one_ne_zero, ite_self_left, imp_self, C, f, fromBlocks_apply₁₂,
        fromBlocks_apply₂₂, zero_mul, one_mul, reduceCtorEq, ite_self, conj_ofReal, zero_add,
        sum_const, Finset.card_singleton, one_smul, Sum.inr.injEq, H'.sign_inr]
    rename_i a b
    have hk := k a.rev b.rev
    simp +contextual [hM.neg_one_pow, mul_assoc, apply_ite, Fin.rev_inj] at hk
    grind [neg_one_pow_eq_ite]
  have hω : (Matrix.reindex f e' C)ᴴ * signMatrix (ε ⊕ᵥ 1) * Matrix.reindex f e' C =
      signMatrix (ε ⊕ᵥ 1) := by
    have hgram := congrArg (Matrix.reindex e' e') hC
    rw [diagonalTransport] at hgram
    conv_lhs => rw [conjTranspose_reindex, ← diagonalTransport f (ε ⊕ᵥ 1), Matrix.mul_assoc]
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv] at hgram ⊢
    convert hgram using 1
    congr
  let ω := U.of IsHermInvolution.isUnit (Matrix.reindex f e' C) hω
  ⟨ω, by
  refine ⟨sq (_ : ℝ) ▸ l2_opNorm_le_of_apply ((reindex_equiv f).1.2 ?_), have A s := ?_; ⟨⟨H,
      fun s ↦ ?_, by simp [trace_conj']; simp [trace], by simp, by simp, by simp [H'.sign_inl,
      H'.weight_eq_zero], by
              simp only [↓reindex_equiv e', lowestKType_neg, Pi.neg_apply, Int.neg_nonneg, ne_eq,
                Int.cast_neg, Sum.forall, H'.weight_eq_zero, Std.le_refl, Int.cast_zero,
                neg_zero, Nat.ofNat_pos, mul_nonneg_iff_of_pos_left, true_and]
              rify
              grind [IsSteep], fun u hu ↦
      (exists_unitary_sub_one_eq_inclMatrix e H.sign_inl hu.1).imp fun s hs ↦ Prod.ext hs ?_⟩, A⟩⟩
  · have abs_r {m : ℕ} (g : Fin m → Fin (M + 1 + M)) (S : Finset (Fin m))
        (y : Fin (M + 1 + M)) : |r g S y| ≤ (6 * B) ^ m := by
      have cpos : 0 ≤ c y := zero_le_one.trans (c1 y).1
      dsimp only [r]
      rw [abs_div, abs_of_nonneg cpos, abs_prod]
      refine (div_le_self (by positivity) (c1 y).1).trans ?_
      calc
        _ ≤ ∏ _j ∈ S, 6 * B  := prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ (o y (g j)).2
        _ ≤ _ := by
          rw [prod_const]
          exact pow_le_pow_right₀ (by linarith) (card_finset_fin_le _)
    simp only [↓reindex_equiv e', Fin.val_rev, Nat.reduceSubDiff, ofReal_mul, ofReal_pow,
      ofReal_neg, ofReal_one, reindex_apply, val_of_coe, submatrix_apply, Equiv.symm_apply_apply,
      pow_add, pow_one, Sum.forall, fromRows_apply_inl, fromBlocks_apply₁₁, Matrix.one_apply,
      apply_ite, norm_one, norm_zero, fromBlocks_apply₁₂, Matrix.zero_apply, forall_const,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, Complex.norm_mul, norm_real, norm_eq_abs,
      norm_pow, norm_neg, one_pow, mul_one, fromRows_apply_inr, Sum.elim_inl, Pi.zero_apply,
      Sum.elim_inr, ω, C, R, d]
    split_ands <;> repeat grw [abs_r]
    all_goals bound
  · erw [mul_assoc, Units.eq_inv_mul_iff_mul_eq]
    simp [mul_sub, ← sub_one_mul, mul_assoc, ← ext_iff]
  · rw [HCParam.phase, A, trace_mul_cycle', ← mul_assoc, ← fromRows_toRows (ω.val.val * _),
      ((Matrix.reindex e e').symm.injective (Matrix.ext ?_) : toRows₁ _ = fromCols (intDiagonal
      l.lowestKType) (replicateCol Unit (ofReal ∘ (0 ⊕ᵥ -r (.castAdd _) Finset.univ ∘ .natAdd _) ∘
      e.symm)) * ω.val.val)]
    · simp only [trace, intDiagonal, Matrix.diagonal, MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.prod_apply, MonoidHom.id_apply, MonoidHom.coe_comp, MonoidHom.coe_ofClass,
      Function.comp_apply, MulAut.conj_symm_apply, diag_apply, lowestKType_neg, Pi.neg_apply,
      Int.cast_neg, InvMemClass.coe_inv, coe_units_inv, fromRows_mul, Matrix.mul_assoc,
      isUnit_iff_ne_zero, ne_eq, GeneralLinearGroup.det_ne_zero, not_false_eq_true,
      mul_nonsing_inv_cancel_left, fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero,
      sum_sum_type, fromRows_apply_inl, fromCols_apply_inl, Finset.univ_unique,
      PUnit.default_eq_unit, fromRows_apply_inr, sum_singleton, sub_add_cancel_left,
      Pi.zero_apply, neg_eq_zero]
      erw [← Matrix.mul_assoc, Matrix.mul_apply]
      exact sum_eq_zero fun u _ ↦ by cases u <;> simp
    · intro i j
      let W := ω.val.val
      change (W * intDiagonal (-l').lowestKType) (.inl (e i)) (e' j) =
        (fromCols (intDiagonal l.lowestKType) (replicateCol Unit
          (ofReal ∘ (0 ⊕ᵥ -r (.castAdd _) Finset.univ ∘ .natAdd _) ∘ e.symm)) * W) (e i) (e' j)
      conv_rhs => erw [← Matrix.fromRows_toRows W, Matrix.fromCols_mul_fromRows]
      erw [intDiagonal, Matrix.mul_diagonal, Matrix.add_apply, intDiagonal, Matrix.diagonal_mul]
      erw [Matrix.mul_apply, Fintype.sum_unique]
      simp only [Matrix.toRows₁_apply, Matrix.toRows₂_apply, Matrix.replicateCol_apply]
      cases i <;> cases j <;>
        simp only [val_of_coe, Pi.neg_apply, Fin.append_left, Int.cast_neg, Fin.append_right,
          Function.comp_apply, sub_neg_eq_add, Fin.rev_rev, Fin.val_rev, Nat.reduceSubDiff,
          ofReal_mul, ofReal_div, ofReal_prod, ofReal_sub, ofReal_neg, ofReal_intCast,
          ofReal_pow, ofReal_one, ofReal_add, reindex_apply, Equiv.sumCongr_symm,
          submatrix_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_apply_apply,
          fromRows_apply_inl, fromBlocks_apply₁₁, Matrix.one_apply, lowestKType_neg,
          H'.weight_eq_zero, neg_zero, Int.cast_zero, mul_zero, H.weight_eq_zero, mul_ite,
          mul_one, ite_self, Sum.elim_inl, Pi.zero_apply, ofReal_zero, PUnit.default_eq_unit,
          Sum.map_inr, fromRows_apply_inr, of_apply, add_zero, W, f, C, R, d, r, x, ω,
          fromBlocks_apply₁₂, Matrix.zero_apply, mul_neg, zero_mul, Sum.elim_inr,
          fromBlocks_apply₂₁, fromBlocks_apply₂₂, neg_mul]
      rename_i i j
      let weights (k : Fin (M + 1)) : ℂ :=
        (l.lowestKType (e (.inr i)) : ℂ) + (l'.lowestKType (e' (.inr k.rev)) : ℂ)
      have product : (∏ k, weights k) = weights j.rev * ∏ k ∈ univ.erase j.rev, weights k :=
        (mul_prod_erase univ weights (mem_univ j.rev)).symm
      simp only [weights, Fin.rev_rev] at product
      rw [product]
      ring
  erw [A, hs, mul_assoc, Units.inv_mul_eq_iff_eq_mul, ← (Matrix.reindex f e').symm.apply_eq_iff_eq]
  simp [← Matrix.mul_assoc, entrywise, ω, C, f, inclMatrix, reindex_equiv e]⟩

end GRH
