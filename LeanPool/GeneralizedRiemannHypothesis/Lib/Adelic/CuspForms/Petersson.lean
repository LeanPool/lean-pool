/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.Star.Orthogonal
public import Mathlib.Analysis.Convex.Integral
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.CuspForms.RealConvolution

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: rapid decay, finite dimension and Poincaré series for cusp forms, and algebraic
modular forms. Here a form is a bounded function reproduced by an integrable minimal idempotent,
with no differential equation. Cuspidality is a bound by the oscillation along unipotent orbits,
with explicit depth, and the cusp is spanned by the shortest vectors of a sorted Minkowski basis.
Source: A. Borel, Automorphic forms on reductive groups (Park City lectures), 7.6-7.9 and 8.3-8.4;
I. Satake, Caractérisation de l'espace des Spitzenformen, Sém. H. Cartan 10 (1957/58), exp. 9 bis;
R. Godement, Série de Poincaré et Spitzenformen, ibid., exp. 10; R. Godement, The spectral
decomposition of cusp forms, Proc. Sympos. Pure Math. 9 (1966) 225-234; S. Miller and W. Schmid, On
the rapid decay of cuspidal automorphic forms, Adv. Math. 231 (2012), arXiv 1106.2149; G. Muić,
Smooth cuspidal automorphic forms and integrable discrete series, arXiv 1610.05483 (cuspidality
through N. Wallach, On the constant term of a square integrable automorphic form, 1984); B. Gross,
Algebraic modular forms, Israel J. Math. 113 (1999) 61-93.

Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

This file: Every conjugate of a small ball in U(J) contains a dilation along an isotropic subspace.
After a rational translation, the pair's operator norm is bounded by a height power. Bounded forms
of integrable discrete series type are cuspidal. Petersson product: invariance, self-adjoint
projector, rank-one action on real translates of forms. -/

@[expose] public section

namespace GRH

open scoped WithCStarModule

open Matrix Submodule U Norms.L2Operator MatMul Space G Prod

/-- Let J be a hermitian involution, A totally isotropic, x∈U(J), c>0. Some y in U(J) has ‖y−1‖
≤ c and g = xyx⁻¹ acts on A by the scalar 1+c and satisfies w*Jgv = w*Jv for all v, w
orthogonal to A. -/
lemma exists_conj_mem_dilationGroup {n m : Type} [Fintype n] {J} {A : Matrix n m ℂ}
    [H : IsHermInvolution J] (hA : Aᴴ * (J * A) = 0) x {c} (hc : 0 < c) : ∃ y : U J,
        dist y.val.val 1 ≤
  c ∧ (x * y * x⁻¹, .mk0 (1 + c) (mod_cast by positivity)) ∈ dilationGroup A := by
  let B := Aᴴ * (J * x.val.val * J)
  let p := toEuclideanCLM (𝕜 := ℂ).symm B.toEuclideanLin.kerᗮ.starProjection
  have projection : IsStarProjection B.toEuclideanLin.kerᗮ.starProjection := by simp
  have hp : IsStarProjection p := by
    rw [isStarProjection_iff'] at projection ⊢
    exact ⟨by simp only [p, ← map_mul, projection.1],
      by
        let e := (toEuclideanCLM (𝕜 := ℂ) (n := n)).symm
        exact (e.map_star' _).symm.trans (congrArg e projection.2)⟩
  have k {l} (v : Matrix n l ℂ) : B * v = 0 ↔ p * v = 0 := by
    simpa [Matrix.ext_col_iff, p, starProjection_eq_self_iff]
      using! congr(∀ j, -$(p.toEuclideanCLM_toLp (vᵀ j)) = 0)
  have e z l (w : Matrix n l ℂ) h := congr($((k (x.val.valᴴ * J * w)).1 h)ᴴ * (p * z))
  have projectionNorm (hstar : IsSelfAdjoint ((1 + c)⁻¹ • (J * p * J))) (hzero :
      p * ((1 + c)⁻¹ • (J * p * J)) = 0) :
      ‖p - (1 + c)⁻¹ • (J * p * J)‖ = max ‖p‖ ‖(1 + c)⁻¹ • (J * p * J)‖ :=
    ((hp.isSelfAdjoint.isStarOrtho_iff_mul_eq_zero hstar).2 hzero).norm_sub
  rcases e 1, congr(-$((k _).2 hp.mul_one_sub_self)ᴴ)
  use of H.isUnit (1 + c • (p - (1 + c)⁻¹ • (J * p * J))) ?_
  on_goal 1 =>
    grw [val_of_coe, dist_self_add_left, norm_smul, projectionNorm, norm_smul, hp.norm_le,
      IsStarProjection.norm_le (e := _ * _)]
  all_goals simp_all only [
    Matrix.mul_assoc, toLpLin_mul_same, isStarProjection_iff', star, ← form_mul_inv_eq,
    InvMemClass.coe_inv, coe_units_inv, ← J.mul_assoc J, H.mul_self, Matrix.one_mul,
    isUnit_iff_ne_zero, ne_eq, GeneralLinearGroup.det_ne_zero, not_false_eq_true,
    mul_nonsing_inv_cancel_left, ↓conjTranspose_mul, H.isHermitian.eq, conjTranspose_conjTranspose,
    hp.isIdempotentElem.mul_self_mul, conjTranspose_zero, Matrix.zero_mul, IsSelfAdjoint,
    conjTranspose_smul,
    Matrix.mul_smul, one_mul, smul_zero, (k _).1, fieldEq, forall_const, mul_one,
    one_classical, conjTranspose_sub, conjTranspose_one, Matrix.sub_mul, neg_sub, neg_zero,
    sub_eq_zero, Real.norm_eq_abs, abs_of_pos, _root_.norm_inv, zero_lt_one, add_pos, fieldLe,
    le_add_iff_nonneg_right, hc.le, sup_of_le_left, Std.le_refl, dilationGroup, Subgroup.ofDiv,
    Subgroup.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_ofPred_eq,
    Subgroup.coe_mul, Units.val_mul, val_of_coe, Matrix.mul_add, Algebra.mul_smul_comm,
    Matrix.mul_sub, Matrix.add_mul, mul_nonsing_inv, Algebra.smul_mul_assoc, smul_mul,
    Matrix.mul_zero, sub_zero, Units.smul_mk0, add_smul, one_smul, Complex.coe_smul, mul_zero,
    add_zero, implies_true, and_self, B, fieldLt, conjTranspose_add, zero_sub, smul_neg,
    smul_add]
  match_scalars <;> field

namespace ThetaKernel

variable {E n n'} [Field E] [CMType E] [Fintype n] [Fintype n'] {s t X} [NormedAddCommGroup X]
  [NormedSpace ℂ X] [CompleteSpace X] {S : Space E n s} {V : Space E n' t} (Θ : ThetaKernel X S V)

/-- The operator norms ‖ω(k)‖ of a theta kernel on a Banach space are bounded for k in a compact
subset of the product of the two adelic groups (Banach–Steinhaus). -/
lemma exists_norm_le_of_isCompact {K} (hK : IsCompact K) : ∃ C, ∀ k ∈ K, ‖Θ.ω k‖ ≤ C :=
  .imp (fun _ ↦ SetCoe.forall'.2) (banach_steinhaus fun φ ↦ by
    simpa using hK.exists_bound_of_continuousOn (f := (Θ.ω · φ)) (by fun_prop))

/-- Fix g₀ in the group of S. For all large exponents a, every g in the group of V has a
translate γg, γ rational, with ‖ω(g₀, γg)‖ ≤ C·ht(g)^a, where C does not depend on g. -/
lemma exists_rat_norm_le_height g₀ : ∀ᶠ a in .atTop, ∀ g,
  ∃ γ ∈ V.Γ, ‖Θ.ω (g₀, γ * g)‖ ≤ 2 ^ a * V.height g ^ a := by
  choose Ω hΩ H using V.mahler_criterion 2
  choose C c using Θ.exists_norm_le_of_isCompact ((isCompact_singleton.insert g₀).prod
    (hΩ.union ((isCompact_univ_pi fun _ ↦ isCompact_U_norm_le _).prod isCompact_singleton)))
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop C] with a ha g
  choose k b using exists_nat_pow_near (one_le_height g) one_lt_two; grw [← b.1, pow_right_comm]
  replace b := (le_firstMinimum_iff.1 (inv_le_of_inv_le₀ firstMinimum_pos b.2.le)).2
  induction k generalizing g with
  | zero =>
    obtain ⟨γ, hγ, hγg⟩ := H g (inv_le_of_inv_le₀ two_pos (by grind [le_firstMinimum_iff]))
    refine ⟨γ, hγ, ?_⟩
    grw [c] <;> simp [*]
  | succ k ih =>
    let W := V.move g
    choose y hy K _ using fun w ↦ exists_conj_mem_dilationGroup (A := fun i (ξ :
      {ξ ∈ W.baseLattice | ‖W.archCoords ξ‖ < 1}) ↦ W.archCoords ξ (w, i)) (Matrix.ext fun ⟨_, a,
      h⟩ ⟨_, b, k⟩ ↦ (stdForm_dotProduct_fst ..).symm.trans (by rw [stdForm_vecAtPoint,
      form_eq_zero_of_norm_mul_lt_one a b (by grw [k.le, mul_one, h])]; simp)) 1 one_pos
    apply_rw [norm_le_norm_add_const_of_dist_le] at hy
    obtain ⟨γ, hγ, translated⟩ := ih (g * (y⁻¹, 1))
      (fun ξ h₁ _ ↦ by_cases id fun l ↦ by
      have ⟨h₁, q⟩ := (W.mem_and_norm_le_of_vecAtPoint ξ _ ξ (mat (y⁻¹, 1)) 1
        ((U.norm_inv _).trans_le <| hy ·) (by simp [W, -inv_mk, move_vecAtPoint, mat])).imp_left
          (· (by simp [ite_mem]) h₁)
      norm_num [pow_succ] at *
      grw [(PiLp.ext _ : archCoords _ ξ = (2 : ℂ) • W.archCoords ξ), norm_smul, ← b] <;>
        simp_intro .. [*, W, archCoords, move_vecAtPoint, ← mulVec_mulVec]
      erw [fst_sum]; simpa [W, archCoords, move_vecAtPoint] using! congrFun₂ (K _) _ ⟨ξ, h₁, by
        grw [q, l, (IsStarProjection.one _).norm_le, ← one_le_pow₀] <;> norm_num⟩)
    refine ⟨γ, hγ, ?_⟩
    grw [pow_succ, ← mul_assoc, ← translated, ← ha, ← c (1, y, 1) ⟨.inr rfl, by tauto⟩,
      ← norm_mul_le]
    simp [Prod.mul_def, mul_assoc, ← map_mul]

end ThetaKernel

open Subgroup MeasureTheory Real Set  Metric ComplexConjugate InnerProductSpace

/-- F a form, its type a cusp kernel; a an isotropic adelic matrix, nonzero at each infinite
place; N the u fixing a, trivial on a^⊥/a. If N ⊆ (g⁻¹Γg ∩ N)K, K compact, and |F(gx) −
F(g)| ≤ D on K, then |F(g)| ≤ D.

Known result: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular
forms. -/
lemma Space.IsForm.norm_le_of_dist_le {E n s} [Field E] [CMType E] [Fintype n] [Nonempty n]
    {V : Space E n s} {F B e a K g D} (he : IsCuspKernel B e) (hA : aᴴ * (stdForm E s * a) = 0)
  (z : ∀ w, a.map (evalInf w) ≠ 0) (hK : IsCompact K) (d : ∀ x ∈ K, dist (F (g * x)) (F g) ≤ D) (k :
  V.IsForm e F) :
  let N := (dilationGroup (m := n) a).comap (_root_.GRH.G.toUnitary.toMonoidHom.prod 1)
  (∀ u : N, ∃ γ ∈ (V.move g).Γ.subgroupOf N, γ.val * u ∈ K) → ‖F g‖ ≤ D := by
  intro N hK'
  have p γ i x := by simpa [mul_assoc] using k.rat_mul _ (V.mem_move_Γ g (g := γ).1 i) (g * x)
  have : IsClosed N.carrier := by
    repeat' first | (intro) | fun_prop | apply_rules only [
      IsClosed.and, isClosed_eq, isClosed_iInter] | simp only [← G.mat.eq_1, ofPred_forall,
      MulEquiv.toMonoidHom_eq_coe, MonoidHom.prod_apply, MonoidHom.coe_ofClass,
      MonoidHom.one_apply, one_smul]
  obtain ⟨c, m, C, b⟩ := k.toIsAutomorphic.continuous,
    isFiniteMeasure_quotMeasure_of_cocompact (G := N) .haar ⟨_, hK.preimage_val, hK'⟩, k.bounded
  have := isMulRightInvariant_of_finite_covolume m
  have u w x y : (x.map (evalInf w))ᴴ * (signMatrix s * .map y (evalInf w)) =
    (xᴴ * (stdForm E s * y)).map (evalInf w) := by simp [stdForm]; rfl
  convert (convex_closedBall ..).average_mem isClosed_closedBall (.of_forall (hK' · |>.elim
    fun γ ⟨i, j⟩ ↦ p _ i _ ▸ d _ j)) (IntegrableOn.of_bound m.measure_univ_lt_top (by
    fun_prop) C (by simp [b]))
  rw [average_eq, smul_eq_zero_of_right]
  on_goal 1 => simp
  refine .trans (by simpa [mul_assoc, k.realConv_eq he.toIsIdempotentKernel.integrable] using
      (integral_mul_realConv k.isBoundedMeasurable
    he.toIsIdempotentKernel.integrable (integrable_const 1) (g * · : N → _)))
    (integral_idem_mul_eq_zero (fun g ↦ log ‖(g
    Classical.ofNonempty)⁻¹.val.val * a.map _‖) _ (⨅ w, (dilationGroup (a.map (evalInf w))).comap
      (.prodMap (Pi.evalMonoidHom _ w) (.id _))) he.toIsIdempotentKernel he.integrable_moment
      (.log ?_ ?_)
    (fun x g ↦ (abs_sub_le_iff.2 ⟨.trans_eq ?_ (U.norm_inv (g Classical.ofNonempty)), ?_⟩).trans ?_)
    (fun _ h g ↦ .trans (by erw [mul_assoc, (inv_mem (Subgroup.mem_iInf.1 h _)).1]) ?_)
    ((nhds_basis_closedBall.forall_iff (by introv _; gcongr)).2
    fun δ h ↦ ⟨_, (log_pos ((Complex.re_le_norm _).trans_lt' ?_)).ne', fun x ↦
    (Classical.skolem.1 fun w ↦
    exists_conj_mem_dilationGroup ?_ _ h).imp fun _ _ ↦ by simpa [dist_pi_le_iff', ← forall_and]⟩)
    (.ofNormedAddCommGroup (fun x ↦ ∫ v : N,
    F (g * (v.val * (x, 1))) ∂_) (continuous_of_dominated ?_
    ?_ (integrable_const C) (.of_forall ?_)) (C * _) fun _ ↦ norm_integral_le_of_norm_le_const ?_)
    (fun r h _ ↦ .trans ?_ (identDistrib_orbitMeasure_mul_right ⟨(r, 1), ?_, ?_⟩ ?_).integral_eq) 1)
  repeat first | fun_prop | grw [← log_div, log_le_self, div_le_iff₀,
    ← norm_mul_le] | simp +contextual only [
    InvMemClass.coe_inv, ne_eq, norm_eq_zero, Units.mul_right_eq_zero, not_false_eq_true,
    implies_true, Pi.mul_apply, _root_.mul_inv_rev, coe_mul, Units.val_mul, mul_assoc,
    Std.le_refl, norm_pos_iff, norm_nonneg, div_nonneg, Units.mul_inv_cancel_left,
    le_prod_opNorm, Nat.add_eq_zero_iff, one_ne_zero, and_false, Units.inv_eq_val_inv,
    MonoidHom.coe_prodMap, Pi.coe_evalMonoidHom, MonoidHom.coe_id, map_snd, snd_inv, id_eq,
    Units.smul_def, Units.val_inv_eq_inv_val, Algebra.mul_smul_comm, norm_smul,
    _root_.norm_inv, inv_eq_zero, Units.ne_zero, log_mul, log_inv, Units.val_mk0,
    Complex.add_re, Complex.one_re, Complex.ofReal_re, lt_add_iff_pos_right, evalInf_apply,
    fst_zero, Pi.zero_apply, Matrix.map_zero, Filter.eventually_true, Subtype.forall,
    Prod.forall, mk_mul_mk, mul_one, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
    Subgroup.smul_def, smul_eq_mul, mem_subgroupOf, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.prod_apply, MonoidHom.coe_ofClass, MonoidHom.one_apply,
    one_smul, *] | grw [← le_self_pow₀]
  all_goals
    intros
    apply matrix_ext_𝔸 _ (by simp only [↓Matrix.map_mul]; erw [one_mul])
  · simpa using! (Subgroup.mem_iInf.1 h · |>.1)
  simp_intro _ [← u]; apply (Subgroup.mem_iInf.1 h _).2 <;> simp [*]

namespace Space

variable {E n} [Field E] [CMType E] [Fintype n] {s} {V : Space E n s} {e F F' B} (he :
  IsCuspKernel B e) (h : V.IsForm e F) (h' : V.IsForm e F') {α β}

attribute [local simp ←] integral_conj integral_const_mul integral_mul_const

lemma integral_comp_mul_right x (a : V.Γ.FixesLeft F) (c : Continuous F := by fun_prop) :
    ∫ g, F (g * x) ∂V.quotMeasure = ∫ g, F g ∂V.quotMeasure ∧
  (Integrable (F <| · * x) V.quotMeasure ↔ Integrable F V.quotMeasure) :=
  identDistrib_orbitMeasure_mul_right x (a _ ·.property) |> fun i ↦ ⟨i.integral_eq,
      i.integrable_iff⟩

lemma inner_eq_petersson (y y' : V.Form e) : ⟪y, y'⟫_ℂ = V.petersson y y' := rfl

lemma IsAutomorphic.petersson_comp_mul_right : V.IsAutomorphic F → V.IsAutomorphic F' → ∀ x,
  V.petersson (F <| · * x) F' = V.petersson F (F' <| · * x⁻¹)
  | {..}, {..}, x =>
    .trans (by simp [petersson]) (integral_comp_mul_right x (by grind [mul_assoc])).1

lemma inner_formRep k y y' : ⟪V.formRep e k y, V.formRep e k y'⟫_ℂ = ⟪y, y'⟫_ℂ :=
  by simpa [-Prod.inv_mk] using! y.property.petersson_comp_mul_right (y'.property.comp_mul_right
      k).toIsAutomorphic k

@[simp] lemma conj_petersson : conj (V.petersson F F') = V.petersson F' F := by simp [petersson,
  mul_comm]

include h

lemma IsForm.conj : V.IsForm (star e) (star F) := ⟨h.toIsAutomorphic.conj, h.bounded.imp (by simp),
  by simpa [realConv, ↓funext_iff] using! congrArg star ∘ h.realConv_eq ∘
  (starL' ℝ).integrable_comp_iff.1⟩

include he

/-- Rank one formula: for a cusp kernel e, a form F of type e and x in G_∞, R(e) sends the
translate F(· x) to conj(e(x))/e(1) · F. -/
lemma IsForm.realConv_translate x g : ∫ z, e z * F (g * (z, 1) * (x, 1)) = conj (e x) / e 1 * F g :=
  h.realConv_eq he.toIsIdempotentKernel.integrable ▸ by
    simpa [realConv, ↓he.convolution_eq, he.apply_inv, mul_assoc] using
      congr($(realConv_realConv h.isBoundedMeasurable
        he.toIsIdempotentKernel.integrable he.toIsIdempotentKernel.integrable x) g)

include h'

/-- For a cusp kernel e on G_∞, forms F, F' of type e and x ∈ G_∞, the Petersson product of F
with the right translate F'(· x) is conj(e(x))/e(1) times ⟨F, F'⟩. -/
lemma IsForm.petersson_real_translate x :
  V.petersson F (F' <| · * (x, 1)) = conj (e x) / e 1 * V.petersson F F' := by
  have t := h'.isBoundedMeasurable.comp (· * (x, 1))
  nth_rw 1 [← conj_petersson, ← h.realConv_eq, petersson_realConv_right, ← integral_inv_eq_self] <;>
    simp [he.apply_inv, h.petersson_comp_mul_right, h'.toIsAutomorphic.comp_mul_right,
    ← petersson_realConv_right t, he.toIsIdempotentKernel.integrable, h.isBoundedMeasurable, t]
  simp [petersson, realConv, h'.realConv_translate he]; ac_rfl

/-- For a cusp kernel e on G_∞, forms F, F' of type e and α, β integrable on G_∞, ⟨R(α)F,
R(β)F'⟩ equals ⟨F, F'⟩ times ∫∫ conj(α(x)) β(y) conj(e(x⁻¹y))/e(1) dy dx. -/
lemma IsForm.petersson_realConv_realConv (hα : Integrable α) (hβ : Integrable β) : V.petersson
  (realConv α F) (realConv β F') = (∫ x, ∫ y, conj (α x) * β y * (conj (e (x⁻¹ * y)) / e 1)) *
  V.petersson F F' := V.conj_petersson ▸ by simp [↓petersson_realConv_right,
  h.petersson_comp_mul_right, mul_assoc, h.petersson_real_translate he, *,
  h'.toIsAutomorphic.comp_mul_right,
  h'.isBoundedMeasurable, h.isBoundedMeasurable, fun x ↦ h.isBoundedMeasurable.comp (· * x),
  isAutomorphic_realConv _ _ h'.rat_mul h'.exists_level.choose_spec]

end Space

end GRH
