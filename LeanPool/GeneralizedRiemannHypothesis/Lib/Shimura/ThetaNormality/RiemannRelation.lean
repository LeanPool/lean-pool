/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Shimura.ThetaModuli.FlatClosure
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Shimura.ThetaModuli.ThetaTorus

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: Normal generation of sections on abelian varieties, kept under good reduction.
Only degrees that are powers of one integer r are treated here, over a rank-one valuation ring of
the complex numbers. Powers of the sup-norm ball of theta functions are the balls, reduction keeps
the ranks, and no cohomology or vanishing theorem is used. Source: S. Koizumi, Theta relations and
projective normality of abelian varieties, Amer. J. Math. 98 (1976); T. Sekiguchi, J. Math. Soc.
Japan 29 (1977) for characteristic p; G. Kempf, Multiplication over abelian varieties, Amer. J.
Math. 110 (1988).

Known result: Riemann's theta relations. They are stated here in one variable for the theta
coordinates of a PEL torus, with multipliers in the ring of integers of a CM field in place of the
matrix with entries ±1/2. The proof uses Schur orthogonality for the theta group. Source: C.-L.
Chai, Riemann's theta formula (2014), Theorem 1.2; A. Nagano, On Riemann type relations for theta
functions on bounded symmetric domains of type I, arXiv 2301.09243 (2023), Theorem 1.1; D. Mumford,
On the equations defining abelian varieties I, Invent. Math. 1 (1966) §3; G. Kempf, Linear systems
on abelian varieties, Amer. J. Math. 111 (1989) 65–94.

This file: Riemann's theta relation; largest theta constants; reduction cut out by level points. -/

@[expose] public section

namespace GRH

open Complex Finite LatticeForm Finset Fint Function Module MvPolynomial NNReal NumberField
  PeriodMap Submodule thetaSpace

variable {V E k K : Type} [FinComplexSpace V] {v} [Field E] [CMBase E] {D : PEL E} {g ℓ} (x :
  ThetaTorus D g ℓ V) [Fintype K] (a : K → 𝓞 E) {μ μ' : K → D.T} {w t} (p : K → 𝓞 E × 𝓞 E)

namespace ThetaTorus

attribute [-simp] map_eq_zero map_smul nsmul_eq_mul

noncomputable instance : Module (𝓞 E) D.T := module ⟨_, by
  rintro a ⟨y⟩ h; exact (D.mem_T _).2 fun z k ↦ by simpa [xiForm, ↓star_smul] using
    ((D.mem_T y).1 h (algebraMap E (𝔸f E) (star a) • z) (torsionClass.ker.smul_mem (star a) k))⟩

/-- For pairs p_l = (a_l, b_l) in O_E: ∑ ā_l a_l = r and ∑ ā_l b_l = 0, with r the degree in the
data D. -/
def IsRiemannTuple (D : PEL E) := ∑ l, star (p l).1 * (p l).1 = D.r ∧ ∑ l,
  star (p l).1 * (p l).2 = 0

/-- The family of coefficient pairs, on two copies of the index set, made of (0, second entry of
k_l) on the first copy and of p_l on the second. -/
def doubledCoeffs (k : K → 𝓞 E × _) := Sum.elim (0, k · |>.2) p

/-- For pairs p_k = (a_k, b_k) in O_E, μ_k in T and w in V, the function z ↦ ∏_k θ_{μ_k}(a_k z +
b_k w) on V. -/
noncomputable def thetaProduct (μ : K → _) w z := ∏ k,
  x.thetaCoord (μ k) (x.intAction (p k).1 z + x.intAction (p k).2 w)

attribute [local simp] thetaShift_apply exp_add exp_neg Ideal.Quotient.eq_zero_iff_mem map_eval
  PeriodMap.torsionLift bicharacter thetaCoord_ne_zero periodPoint
  PeriodMap.sub_mem_periodLattice_iff adjoint thetaProduct Valuation.pos_iff canonicalMultiplier
  div_eq_inv_mul mul_pow thetaNorm_pow thetaRanks

/-- Let ∑ ā_k a_k = r, ∑ ā_k b_k = 0, ∑ ā_k μ_k = t, y over T. If U_{a_k u} θ_{μ_k} = χ(a_k u)
e(⟨a_k y, μ_k⟩) θ_{μ'_k} for all k, then U_u P_μ = χ(u)^r e(⟨y, t⟩) P_{μ'} in degree rB, P =
`ThetaTorus.thetaProduct`. -/
lemma thetaShift_thetaProduct {p} (hp : IsRiemannTuple p D) (ht : ∑ k, star (p k).1 • μ k = t) {u y}
    (k : y ∈ x.latticeOver D.T) (h : ∀ k, x.B.thetaShift (x.intAction (p k).1 u) (x.thetaCoord
  (μ k)) = (x.multiplier (x.intAction (p k).1 u) * x.B.riemannPhase (x.intAction (p k).1 y)
  (x.torsionLift (μ k))) • x.thetaCoord (μ' k)) z : (D.r • x.B).thetaShift u (x.thetaProduct p μ w)
  z = x.multiplier u ^ D.r * x.B.riemannPhase y (x.torsionLift t) * x.thetaProduct p μ' w z := by
  obtain ⟨hp_norm, hp_orth⟩ := hp
  have h_mem : ∑ k, x.intAction (star (p k).1) (x.torsionLift (μ k)) -
      x.torsionLift t ∈ x.periodLattice := by
    have action (c : 𝓞 E) (v : D.Index → E) :
        x.intAction c (x.periodPoint v) = x.periodPoint (c • v) := by
      simp [intAction, ← toRealVectors_smul]
    simp only [torsionLift, action, ← map_sum]
    apply x.sub_mem_periodLattice_iff.mpr
    have coe_smul (c : 𝓞 E) (v : D.T) :
        ((c • v : D.T) : AdelicTorsion E D.Index) = c • (v : AdelicTorsion E D.Index) := rfl
    simpa [map_sum, map_smul, coe_smul] using congrArg Subtype.val ht
  obtain ⟨m, hm⟩ : ∃ m : ℤ, x.B.riemannForm y
      (∑ k, x.intAction (star (p k).1) (x.torsionLift (μ k)) - x.torsionLift t) = m :=
    x.dualLattice_periodLattice.ge k _ h_mem
  -- Moving each coefficient across `x.B` by adjunction turns `hp` into identities of
  -- sums.
  have h_norm (z : V) :
      ∑ k, x.B u (x.intAction (star (p k).1) (x.intAction (p k).1 z)) = D.r *
        x.B u z := by
    simpa [map_sum, mul_sum, adjoint, nsmul_eq_mul] using congrArg
      (fun c : 𝓞 E ↦ x.B u (x.intAction c z)) hp_norm
  have h_orth : ∑ k, x.B u (x.intAction (star (p k).1) (x.intAction (p k).2 w)) =
    0 := by
    simpa [map_sum, mul_sum, adjoint, nsmul_eq_mul] using congrArg
      (fun c : 𝓞 E ↦ x.B u (x.intAction c w)) hp_orth
  have h_chi : x.B.riemannForm
    (x.intAction (D.rescaledBeta * ∑ k, star (p k).1 * (p k).1) u) u =
      x.B.riemannForm (x.intAction (D.rescaledBeta * D.r) u) u := by
        rw [hp_norm]
  -- `exp (π i r c) = exp (π i c) ^ r`, and `exp (2 π i m) = 1` drops out.
  have h_pow (c : ℂ) : cexp (Real.pi * I * (D.r * c)) = cexp (Real.pi * I * c) ^
    D.r := by
    simp [← exp_natCast_mul, mul_left_comm]
  have h_int (c : ℂ) : cexp (2 * Real.pi * I * (c + m)) = cexp (2 * Real.pi * I * c) := by
    simp [mul_add, exp_add, mul_comm _ (m : ℂ)]
  -- By adjunction and `h_chi` the multipliers give `χ(u) ^ r`; by `hm` the phases give
  -- `e(⟨y, t⟩)`, since `e(m) = 1`.
  have h_multiplier : ∏ k, x.multiplier (x.intAction (p k).1 u) = x.multiplier u ^
    D.r := by
    simp only [mul_sum, mul_left_comm, map_sum, map_mul, sum_apply, mul_apply_eq_comp,
      LinearMap.coe_sum, Finset.sum_apply, riemannForm_def, adjoint, star_star, sub_im,
      div_eq_inv_mul, mul_inv_rev, map_natCast, natCast_apply_eq_smul,
      ContinuousLinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, LinearMap.smul_apply,
      ← ofReal_inj, ofReal_sum, ofReal_mul, ofReal_inv, ofReal_ofNat, ofReal_sub,
      canonicalMultiplier] at h_chi ⊢
    simp only [← mul_sum] at h_chi
    simp only [← exp_sum, ← mul_sum, h_chi, nsmul_eq_mul]
    push_cast
    exact h_pow _
  have h_phase : ∏ k, x.B.riemannPhase (x.intAction (p k).1 y) (x.torsionLift (μ k)) =
      x.B.riemannPhase y (x.torsionLift t) := by
    simp [← ofReal_inj, sub_eq_iff_eq_add', map_sub, riemannForm_def,
      torsionLift, periodPoint, adjoint, div_eq_inv_mul] at hm ⊢
    simp only [← mul_sum] at hm
    simp only [← exp_sum, ← mul_sum, hm, h_int]
  -- The twisted translation of the product is the product of the twisted translations: their
  -- exponents add up by `h_norm` and `h_orth`.
  have h_translate : (D.r • x.B).thetaShift u (x.thetaProduct p μ w) z =
      ∏ k, x.B.thetaShift (x.intAction (p k).1 u) (x.thetaCoord (μ k))
        (x.intAction (p k).1 z + x.intAction (p k).2 w) := by
    simp [adjoint, div_eq_inv_mul, thetaShift_apply, exp_add,
      exp_neg, thetaProduct]
    simp only [← exp_sum, ← mul_sum, h_orth, h_norm, exp_zero, inv_one, one_mul, add_right_comm,
      nsmul_eq_mul, mul_left_comm (2⁻¹ : ℂ)]
  rw [h_translate, prod_congr rfl fun k _ ↦ congrFun (h k) _]
  simp only [Pi.smul_apply, smul_eq_mul, thetaProduct, ← h_multiplier, ← h_phase, prod_mul_distrib]

/-- Riemann's theta relation. For P, P' the products `ThetaTorus.thetaProduct` of pairs p, q
satisfying `ThetaTorus.IsRiemannTuple`, with one w and ∑ āμ = ∑ ā'μ': |T| P'_{μ'}(0) P_μ(z) = ⌊√[T :
T[r]]⌋ ∑_{s∈T} P_{μ−as}(0) P'_{μ'+a's}(z).

Known result: Riemann's theta relations. -/
lemma riemann_relation {p} (hp : IsRiemannTuple p D) (ht : ∑ k, star (p k).1 • μ k = t) {q} (hq :
  IsRiemannTuple q D) (h : ∑ k, star (q k).1 • μ' k = t) [Fintype D.T] z : Fintype.card D.T *
  x.thetaProduct q μ' w 0 * x.thetaProduct p μ w z = (D.rTorsion.relIndex D.T).sqrt * ∑ s,
  x.thetaProduct p (μ - (·.1 • s) ∘ p) w 0 * x.thetaProduct q (μ' + (·.1 • s) ∘ q) w z := by
  obtain ⟨m, r, _⟩ := x.latticeOver_mono (S := D.rTorsion) D.torsion_mem_lagrangian,
    x.hasGoodReduction_trivial.one_lt.ne_bot, (x.thetaCoord_mem_thetaSpace · |>.1)
  obtain ⟨_, d⟩ := x.discreteTopology_latticeOver_lagrangian.of_subset m,
    ((dualLattice_nsmul_le r fun _ ↦ (x.nsmul_mem_latticeOver r).1).antisymm fun _ h
    _ ↦ by simpa using h _ ∘ (x.nsmul_mem_latticeOver r).2).trans x.dualLattice_periodLattice
  rw [← x.relIndex_latticeOver, ← (((x.isAppellHumbert_of_le m).nsmul _).shift _
    _).sum_shift_mul_shift (hp := x.isPosRiemann.nsmul r) _ (⟨_, d.ge <| x.torsionLift_mem ·⟩)
    (d.le ·.property |>.elim fun y ⟨h, e⟩ ↦ ⟨.addLeft ⟨_, h⟩, by simp [← e, ← map_add,
                                                                   ← map_sub]; simp⟩)
    ⟨_, ?_⟩ ⟨_, ?_⟩] <;> try exact ⟨by fun_prop [thetaProduct], fun l
    h z ↦ by erw [mul_right_comm, ← x.thetaShift_thetaProduct ‹_› ‹_› (x.latticeOver_mono
    D.lagrangian_le_T (m h)) fun k ↦ thetaShift_of_mem (x.thetaCoord_mem_thetaSpace_lagrangian _) (m
    (by grind [=_ nsmul_mem_latticeOver, PEL.rTorsion, intAction_mem_periodLattice, =_
    map_nsmul]))]; simp [field]⟩
  congr with s; have d := congr($(x.riemannPhase_rescaledBeta_eq (x.torsionLift_mem s)
    (x.torsionLift_mem s) rfl) ^ D.r)
  have L y h p μ := (x.thetaShift_thetaProduct (p := p) (K := K) (w := w) (μ' := μ +
    (·.1 • ⟨frameTorsionClass g y, h⟩) ∘ p) · rfl (x.intAction_rescaledBeta_mem_latticeOver le_rfl
    (by tauto)) (u := x.Q _) fun k ↦ by simpa [intAction, smul_comm (cmEmbedding (p k).1.val),
    add_comm] using (x.thetaShift_thetaCoord (s := (p k).1 • ⟨_, h⟩) (map_smul ..) _))
  erw [← map_neg, ← map_neg, L] <;> simp [*, two_mul, add_mul, field, sub_eq_add_neg] at *
  simp [← smul_neg, sq_eq_one_iff.2 d]; ring!

/-- Under good reduction and v(|T|) = 1, every s in T is u + (s − u) with v(θ_u(0))
v(θ_{s−u}(0)) ≥ v(θ_t(0))² for all t: both theta constants have the largest valuation. -/
lemma exists_peak (G : HasGoodReduction x.B x.multiplier v D.r) (hv : v (Nat.card D.T) = 1) s :
    ∃ u, ∀ w ∈ [u, -u, s - u], ∀ t, v (x.thetaCoord t 0) ≤ v (x.thetaCoord w 0) := by
  obtain ⟨T, ⟨o, ho⟩, ⟨η, H⟩, ⟨r, e⟩, u, hu⟩ :=
    (LatticeForm.IsSize.of_mem_thetaSpace G.toIsAmpleType <| x.thetaCoord_mem_thetaSpace ·),
        exists_max (v <|
    x.thetaCoord · 0), x.exists_thetaCoord_sign_smul (-1), Nat.exists_eq_add_of_lt D.three_le_r,
    exists_max fun u ↦ v (x.thetaCoord (s - u) 0) ⊓ _
  obtain ⟨N, le⟩ := G.hasMultiplicativeNorm (φ :=
    _ * _) (by simpa using! mul_shift_mem_sizes (T s) (T (D.r • o - s)) 0)
    ⟨G.nsmul r.succ_ne_zero, pow (x.thetaCoord_mem_thetaSpace 0) _⟩, (size_le_iSup <| T ·)
  simp only [sizeAt, thetaShift_apply, div_eq_inv_mul, map_zero, neg_zero, add_zero, exp_neg,
    zero_add, map_mul, map_inv₀, thetaNorm_thetaCoord, fieldLe, Nat.succ_eq_add_one,
    G.hasMultiplicativeNorm (T _) (T _), thetaNorm_pow, fieldEq, Nat.card_eq_fintype_card,
    Units.val_neg, Units.val_one, Int.reduceNeg, neg_smul, one_smul] at le N hv H
  have termBound (w : D.T) (z : torsionPoints (classLattice g ⊥ x.Q)) :
      v (x.thetaCoord w z) ≤ v (cexp (2⁻¹ * x.B z z)) * x.B.thetaNorm v (x.thetaCoord 0) := by
    have nonzero : v (cexp (2⁻¹ * x.B z z)) ≠ 0 :=
      fun hz ↦ Complex.exp_ne_zero _ (v.zero_iff.1 hz)
    exact ((div_le_iff₀ (pos_of_ne_zero nonzero)).1 (le w z)).trans_eq (mul_comm _ _)
  have A := not_lt.1 fun q ↦ q.not_ge ((le_of_mul_le_mul_right (congr(v (x.thetaCoord
    o 0) * $N).ge.trans (mul_iSup_le fun z ↦ ?_)) (by simp [G.thetaNorm_pos])).trans (hu u))
  · use u, List.forall_mem_cons.2 ⟨fun _ ↦ by grw [← neg_zero, H, H, map_mul, ho, map_mul, A,
      inf_le_right], by simp [(ho _).trans, A.trans]⟩
  have nonzero : x.thetaCoord o 0 ≠ 0 := fun hz ↦
    x.thetaCoord_vector_ne_zero 0 (funext fun t ↦
      v.zero_iff.1 (by simpa [hz] using ho t))
  have bound := congr(v $(x.riemann_relation (w := 0) (p := const _ (1, 0)) (μ' := const _ o) (μ :=
    Option.elim'
    (D.r • o - s) (Sum.elim ![s, 0] (0 : Fin r → _))) ?S ?_ ?S rfl z)).trans_le ((v.leSubmodule
    _).smul_mem (Nat.cast _) (sum_mem fun t ↦ by
    simp only [mem_univ, thetaProduct, Nat.succ_eq_add_one, Nat.reduceAdd, comp_const, one_smul,
      Pi.sub_apply, const_apply, map_one, one_apply_eq_self, map_zero, add_zero,
      Fintype.prod_option, Option.elim'_none, Option.elim'_some, Fintype.prod_sum_type,
      Sum.elim_inl, Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_sub, Sum.elim_inr, Pi.zero_apply, prod_const, card_univ,
      Fintype.card_fin, Pi.add_apply, Fintype.card_option, Fintype.card_sum,
      Valuation.mem_leSubmodule_iff, map_mul, map_pow, forall_const]
    grw [ho, ← min_mul_max _ (v _), hu, ho (s - t), ho (-t), termBound]))
  on_goal 3 =>
    simp only [Nat.card_eq_fintype_card, Subtype.forall, fieldLe, le_inf_iff, min_le_iff,
      ↓sizeAt_pow, pow_add, pow_one, fieldEq, min_lt_iff, fieldLt, ne_eq, Nat.succ_eq_add_one,
      Nat.reduceAdd, const_apply, star_one, one_smul, Fintype.sum_option, Option.elim'_none,
      Option.elim'_some, Fintype.sum_sum_type, Sum.elim_inl, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero,
      Sum.elim_inr, Pi.zero_apply, sum_const_zero, sub_add_cancel, sum_const, card_univ,
      Fintype.card_option, Fintype.card_sum, Fintype.card_fin, e, hv] at *
  on_goal 2 =>
    simp only [Nat.card_eq_fintype_card, Subtype.forall, fieldLe, le_inf_iff, min_le_iff,
      ↓sizeAt_pow, pow_add, pow_one, fieldEq, min_lt_iff, fieldLt, ne_eq, IsRiemannTuple,
      Nat.succ_eq_add_one, Nat.reduceAdd, const_apply, star_one, mul_one, sum_const, card_univ,
      Fintype.card_option, Fintype.card_sum, Fintype.card_fin, nsmul_one, Nat.cast_add,
      Nat.cast_ofNat, Nat.cast_one, mul_zero, e, hv] at *
    simp only [nsmul_zero, and_true]
  on_goal 1 =>
    simp only [Nat.card_eq_fintype_card, Subtype.forall, fieldLe, le_inf_iff, min_le_iff,
      ↓sizeAt_pow, pow_add, pow_one, fieldEq, min_lt_iff, fieldLt, ne_eq, thetaProduct,
      Nat.succ_eq_add_one, Nat.reduceAdd, const_apply, map_one, one_apply_eq_self, map_zero,
      add_zero, prod_const, card_univ, Fintype.card_option, Fintype.card_sum,
      Fintype.card_fin, Fintype.prod_option, Option.elim'_none, Option.elim'_some,
      Fintype.prod_sum_type, Sum.elim_inl, Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Sum.elim_inr, Pi.zero_apply, map_mul,
      map_pow, one_mul, max_self, mul_pow, Pi.mul_apply, sizeAt, thetaShift_apply,
      div_eq_inv_mul, neg_zero, exp_neg, zero_add, map_inv₀, Pi.pow_apply, inv_pow, ge_iff_le,
      e, hv] at *
  have thetaValue : v (x.thetaCoord o 0) ≠ 0 := fun hv ↦ nonzero (v.zero_iff.1 hv)
  have expValue : v (cexp (2⁻¹ * x.B z z)) ≠ 0 :=
    fun hv ↦ Complex.exp_ne_zero _ (v.zero_iff.1 hv)
  let factor := (v (x.thetaCoord o 0) ^ (2 + r) * v (cexp (2⁻¹ * x.B z z)) ^ (3 + r))⁻¹
  have nonnegative : 0 ≤ factor := zero_le
  have normalized := mul_le_mul_of_nonneg_right bound nonnegative
  convert normalized using 1 <;> simp only [factor, pow_add, mul_comm (2⁻¹ : ℂ)] <;>
    field_simp [thetaValue, expValue]

/-- Let the theta torus x satisfy `HasGoodReduction` for v, with residue field k. If the N_l have at
t the reduced theta vectors of the level points as coordinates, then `IsCutOutAt`
holds at t for the reductions of all theta vectors (θ_s(z))_s. -/
lemma isCutOutAt_reduction [Field k] {φ : v.valuationSubring →+* k} (hφ : Surjective φ) (G :
  HasGoodReduction x.B x.multiplier v D.r) {q p : _ → _} (hq : ∀ z, IsIntegralCoords (x.thetaCoord
  · z) (q z)) (hp : ∀ l : D.levelTorsion, IsIntegralCoords (x.thetaCoord · (x.torsionLift l)) (p l))
  {S t} {N : _ → LineBundle S _} (hx : ∀ l, (N l).IsHomogCoords t (φ <| p l ·)) :
  IsCutOutAt D.r D.i (thetaRanks D.T D.r) N t (.range (φ ∘ q ·)) := fun l hl c ↦ by
  obtain ⟨T, R, H, Y, U⟩ := pow (x.thetaCoord_mem_thetaSpace c), G.pow, @eval₂_mul_of_isHomogeneous,
    @isHomogeneous_X_pow, (x.formSpan_eq_normBall G c · ▸ (LinearMap.range_domRestrict ..).trans
    (map_homogeneousSubmodule_eq_formSpan ..))
  choose e _ E using (lt_iff_exists_add.1 <| @Nat.pow_lt_pow_succ _ · G.one_lt)
  have W j := ext fun _ ↦ mem_dualLattice_nsmul.trans
    (x.dualLattice_periodLattice ▸ x.nsmul_mem_latticeOver (pow_ne_zero j G.one_lt.ne_bot))
  have P j {I} {a p : I → _} k (h : ∀ b, IsIntegralCoords (x.thetaCoord · (a b)) (p b)) :=
    (R j).thetaNorm_lt_iff_coords (T _) (by simp) (p :=
    fun l ↦ (·.val.eval (p l))) (U j) k (h · |>.imp' _ fun s ⟨e, t, h⟩ ↦ ⟨fun f ↦ by simpa
    [eval_eq, aeval_def, eval₂_eq, e] using (H f.property (algebraMap ..) s⁻¹ _), ⟨_, Y t _⟩, by
    simp [h]⟩)
  have Q j (f : homogeneousSubmodule ..) := P _ (⟨·.val, by
      simp⟩) hq ⟨_, E j ▸ f.property.mul (Y c _)⟩
  simp only [thetaNorm, LinearMap.domRestrict_apply, AlgHom.toLinearMap_apply, ↓thetaNorm_pow,
    ↓← v.mem_maximalIdeal_iff, ← IsLocalRing.ker_eq_maximalIdeal φ hφ, RingHom.mem_ker, map_eval,
    eval_map, add_smul, map_mul, map_pow, aeval_X, sizeAt_mul, ne_eq, ne_of_gt, not_false_eq_true,
    G.hasMultiplicativeNorm (.of_mem_thetaSpace (f := aeval _ (Subtype.val _)) (R _).toIsAmpleType
      ((U _).le ⟨_, rfl⟩).1) ⟨G.nsmul _, _⟩, pow_add,
    G.thetaNorm_pos (x.thetaCoord_mem_thetaSpace c) (x.thetaCoord_ne_zero c), pow_pos,
    mul_lt_mul_iff_left₀, eval_X, mul_eq_zero, pow_eq_zero_iff, or_iff_not_imp_right, *] at P Q
  have L d : Surjective fun f : homogeneousSubmodule D.T _ d ↦ (⟨_, f.property.map φ⟩ :
      homogeneousSubmodule ..) | ⟨g, h⟩ => ⟨⟨_, sum_mem fun m a ↦ isHomogeneous_monomial
    (surjInv hφ (g.coeff m)) (h.degree_eq_sum_deg_support a).symm⟩, by simp [surjInv_eq]⟩
  use by simp +contextual, fun j ↦ ?_, fun _ a ↦ Subtype.forall'.2 ((L _).forall.2 fun f ↦ by
   simpa +contextual [Q, hx .., ((hx ..).1.1 (hl _)).ne_zero, H f.property, mul_comm (φ _)] using! P
    _ (W _ ▸ fun ⟨_, y, h, rfl⟩ ↦ ⟨⟨_, D.degree_spec.2 _ a _ h⟩, by simp⟩) hp f)
  erw [← (imageMod ..).span_eq, map_coe, Set.image_eq_range, ← (L _).range_comp, (R
    _).finrank_reduction_eq (T _) (by simp) (U _) hφ (y := ⟨⟨_, by simp⟩, by
    simp [Algebra.smul_def]; tauto⟩) fun f ↦ by simp +contextual [Q, H f.property], ← (finrank
    ..).sqrt_eq', (R _).finrank_sq_eq_relIndex (hp := (R _).isPosRiemann).2.1, W,
    relIndex_latticeOver]; simp

/-- The family of pairs in O_E consisting of (1, 0) twice, (c, 1), (1, −cBar), and (a_l, 0) for
every l. -/
noncomputable def _root_.GRH.paddingTuple bicharacter := @Sum.elim Bool _ _ (fun _ ↦ (1, 0))
    (Sum.elim (cond · (bicharacter, 1) (1, -star bicharacter)) (a ·, 0))

end ThetaTorus

end GRH
