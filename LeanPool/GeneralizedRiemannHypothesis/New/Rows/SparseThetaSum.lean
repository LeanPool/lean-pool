/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Weil.FockCoeffDecay
public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Holomorphic.NearMaximum

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Products of theta forms detect all good forms (see New.Rows.Separation).

This file: Crude formal degree bound; rotation argument isolating a value at a point where |F| is at
least half its supremum. Sparse
theta sums approximate a matrix coefficient; first minimum of Hom lattices. -/

@[expose] public section

namespace GRH

open MeasureTheory Matrix Norms.L2Operator Finset Fintype AddCircle NumberField
variable {E n} [Field E] [NumberField E] [Fintype n] [Nonempty n] {s m} {B : ℝ} (hn :
  numInfPlaces E * (2 * card n ^ 3) ≤ m) (hm : m ≤ B) (hB : 10 ^ 13 ≤ B) {o} {k w : InfinitePlace
  E → _} (ho : @IsPosFirstOrder n s o) (hu : ∀ τ, IsKDominant s o (w τ)) (hd : ∀ τ,
  IsKDominant s o (k τ)) (hw : ∀ τ,
  HasHolGap s (w τ) (300 * m)) (hk : ∀ τ, HasHolGap s (k τ) (300 * m)) (hk' : ∀ τ i, |↑(k τ i)| ≤ B)

attribute [fun_prop] IsHolOfWeight IsHolOfWeight.continuous

attribute [local simp] maxOpNorm abs_of_pos Measure.real

@[bound] lemma one_le_maxOpNorm (h : GInf E s) : 1 ≤ maxOpNorm h :=
  (norm_le_pi_norm _ Classical.ofNonempty).trans' (U.one_le_norm _)

include hn hm hB ho hu hd hw hk hk'

/-- Let w, k be dominant with gap 300m, |k| ≤ B, 2f|n|³ ≤ m ≤ B, B ≥ 10¹³ (f infinite places).
Then ∫|mh_k|² > 0
(`holMinorsPi`); if A is continuous, |A(h)| ≤ C‖h‖^N, N ≤ 6m, then A·mh_w is integrable and
|∫A·mh_w| ≤ C·B^{7m}∫|mh_k|². -/
lemma integral_mul_holMinorsPi_le : 0 < ∫ h, ‖holMinorsPi s k h‖ ^ 2 ∧ ∀ A, Continuous A →
  ∀ C N, N ≤ 6 * m → (∀ h, ‖A h‖ ≤ C * maxOpNorm h ^ N) → Integrable (A * holMinorsPi s w) ∧
  ‖∫ h, A h * holMinorsPi s w h‖ ≤ C * B ^ (7 * m) * ∫ h, ‖holMinorsPi s k h‖ ^ 2 := by
  obtain ⟨_, _, q, _⟩ := @card_pos n _ _, le_of_mul_le_of_one_le_right hn card_pos,
    (card n).pow_le_pow_right card_pos (2).le_succ, (card n).le_mul_self
  let c := 2 * card n ^ 3 * 5; choose b e using
    (dsCoeff_eq_holMinors ho (8 * m) (300 * m) · · · (by lia))
  choose i t using fun τ ↦ integral_tail_le (hg := b _ (hd τ) (hk τ)) (L := 2 * ⌊B⌋₊ + card n)
    (fun a ↦ by grw [Pi.add_apply, abs_add_le, abs_twoRho_le, ← Nat.le_floor (n := (k τ a).natAbs)]
    <;> simp [*]) c (by lia)
  obtain ⟨_, P⟩ := (isHolOfWeight_holMinorsPi ho hu).continuous, univ.prod_pos fun τ _ ↦
    formalDegree_pos (b _ (hd τ) (hk τ))
  refine have I := by simp [holMinorsPi, formalDegree, prod_pow,
      ← integral_fintype_prod_volume_eq_prod, *]
    ⟨(inv_pos.2 P).trans_eq I, fun A a C N hN H ↦ have := by simpa using (norm_nonneg _).trans (H 1)
      have j := (Integrable.fintype_prod i).const_mul (C * 2 ^ N * ∫ h, ‖holMinorsPi s k h‖ ^ 2)
      (imp_and.2 ⟨j.mono' (by fun_prop), (norm_integral_le_of_norm_le j · |>.trans ?_)⟩) (.of_forall
      fun h ↦ (IsGreatest.pi_norm (h · |>.val.val)).1.elim fun a z ↦ (norm_mul_le ..).trans ?_)⟩
  · grw [integral_const_mul, (integral_fintype_prod_eq_prod _).trans_le (prod_le_prod₀ (by
      intros; rw [formalDegree]; positivity) fun τ _ ↦ t τ), mul_right_comm,
      mul_assoc C, prod_const,
      q, pow_mul' 2, le_self_pow₀ (a := 8), ← mul_pow, ← mul_pow, ← pow_mul', card_univ,
      hn, hN, pow_mul, ← mul_pow, pow_mul B, (?_ : _ + 1 ≤ 5 * B)] <;> try bound
    · gcongr
      field_simp
      bound
    · rify at *
      grind [Nat.floor_le]
  grw [H, holMinorsPi, norm_prod, fun τ ↦ (e _ (hu τ) (hw τ) _ ▸ norm_dsCoeff_le_pow (by tauto)
    (c := c + ite (τ = a) N 0) (by rify at *; grind) _ :)]
  simp [pow_add, ← z, div_pow, field, -mul_ite, ← I]

/-- Isolation, for k, w as in `integral_mul_holMinorsPi_le`. Let F be continuous, holomorphic of
weight k,
|F| ≤ 2|F(z)| ≠ 0, K₀ bounded. If each x with |F(x)| ≥ |F(z)| has ∫conj F(xh)·K·mh_w = 0 for
some K holomorphic of weight k − w, |K − K₀| ≤ ε‖h‖^{6m}, then |K₀(1)| ≤ (4B^{7m} + 1)ε. -/
lemma isolation [IsCMField E]
    {F z C ε} {K₀ : _ → ℂ} (hF : Continuous F) (c : IsAdelicHol o k F) (ha : F z ≠ 0)
    (h2 : ∀ x, ‖F x‖ ≤ 2 * ‖F z‖) (g : ∀ h, ‖K₀ h‖ ≤ C) (H : Integrable (holMinorsPi s w) → ∀ x, ‖F
  z‖ ≤ ‖F x‖ → ∃ K, IsHolOfWeight s o (k - w) K ∧ (∀ h, ‖K h - K₀ h‖ ≤ maxOpNorm h ^ (6 * m) * ε) ∧
  ∫ h, star (F (x * (h, 1))) * K h * holMinorsPi s w h = 0) : ‖K₀ 1‖ ≤ 4 * ε * B ^ (7 * m) + ε := by
  have ⟨I, i⟩ := integral_mul_holMinorsPi_le hn hm hB ho hu hd hw hk hk'
  choose K hK r _ using fun θ ↦ H (by simpa using i 1 continuous_one 1 0 : _ ∧ _).1
    _ (by simpa using congr(‖$((c z).apply_mul_diagTorus 1 (@toCircle 1 θ ^ o ·))‖).ge)
  refine let W θ h := _; have v h : ∫ θ, W θ h = _ :=
        (c z).circle_mean_holMinorsPi ho hd h ▸ integral_conj; ?_
  have hf := ((i (K 0) (by fun_prop) (C + ε) _ le_rfl fun h ↦ by
    grw [norm_le_insert' _ (K₀ h), r, ← g]; ring_nf; bound).1.comp_snd volume).mul_bdd (g :=
    W.uncurry) (by fun_prop) (.of_forall (by simp [W]; tauto))
  obtain ⟨j, this⟩ := hf.integral_prod_right, integral_prod_symm _ hf ▸ integral_prod _ hf ▸
    norm_integral_le_of_norm_le_const (hf.prod_right_ae.mono fun θ X ↦ by
      have ⟨d, q⟩ := i (W θ * (K 0 - K θ)) (by fun_prop) (4 * ε * ‖F z‖) _ le_rfl fun h ↦ by
        simp only [Circle.coe_inv, Circle.coe_zpow, prod_inv_distrib, map_mul, map_inv₀,
          map_prod, map_zpow₀, Pi.mul_apply, Pi.sub_apply, Complex.norm_mul, RCLike.norm_conj,
          norm_inv, norm_prod, norm_zpow, Circle.norm_coe, _root_.one_zpow, prod_const_one,
          inv_one, mul_one, maxOpNorm, W]
        grw [h2, ← sub_sub_sub_cancel_right _ _ (K₀ h), norm_sub_le, r, r]
        linarith
      rwa [← sub_eq_zero.1 ((integral_sub d X).symm.trans _)]
      simp; ring_nf; simp_all [W, mul_right_comm _ _⁻¹, mul_assoc z, integral_neg])
  simp_all only [← mul_assoc, ne_eq, Prod.forall, maxOpNorm, RCLike.star_def, Prod.mk_mul_mk,
    mul_one, Prod.mk_one_one, map_mul, Function.uncurry_apply_pair, integral_const_mul,
    isUnit_iff_ne_zero, map_eq_zero, not_false_eq_true, integrable_mul_const_iff,
    integral_mul_const, Complex.norm_mul, RCLike.norm_conj, Measure.real,
    AddCircle.measure_univ, ENNReal.ofReal_one, ENNReal.toReal_one, ge_iff_le]
  grw [norm_le_insert (K 0 1), r]
  simpa [↓(sub_add_cancel k w ▸ (hK 0).mul ho.1
    (isHolOfWeight_holMinorsPi ho hu)).integral_mul_conj_holMinorsPi ho hd j, I, field] using this

omit hn hm hB ho hu hd hw hk hk'

open BigOperators Circle ComplexConjugate Prod Space WeilData

attribute [local simp] EuclideanSpace.norm_eq Modulus.liftFn_apply Set.indicator firstMinimum_pos
  move_vecAtPoint vecToMat le_of_lt realCoord traceChar vacuumFn

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] {s : _} [Fintype n'] {s'} [Nonempty n]
  [Nonempty n'] {S : Space E n s} (T : Space E n' s')

/-- For a nonzero integer N in the different of E, the shortest vector length of the lattice of
Hom(S,T) is at least λ_S·λ_T/(6N(fn)²n′n), with n, n′ the ranks and f the number of infinite
places. -/
lemma firstMinimum_mul_le_hom {N} [NeZero N] (hd : ↑N ∈ differentIdeal ℤ (𝓞 E)) :
    S.firstMinimum * T.firstMinimum / (shortBasisConst E n N * Fintype.card n' * Fintype.card n) ≤
  (S.hom T).firstMinimum := by
  rw [le_firstMinimum_iff]
  use by grw [firstMinimum_le_one, firstMinimum_le_one] <;> simp [Nat.cast_inv_le_one,
    ← Nat.cast_mul], fun z _ o ↦ ?_
  choose Y hY hY' using S.exists_short_basis hd
  choose a b using (T.mem_and_norm_le_of_vecAtPoint _ S · (vecToMat (vecAtPoint _ z)) 1 (fun w ↦
    l2_opNorm_le_of_apply ((archCoords _ z).norm_apply_le ⟨w, ·, ·⟩)) (by erw [one_smul,
    vecAtPoint_hom _ _ (vecToMat z), ratMap_mulVec_vecAtPoint]))
  have := S.firstMinimum_pos
  grw [firstMinimum_le (a _ (by simp_all [baseLattice]) (hY _)) (Function.ne_iff.1 fun H :
    (vecToMat z * Y.val)ᵀ = 0 ↦
    o (by simpa using! congr(matToVec ($Hᵀ * Y.inv)))).choose_spec, b, hY']; simp [field]

omit [Nonempty n] [Nonempty n'] in
/-- For Ψ_t(y) = ψ(tr(yt)) modulo 𝔪 and an adelic vector z, ⟨v ⊗ Ψ_t ⊗ vac, ϱ(z)(w ⊗ Ψ_t ⊗ vac)⟩
is Ψ_t read at α⁻¹z_f (`Modulus.liftFn`) times ⟨v, ρ(z_∞)w⟩ times the vacuum at the finite
part z_f. -/
lemma dataInner_traceChar [WeilData E] {𝔪} t v w z : dataInner _ (modDatum S T 𝔪 (traceChar t) v)
  (ϱ _ z (modDatum S T 𝔪 (traceChar t) w)) = 𝔪.liftFn (traceChar t ∘ vecToMat) (finCoord z) *
  (realInner v (realHeisOp (realCoord z) w) * vacuumFn (0, z · |>.2)) := by
  -- The finite part of the datum of `traceChar t` is the vacuum translated by a finite vector `y`.
  -- Moving `ϱ z_f` past `ϱ y` costs the phase `β(z_f, y) ^ 2`; if `α⁻¹ z_f` is integral, this is
  -- the lift of `traceChar t` at it.
  choose lift hlift using fun i j ↦ 𝔪.reduction_surjective (t i j)
  -- `tLift` is an integral lift of the transpose of `t`, so the trace of `x * t` is a dot product
  let tLift (p : n' × n) : Ô E := lift p.2 p.1
  have h_char :
      traceChar t ∘ vecToMat = fun x ↦ 𝔪.primAddChar (x ⬝ᵥ 𝔪.reduction ∘ tLift) := by
    simp [funext_iff, tLift, hlift, trace, Matrix.mul_apply, dotProduct, sum_prod_type, traceChar,
      vecToMat]
  let y : n' × n → 𝔸 E := finVec (star (idem 𝔪.places • 𝔪.generator⁻¹.val • Subtype.val ∘ tLift))
  let zf : n' × n → 𝔸 E := fun i ↦ (0, (z i).2)
  change _ = _ * (_ * vacuumFn zf)
  -- the pairing splits into a real and a finite part; `ϱ y` is unitary and cancels after `ϱ_swap`
  trans realInner v (realHeisOp (realCoord z) w) *
    ((adelicHeis E (homSigns s s')).β zf y ^ 2 * vacuumFn zf)
  · have projectionMove (u : n' × n → 𝔸 E) (hu : ∀ i, (u i).1 = 0)
        (f : 𝒮 (S.hom T)) :
        (S.hom T).projReal ((S.hom T).ϱ u f) = (S.hom T).ϱ u ((S.hom T).projReal f) :=
      (rho_integrated (S.hom T) (hy := hu) ..).symm
    have hy : ∀ i, (y i).1 = 0 := by intro i; simp [y, finVec]
    have hz : ∀ i, (zf i).1 = 0 := fun _ ↦ rfl
    rw [modDatum, modDatum, rho_integrated_realCoord, dataInner_integrated,
      h_char, 𝔪.name_char_eq_translate_projOn _ tLift, projOn_vacElem, ϱ_swap]
    change _ * (S.hom T).dataInner ((S.hom T).projReal ((S.hom T).ϱ y _))
      ((S.hom T).projReal (((adelicHeis E (homSigns s s')).β zf y ^ 2) •
        (S.hom T).ϱ y ((S.hom T).ϱ zf _))) = _
    simp only [map_smul, projectionMove y hy, projectionMove zf hz, projReal_vacElem,
      dataInner_rho, dataInner_rho_of_vacElem, smul_eq_mul]
  by_cases hz : ∀ i, finCoord z i ∈ Ô E
  · -- The phase of `ϱ zf` past `ϱ y` is the lift of `traceChar t` at `α⁻¹ z_f`.
    have h_beta : ((adelicHeis E (homSigns s s')).β zf y : ℂ) ^ 2 =
      (ψf E (algebraMap E (𝔸f E) j * ∑ x, star α.val *
        (idem 𝔪.places * (𝔪.generator⁻¹.val * (tLift x).val)) * (z x).2) : Circle) := by
      simp [y, zf, finVec, adelicHeis, stdForm, stdAddChar, dotProduct, fst_sum, snd_sum,
        mulVec_diagonal, ← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow,
        two_mul, ← map_add, ← add_mul]
    rw [h_char, 𝔪.liftFn_apply, dite_eq_left fun i ↦ mul_mem (idem_mem_Ô _) (hz i), h_beta,
      mul_left_comm]
    simp [zf, finCoord, stdLattice.psi₀_apply, dotProduct, ← map_mul, ← map_sum, mul_sum,
      mul_assoc,
      mul_left_comm, mul_comm (tLift _).val]
  · -- Otherwise `z_f` lies outside the support of the vacuum.
    have h_vac : vacuumFn zf = 0 := by simpa [zf, vacuumFn, finCoord] using hz
    simp only [h_vac, mul_zero]

/-- Sparse theta sums. Let c ≠ 0, cα𝔪Ô ⊆ Ô, 0 < m, m|τc| ≤ √(2π Im τj)·λ_{Hom(S,T)}(g,h) for all
τ, q > fnn′, Q homogeneous of degree d. Then for some Ψ mod 𝔪, θ[Ψ,Q](gu,hu′) is within
(100(d+2q)/m²)^q(‖u‖‖u′‖)^{3q}‖v_Q‖² of ⟨v_Q, Ω(u,u′)v_Q⟩ for all real u, u′. -/
lemma norm_modKernel_sub_realInner_le [WeilData E] {a b γ γ' ψ ψ' 𝔪 g} (ha : a.HasWeight γ ψ) (hb :
  b.HasWeight γ' ψ') {c : E} (c0 : c ≠ 0) (hc : ∀ z, 𝔪.reduction z = 0 → ↑c *
  (α.val * ↑z) ∈ Ô E) h m
  q (m0 : 0 < m) (hm : ∀ w, m * ‖Φ w c‖ ≤ √(2 * .pi * (Φ w j).im) * ((S.move g).hom (T.move
  h)).firstMinimum) (hq : Fintype.card (InfinitePlace E × n' × n) < q) Q {v} (hv : v = polyVector _
  Q) (d : ℕ) (hQ : ∀ (c : ℝ) x, Q.eval (c • x) = c ^ d * Q.eval x) : ∃ Ψ, ∀ u u', ‖modKernel S T a b
  𝔪 Ψ Q (g * (u, 1)) (h * (u', 1)) - realInner v (realPairWeil γ γ' (u, u') v)‖ ≤ maxOpNorm u' ^
  (3 * q) * (100 * (d + 2 * q) / m ^ 2) ^ q * ‖realInner v v‖ * maxOpNorm u ^ (3 * q) := by
  use 𝔼 t, conj (modKernel S T a b 𝔪 (traceChar t) Q g h) • traceChar t, fun u u' ↦ ?_
  let L := (S.hom T).move (G.onHom (g, h))
  rw [show hom .. = L by simp [L, move, hom, Units.ext_iff, mul_kronecker_mul, G.onHom]] at hm
  have A (y : {y | c • y ∈ L.baseLattice ∧ y ≠ 0}) : m ≤ ‖WithLp.toLp 2
    (realCoord (L.vecAtPoint y))‖ := by
    grw [← mul_le_mul_iff_right₀ L.firstMinimum_pos, ← norm_smul_of_nonneg,
      firstMinimum_le y.property.1, mul_comm, ← norm_smul_of_nonneg]
    · simp only [archCoords, ne_eq, Set.mem_ofPred_eq, AddMonoidHom.mk'_apply, LinearMap.map_smulₛₗ,
        Pi.smul_apply, smul_eq_mul, fst_mul, Pi.mul_apply, toAdele_apply_fst,
        EuclideanSpace.norm_eq, PiLp.smul_apply, Complex.real_smul, ← mul_assoc, Complex.norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos, realCoord, val_scaleIdele_fst,
        div_inv_eq_mul, firstMinimum_pos, Real.sqrt_nonneg, abs_of_nonneg, ← mul_rotate √_, m0]
      grw [hm]
    · simp only [le_of_lt, m0]
    · simp only [ne_eq, Set.mem_ofPred_eq, smul_eq_zero, y.property.2, or_self, not_false_eq_true,
        c0]
    · simp only [firstMinimum_pos, le_of_lt]
  have ⟨p, r⟩ := tsum_inv_pow_le_of_separated (n := 2 * q) m0 (fun y z h ↦ by simpa [sub_div]
    using (A ⟨y - z, by grind [smul_sub, sub_mem]⟩)) A (by simp_all; omega)
  have h4 :=
    (hasSum_sum (s := ⊤) fun t _ ↦ let φ := ω _ (G.onHom (g, h)) ∘ modDatum S T 𝔪 (traceChar t)
    hasSum_dataInner _ (φ (realPairWeil γ γ' (u, u') v)) (φ v)).mul_left
    (Fintype.card (Matrix n n' 𝔪.ResRing) : ℂ)⁻¹
  simp only [top_eq_univ, Function.comp_apply, dataInner_omega_left, ω_ϱ, rep_apply_apply,
    inv_mul_cancel, map_one, one_apply_eq_self, dataInner_traceChar, Modulus.liftFn_apply,
    finCoord, Prod.forall, traceChar, vecToMat, vacuumFn, Pi.zero_apply, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sum_const_zero, neg_zero,
    Real.exp_zero, Complex.ofReal_one, mul_ite, one_mul, dite_mul, zero_mul, sum_ite_irrel,
    sum_dite_irrel, ← sum_mul, Modulus.isPrimitive_primAddChar, sum_addChar_trace_mul,
    ← ext_iff, of_apply, Matrix.zero_apply, Nat.cast_ite, CharP.cast_eq_zero, ite_mul, mul_dite,
    Nat.cast_eq_zero, Fintype.card_ne_zero, inv_mul_cancel_left₀, θ_apply] at h4
  refine ((((hasSum_subtype_iff_of_support_subset ?_).2 (hasSum_ite_sub_hasSum h4
    0)).norm_le_of_bounded (p.hasSum.mul_left _) fun y ↦ .trans ?_ (norm_realInner_realHeisOp_le
    (pairHomInf (u, u')) hv hQ le_rfl (by simp) (m0.trans_le (A y)))).trans' ?_).trans ?_
  · simp_intro y h
    simpa [L, baseLattice] using
      (hc _ <| (𝔪.reduction_idem_mul ⟨_, h.2.1 _ _⟩).symm.trans <| h.2.2.1.2 · ·)
  · simp; split_ifs <;> simp [L, realPairWeil]
  · rw [← modKernelBilin_apply]; simp [modKernel, pairTheta, ← mk_mul_mk, mul_comm (conj _),
      modDatum, *, pairWeil_integrated,
      Finset.expect, NNRat.smul_def, ← ZeroMemClass.zero_def, realCoord.eq_unfold, ← Pi.zero_def]
    simp [pairWeil, mul_mul_mul_comm _ _ (_ * _), ← coe_inv_eq_conj, mul_mul_mul_comm _ _⁻¹]
  · nth_grw 1 [Complex.re_le_norm, r, hq, hq, pow_mul, mul_assoc,
      ← mul_pow, show ‖(pairHomInf _).val.val‖ ≤ maxOpNorm u * _ from
      (NonUnitalStarAlgHom.norm_apply_le
        ({ blockMatrix with .. } : _ →⋆ₙₐ[ℂ] Matrix (InfinitePlace E × n' × n) _ _) _).trans
        ((pi_norm_le_iff_of_nonempty _).2 fun w ↦ (norm_pairHom_le ..).trans (by
          gcongr <;> apply norm_le_pi_norm _ w))] <;> simp [U.one_le_norm, submatrix_smul, star]
    linear_combination

end GRH
