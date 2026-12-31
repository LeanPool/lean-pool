/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Data.Finset.Interval
public import Mathlib.Topology.MetricSpace.Ultra.Pi
public import LeanPool.GeneralizedRiemannHypothesis.New.Heights.OneDeterminant
public import LeanPool.GeneralizedRiemannHypothesis.New.Trace.BadShare
public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.CrudeEnergy
public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.FiniteSystem

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Second moment of the Poincaré series with constant one. For the normalised Poincaré series P on
columns, the mean over level translates s of the squared Hilbert–Schmidt norm of P*sP is at most
nearly (columns)²/(expected rows), bad types carry little of P, and a variance inequality turns this
into large rank of some translate modulo any subspace of the rows. In rank one, Poisson summation on
a product of two Kloosterman sides with a sharp diagonal term is known. Related work: Herman, Beyond
endoscopy for the Rankin–Selberg L-function, 2011; Iwaniec–Li, The orthogonality of Hecke
eigenvalues, 2007; Michel–Ramakrishnan–Yang, Bessel periods on U(2,1)×U(1,1), 2023.

Phase sums are sharply dominated by local Bessel kernels. In the unfolded second moment of the
Poincaré series, the summed main terms are dominated by the quadratic form of a positive kernel of
local Bessel (orbital) integrals at a finite set of primes, with a constant near 1. With the sieve
this bounds the main term sharply. Literature: Kloosterman sums as local orbital integrals, normal
forms for Bessel double cosets and Siegel's formula are known. Related work: Jacquet–Ye, Germs of
Kloosterman integrals for GL(3), 1999; Y. Liu, Relative trace formulae toward Bessel and
Fourier–Jacobi periods, 2014; Siegel, Über die analytische Theorie der quadratischen Formen, 1935.

Part of: Translates of the columns fill the rows (see New.Filling.FillingTheorem).

Part of: Incoherent and degenerate pairs are negligible (see New.Filling.CrudeEnergy).

This file: Trace of a small central projection on the Bessel-subgroup terms is small. Sharp bound
for the second moment over elements fixing vectors with unit minors. Moment bounds for the Poincaré
series and spread of translates modulo any subspace. -/

@[expose] public section

namespace GRH

open scoped WithCStarModule

open Module  Complex EuclideanSpace Finset Fint Fintype InnerProductSpace Matrix
  MeasureTheory IntegralPlace Real Matrix.Module

namespace Filling

variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰} [ok :
  S.IsAdmissible] {V} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private lemma phase_trace_eq [WeilData E] {T : Finset (FinPlace E)} [T.StarStable]
    [P : IntegralPlace (LocProd T)] {F} [hF : S.IsFillingLevel T F]
    [Fact (↑S.gIdele⁻¹ ∈ integralOff T)] {i : Fin 2}
    {x : MonoidAlgebra ℂ ((w : S.chosenPlaces i) → GL 𝔰.BesselIndex (ResField w.val))}
    (hx : IsCentralProj x) {σ : ((w : S.chosenPlaces i) → GL 𝔰.BesselIndex (ResField w.val)) →
      S.latStabilizer} (hσ : ∀ s, S.reduction (σ s) = Pi.mulSingle i s)
    (y : (S.latMiddle (LocProd T)).G)
    (a : y ∈ unitaryLevel R 1 (S.latMiddle (LocProd T)).splitGram) :
    ↑S.columnDim * (∑ s, x.coeff s * phase F.g (y * S.toPlaces T (σ s) * y⁻¹)) =
      ∑ s, x.coeff s * ∑ c : S.Classes × S.BesselCoord,
        S.amplitudeSum (σ := .full) (S.ratMiddle E).besselS c.1
          (Pi.mulSingle i s)⁻¹ c.1 (c.2, c.2) / S.unipCovolume := by
  have G (k l : S.latStabilizer) := hF.reduction_eq_iff (k := k) (l := l)
  obtain ⟨k, rfl, o, -⟩ := exists_toPlaces_eq y
  lift k to S.latStabilizer using mem_latStabilizer_iff.2 ⟨o, a⟩
  conv_rhs => rw [← (MulAut.conj (S.reduction k i)).sum_comp]
  simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply]
  rw [mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  let l := k * σ s * k⁻¹
  erw [hx.2, show _ * _ = S.toPlaces T l by simp [l], Pi.mulSingle, Function.update_eq_iff
    (g := S.reduction l).2 (by simp_all [l]), phase]
  split_ifs with hs
  · obtain ⟨k, r, o⟩ := exists_toPlaces_eq hs.choose
    obtain ⟨b, e⟩ := hs.choose_spec
    simp only [← r] at o b e ⊢
    lift k to S.latStabilizer using (mem_latStabilizer_iff (T := T)).2 ⟨o.1, by
      simpa using div_mem (mem_latStabilizer_iff.1 l.property).2 (unitaryLevel_le_unitaryLevel_one
          e)⟩
    simp [↓hF.psi_simpleRootSum_eq_unipotentChar, o, by simpa [(G ..).2 e] using
      (amplitudeSum_besselU_mul (side := .full) isStable_besselS (u := 1) (one_mem _)
      (o.2.1 b) · 1), amplitudeSum_besselS_one, S.unipCovolume_pos.ne', columnDim]
    ac_rfl
  · have empty {c : S.Classes} :
        IsEmpty ↥(((S.ratMiddle E).besselS : Set (S.G E)) ∩
          S.termsOver c (S.reduction l)⁻¹ c) := by
      refine ⟨?_⟩
      rintro ⟨_, a, k, e, f⟩
      obtain ⟨_, hu, δ, _⟩ := exists_besselU_mul_toBesselH a
      apply hs
      let y := c.out⁻¹ * stdEmbFin δ * c.out
      have f : k * (S.inclHFin y)⁻¹ ∈ besselU := by simpa [*, y, termPosition, ratToFin_toBesselH,
        mul_assoc] using Membership.mem.termPosition_mem_besselU _ hu
      cases eq_one_of_reduceAt_eq_one le_rfl _ _ ((forall_congr'
        (S.reduction_inclHFin_eq_one_iff (mem_unitaryLevel_of_besselU_mul f (inclHFin_mem_besselH y)
        (unitaryLevel_one.ge (by simpa [latStabilizer] using k.property))).1 (i + 1))).1
        fun _ ↦ by
          ext a b
          cases (besselH_apply_eq_or f (inclHFin_mem_besselH y) a b) <;>
            simp [*, l, reduction_apply_congr k, reduction_apply_congr 1, -Matrix.one_apply])
      exact ⟨_, Membership.mem.map_mem_unitriangularOn _ (by simpa [y] using f : k⁻¹.val ∈ besselU),
        (G k⁻¹ _).1 (by simp [*])⟩
    simp [amplitudeSum, tsum_empty]

/-- Let x be a central idempotent of ℂ[𝐆_i] with Re x(1) ≤ b⁻⁸/2. Then Re ∑_s x(s)·ν⁻¹∑_c tr
A_S(c,s⁻¹,c) ≤ b⁻⁴D_c, where A_S sums the amplitudes of terms in the Bessel subgroup. -/
lemma re_trace_besselS_le [WeilData E] {𝔰} (S : Filling E 𝔰) [ok : S.IsAdmissible] {i x} (hx :
  IsCentralProj x) (b : (x.coeff 1).re ≤ (S.b ^ 8)⁻¹ / 2) :
  (∑ s, x.coeff s * ∑ y : _ × _, S.amplitudeSum (σ := .full) (S.ratMiddle E).besselS y.1
  (Pi.mulSingle i s)⁻¹ y.1 (y.2, y.2) / S.unipCovolume).re ≤ (S.b ^ 4)⁻¹ * S.columnDim := by
  let T := univ.biUnion fun p : Σ i, S.chosenPlaces i ↦ {p.2.val, star p.2.val}
  have : T.StarStable := ⟨by aesop⟩
  have := Fact.mk ((mem_integralOff T).2
    (idem_mul_mem_Ô.1 ((mul_comm ..).subst ((S.inv_gIdele_smul_mem_iff ⟨idem Tᶜ, idem_mem_Ô _⟩).2
    (by simp [reduceAboveG, -reduceAt_eq_zero]; grind [reduceAt_idem, star_idem, coe_star_Ô])))))
  have ⟨P, F, hF⟩ := S.exists_isFillingLevel T
  obtain ⟨G, B, σ, hσ⟩ := hF.reduction_eq_iff,
    hF.floorZeroForm_le_main_term ⟨_, unitaryLevel_le_unitaryLevel_one, le_rfl⟩ 0
    (by grind [S.pow_chain]), Classical.axiomOfChoice (ok.reduction_surjective <| Pi.mulSingle i ·)
  have z g := ENNReal.toReal_pos (unitaryLevel_open_compact.1 (g := g).measure_ne_zero _ (by simp))
    (hF.groupMeasure_ne_top unitaryLevel_le_unitaryLevel_one)
  let cells s := (fun x ↦ (S.toPlaces T (σ s))⁻¹ * x) ⁻¹'
    (unitaryLevel R F.g (S.latMiddle (LocProd T)).splitGram : Set _)
  have cellsMeasurable s : MeasurableSet (cells s) :=
    measurable_const_mul (S.toPlaces T (σ s))⁻¹ (measurableSet_unitaryLevel (g := F.g))
  have cellsDisjoint : Pairwise fun s t ↦ Disjoint (cells s) (cells t) := fun s t n ↦
    Set.disjoint_left.2 fun z u ↦ mt (div_mem u.out) (by simp [← G, *])
  let moment (u : (S.latMiddle (LocProd T)).G) :=
    ‖∫ y in (unitaryLevel R 1 (S.latMiddle (LocProd T)).splitGram : Set _),
        phase F.g (y * u * y⁻¹) ∂F.groupMeasure‖ₑ ^ 2
  change (∫⁻ x, moment x ∂F.groupMeasure) ≤ _ at B
  grw [← setLIntegral_le_lintegral (s := ⋃ s, cells s) moment] at B
  rw [lintegral_iUnion (μ := F.groupMeasure) cellsMeasurable cellsDisjoint moment] at B
  dsimp only [moment, cells] at B
  grw [← setLIntegral_mono' (measurable_const_mul _ measurableSet_unitaryLevel) fun z e ↦ by
    rw [setIntegral_congr_fun measurableSet_unitaryLevel fun y a ↦ (phase_mul_of_mem_unitaryLevel
      (unitaryLevel_one_le_normalizer a (inv_mem e))).symm.trans (by rfl)], sdiff_le,
    SemilocalField.volume_O, hF.inv_two_pow_le_groupMeasure (volume_nonunits_le le_rfl)] at B
  grw [re_le_norm, ← mul_le_mul_iff_right₀ (z 1), ← norm_smul_of_nonneg, ← measureReal_def,
    ← sq_le_sq₀, ← setIntegral_const, ← setIntegral_congr_fun measurableSet_unitaryLevel (f := fun y
    ↦ S.columnDim * ∑ s, x.coeff s * phase F.g (y * S.toPlaces T (σ s) * y⁻¹))
      (fun y a ↦ phase_trace_eq hx hσ y a),
    integral_const_mul, integral_finsetSum _ fun s _ ↦
    ContinuousOn.integrableOn_compact unitaryLevel_open_compact.2 (by fun_prop)]
  · simp only [integral_const_mul, Complex.norm_mul, RCLike.norm_natCast, mul_pow]
    grw [norm_sum_le, norm_mul_le, sum_mul_sq_le_sq_mul_sq,
      (by simpa [by simpa [-Fintype.card_pi]
      using hx.isChar.apply_inv, x.coeff_mul_apply_left, Finsupp.sum_fintype, mul_conj',
      ← ofReal_pow] using (hx.1.eq ▸ b :) :),
      (by simpa [← sum_mul, ENNReal.toReal_sum, ← le_div_iff₀, z, ← two_mul] using
        (ENNReal.toReal_mono (by simp [ENNReal.mul_ne_top,
          hF.groupMeasure_ne_top unitaryLevel_le_unitaryLevel_one]) B) :)]
    have := (z F.g).ne'; simp [field, Measure.real]
  all_goals positivity

omit ok in
private lemma leadingMinor_ne_zero_of_reduction {c c' : S.Classes} {s : S.GRes}
    (hn : ∃ w : S.chosenPlaces 0, ∀ l,
      leadingMinor ((S.latMiddle _).frameGram (s 0 w).val) l ≠ 0)
    {γ : S.G E} (hγ : γ ∈ S.termsOver c s c') (l) :
    leadingMinor (S.frameProducts γ) l ≠ 0 := by
  obtain ⟨w, hw⟩ := hn
  obtain ⟨k, r, f⟩ := hγ
  intro e
  apply hw l
  erw [← r, leadingMinor, submatrix_submatrix, ← map_splitGram_latMiddle (reduceAt _),
    ← Matrix.map_mul, submatrix_map, ← RingHom.map_det,
    Subtype.ext (((Ô E).subtype.map_det _).trans _), map_zero]
  erw [RingHom.mapMatrix_apply, ← submatrix_map, Matrix.map_mul, map_splitGram_latMiddle,
    ← submatrix_submatrix, ← frameGram, congr(frameGram _ ($f).val.val), frameGram_termPosition,
    submatrix_map, ← RingHom.map_det]
  simpa [leadingMinor] using e

private lemma linkEnergy_fixingSet_le [WeilData E] (Sg : Finset (S.chosenPlaces 0))
    (D : ∀ _, _) :
    linkEnergy (σ := .cut) (Set.univ ∩ {γ | S.termDisc γ ≠ 0}) (fixingSet Sg D)
        {_Λ | Sg ≠ univ} ≤
      ENNReal.ofReal ((1 + (S.b ^ 4)⁻¹) * ((S.b ^ (6 * 𝔰.k))⁻¹ ^ #Sg) *
        S.mainEnergy * S.unipCovolume ^ 2) := S.of_size_bounds (by
  intros
  set y : ℝ := (S.b ^ (6 * 𝔰.k))⁻¹ ^ #Sg
  obtain ⟨x, u, e⟩ := exists_nonneg_add_of_le S.thousand_le_b
  have a := S.ϱ_le_k
  have c := S.card_chosenPlaces 0 ▸ Sg.card_le_univ
  simp_rw [linkEnergy, Set.univ_inter, ← _root_.tsum_prod]
  refine (tsum_subtype_support _).ge.trans (CompleteLattice.summable.tsum_le_of_sum_le fun F ↦ ?_)
  have witnesses (j : F) :=
    let c := j.val.val.1
    let c' := j.val.val.2.1
    let s : S.GRes := j.val.val.2.2.1.val
    let Λ := j.val.val.2.2.2.val
    have nonzero : S.amplitudeSum (σ := .cut) (S.termsOfLink Λ) c s c' ≠ 0 := by
      intro zero
      apply j.val.property
      change ‖S.amplitudeSum (σ := .cut) (S.termsOfLink Λ) c s c'‖ₑ ^ 2 = 0
      simp [zero]
    have minors (γ : S.G E) (hγ : γ ∈ S.termsOver c s c') l :
        leadingMinor (S.frameProducts γ) l ≠ 0 :=
      j.val.val.2.2.1.property.2.elim (fun h ↦ (j.val.val.2.2.2.property h).elim)
        (fun hn ↦ leadingMinor_ne_zero_of_reduction hn hγ l)
    S.exists_hasSum_cosetAmplitude («π» := .cut) nonzero minors
  choose t σ n ht L H H' using witnesses
  simp (disch := bound) only [← ofReal_norm, ← ENNReal.ofReal_pow, ← F.sum_coe_sort,
    ← ENNReal.ofReal_sum_of_nonneg]
  gcongr
  cases hk : 𝔰.k
  · omega
  rename_i k
  let r := (∏ v, √𝔰.openCellConst * ∏ a : Fin 𝔰.n,
    S.frameScaleSq v a ^ (k + 2 * a.rev)) / Fintype.card S.BesselCoord
  have c0 := 𝔰.openCellConst_pos; choose τ hτ using (Real.range_exp.ge <| S.frameScaleSq_pos · ·)
  refine le_of_tendsto_of_frequently (tendsto_finsetSum _ fun j _ ↦ (H j).norm.pow 2)
    (Filter.frequently_atTop.2 fun A ↦ let T₀ := A.biUnion univ.image ∪ univ.image t
    ⟨univ.map (.arrowCongrRight (.subtype (· ∈ T₀))), fun p h ↦ mem_map.2 ⟨(⟨p ·, by grind⟩),
    by simp, rfl⟩, le_of_mul_le_mul_left (a := r ^ 2) ?_ (by
      dsimp only [r]
      simp only [← hτ]
      positivity)⟩)
  apply le_of_tendsto_of_frequently ((tendsto_finsetSum _ fun j _ ↦ (tendsto_finsetSum _ fun p _ ↦
    H' j p).norm.pow 2).const_mul _) ((S.exists_places_integralOff T₀).mp (.mono _ _)); rotate_right
  focus
    rintro T (o : ∀ i j, _ ∧ _) ⟨_, h₀, g, hT⟩; obtain ⟨P, G, hG⟩ := S.exists_isFillingLevel T
    obtain ⟨Y, hm, K⟩ := hG.exists_finite_sieveSystem Sg D
    apply ((Filter.Eventually.all fun i ↦ hG.sum_blocks_le_topKernel hT
      (j := {j // t j = t i}) _ (ht · |>.1) (fun j ↦ (ht j).2.1.trans congr($(j.property)))
      (ht i).2.2.1 (fun j ↦ hm (n j) (by simp [ht]))
      (o i · |>.1) ⟨i, rfl⟩ («π» := .cut) _ _ (o i · |>.2)
      ).exists_mem_basis_of_smallSets Metric.nhds_basis_closedBall).elim
    focus
      rintro ε ⟨p, M⟩; let V := IsUltrametricDist.closedBall_openAddSubgroup (LocProd T) p
      apply ((mul_le_mul_of_nonneg_left (S.sieve T h₀ g.out (K V (isCompact_closedBall ..))
        le_sup_right) _).trans _).trans'
      · rw [mul_sum, ← sum_fiberwise_of_maps_to fun i ↦ mem_image_of_mem t, re_sum, mul_sum]
        use sum_le_sum (forall_mem_image.2 fun i _ ↦ by
          simpa only [← sum_subtype_eq_sum_filter, ht, subtype_univ, Subtype.prop (p := (t · = _)),
            sum_map, Nat.not_succ_le_self] using! M i ⟨V.isOpen', isCompact_closedBall ..,
            zero_mem V⟩)
      · unfold packetConst siegelConst; positivity
      · obtain D := ‹0 ≤ S.mainEnergy›, S.besselDegree_pos, volÔ_ne_zero (E := E)
        simp only [inv_pow, prod_div_distrib, prod_const, Finset.card_range, card_univ, Fin.isValue,
          prod_range]
        grw [← besselDegree, prod_comm, IsAdmissible.packetConst_mul_mass_le, ← sq_sqrt c0.le,
          (?_ : (1 + _) ^ _ ≤ 1 + S.b⁻¹ ^ 9), ← c]
        · simp only [y, frameScaleProd, hk, pow_add, prod_mul_distrib, prod_pow, fieldLe, ← e,
            inv_pow, ← hτ, card_univ, prod_const, Fin.val_rev, Nat.succ_sub_succ, pow_mul]
          clear * - u D
          rw [← sub_nonneg]
          ring_nf
          positivity
        · grw [add_comm, add_one_le_exp, ← Real.exp_natCast_mul, S.f_le_b,
          Real.exp_bound' _ _ one_pos] <;>
          simp only [range_one, sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, ne_eq,
            one_ne_zero, not_false_eq_true, div_self, pow_one, Nat.factorial_one, mul_one, div_one,
            inv_pow, add_le_add_iff_left, fieldLe, zero_mul, zero_le_one] <;> bound
  focus
    intro i j l e
    ext <;> simp only [ht, by simpa [ht] using e]
  swap
  · -- the correlation integrals of the product vector are the products of the local ones
    intro i j; ext
    have triangular : σ j.val ∈ GT 𝔰.ϱ := (ht j).1
    rw [Finset.prod_congr rfl fun v _ ↦
      (S.besselSys v).band_limits.2 _
        (Membership.mem.ratToInf_mem_unitriangularOn triangular v) _ _ ?_ ?_]
    · simp_rw [normCorrelation, gram_apply, inner_smul_left_eq_smul, inner_smul_right_eq_smul,
        real_smul]
      simp only [inner, besselFn, besselCorrelation, Pi.mul_apply, Pi.inv_apply, star_def,
        prod_univ_sum, ratToInf_weylElem_mul, prod_mul_distrib, ← map_prod, sum_prod_type,
        ← integral_fintype_prod_volume_eq_prod, ← ofReal_prod]; rfl'
    all_goals (repeat simp [ht, frameScaleSq, padTuple, unitOrOne, j.property])
  · intro i p
    simp only [unitOrOne, frameScaleSq.eq_1 S _ 𝔰.ϱ, tsub_self, mul_zero, pow_zero, ofReal_div,
      ofReal_one,
      ofReal_natCast, padTuple, lt_self_iff_false, ↓reduceDIte, ↓reduceIte, div_mul_eq_mul_div,
        one_mul,
      isUnit_iff_ne_zero, ne_eq, div_eq_zero_iff, map_eq_zero, Units.ne_zero, Nat.cast_eq_zero,
        N_prime,
      Nat.Prime.ne_zero, or_self, not_false_eq_true, IsUnit.unit_spec, Complex.norm_div,
        RCLike.norm_natCast, div_pow,
      OfNat.ofNat_ne_zero, pow_eq_zero_iff, div_sub_one, Nat.cast_nonneg, pow_succ_nonneg,
        sqrt_div', sqrt_sq, hk,
      add_tsub_cancel_right, prod_div_distrib, prod_mul_distrib, prod_const, card_univ,
        prod_pow, mul_eq_zero,
      ofReal_eq_zero, (S.frameScaleSq_pos ..).ne', Complex.norm_mul, norm_real, norm_eq_abs,
        frameScaleSq_pos, abs_of_pos,
      pow_add, mul_pow, pow_one, prod_range, Fin.is_lt, Fin.eta, @prod_comm (Fin 𝔰.ϱ),
        Level.headDensity,
      Function.comp_apply, Units.coe_map, MonoidHom.coe_ofClass, RingHom.coe_comp, Pi.one_apply,
        Units.val_one, mul_one,
      P.md_evalPlaces_rpow_half (h₀ _ (p _).property), ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_prod,
      ENNReal.toReal_inv, toReal_eNorm, prod_inv_distrib, inv_pow, fieldEq, Fintype.card_pi,
        Nat.cast_prod,
      ↓Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.rev_castSucc, Fin.val_succ, Fin.val_rev,
        mul_add, Fin.val_last,
      Fin.rev_last, Fin.coe_ofNat_eq_mod, Nat.zero_mod, add_zero, one_pow]
    conv =>
      congr <;> simp [sqrt_eq_rpow, rpow_pow_comm, finsetProd_rpow, ((ht i).2.2.1 _).le,
        prod_nonneg]
    have normPositive (a : Fin 𝔰.ϱ) (v : NumberField.InfinitePlace E) :
        0 < ‖Φ v (p a).val.val‖ := norm_pos_iff.2 ((map_ne_zero (Φ v)).mpr (p a).val.ne_zero)
    have productNe (a : Fin 𝔰.ϱ) :
        (∏ v, ‖Φ v (p a).val.val‖) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun v _ ↦ (normPositive a v).ne'
    have totalNe : (∏ a : Fin 𝔰.ϱ, ∏ v, ‖Φ v (p a).val.val‖) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun a _ ↦ productNe a
    apply (div_eq_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero _ totalNe) totalNe)
      (Finset.prod_ne_zero_iff.2 fun a _ ↦ pow_ne_zero _ (productNe a)))).2
    ring
  exact Filter.Eventually.all fun i ↦ Filter.Eventually.all fun j ↦
    (S.eventually_isIntegralOff _).and
      (Filter.Eventually.all fun p ↦ S.eventually_isIntegralOff _))

/-- Main-term estimate: under the standing hypotheses, for every set Σ of chosen places
above q₀, the `Filling.energy` of all terms over `Filling.fixingSet` Σ is
at most (1 − b⁻⁴)(1 + 9b⁻⁴)·𝐝·b^{−6k|Σ|}, where k = |κ|. -/
lemma energy_fixingSet_le [WeilData E] {𝔰} {S : Filling E 𝔰} [S.IsAdmissible] Sg D :
  energy (S.amplitudeSum (σ := .full) .univ) (fixingSet Sg D) ≤ (1 - (S.b ^ 4)⁻¹) *
  ((1 + 9 / S.b ^ 4) * S.mainEnergy * (S.b ^ (6 * 𝔰.k))⁻¹ ^ #Sg) := S.of_size_bounds (by
  intros; set y : ℝ := _ ^ #Sg
  have c := S.card_chosenPlaces 0 ▸ Sg.card_le_univ
  have hy : S.tailScale ^ 20 * S.besselEnergy ≤ y * S.mainEnergy := by
    grw [← IsAdmissible.besselEnergy_le]
    simp only [inv_pow, Fin.isValue, fieldLe, y]
    grw [c, pow_mul _ 4 6, tailScale_pow_four]
    · ring_nf
      rfl
    · bound
  let X : ℕ := (S.levelPrime 0) ^ Sg.card
  have fixes (s) (hs : s ∈ fixingSet Sg D) : S.FixesNormAtLeast s X := by
    refine ⟨Sg.image (fun w ↦ (⟨0, w⟩, (D w).1)), ?_, ?_⟩
    · rw [prod_image (by simp)]
      simp [X]
    · exact forall_mem_image.2 fun w hw ↦ ⟨(D w).2, hs.1 w hw⟩
  have positiveX : X ≠ 0 := pow_ne_zero _ (S.levelPrime_prime 0).1.ne_zero
  have besselBound : S.besselEnergy ≤ y * S.mainEnergy :=
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))).trans hy
  have mainBound : (∃ Λ : Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E), Λ ∉ {Λ | Sg ≠ univ}) →
      S.tailScale ^ 12 / X ^ 𝔰.k * S.mainEnergy ≤ y * S.mainEnergy := by
    simp only [Fin.isValue, ne_eq, Set.mem_ofPred_eq, Decidable.not_not, exists_const]
    intro full
    dsimp only [X]
    push_cast
    grw [← le_levelPrime, pow_mul _ 4 3, tailScale_pow_four]
    simp [y, field, S.card_chosenPlaces, full]
    ring_nf
    gcongr
    lia
  refine (energy_le_of_linkEnergy_le (S := S) (T := Set.univ) (Ω := fixingSet Sg D)
    (C := y * S.mainEnergy) (X := X) (by positivity) (by tauto) (fun _ ↦ hy) positiveX fixes
    (w := (1 + (S.b ^ 4)⁻¹) * y * S.mainEnergy) (by positivity) besselBound
    {_Λ | Sg ≠ univ} mainBound (linkEnergy_fixingSet_le Sg D)).trans ?_
  let δ := (S.b ^ 4)⁻¹
  have δNonneg : 0 ≤ δ := by dsimp [δ]; positivity
  have δSmall : δ ≤ 1 / 4 := by
    rw [show δ = (S.b ^ 4)⁻¹ by rfl, one_div]
    exact (inv_le_inv₀ (by positivity) (by norm_num)).2 (by
      have : 2 ≤ S.b := ‹2 ≤ S.b›
      calc
        (4 : ℝ) ≤ 2 ^ 4 := by norm_num
        _ ≤ S.b ^ 4 := by gcongr)
  have cube : (S.b ^ 12)⁻¹ = δ ^ 3 := by
    simp only [δ, ← inv_pow, ← pow_mul, Nat.reduceMul]
  simp only [cube, div_eq_mul_inv]
  change (1 + δ) ^ 2 * ((1 + δ) * y * S.mainEnergy) +
    δ ^ 3 * (y * S.mainEnergy) ≤ (1 - δ) * ((1 + 9 * δ) * S.mainEnergy * y)
  calc
    _ = ((1 + δ) ^ 3 + δ ^ 3) * (y * S.mainEnergy) := by ring
    _ ≤ ((1 - δ) * (1 + 9 * δ)) * (y * S.mainEnergy) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [mul_nonneg δNonneg (sub_nonneg.2 δSmall),
        mul_nonneg (sq_nonneg δ) (sub_nonneg.2 δSmall)]
    _ = _ := by ring)

attribute [-simp] mul_re univ_unique Fintype.card_pi

/-- Second moment bound: under `Filling.IsAdmissible`, for i = 0, 1, the energy `Filling.energy` of
the terms outside the Bessel subgroup S(E⁺), over the s whose i-th component is that of an element
of the image SBar of S, is at most b⁻¹²d₁, d₁ = |SBar|·D_c, D_c = `Filling.columnDim`. -/
lemma energy_compl_besselS_le [StablyUnram E] i :
    energy (S.amplitudeSum (σ := .full) (S.ratMiddle E).besselSᶜ) {s | ∃ t ∈ S.reducedImage
      besselS, s i = t i} ≤
  (S.b ^ 12)⁻¹ * S.besselEnergy := S.of_size_bounds (by
  intros; obtain _ := S.ϱ_le_k, @besselFrame_castSucc 𝔰 ⟨0, pos_of_gt S.ϱ_le⟩
  grw [energy_le_of_linkEnergy_le (by bound) (by grind [IsStable, S.isStable_besselS]) ?_ (by simp)
    (fun s h ↦ ⟨image (.map (.mk i) id) ⊤, (prod_image (by intro; grind)).ge,
    forall_mem_image.2 fun p _ ↦ ⟨⟨Pi.single (0 : Fin (𝔰.ϱ + 1)) 1, by simp⟩,
    .symm ?_⟩⟩) le_rfl le_rfl ∅ (by
    simp only [Set.mem_empty_iff_false, not_false_eq_true, exists_const, top_eq_univ, Prod.map_fst,
      prod_const, card_univ, card_prod, card_bool, Nat.cast_pow, forall_const,
      S.card_chosenPlaces]
    grw [← ok.mainEnergy_le, codimFactor, g_le_b_pow, ← le_levelPrime]
    simp [div_pow, field, pow_mul _ 4 2, tailScale_pow_four]; ring_nf; bound)
    (by simp [linkEnergy])]
  · simp
  · rintro ⟨γ, n, c, c', _, ⟨_, ⟨t, ht, rfl⟩, hs⟩, ⟨k, rfl, hk⟩, ζ, hζ, h⟩
    choose X Y e h using (h · bot_le)
    have firstRow := congrFun (e 0) (𝔰.besselFrame 0)
    have tail i := (h 0).2.2 i.succ (Fin.succ_pos i)
    have firstEntry : ζ = γ.val.val (𝔰.besselFrame 0) (𝔰.besselFrame 0) := by
      simpa [Matrix.mulVec_apply_eq_sum, Matrix.one_apply, Fin.sum_univ_succ,
        (h 0).1, (h 0).2.1, fun i ↦ (tail i).1, fun i ↦ (tail i).2] using firstRow
    have h3 : (1⁻¹ * stdEmbFin (U.of isUnit_one (scalar Unit ζ) (by simp [mul_comm, hζ])) *
        1).val () () = k.val.val (𝔰.besselFrame 0) (𝔰.besselFrame 0) := by
      have entry := congrFun₂ (hk ▸ frameImage_termPosition) (𝔰.besselFrame 0) 0
      simp_all [classCoord_eq_fromBlocks, Matrix.mul_apply, U.of,
        Fintype.sum_sum_type, Matrix.one_apply, finAdeleMat, frameImage, submatrix_apply]
    have := S.eq_one_of_reduceAt_eq_one (by simp; omega) _ (mem_Kf.2 fun _ _ ↦
      h3 ▸ k.property.isIntMatrix _ _) fun w ↦ by
      ext; convert hs ▸ reduction_apply_congr 1 i w
        (mem_besselS_iff_frameImage.1 ht (𝔰.besselFrame 0) 0 bot_le)
      · use congr(reduceAt _ ⟨$h3, _⟩)
      · simp
    cases (by simpa [U.of] using congr($(this).val () ()) : ζ = 1)
    cases n (mem_besselS_iff_frameImage.2 fun j ↦
      wellFounded_lt.fix fun b ↦ by clear * - e h; grind [congrFun
      (e b) j, mulVec_apply_eq_sum, Fintype.sum_eq_single b, Matrix.one_apply, submatrix_apply])
  obtain ⟨_, ⟨k, hk, rfl⟩, h⟩ := h; have := (mem_besselS_iff_frameImage.1 hk · 0)
  simp [h, ← intGL_map_reduceAboveG, Units.smul_def]; simp_all [funext_iff, mulVec_eq_sum,
    inclMatrix, -Sum.forall, ite_eq_iff', ← Submonoid.one_def, ← ZeroMemClass.zero_def])

/-- Let Θ ≥ 0 on 𝐆 have positive type, sum over each Ω at most the `Filling.energy` of all
terms over Ω, and vanish unless s
fixes given nonzero frame vectors modulo w or wBar for all w ∈ A (chosen places above q₀). Then
∑Θ ≤ (1 + 9b⁻⁴)·𝐝·b^(−6|κ||A|).

Second moment of the Poincaré series with constant one. -/
lemma sum_le_of_positive_type [WeilData E] {Θ : _ → ℝ} (h0 : ∀ s, 0 ≤ Θ s) (u : _ → V) (hu :
  ∀ a b, ⟪u a, u b⟫_ℂ = Θ (a⁻¹ * b)) A (D : ∀ _, _) (hB : ∀ Ω, ∑ s with s ∈ Ω, Θ s ≤ energy
  (S.amplitudeSum (σ := .full) .univ) Ω) (hA : ∀ s, Θ s ≠ 0 → ∀ w ∈ A, s ∈ S.vectorFixer (i :=
    0) w (D w)) :
  ∑ s, Θ s ≤ (1 + 9 / S.b ^ 4) * S.mainEnergy * (S.b ^ (6 * 𝔰.k))⁻¹ ^ #A := by
  induction A using WellFoundedGT.induction generalizing V Θ D with
  | ind A ih =>
    obtain ⟨hq, q, _⟩ := S.levelPrime_le 0, S.le_levelPrime 0, S.thousand_le_b,
      (Finset.sum_nonneg fun i _ ↦ h0 i), S.ϱ_le_k
    by_contra! hK
    apply hK.not_ge
      (le_of_mul_le_mul_left (.trans _ (energy_fixingSet_le A D)) (by bound [@one_lt_pow₀ ℝ]))
    grw [← hB, one_sub_mul, sub_le_comm, ← sum_sdiff_eq_sub (by simp), ← sum_filter_ne_zero]
    obtain hw | ⟨w, hw⟩ := (Classical.em (∃ w, w ∉ A)).symm
    · rw [Finset.sum_eq_zero (by simp; grind [fixingSet])]; bound
    choose! L hL using fun s (e : s ∉ S.fixingSet A D) h ↦ by simpa using (e ⟨hA s h, .inr ⟨w, ·⟩⟩)
    grw [← Finset.sum_fiberwise _ L, sum_le_card_nsmul _ _ (3 * univ.sum Θ / S.b ^ 10)
      fun l _ ↦ let F b := frameImage (cond b (S.latMiddle (ResField w.val)).splitGram 1) *
        inclMatrix (ResField w.val) (Fin.castLE l.is_le)
      (le_div_iff₀' (by bound)).2 (.trans ?_ ((card_mul_sum_det_le (.mk' (· 0 w) (by simp)) F h0 hu
      (univ.sum Θ / S.b ^ (6 * 𝔰.k)) (by bound) fun b v hv ↦ by
      grw [sum_filter, ih _ (ssubset_insert hw) _ (fun a ↦
        basisFun _ ℂ (cond b invTransposeGL 1 (a 0 w) • F b *ᵥ v) ⊗ₜ[ℂ] u a) _
        (Function.update D w ⟨b, _, (map_ne_zero_iff _
          (inclMatrix_mulVecLin_injective (Fin.castLEEmb l.is_le) _)).2 hv⟩)
        (.trans (by gcongr; bound) <| hB ·), ← hK] <;>
        simp only [pow_succ, pow_zero, one_mul, Fin.isValue, not_false_eq_true,
          card_insert_of_notMem, inv_pow, fieldLe, Std.le_refl, hw, cond_eq_ite,
          MonoidHom.mk'_apply, ne_eq, ite_eq_right_iff, fieldEq, not_imp, mem_insert,
          Fin.coe_castLEEmb, mulVecBilin_apply, forall_eq_or_imp, Function.update_self,
          Subtype.forall, and_imp, ite_nonneg, implies_true, h0, inner, basisFun_apply,
          LinearMap.coe_comp, Function.comp_apply, TensorProduct.map_tmul, LinearMap.compr₂_apply,
          TensorProduct.lift.tmul, TensorProduct.mapBilinear_apply, innerₛₗ_apply_apply,
          PiLp.single_apply, RCLike.star_def, MonoidWithZeroHom.map_ite_one_zero, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte, ← eq_inv_smul_iff,
          smul_smul, LinearMap.mul'_apply, ite_mul, zero_mul, map_mul,
          map_inv, apply_ite ofReal, ofReal_zero, hu]
      · exact fun s h _ ↦ ⟨by cases b <;> simp only [vectorFixer, Fin.isValue, mulVec_mulVec,
          Subgroup.mem_comap, MonoidHom.mk'_apply, MulAction.mem_stabilizer_iff] <;>
          (repeat erw [mul_smul]) <;>
          simpa [F, ← mul_inclMatrix, ← mulVec_mulVec, inv_smul_eq_iff] using! h.symm, by grind⟩
      tauto).trans ?_))]
    · simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, fieldLe]
      grw [← le_self_pow₀, ← k_le_b, ← S.ϱ_le_k] <;> push_cast <;> nlinarith
    · gcongr <;>
        (simp only [ne_eq, mem_filter, mem_sdiff, mem_univ, true_and, implies_true,
          Finset.sum_nonneg, h0, Fin.isValue, card_eq_nat_card, ↓card_resField_eq_levelPrime, q,
          cond_eq_ite, mul_inclMatrix, submatrix_submatrix, CompTriple.comp_eq, ↓reduceIte,
          transpose_submatrix, transpose_splitGram, MonoidHom.mk'_apply, Bool.false_eq_true,
          ← inclMatrix.eq_1, not_and, and_imp, F, subset_iff])
      bound
    focus
      grw [mul_div_left_comm, div_le_one_of_le₀]
      · linarith
      focus
        grw [← sq_le_sq₀, mul_pow, sq_sqrt, card_eq_nat_card, card_resField_eq_levelPrime, hq, hq]
        focus
          simp only [Fintype.card_fin, ← pow_mul, card_sum, card_unique, ← pow_add]
      all_goals (repeat bound [l.isLt])

/-- Under `Filling.IsAdmissible`, let x be a central idempotent of ℂ[𝐆_i]. The ℓ² norms of the rows
of the block matrix (∑_t x(t)ν⁻¹A_T(c, t⁻¹, c')), T the complement of 𝐒(E⁺), sum to at most
b⁻⁴D_c, D_c = `Filling.columnDim`. -/
lemma sum_norm_amplitudeSum_le [StablyUnram E] i {x} (hx : IsCentralProj x) : ∑ a :
  _ × _, ‖WithLp.toLp 2 fun b : _ × _ ↦ ∑ t, x.coeff t * (S.amplitudeSum (σ := .full)
    (S.ratMiddle E).besselSᶜ
  a.1 (Pi.mulSingle i t)⁻¹ b.1 (a.2, b.2) / S.unipCovolume)‖ ≤ (S.b ^ 4)⁻¹ * S.columnDim := by
  let φ : _ →* S.GRes := .mulSingle _ i; have := S.thousand_le_b
  let Y s := ∑ c, ∑ c', ‖∑ t,
    x.coeff t • S.amplitudeSum (σ := .full) (S.ratMiddle E).besselSᶜ c ((φ t)⁻¹ * s) c'‖ ^ 2 /
      S.unipCovolume ^ 2
  have h := ((card_nsmul_le_sum {s | s ∈ S.reducedImage besselS} Y (Y 1) fun σ
    h ↦ ?_).trans ?_).trans (S.energy_compl_besselS_le (i + 1))
  · simp only [← card_subtype, subtype_univ, card_univ, nsmul_eq_mul, besselEnergy,
      Nat.card_eq_fintype_card, fieldLe] at h
    grw [← sq_le_sq₀, sq_sum_le_card_mul_sum_sq, show ∑ _, _ = Y 1 by simp [Y, φ, norm_sq_eq,
      sum_prod_type, ← sum_div, div_pow, mul_div, @sum_comm S.Classes _ S.BesselCoord],
      (le_div_iff₀ _).2 h] <;>
      simp only [card_univ, card_prod, Nat.cast_mul, columnDim, fieldLe, fieldLt, mem_univ,
        norm_nonneg, imp_self, implies_true, Finset.sum_nonneg, zero_mul] <;> bound
  · choose p σ₀ h₀ h₁ using (exists_besselS_mem_termsOver · (mem_filter.1 h).2)
    apply congr(∑ c, $(sum_bijective p (Finite.injective_iff_bijective.1 fun c d h ↦
      (eq_and_mem_classUnip_of_besselS (by aesop)
      (mul_inv_cancel σ ▸ termsOver.mul (h₁ c)
        (termsOver.inv (show σ₀ d ∈ S.termsOver d σ (p c) from h.symm ▸ h₁ d)))).1) _ _
      fun d ↦ .symm ?_)).le
    obtain ⟨u, hu, η, hη, e⟩ := mem_besselS.1 (h₀ d)
    choose k hk using fun v ↦ exists_toBesselH_eq (Membership.mem.ratToInf_mem_unitriangularOn hη v)
    let A v := (S.besselSys v).rep (k v)
    let := @instDecidableEqProd
    let tensor : Matrix S.BesselCoord S.BesselCoord ℂ := kroneckerPi fun v ↦ (A v).val
    have starTensor : star tensor = kroneckerPi (fun v ↦ star (A v).val) := by
      ext i j
      simp [tensor, kroneckerPi, Matrix.star_apply]
    let rotation : Matrix S.BesselCoord S.BesselCoord ℂ :=
      (S.unipotentChar (S.ratToFin u))⁻¹ • tensor
    have rotationMem : rotation ∈ Matrix.unitaryGroup S.BesselCoord ℂ := by
      rw [mem_unitaryGroup_iff]
      dsimp only [rotation]
      rw [star_smul, smul_mul_smul]
      have scalar : (S.unipotentChar (S.ratToFin u))⁻¹ *
          star ((S.unipotentChar (S.ratToFin u))⁻¹) = 1 := by
        rw [Complex.star_def, mul_conj', norm_inv, unipotentChar, norm_selfDualChar, inv_one,
          Complex.ofReal_one, one_pow]
      rw [scalar, one_smul, starTensor]
      dsimp only [tensor]
      rw [← kroneckerPi_mul, funext (A · |>.property.2), kroneckerPi_one]
    let conjugated := UnitaryGroup.map_star (⟨rotation, rotationMem⟩ :
      Matrix.unitaryGroup S.BesselCoord ℂ)
    let product :=
      Matrix.kronecker (1 : Matrix S.BesselCoord S.BesselCoord ℂ) conjugated.val
    have productMem : product ∈ unitary (Matrix (S.BesselCoord × S.BesselCoord)
        (S.BesselCoord × S.BesselCoord) ℂ) :=
      kronecker_mem_unitary (one_mem _) conjugated.property
    let operator := toEuclideanCLM (𝕜 := ℂ) product
    have mapped : operator ∈ unitary _ :=
      Unitary.map_mem (toEuclideanCLM (𝕜 := ℂ)) productMem
    rw [← Unitary.norm_map ⟨operator, mapped⟩, map_sum]
    congr! 4
    rw [map_smul, ← amplitudeSum_move
      (fun u hu v hv γ ↦ not_congr (S.isStable_besselS u hu v hv γ)) _
      (S.classUnip _).one_mem.2 _ (h₁ _)] <;>
        simp only [one_mul, mul_inv_cancel_right, mul_one, Set.mem_compl_iff, SetLike.mem_coe,
          inv_mem_iff, h₀, mul_mem_cancel_right, implies_true, map_one, Subtype.forall, one_mem]
    intros
    ext
    simp only [besselKernel, e, _root_.mul_inv_rev, map_mul, map_inv, inv_inv, mul_assoc,
      besselFn_ratToInf_mul hu, Pi.smul_apply, smul_eq_mul, star_mul', star_inv₀, RCLike.star_def,
      kronecker.eq_1, UnitaryGroup.map_star_coe, toEuclideanCLM_toLp, mulVec_apply_eq_sum,
      kroneckerMap_apply, Matrix.one_apply, map_apply, Matrix.smul_apply, map_inv₀, ite_mul,
      one_mul, zero_mul, sum_prod_type, sum_ite_irrel, sum_const_zero, Finset.sum_ite_eq, mem_univ,
      ↓reduceIte, operator, product, conjugated, rotation, tensor]
    simp only [besselFn, Pi.mul_apply, hk, Pi.inv_apply,
        ((besselSys ..).tail.isBesselFunction _).map_H,
      ofLp_toEuclideanCLM, ↓mulVec_eq_sum, op_smul_eq_smul, Finset.sum_apply, Pi.smul_apply,
      transpose_apply, smul_eq_mul, Fintype.prod_sum, prod_mul_distrib, map_sum, map_mul, map_prod,
      mul_sum, kroneckerPi, of_apply]
    ac_rfl
  simp_rw [Y, energy, ← @sum_comm S.GRes, ← sum_div]; gcongr
  refine .trans ?_ (by simpa [apply_ite, sum_ite] using
    hx.sum_norm_conv_le φ fun s ↦ ite (∃ t, _) (S.amplitudeSum (σ := .full) ..) 0)
  grw [← subset_univ]
  congr!; aesop

private lemma splitAmplitude [StablyUnram E] (c : S.Classes) (s : S.GRes) (c' : S.Classes)
    (i j : S.BesselCoord) :
    S.amplitudeSum (σ := .full) .univ c s c' (i, j) =
      S.amplitudeSum (σ := .full) (S.ratMiddle E).besselS c s c' (i, j) +
        S.amplitudeSum (σ := .full) (S.ratMiddle E).besselSᶜ c s c' (i, j) := by
  have B := S.amplitudeSum_split (σ := .full) .univ (S.ratMiddle E).besselSᶜ
  simp only [Set.univ_inter, compl_compl] at B
  exact congrArg (fun (A : S.Classes → S.GRes → S.Classes →
    EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord)) ↦ A c s c' (i, j)) B

private lemma trace_complement_le [WeilData E] {g} {ρ : Representation ℂ S.GRes V}
    (hρ : ∀ s x y, ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ)
    {P : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V}
    (hu : ∀ a b (x y : S.Classes × S.BesselCoord),
      ⟪ρ b (P (.single y 1)), ρ a (P (.single x 1))⟫_ℂ =
        S.amplitudeSum (σ := .full) .univ x.1 (a⁻¹ * b) y.1 (x.2, y.2) / S.unipCovolume)
    (hg : ∀ i, IsCentralProj (g i)) (hb : ∀ i, ((1 - g i).coeff 1).re ≤ (S.b ^ 8)⁻¹ / 2)
    (s : S.GRes) :
    (∑ y, ‖(ρ.asAlgebraHom (1 - piTensorElem g)) ((ρ s ∘ₗ P) (.single y 1))‖ ^ 2) ≤
      4 * (S.b ^ 4)⁻¹ * S.columnDim := by
  have G := IsCentralProj.piTensorElem hg
  have o i := (hg i).one_sub
  have pr {z} (hz : IsCentralProj z) y : ⟪_, _⟫_ℂ = _ :=
    (hz.self_adjoint ρ 1 (innerₛₗ ℂ) hρ y _).trans congr(⟪y, $(hz.1.map ρ.asAlgebraHom) y⟫_ℂ)
  have hb' i := add_le_add (S.re_trace_besselS_le (o i) (hb i)) ((sum_norm_amplitudeSum_le i
    (o i)).trans' (sum_le_sum fun a _ ↦ (PiLp.norm_apply_le _ a).trans' (re_le_norm _)))
  have k := Finset.sum_nonneg (s := Finset.univ) fun y _ ↦
    pr (.piTensorElem o) (P (.single y 1)) ▸ inner_self_nonneg
  have tensorDifference :
      piTensorElem (1 - g ·) =
        (∑ i, piTensorElem (Pi.mulSingle i (1 - g i))) - (1 - piTensorElem g) := by
    ext
    simp [← map_one piTensorElem, -map_one]
    ring
  simp only [MonoidAlgebra.coeff_sub, FunLike.coe_sub, Pi.sub_apply, mul_sum, @sum_comm (_ × _),
    re_sum,
    columnDim, Nat.cast_mul, Fin.forall_fin_two, Fin.isValue,
    ↓@norm_sq_eq_re_inner ℂ, ↓pr G.one_sub, LinearMap.coe_comp, Function.comp_apply, map_sub,
      map_one,
    IsIdempotentElem.one_sub_iff, LinearMap.sub_apply, one_apply_eq_self,
    (by simpa using congr(ρ.asAlgebraHom $(G.2.commute (.single s 1)) ·).symm),
      CStarModule.inner_sub_right, ↓hρ,
    inner_self_eq_norm_sq_to_K, coe_algebraMap, RCLike.re_to_complex, sum_sub_distrib, mul_add,
    tsub_le_iff_right,
    tensorDifference,
    Fin.sum_univ_two, map_add, asAlgebraHom_piTensorElem_mulSingle,
      asAlgebraHom_eq_sum (ρ.comp _), MonoidHom.coe_comp,
    MonoidHom.coe_mulSingle, LinearMap.add_apply, LinearMap.coe_sum, LinearMap.coe_smul,
      Finset.sum_apply,
    Pi.smul_apply, CStarModule.inner_add_right, CStarModule.inner_sum_right,
      CStarModule.inner_smul_right,
    (by simpa using (hu · 1)), splitAmplitude, add_div, sum_add_distrib, sub_nonneg,
    ge_iff_le] at hb' k ⊢
  obtain ⟨hzero, hone⟩ := hb'
  linarith only [k, hzero, hone]

omit ok in
private lemma energy_eq_sum_singletons {W : Type*} [NormedAddCommGroup W]
    (A : S.Classes → S.GRes → S.Classes → W) (Ω : Set S.GRes) :
    (∑ s with s ∈ Ω, energy A {s}) = energy A Ω := by
  simp only [energy, Set.mem_singleton_iff, Finset.filter_eq', mem_univ, ite_true, sum_singleton]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_comm]

/-- Filling: let ρ be unitary, ⟨ρ(s)Qe_y, Qe_x⟩ = c·(amplitude sums), c > 0, R = ρ(∏g_i) for
central idempotents with Re(1−g_i)(1) ≤ b⁻⁸/2, rank R ≤ |𝐆|·deg·mass. Each subspace F of im
R, of share φ, has an s with dim (Rρ(s)Q)⁻¹F ≤ ½(1 + φ + 19b⁻⁴)D_c. -/
lemma Fits.exists_translate_finrank_comap_le [WeilData E] {g c} [Module.Finite ℂ V] {ρ :
  Representation ℂ _ V} (hρ : ∀ s x y, ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ) {Q :
  EuclideanSpace ℂ (_ × _) →ₗ[ℂ] V} (hQ : ∀ s x y, ⟪ρ s (Q (.single y 1)), Q (.single x 1)⟫_ℂ =
  ofReal c * S.amplitudeSum (σ := .full) .univ x.1 s y.1 (x.2, y.2)) (hg : ∀ i, IsCentralProj (g
    i)) (hb : ∀ i,
  ((1 - g i).coeff 1).re ≤ (S.b ^ 8)⁻¹ / 2) (hc : 0 < c) (hD : finrank ℂ (ρ.asAlgebraHom
  (piTensorElem g)).range ≤ Nat.card S.GRes * S.besselDegree * mass E 𝔰.r) : IsSpread
  ((ρ.asAlgebraHom (piTensorElem g)).rangeRestrict ∘ₗ ρ · ∘ₗ Q) (19 / 2 * (S.b ^ 4)⁻¹) := by
  set R := ρ.asAlgebraHom (piTensorElem g); intro F φ; apply S.of_size_bounds; intros
  obtain ⟨t, ht⟩ := (isSquare_iff.2 (mul_pos hc S.unipCovolume_pos).le).inv
  let P := t • Q
  have shareNonneg : 0 ≤ φ := by
    dsimp only [φ]
    positivity
  have covolumeNe : (S.unipCovolume : ℂ) ≠ 0 := ofReal_ne_zero.mpr S.unipCovolume_pos.ne'
  have rankShare : φ * finrank ℂ R.range = finrank ℂ F := by
    apply div_mul_cancel_of_imp
    intro zero
    have rankZero : finrank ℂ R.range = 0 := by exact_mod_cast zero
    exact_mod_cast Nat.eq_zero_of_le_zero (rankZero ▸ F.finrank_le)
  have hu a b x y : ⟪ρ b (P (.single y 1)), ρ a (P (.single x 1))⟫_ℂ =
      S.amplitudeSum (σ := .full) .univ x.1 (a⁻¹ * b) y.1 (x.2, y.2) / S.unipCovolume := hρ a⁻¹
        .. ▸ by
    simp [← mul_apply_eq_comp, ← map_mul, P, ← mul_assoc, ← ofReal_mul, ← ht, hQ, field, hc.ne']
  refine (exists_le_of_sum_le univ_nonempty (g := fun _ ↦ S.columnDim / 2 * (1 + 9 * (S.b ^ 4)⁻¹ +
    φ)) ((sum_le_sum fun s _ ↦ finrank_sub_le_re_inner_dyadSum (stdOrthonormalBasis ..) (ρ s ∘ₗ P)
    (ρ.asAlgebraHom (1 - piTensorElem g)) (F.comap (R.rangeRestrict ∘ₗ ρ s ∘ₗ Q)) (F.map
    R.range.subtype) (Eq.trans_le ?_ (S.sum_norm_amplitudeSum_le 0 (.one_sub ⟨.zero, by simp⟩)))
    fun _ ↦ (⟨_, F.smul_mem t ·, by simp [P, R]⟩)).trans ?_)).imp fun s h ↦ ?_
  · congr! 2
    rename_i x _
    ext i
    rw [← basisFun_inner]
    simp [inner_sub_right, LinearMap.adjoint_inner_right, inner_single_left, hu,
      splitAmplitude, amplitudeSum_besselS_one, ite_div, add_div, apply_ite, covolumeNe,
      Finsupp.single_apply, MonoidAlgebra.one_def]
    by_cases same : i = x
    · subst i
      simp
    · have separate : ¬(x.1 = i.1 ∧ x.2 = i.2) := fun e ↦ same (Prod.ext e.1.symm e.2.symm)
      simp [same, separate]
  · grw [← re_sum, ← sum_inner, re_le_norm, norm_inner_le_norm, ← sq_le_sq₀, mul_pow,
      @norm_sq_eq_re_inner ℂ, inner_sum_sum_eq_card_mul (energy (S.amplitudeSum (σ := .full)
        .univ) {·}) ?H]
    focus
      simp only [RCLike.mul_re, RCLike.natCast_re, map_sum, RCLike.re_to_complex, ofReal_re,
        RCLike.natCast_im, RCLike.im_to_complex, ofReal_im, sum_const_zero, mul_zero, sub_zero,
        @norm_sq_eq_re_inner ℂ, ↓inner_dyadSum, ← Submodule.coe_inner, OrthonormalBasis.orthonormal,
        orthonormal_iff_ite.1, apply_ite, norm_one, norm_zero, ite_pow, one_pow, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_ite_eq', mem_univ, ↓reduceIte,
        sum_const, card_univ, Submodule.finrank_map_subtype_eq, Fintype.card_fin, nsmul_eq_mul,
        ← rankShare, mul_one, ofReal_mul, ofReal_natCast, mul_pow]
      grw [sum_le_of_positive_type (fun _ ↦ by unfold energy; positivity) _ ?H ∅ (fun _ ↦
        ⟨⊤, 1, by simp⟩) (fun Ω ↦ (energy_eq_sum_singletons _ Ω).le) nofun, hD,
        ← four_mul_le_sq_add]
      focus
        simp [mainEnergy]
        field_simp [mass_pos, besselDegree_pos, ne_of_gt]
    all_goals first
      | positivity
      | norm_num [energy, sum_filter, norm_sq_eq, sum_prod_type, sum_div, hu, div_pow,
          @sum_comm S.Classes _ S.BesselCoord, @sum_comm S.GRes]
  have traceBound := trace_complement_le hρ hu hg hb s
  have rankBound := h.2
  simp only [finrank_euclideanSpace, columnDim, card_prod, Nat.cast_mul] at rankBound traceBound ⊢
  nlinarith only [rankBound, traceBound]

end Filling

end GRH
