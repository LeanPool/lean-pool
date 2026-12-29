/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.SchurTest

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Incoherent and degenerate pairs are negligible (see New.Filling.CrudeEnergy).

This file: Schur-test bound for total amplitude of a thin double-coset class of terms. -/

@[expose] public section

namespace GRH

open AddSubgroup Fin DoubleCoset ENNReal Finset Fintype LinearMap MatMul Matrix MeasureTheory Metric
  Pointwise Real Norms.Elementwise

attribute [-simp] Nat.cast_mul

attribute [local simp] frameVolume_mul_left Filling.minorNorm Filling.basisScale prod_eq_zero_iff
  Subgroup.mem_sup_left realFrameGram_mul_invariant div_pow mul_pow unipotentOf_mem_besselU0

variable {E} [Field E] [CMType E] [StablyUnram E] {𝔰} {S : Filling E 𝔰} [S.IsAdmissible] {j :
  Fin (𝔰.ϱ + 2)} {c s c' γ} (hk : γ ∈ S.termsOver c s c') (h : S.HasLevel j γ)

include hk h

omit [StablyUnram E] [S.IsAdmissible] in
/-- Let γ have level j and h_c⁻¹γh_c' ∈ K. Every δ in the class of γ has level j, the same Z and
the same reduction, and the middle parts of the frame images of h_c⁻¹δh_c' and h_c⁻¹γh_c'
differ by rows in g·(Ô-span of the first ϱ rows of Z(h_c⁻¹γh_c')); Z(γ) = (h(f_j, γf_l)), f the
frame. -/
lemma Filling.terms_of_class_spec δ (m : δ ∈ doubleCoset γ (S.classUnip₀ c) (S.classUnip₀ c')) :
    S.HasLevel j δ ∧ S.frameProducts δ = S.frameProducts γ ∧ δ ∈ S.termsOver c s c' ∧ ∀ i,
  (frameMiddle (S.termPosition c c' δ) - frameMiddle (S.termPosition c c' γ))ᴴ.col
  i ∈ S.gIdele • colLattice (Ô E) (xRows ((S.latMiddle _).frameGram (S.termPosition c c' γ)))ᴴ := by
  obtain ⟨u, ⟨U, hu⟩, x, ⟨X, hx⟩, rfl⟩ := mem_doubleCoset.1 m
  refine ⟨(isStable_hasLevel j _ (inv_mem hu.1) _ hx.1 _).2 h, (frameGram_inv_mul_mul (inv_mem hu.1)
    hx.1).trans (by simp_all [mem_besselU0_iff.1]), by
      simpa using termsOver.mul (termsOver.mul U.2 hk) X.2,
    fun i ↦ ⟨_, ⟨_, (star_mem_Ô <| (S.principalLevel_eq_unitaryLevel.le (x :=
    termPosition ..) U.2).2 (.inr (.inl i)) <| eStar ·), rfl⟩, ?_⟩⟩
  rw [frameMiddle, show frameImage _ = frameImage (S.termPosition c c u * S.termPosition c c' γ) by
    simp [↓frameImage_termPosition, coe_termPosition,
      classCoord, ↓frameImage_mul_of_mem_besselU0 hx, ↓frameImage_mul]]
  have hU := Membership.mem.termPosition_mem_besselU c hu.1
  simp [funext_iff, mulVec_eq_sum, frameGram, splitGram, Matrix.mul_apply, Fintype.sum_sum_type,
    apply_inr_of_mem_besselU hU, show star S.gIdele = S.gIdele by ext; simp [gIdele],
    ← Units.smul_def, map_sum,
    mul_comm]

omit [StablyUnram E] in
private lemma Filling.schur_numeric_bound :
    let R v := diagonal fun i : IndexBelow j ↦ π * S.g / (S.b * S.basisScale v (.inl i))
    let scale := S.b ^ (6 * 𝔰.n + 2)
    let positions := S.termPosition c c' γ
    let spanSmall := colLattice (Ô E)
      (((S.latMiddle _).frameGram positions).submatrix (fun x : IndexBelow j ↦ x.val.castSucc) id)ᴴ
    let spanLarge := colLattice (Ô E) (xRows ((S.latMiddle _).frameGram positions))ᴴ
    ENNReal.ofReal (↑((S.gIdele • spanSmall).toAddSubgroup.relIndex
      (S.gIdele • spanLarge).toAddSubgroup) ^ Fintype.card 𝔰.MiddleIndex) *
        (ENNReal.ofReal S.tailScale * ∏ i, ENNReal.ofReal
          (((2 * scale ^ 2) ^ j.val /
                ‖((realFrameGram (S.ratToInf γ i)).submatrix (castLE j.is_le)
                  (castLE j.is_le)).det‖) ^ (𝔰.k + 𝔰.n) *
            (π ^ Fintype.card (IndexBelow j) / (Fintype.card (IndexBelow j)).factorial /
                (scale ^ Fintype.card (IndexBelow j) * ‖(R i).det‖) ^ 2) ^ 𝔰.k)) *
      (ENNReal.ofReal S.unipCovolume * Fintype.card S.BesselCoord) ≤
      ENNReal.ofReal (S.unipCovolume * ((∏ i, (Fintype.card (S.besselSys i).I : ℝ)) *
        S.tailScale ^ 2 * (((S.g : ℝ) ^ (min 𝔰.ϱ j * 𝔰.k * numInfPlaces E))⁻¹ *
          ((S.b ^ 4) ^ (min 𝔰.ϱ j * 𝔰.k * numInfPlaces E))⁻¹) *
        ((S.xRowsIndex j positions : ℝ) ^ (𝔰.k + 1) /
          √(|↑(Algebra.norm ℚ (leadingMinor (S.frameProducts γ) j))| /
            S.N ^ (2 * (j - 𝔰.ϱ) * numInfPlaces E)) ^ (𝔰.k + 1)))) := by
  intro R scale positions spanSmall spanLarge
  have indexEq : (S.gIdele • spanSmall).toAddSubgroup.relIndex
      (S.gIdele • spanLarge).toAddSubgroup = S.xRowsIndex j positions := by
    change (S.gIdele • spanSmall.toAddSubgroup).relIndex
      (S.gIdele • spanLarge.toAddSubgroup) = _
    exact AddSubgroup.relIndex_pointwise_smul S.gIdele spanSmall.toAddSubgroup
      spanLarge.toAddSubgroup
  rw [indexEq]
  dsimp only [scale, positions]
  refine S.of_size_bounds fun g τ b t _ _ N ν o _ _ ↦ ?_
  have D v : _ = _ * Φ v (leadingMinor (S.frameProducts γ) j) :=
    det_submatrix_realFrameGram_ratToInf ..
  let e : IndexBelow j ↪ Fin j := ⟨fun i ↦ ⟨i, i.property⟩, id fun _ ↦ by grind⟩
  have := (one_le_prod_norm_Φ · h.2.1) (.det fun _ _ ↦ isIntegral_frameProducts hk ..)
  simp (disch := intros; positivity) only [abs_norm_eq_prod_norm_sq, prod_pow, pow_mul', D,
    sqrt_sq, ← div_pow, ← ofReal_prod_of_nonneg, ← ofReal_mul,
    pow_add _ 𝔰.k, ← ofReal_natCast, ofReal_le_ofReal_iff, prod_mul_distrib]
  have C (x : ℝ) : x ^ j.val = x ^ (j - 𝔰.ϱ) * x ^ min 𝔰.ϱ j := by simp [← pow_add, min_comm 𝔰.ϱ]
  apply le_of_le_of_eq
    (by grw [show _ ^ 𝔰.n ≤ S.tailScale / ((∏ v, ‖Φ v _‖) / (S.N ^ numInfPlaces E) ^ (j - 𝔰.ϱ)) by
    simp only [mul_pow, val_castLE, Finset.prod_div_distrib, Finset.prod_const, card_univ,
      Fintype.card_fin, Complex.ofReal_div, Complex.ofReal_prod, Complex.ofReal_pow,
      Complex.ofReal_natCast, Complex.norm_mul, Complex.norm_div, norm_prod, norm_pow,
      Complex.norm_real, norm_eq_abs, RCLike.norm_natCast, prod_mul_distrib, div_pow]
    grw [t, ← one_le_abs_kappa, N_le, le_self_pow₀ this, ← N.nat_succ_le]
    on_goal 1 =>
      simp only [← pow_mul, ← pow_add, one_pow, prod_const_one, one_div,
        Nat.succ_eq_add_one, zero_add, Nat.cast_one, div_one, fieldLe]
      grw [j.is_le, pow_le_tailScale]
    repeat lia, C, show _ ^ (_ - _) ≤ (S.g / S.b ^ 6) ^ min 𝔰.ϱ j by
    grw [← le_g, t]; simp only [mul_pow, div_pow, fieldLe, ← pow_mul, ← pow_add]
    gcongr; grind [S.ϱ_le], two_le_pi, ← Nat.factorial_le bot_le])
  simp [R, C, Fintype.card_subtype, card_filter_val_lt, pow_right_comm _ _ 2, prod_pow_eq_pow_sum,
    e, ← sum_of_injective e e.inj' _ (𝔰.ϱ - ·) (by simp [Fin.forall_iff]; lia) fun _ ↦ rfl]
  field

seal Finset.univ Finset.sum Finset.prod in
/-- Under `Filling.IsAdmissible`, if γ has level j and h_c⁻¹γh_c' ∈ K, the sum of
`Filling.schurIntegral` over 𝐔⁰_c(g)γ𝐔⁰_c'(g) is at most
ν·#`Filling.BesselCoord`·τ²·(b⁴g)^(−min(ϱ,j)kf)·(i/√D)^(k+1), τ = `Filling.tailScale`, i the index
`Filling.xRowsIndex` of h_c⁻¹γh_c', D = `Filling.minorNorm` j γ, ν = `Filling.unipCovolume`,
f the number of infinite places. -/
lemma Filling.tsum_schurIntegral_le : ∑' δ : doubleCoset γ (S.classUnip₀ c) (S.classUnip₀ c'),
  S.schurIntegral c c' δ ≤ .ofReal (S.unipCovolume * (Fintype.card S.BesselCoord *
  S.tailScale ^ 2 *
  (S.b ^ 4 * S.g)⁻¹ ^ (min 𝔰.ϱ j * 𝔰.k * numInfPlaces E) * (S.xRowsIndex j (S.termPosition c c'
  γ) / √(S.minorNorm j γ)) ^ (𝔰.k + 1))) := S.of_size_bounds fun g τ b t _ _ N ν o _ _ ↦ by
  have D v : _ = _ * Φ v (leadingMinor (S.frameProducts γ) j) :=
    det_submatrix_realFrameGram_ratToInf ..
  let e : IndexBelow j ↪ Fin j := ⟨fun i ↦ ⟨i, i.property⟩, id fun _ ↦ by grind⟩
  let R v := diagonal fun i : IndexBelow j ↦ π * S.g / (S.b * S.basisScale v (.inl i))
  let s (x : _ → Matrix _ (IndexBelow j) ℂ) v :=
    unipotentOf (inclMatrix ℂ (·.val : IndexBelow j → _) * (x v * R v)ᴴ, 0)
  have := (by fun_prop : Continuous s).measurable
  simp (disch := fun_prop) only [schurIntegral, ← lintegral_tsum, ENNReal.tsum_mul_left,
    Fintype.card_pi, Nat.cast_prod, _root_.mul_inv_rev, mul_pow, inv_pow, minorNorm,
    div_pow, ge_iff_le]
  grw [lintegral_boxCutoff_le_of_average c volume this (by simp [s]) _ (fun u hu y ↦ by
    conv_lhs => rw [doubleCoset, ← smul_coe_set hu, smul_mul_assoc, smul_mul_assoc,
      ← Set.image_smul, tsum_image (S.schurWeight c' · _) (by simp)]
    simp [schurWeight, ratToInf_mem_besselU0 hu.2, doubleCoset]) (ball 0 1) (by
    repeat refine (Measure.pi_ball _ _ one_pos).ge.trans' (one_le_prod fun _ _ ↦ ?_)
    simpa using! one_le_two.trans two_le_pi) fun u hu y hy ↦ ?_]; rotate_right
  on_goal 1 =>
    set X := @ball _ (_) _ 1
  on_goal 1 =>
    choose G _ O T using terms_of_class_spec hk h
  on_goal 1 =>
    grw [lintegral_tsum (by clear_value s; fun_prop),
      tsum_le_of_colouring _
        ((relIndex_pointwise_smul S.gIdele ..).trans_gt
          (one_le_xRowsIndex_and_saturationIndex hk h).1).ne' T (∫⁻ x in X,
      S.schurWeight c' · (u * s x * y)) _ fun B (hB : ∀ ⦃_⦄, _) p₀ i r ↦ ?_]
  on_goal 1 =>
    choose! l _ M using fun p h ↦ (G _ (hB i)).exists_frameImage_toRows₂_eq_add
      (.subtype (·.val < ↑j)) (by simp) (G _ (hB h)) (by simp [*])
      (Submodule.mem_sup_left <| by
        simpa [*, frameGram_termPosition, Pi.sub_def] using! r p h _ i ·)
  on_goal 1 =>
    let L (l : type_of% (l p₀)) v := l.map (Φ v · * (S.b / π))
  on_goal 1 =>
    choose K _ iK hK using fun v ↦
      exists_kernel_frameVolume_le (hy v).2 e (R v) (by simp [R, o.ne'])
      ((D v).trans_ne (by simp [h.2]))
      (frameX₀Part ((u v)⁻¹ * S.ratToInf p₀ v) * inclMatrix ℂ (castLE j.is_le))
  on_goal 1 =>
    apply (mul_le_mul_right ((lintegral_pi_prod ..).trans_le (prod_mono iK)) _).trans'
  on_goal 1 =>
    have := IsOpen.measurableSet (s := X) isOpen_ball
  on_goal 1 =>
    grw [← volume_pi, ← lintegral_const_mul, ← tsum_congr fun p ↦
      (lintegral_sub_right_eq_self _ (L _)).trans (lintegral_indicator ‹_› _), ← lintegral_tsum]
  any_goals fun_prop
  on_goal 1 =>
    gcongr
  on_goal 1 =>
    set w := fun _ : B ↦ _
  on_goal 1 =>
    choose q W using (w.support.pairwise_eq_iff_exists_eq (l ·)).1 fun _ hp _ h _ ↦ sub_eq_zero.1
      (ext fun a _ ↦
      col_eq_zero_of_norm_lt_one (c := c)
        (by simp [Matrix.map_sub, IsIntMatrix.sub, *]) a fun v ↦ by
      simp only [Function.mem_support, ne_eq, Set.indicator_apply_eq_zero, not_imp, w] at h hp
      have e := X.sub_mem_sub h.1 hp.1
      simp only [sub_ball, neg_zero, _root_.zero_lt_one, _root_.thickening_ball, zero_vadd,
        _root_.sub_sub_sub_cancel_left, mem_ball, dist_zero_right, pos_add_self_iff, pi_norm_lt_iff,
        Pi.sub_apply, norm_lt_iff, Matrix.sub_apply, map_apply, ← sub_mul, Complex.norm_mul,
        Complex.norm_div, Complex.norm_real, norm_eq_abs, abs_pi,
        ← lt_div_iff₀ (by positivity : 0 < |S.b| / π), Subtype.forall, map_sub, gt_iff_lt, X, L]
        at e ⊢
      grw [e, pi_le_four] <;> simp [field, Nonempty.intro a]; nlinarith [S.k_le_b])
  on_goal 1 =>
    grw [tsum_classCutoff_box_le (V := (piMap fun v ↦
      ((Fintype.linearCombination ℂ _).restrictScalars ℝ).compLeft _).range)
      (fun _ ↦ Subtype.ext) (fun p hp ↦ ⟨O _ (hB p.property), by simp, by
      exact (by simpa [schurWeight, boxCutoff, W p hp] using hp :).2.1.1, ?_⟩) fun p a r b ↦
      ⟨_, funext₂ fun v _ ↦ (frameVector_sub_eq_sum (by simp [M, W _ a, W _ b]) ..).symm⟩,
      pow_le_tailScale (by grw [finrank_range_le]; simp; lia)]
  swap
  on_goal 1 =>
    grw [X.indicator_le_self .., schurWeight, boxCutoff, Set.indicator_le_self .., W p hp]
  on_goal 1 =>
    gcongr
  on_goal 1 =>
    cases mem_besselU0_iff_unipotentOf.1 (hu v)
  on_goal 1 =>
    grw [← hK v _ _ _ (((G p _).1.ratToInf v).besselU_mul (inv_mem (mul_mem (hu v)
      (unipotentOf_mem_besselU0 _ : s (a - L q) v ∈ _))).1)] <;>
      simp only [Pi.sub_apply, Matrix.sub_mul, conjTranspose_sub, conjTranspose_mul,
        Matrix.mul_sub, _root_.mul_inv_rev, mul_assoc, frameX₀Part_unipotentOf_inv_mul,
        conjTranspose_conjTranspose, Matrix.mul_assoc, inv_mem_iff, unipotentOf_mem_besselU0,
        Subgroup.mem_sup_left, realFrameGram_mul_invariant, Matrix.add_mul, ← ext_iff,
        Matrix.add_apply, Matrix.sub_apply, realFrameGram_ratToInf, Complex.ofReal_div,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, Subtype.coe_prop,
        implies_true, Pi.mul_apply, frameVolume_mul_left, Pi.inv_apply, div_pow, inv_inv,
        Std.le_refl, s, *]
  on_goal 1 =>
    simpa [↓mul_inclMatrix, ↓basisScale_besselFrame, L, W p hp, by
        simpa using congrFun₂ (M _ p.property),
      Matrix.mul_apply, mul_sum, R, *, add_left_comm (_ * _), add_mul, add_sub, e, ← castSucc_mk,
      sum_mul,
      inclMatrix, frameX₀Part, diagonal_apply, add_assoc, sub_eq_iff_eq_add'] using fun _ _ ↦
      sum_congr _ _ (by have := o.ne'; simp [*, field, ← Complex.ofReal_pow])
  exact schur_numeric_bound hk h


/-- Let γ have level j, lie over (c, s, c') and satisfy ∏_v|𝐠(γ)|_v ≤ N^f·`Filling.minorNorm` j γ.
Then the absolute amplitudes, for cut Bessel functions, over the double coset
𝐔⁰_c(g)γ𝐔⁰_c'(g) sum to at most ν·`Filling.classSize` j (𝐠*), 𝐠* = `Filling.classGauge` j c c' γ,
ν = `Filling.unipCovolume`. -/
lemma Filling.tsum_amplitudeAbs_class_le (k : S.termDiscNorm γ ≤ S.N ^ numInfPlaces E * S.minorNorm
  j γ) : ∑' δ : doubleCoset γ (S.classUnip₀ c) (S.classUnip₀ c'), S.amplitudeAbs (σ := .cut) c
    c' δ ≤
  .ofReal (S.unipCovolume * S.classSize j (S.classGauge j c c' γ)) := of_size_bounds (by
  intros; let : MeasurableSpace (S.G E) := ⊤; have := h.minorNorm_pos
  grw [classSize, classGauge, max_eq_right k, ← show S.N ^ numInfPlaces E * S.tailScale ^ 8 /
    (S.tailScale ^ 32) ^ min 𝔰.ϱ j * S.besselEnergy ≤ ite .. by
    grw [N_le, ← pow_mul, pow_le_tailScale (by lia), ← pow_succ']; split
    on_goal 1 => grw [← IsAdmissible.besselEnergy_le, div_le_self]
    any_goals gcongr
    repeat bound, ← ENNReal.pow_le_pow_left_iff, ← lintegral_count, sq_lintegral_le .of_discrete
    .of_discrete fun δ ↦ amplitudeAbs_sq_le, lintegral_count, lintegral_count,
    tsum_schurIntegral_le hk h, ← tsum_image _ (by simp),
    (tsum_schurIntegral_le (termsOver.inv hk) h.inv).trans'
      (tsum_mono_subtype _ (by simp [doubleCoset,
    mul_assoc, -Set.mul_singleton, -Set.singleton_mul])), show S.termPosition _ _ γ⁻¹ =
    (S.termPosition c c' γ)⁻¹ by simp [termPosition, mul_assoc], show S.minorNorm j γ⁻¹ =
    S.minorNorm j γ by
      have gram : S.frameProducts γ⁻¹ = (S.frameProducts γ)ᴴ := by
        simpa only [← Matrix.coe_units_inv, ← InvMemClass.coe_inv] using
          (Filling.frameGram_inv (T := S.ratMiddle E) (γ := γ))
      simp only [Filling.minorNorm, gram, leadingMinor, ← conjTranspose_submatrix,
        det_conjTranspose, map_star_complex, abs_norm_eq_prod_norm_sq, norm_star],
    ← ofReal_mul, ← ofReal_pow, mul_pow, mul_pow, sq_sqrt, ← sq_sqrt this.le, sqrt_sq, pow_mul
    _ 4 2, pow_mul _ 4 8, tailScale_pow_four, IsAdmissible.card_besselCoord_le] <;> try positivity
  congr! 1; push_cast [besselEnergy, columnDim, div_pow, inv_pow]; field)

end GRH
