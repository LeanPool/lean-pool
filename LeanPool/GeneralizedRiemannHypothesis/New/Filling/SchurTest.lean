/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.AmplitudeSums
public import LeanPool.GeneralizedRiemannHypothesis.New.RealPlace.VolumeKernel

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Incoherent and degenerate pairs are negligible (see New.Filling.CrudeEnergy).

This file: Energy of terms of the second moment; splitting; passage to cut Bessel functions. Size
function of a class of terms; open-cell mass fits under it. -/

@[expose] public section

namespace GRH

open Subgroup ComplexOrder ENNReal Finset MeasureTheory Real

namespace Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {V : Type _} {S : Filling E 𝔰}
  [NormedAddCommGroup V] (A : S.Classes → S.GRes → S.Classes → V) (Ω : Set _) (T : Set ↥(S.G E))
  (Ω' : Set _)

/-- The energy over Ω of a family A of vectors in a normed group: ν⁻² (ν = `Filling.unipCovolume`)
times the sum of ‖A(c, s,
c')‖² over classes c, c' and s ∈ Ω. -/
noncomputable def energy := ∑ c, ∑ c', ∑ s with s ∈ Ω, ‖A c s c'‖ ^ 2 / S.unipCovolume ^ 2

/-- The sum, over c, c', s ∈ Ω and links Λ ∈ R, of the squared norms of the blocks over (c,s,c')
of the elements of T with link Λ. -/
noncomputable def linkEnergy {σ : Side} (R : Set _) := ∑' (c) (c') (s : Ω') (Λ :
  R), ‖S.amplitudeSum (σ := σ) (T ∩ link ⁻¹' {Λ.val}) c s.val c'‖ₑ ^ 2

variable [StablyUnram E] [S.IsAdmissible] (U : Set ↥(S.G E)) {ε : ℝ}
  {A B : S.Classes → S.GRes → S.Classes → V} {Ω : Set _}

lemma amplitudeSum_split {σ : Side} : S.amplitudeSum (σ := σ) T = S.amplitudeSum (σ := σ) (T ∩
  Uᶜ) + S.amplitudeSum (σ := σ)
  (T ∩ U) := funext₃ fun _ _ _ ↦ (tsum_congr_set_coe _ (by grind)).trans
  ((summable_amplitude ..).tsum_union_of_disjoint (by grind) (summable_amplitude ..))

omit [StablyUnram E] [S.IsAdmissible] in
lemma energy_add_le (hε : 0 < ε) : energy (A + B) Ω ≤
  (1 + ε) * energy A Ω + (1 + ε⁻¹) * energy B Ω := by
  simp only [energy, Pi.add_apply, mul_sum, ← sum_add_distrib]
  gcongr; grw [norm_add_le, add_sq, two_mul_le_add_mul_sq hε]; grind

/-- Under `Filling.IsAdmissible`, for any set U of rational terms and any Ω, the family A_U − A♭_U,
the difference of the amplitude sums for the Bessel functions and for their cuts, has energy
over Ω at most b⁻³⁰d₁, d₁ = `Filling.besselEnergy`. -/
lemma energy_sub_cut_le : energy (S.amplitudeSum (σ := .full) U - S.amplitudeSum (σ := .cut) U) Ω ≤
  (S.b ^ 30)⁻¹ * S.besselEnergy := by
  unfold energy amplitudeSum
  simp_rw [Pi.sub_apply, ← Summable.tsum_sub (summable_amplitude ..) (summable_amplitude ..),
    ← Finset.sum_div, @sum_comm S.GRes, ← toReal_eNorm]
  obtain ⟨⟨r, k⟩⟩ := S.ϱ_le_k.dest, S.one_le_b, S.k_le_f, S.unipCovolume_pos
  grw [besselEnergy, columnDim, ← le_mul_of_one_le_right' NeZero.one_le, filter_subset,
    sum_sq_le_sq_sum_of_nonneg, ← Nat.card_pos.succ_le, (toReal_sum _).ge,
    toReal_le_of_le_ofReal _ ∘ (amplitudeAbs_lt_top_and_cut_le (side := .full) U ..).2.trans']
  any_goals simp only [sum_const, card_univ, nsmul_eq_mul, Order.succ_eq_add_one, zero_add,
    Nat.cast_one, one_mul, fieldLe, tsum_fintype, fieldLt, zero_mul, unipCovolume_pos,
    div_pos_iff_of_pos_left, Nat.ofNat_pos, le_of_lt, mem_univ, ne_eq, eNorm_ne_top,
    not_false_eq_true, imp_self, implies_true, toReal_eNorm, norm_nonneg]
  · grw [Fintype.card_eq_nat_card, Nat.card_pi, Nat.card_pi.le, card_GL_le _]
    simp only [card_resField_eq_levelPrime, Fintype.card_sum, Fintype.card_fin, Fintype.card_unique,
      prod_const, card_univ, S.card_chosenPlaces, Fin.prod_univ_two, Fin.isValue, ← mul_pow,
      Nat.cast_pow]
    grw [g_le_b_pow, ← one_le_two]
    simp only [← pow_mul, ← pow_add, ← k, mul_one]
    gcongr
    lia
  on_goal 1 =>
    simp only [amplitude, fun (side : Side) c s d γ ↦
      integrable_toReal_smul (by fun_prop) (by fun_prop)
        ((le_tsum (f := _) γ).trans_lt
          ((amplitudeAbs_lt_top_and_cut_le (side := side) U c s).1 d).2),
      ← integral_sub, ← smul_sub]
  grw [eNorm_tsum_le_tsum_eNorm, eNorm_integral_le_lintegral_eNorm, enorm_toReal_smul_le]

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰) (c : S.Classes)
  (γ : ↥(S.G E)) (c' : S.Classes) (γ' : ↥(S.G E))

/-- The number τ²·√(D/(M·g^(2min(ϱ,j)kf)·x^(k+1))), with M = `Filling.countWeight` 0, k = |κ|, f the
number of infinite places, and D = 𝐝 for j > ϱ, else τ^(13−32j)𝐝₁. -/
noncomputable def classSize (j : Fin (𝔰.ϱ + 2)) x := S.tailScale ^ 2 * √(ite (𝔰.ϱ < j) S.mainEnergy
  (S.tailScale ^ 13 / (S.tailScale ^ 32) ^ j.val * S.besselEnergy) /
  (S.countWeight 0 * S.g ^ (2 * min 𝔰.ϱ j * 𝔰.k * numInfPlaces E) * x ^ (𝔰.k + 1)))

/-- Let γ be near with x = ∏_v|𝐠_v(γ)| ≥ 1, and let a be the top-level class size
`Filling.classSize` at x. Then b^(−k³f) ≤ a, and the product over infinite places of the open-cell
masses `cellMass` at γ is at most (νa/2)². -/
lemma IsNear.le_classSize_and_cellMass_le {S : Filling E 𝔰} {γ} [ok : S.IsAdmissible] (n :
  S.IsNear γ) (N : 1 ≤ S.termDiscNorm γ) : (S.b ^ (𝔰.k ^ 3 * numInfPlaces E))⁻¹ ≤ S.classSize ⊤
  (S.termDiscNorm γ) ∧ ∏ v, cellMass (S.ratToInf γ v) (S.besselSys v).deg S.boxSize (Fintype.card
  (S.besselSys v).I) ≤ (S.unipCovolume * S.classSize ⊤ (S.termDiscNorm γ) / 2) ^ 2 := by
  apply S.of_size_bounds; intros
  obtain ⟨⟨_, e⟩, b, m, Q, q, h, t, K⟩ := S.ϱ_le.dest, S.one_le_b, ok.packetConst_mul_mass_le,
    S.N_le, S.size_le, S.pow_le_k, ‹2 ≤ S.tailScale›,
    univ.one_le_prod₀ fun v _ ↦ S.one_le_abs_kappa v, Nonempty.intro 𝔰.k₀,
    S.besselDegree_pos, mass_pos E 𝔰.r, rootDiscr_pos E, 𝔰.openCellConst_pos
  rw [classSize, termDiscNorm, frameScaleProd, ite_eq_left, min_eq_left] at *
  on_goal 1 => constructor
  on_goal 1 =>
    grw [countWeight, ← ok.besselEnergy_le, besselEnergy, columnDim, g_le_b_pow, ← S.N_prime.one_le,
      ← t, ← one_le_two, one_pow, ← t, ← one_le_two,
      fun v ↦ ((n.norm_map_leadingMinor_le ⊤ v).trans'
      (by
        simp only [↓← Complex.real_le_real, ↓← map_termDisc_eq_norm, frameDisc, map_sub,
          map_mul, map_star_complex, RCLike.star_def, RCLike.mul_conj, Complex.coe_algebraMap,
          map_pow, map_natCast, Complex.ofReal_pow, tsub_le_iff_right]
        bound) : ‖Φ v (S.termDisc γ)‖ ≤
      _), one_mul, ← @NeZero.one_le (Fintype.card S.BesselCoord), ← le_sqrt_of_sq_le]
  on_goal 1 =>
    simp only [inv_pow, ← pow_mul, one_pow, Nat.card_eq_fintype_card, mul_one, one_mul,
      Nat.cast_one, div_one, pow_zero, prod_const, card_univ, fieldLe, ← pow_add]
  on_goal 1 =>
    gcongr; exact h.dest.choose_spec ▸ by lia
  on_goal 1 =>
    simp_rw [cellMass, mainEnergy, besselDegree, gramDiscReal_realFrameGram_ratToInf, frameScaleSq,
      ← pow_abs_two_mul (kappa ..), add_comm 𝔰.k, pow_add] at *
  on_goal 1 =>
    grw [packetConst, unipOrder, siegelConst, ← two_le_pi, tsub_le_self, Nat.factorial_le_pow, ← b,
      ← S.N_prime.one_le, abs_kappa_le, tsub_le_self, tsub_le_self] at m
    on_goal 1 => set g := S.g
  on_goal 1 =>
    simp (disch := positivity) only [volÔ_eq, abs_discr_eq_rootDiscr_pow,
      prod_pow_eq_pow_sum _ _ |_|,
      boxSize, columnDim, tailScale, Finset.prod_div_distrib, prod_const, prod_mul_distrib,
      card_univ, prod_pow, Fintype.card_pi, Fintype.card_fin, ← Real.log_le_log_iff, log_mul,
      log_div,
      Real.log_pow, Real.log_inv, Real.log_rpow, log_sqrt, Real.log_one, push_cast] at *; rify at *
  on_goal 1 =>
    linear_combination (norm := rw [← neg_nonneg, ← e]) m + 3 * t + ↑(numInfPlaces E) *
      (((𝔰.k + 𝔰.ϱ + 0.5) * q + Real.log S.b * h) / 1000 + 𝔰.ϱ ^ 7 * Q)
  on_goal 1 =>
    clear * - b N K; ring_nf; positivity
  repeat simp [one_le_pow₀, b]

/-- For a class c, the function equal to the cutoff β_c on the set `Filling.boxedPoints` and zero
outside it. -/
noncomputable def boxCutoff := S.boxedPoints.indicator (S.classCutoff c)

/-- The weight β⁰_c(γ⁻¹y)·∏_v (Δ(y_v)/Δ((γ⁻¹y)_v))^(k+ϱ+1) of Schur's test, with β⁰ the boxed
cutoff `Filling.boxCutoff`, Δ = `frameVolume` and k = |κ|. -/
noncomputable def schurWeight y := S.boxCutoff c ((S.ratToInf γ)⁻¹ * y) * ∏ v, .ofReal
    ((frameVolume (y v) / frameVolume (((S.ratToInf γ)⁻¹ * y) v)) ^ (𝔰.k + 𝔰.n))


/-- The integral over y of β⁰_c(y)·∏_v‖W_v(y_v)‖² times the weight `Filling.schurWeight` at (y,
γ⁻¹y), with β⁰ the truncated cutoff `Filling.boxCutoff`; used in Schur's test. -/
noncomputable def schurIntegral := ∫⁻ y,
  S.boxCutoff c y * (∏ v, ‖(S.besselSys v).W .cut (y v)‖ₑ ^ 2) * S.schurWeight c' γ' y

variable [StablyUnram E] {S : Filling E 𝔰} {c c' : S.Classes} {γ : ↥(S.G E)} {X : Type _}
  [MeasurableSpace X]

omit [StablyUnram E] in
lemma inCut_of_besselKernel_ne_zero {y} (h : S.besselKernel (σ := .cut) γ y ≠ 0) v : InCut (y v)
  S.b ∧
  InCut (((S.ratToInf γ)⁻¹ * y) v)
  S.b := by
  have hnorm : ‖S.besselKernel (σ := .cut) γ y‖ₑ ≠ 0 := eNorm_ne_zero.2 h
  rw [enorm_besselKernel] at hnorm
  obtain ⟨left, right⟩ := mul_ne_zero_iff.1 hnorm
  exact ⟨(S.besselSys v).tail.inCut_of_ne_zero (y v)
      (eNorm_ne_zero.1 (Finset.prod_ne_zero_iff.1 left v (mem_univ _))),
    (S.besselSys v).tail.inCut_of_ne_zero (((S.ratToInf γ)⁻¹ * y) v)
      (eNorm_ne_zero.1 (Finset.prod_ne_zero_iff.1 right v (mem_univ _)))⟩

@[fun_prop] lemma measurable_boxCutoff [S.IsAdmissible] :
  Measurable (S.boxCutoff c) := by delta boxCutoff boxedPoints frameBox; measurability

@[fun_prop] lemma measurable_schurWeight [S.IsAdmissible] :
  Measurable (S.schurWeight c γ) := by fun_prop [schurWeight]

lemma amplitudeAbs_sq_le [S.IsAdmissible] : S.amplitudeAbs (σ := .cut) c c' γ ^ 2 ≤
  S.schurIntegral c c' γ * S.schurIntegral c' c γ⁻¹ := by
  rw [mul_comm, schurIntegral, ← lintegral_mul_left_eq_self _ (S.ratToInf γ⁻¹)]
  apply sq_lintegral_le <;> try fun_prop
  by_contra! ⟨_, n⟩; cases by simpa using n.ne_zero
  simp_all [boxCutoff, classCutoff, boxedPoints, ↓inCut_of_besselKernel_ne_zero ‹_›,
    (isBoxPartition_epsilon c).2, ↓(isBoxPartition_epsilon c').2, enorm_besselKernel, schurWeight,
    sq]; ac_nf at n
  simp [← mul_assoc, ← prod_mul_distrib, ← ofReal_mul, ← mul_pow, field,
    frameVolume_pos, le_of_lt, ne_of_gt] at n

/-- Averaging: let s map (X, m) measurably to 𝐔⁰_∞, B ⊆ X with m(B) ≥ 1, F ≥ 0 be measurable and
left 𝐔⁰_c(g)-invariant, ∫_B F(u·s(x)·y)dm ≤ C for u ∈ 𝐔⁰_∞, y ∈ `Filling.boxedPoints`. Then
∫β⁰_c∏_v‖W_v‖²F ≤ C·ν·#`Filling.BesselCoord`, for W_v cut, β⁰ = `Filling.boxCutoff`. -/
lemma lintegral_boxCutoff_le_of_average [S.IsAdmissible] c (m : Measure X) [SFinite m] {s : X → _ →
  _} (ms : Measurable s) (hs : ∀ x v, s x v ∈ besselU0) {F} (mF : Measurable F) (hF :
  ∀ u ∈ S.classUnip₀ c, ∀ y, F (S.ratToInf u * y) = F y) B (hm : 1 ≤ m
  B) {C} (h : ∀ u, (∀ v, u v ∈ besselU0) → ∀ y ∈ S.boxedPoints, ∫⁻ x in B, F (u * s x * y) ∂m ≤
  C) : ∫⁻ y, S.boxCutoff c y * (∏ v, ‖(S.besselSys v).W .cut (y v)‖ₑ ^ 2) * F y ≤
  C * (.ofReal S.unipCovolume * Fintype.card S.BesselCoord) := by
  cases (S.exists_cutoff_classUnip _).choose_spec
  grw [Fintype.card_pi, Nat.cast_prod, ← (S.besselSys _).tail.lintegral_sq_cut_le,
    ← lintegral_classCutoff_mul_prod _ _ c]
  on_goal 1 =>
    simp (disch := fun_prop) only [
      ← (measurePreserving_pi_orbitMeasure 𝔰.besselHaar₀).lintegral_comp,
      Pi.mul_apply, lintegral_prod, ↓← lintegral_const_mul]
  on_goal 1 =>
    gcongr 1
    on_goal 1 => by_cases x ∈ S.boxedPoints
  all_goals simp +contextual only [boxCutoff, classCutoff, SetLike.coe_mem, implies_true,
    mul_mem_boxedPoints_iff, Set.indicator_of_mem, Set.indicator_of_notMem, Pi.mul_apply,
    mem_sup_left, (isBoxPartition_epsilon c).2, Subgroup.mem_inf.1 (_ : besselU0).property,
    ((S.besselSys _).tail.isBesselFunction _).map_U, ← ofReal_norm, norm_smul, norm_wave,
    one_mul, mul_right_comm _ _ (F _), ← mul_assoc, not_false_eq_true, zero_mul,
    lintegral_const, zero_le, FixesLeft, *]
  on_goal 1 =>
    set p := Exists.choose _
  on_goal 1 =>
    have e t := ((Equiv.inv _).tsum_eq _).trans
      congr(∑' k : (S.classUnip₀ c).subgroupOf (S.classUnip c),
        $(lintegral_mul_left_eq_self (μ := .pi fun _ ↦ 𝔰.besselHaar₀)
          (fun u ↦ (p * F) (((u * t) · |>.val) * x) * p (S.ratToInf k * (u · |>.val) * x))
          (⟨_, ratToInf_mem_besselU0 k⁻¹.property.2 ·⟩)))
  on_goal 1 =>
    simp (disch := first | fun_prop | simp [← mem_subgroupOf]) only [Equiv.inv_apply,
      inv_inv, subtype_apply, Pi.mul_apply, mul_assoc, Subgroup.coe_mul,
      ← Pi.mul_def (S.ratToInf _),
      InvMemClass.coe_inv, map_inv, inv_mul_cancel_left, ← lintegral_tsum, ENNReal.tsum_mul_right,
      one_mul, Pi.inv_apply, ENNReal.tsum_mul_left, mul_one, ↓lintegral_mul_const, ofReal_norm,
      ge_iff_le, *] at e ⊢
  on_goal 1 =>
    grw [← mul_one (lintegral ..), hm, ← setLIntegral_const, funext fun x ↦
      (lintegral_mul_right_eq_self _ (⟨_, hs x ·⟩)).symm.trans (e _).symm, lintegral_lintegral_swap]
  on_goal 1 =>
    gcongr
    on_goal 1 =>
      rw [lintegral_mul_const]
      on_goal 1 => bound
  repeat fun_prop

end Filling

end GRH
