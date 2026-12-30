/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.UnipotentCovolume

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Second moment of the Poincaré series with constant one (see New.Filling.Moments).

Part of: Incoherent and degenerate pairs are negligible (see New.Filling.CrudeEnergy).

This file: Blocks of the unfolded moment: convergence, cut, weight change, moves, identity term. -/

@[expose] public section

namespace GRH

open NumberField MeasureTheory Measure Complex ENNReal  Finset Fintype

namespace Filling

variable {E} [Field E] [CMType E] {𝔰} {S :
  Filling E 𝔰}

lemma isStable_besselS : S.IsStable (S.ratMiddle E).besselS := by
  simp +contextual [IsStable, mul_mem_cancel_right, mul_mem_cancel_left]

attribute [local simp] mul_assoc SMul.smul
variable {A : Subgroup 𝔰.G₁} (ν : Measure A) [h : IsUnimodularHaar ν]

instance : SigmaFinite (orbitMeasure ν (@volume 𝔰.G₁ _)) :=
  .withDensity_of_ne_top ((Classical.epsilon_spec h.out).ae_lt_top.mono (by order))

lemma measurePreserving_pi_orbitMeasure {P} [Fintype P] :
  MeasurePreserving (fun p ↦ (p.2 · |>.val) * p.1) (.prod (.pi fun _
  ↦ orbitMeasure ν volume) (.pi fun _ ↦ ν)) (@volume (P → 𝔰.G₁) _) := (measurePreserving_pi _ _
  fun _ ↦ measurePreserving_orbitMeasure).comp (measurePreserving_arrowProdEquivProdArrow ..).symm

lemma tsum_integral_apply {X J I} [MeasurableSpace X] {μ : Measure X} [Countable J] [Fintype I]
    {g : J → X → EuclideanSpace ℂ I} (m : ∀ j, Measurable (g j)) (h : ∑' j, ∫⁻ x, ‖g j x‖ₑ ∂μ < ∞)
    i : (∑' j, ∫ x, g j x ∂μ) i = ∫ x, ∑' j, g j x i ∂μ := .trans ((funext fun j ↦
  eval_integral_piLp (.eval_piLp
    ⟨by fun_prop, (le_tsum (fun j ↦ ∫⁻ x, ‖g j x‖ₑ ∂μ) j).trans_lt h⟩) i) ▸
  (EuclideanSpace.proj i).map_tsum (.of_eNorm (ne_of_lt (by grw [eNorm_integral_le_lintegral_eNorm,
  h])))) (integral_tsum (by fun_prop) (ne_of_lt (by grw [PiLp.eNorm_apply_le, h]))).symm

variable {side : Side}

noncomputable instance : Fintype S.GRes := .ofFinite _

lemma besselFn_mul_of_mem_classUnip {c} (u : S.classUnip c) y : S.besselFn (σ := side)
  (S.ratToInf u * y) =
  S.besselFn (σ := side) y := have := u.property
  by simp_all [classUnip, besselFn_ratToInf_mul,
    unipotentChar_eq_of_mem_principalLevel (one_mem _) _ c.out]

lemma besselKernel_besselU_mul {u u'} (a : u ∈ besselU) (a' : u' ∈ besselU) γ y :
  S.besselKernel (σ := side) (u * γ * u'⁻¹) (S.ratToInf u * y) =
  ((S.unipotentChar (S.ratToFin u))⁻¹ * S.unipotentChar (S.ratToFin u')) • S.besselKernel (σ :=
    side) γ y := by
  ext; simp [besselKernel, *, besselFn_ratToInf_mul, unipotentChar, ← inv_eq_conj, field]

variable [StablyUnram E] [S.IsAdmissible] (T c s c')

lemma lintegral_classCutoff_mul_prod {w : _ → _} (hm : ∀ v, Measurable (w v)) (hU : ∀ v,
  besselU.FixesLeft (w v)) c : ∫⁻ y, S.classCutoff c y * ∏ v, w v (y v) =
  .ofReal S.unipCovolume * ∏ v, ∫⁻ y, w v y ∂besselQuotMeasure := by simp (disch := measurability)
  [← (measurePreserving_pi_orbitMeasure 𝔰.besselHaar).lintegral_comp, lintegral_prod, Pi.mul_def,
  hU, lintegral_mul_const, lintegral_classCutoff_eq_unipCovolume, lintegral_pi_prod]

private lemma cutoff_exponent_le (𝔰 : Shape) {r f : ℕ}
    (hk : 1000 * (2 * 𝔰.ϱ + 2) ^ 9 + r = 𝔰.k) (hf : 𝔰.k ≤ f) :
    let k := 1000 * (2 * 𝔰.ϱ + 2) ^ 9 + r
    let rank := 𝔰.ϱ + (k + 1 + 𝔰.ϱ)
    2 + 6 * (𝔰.n ^ 2 * (f * ((𝔰.ϱ + 1) * (2 * rank)))) + 2 * (rank ^ 3 * f) +
      2 * (k * f) + k ^ 3 * f ≤ 3 * (rank ^ 3 * f) := by
  dsimp only
  lia

private lemma cutoff_majorant_le {b ν : ℝ} (hb : 2 ≤ b) (hν : 0 ≤ ν)
    (m n f w l bound count : ℕ) (hc : (count : ℝ) ≤ b ^ bound)
    (he : 2 + m + n * f + bound + w ≤ l) :
    (ENNReal.ofReal (b ^ l))⁻¹ *
      (2 * (ENNReal.ofReal (b ^ m) * ENNReal.ofReal ν *
        (ENNReal.ofReal (b ^ n) ^ f * count))) ≤ ENNReal.ofReal (ν * (b ^ w)⁻¹ / 2) := by
  have bpos : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have bOne : 1 ≤ b := le_trans (by norm_num) hb
  have four : (4 : ℝ) ≤ b ^ 2 := by
    calc
      (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hb 2
  have boundPower : 4 * b ^ m * (b ^ n) ^ f * count * b ^ w ≤ b ^ l := by
    calc
      _ ≤ b ^ 2 * b ^ m * (b ^ n) ^ f * b ^ bound * b ^ w := by gcongr
      _ = b ^ (2 + m + n * f + bound + w) := by rw [← pow_mul]; simp only [pow_add]
      _ ≤ _ := pow_le_pow_right₀ bOne he
  apply (le_ofReal_iff_toReal_le (by finiteness) (by positivity)).2
  simp only [toReal_mul, toReal_inv, toReal_ofReal (pow_nonneg bpos.le _), toReal_natCast,
    toReal_ofNat, toReal_ofReal hν, toReal_pow]
  have product := mul_le_mul_of_nonneg_left boundPower hν
  field_simp [ne_of_gt bpos]
  convert product using 1 <;> ring

/-- Under `Filling.IsAdmissible`, for the full or cut W and γ over the terms of T over (c, s, c'):
∑β_c'(γ⁻¹y)∏_v‖W_v((γ⁻¹y)_v)‖ is bounded in y, and amplitudes converge absolutely. For fixed
c, s, ∑_{c',γ}∫β_c(y)β_c'(γ⁻¹y)‖kernel − cut kernel‖dy ≤ νb^(−k³f)/2. Here β_c =
`Filling.classCutoff` c and ν = `Filling.unipCovolume`. -/
lemma amplitudeAbs_lt_top_and_cut_le : let X d := T ∩ S.termsOver c s d; (∀ c',
    (∃ M : NNReal, ∀ y, ∑' γ : X c', S.classCutoff c'
    ((S.ratToInf γ)⁻¹ * y) * ∏ v, ‖(S.besselSys v).W side (((S.ratToInf γ)⁻¹ * y) v)‖ₑ ≤ M) ∧ ∑' γ :
    X c', S.amplitudeAbs (σ := side) c c' γ < ∞) ∧ ∑' (d) (γ : X d), ∫⁻ y, S.classCutoff c y *
      S.classCutoff d
    ((S.ratToInf γ)⁻¹ * y) * ‖S.besselKernel (σ := side) γ y - S.besselKernel (σ := .cut) γ y‖ₑ ≤
    .ofReal (S.unipCovolume * (S.b ^ (𝔰.k ^ 3 * numInfPlaces E))⁻¹ / 2) := S.of_size_bounds <| by
  intros; rename_i X; obtain ⟨⟨r, k⟩, f⟩ := S.pow_le_k.dest, S.k_le_f
  choose A m hm hU hW hA _ l using (S.besselSys · |>.tail.exists_majorant)
  let Q (z : InfinitePlace E → 𝔰.G₁) := Set.univ.pi fun v ↦ {g | InCut (z v * g) S.b}
  have R {z} : MeasurableSet (Q z) := .univ_pi (by measurability)
  choose! u a b using fun {d z g} (h : (Q z).indicator (fun _ ↦ S.classCutoff d z * 1) g ≠ 0) ↦
    exists_classUnip_mul_mem_boxedPoints d (Set.mem_of_indicator_ne_zero h · ⟨⟩)
  have n y := lintegral_mono (μ := .pi m) fun g ↦ tsum_classCutoff_box_le (V := ⊤) (y' :=
    y) Sigma.subtype_ext (fun (p : Σ d, X d) h ↦
    ⟨termsOver.mul p.2.property.2 (termsOver.inv (a h).2), by simp [a h], by
      simpa using! b h, Set.indicator_le_self _ _ g⟩) (by simp)
  simp (disch := fun_prop (disch := tauto)) only [Q, pi_pi, mul_one, lintegral_const,
    lintegral_indicator_const R, lintegral_tsum, tsum_sigma'] at n
  have o {n} := one_le_ofReal.2 (one_le_pow₀ (n := n) ‹_›)
  grw [← hA] at n
  have e (τ : Side) (y : InfinitePlace E → 𝔰.G₁) :
      ENNReal.ofReal (S.b ^ (3 * 𝔰.r ^ 3 * numInfPlaces E)) ^
        #{v | (S.besselSys v).W .full (y v) ≠ (S.besselSys v).W .cut (y v)} *
          ∏ v, ‖(S.besselSys v).W τ (y v)‖ₑ ≤ ∏ v, A v (y v) := by
    simpa [↓prod_mul_distrib, prod_ite] using (Fintype.prod_mono fun v ↦ hW v τ (y v))
  have h1 := lintegral_mono (μ := volume) fun y ↦
    mul_le_mul_right (n y) (S.classCutoff c y * ∏ v, A v (y v))
  simp (disch := fun_prop) only [← ENNReal.tsum_mul_left, lintegral_tsum, lintegral_mul_const,
    mul_mul_mul_comm _ _ (classCutoff ..), lintegral_classCutoff_mul_prod _ hU, pi_univ] at h1
  grw [mul_comm, mul_mul_mul_comm, ← prod_mul_distrib, l, prod_mul_distrib, prod_const,
    ← Nat.cast_prod, ← Fintype.card_pi] at h1
  let penalty : ℝ≥0∞ := ENNReal.ofReal (S.b ^ (3 * 𝔰.r ^ 3 * numInfPlaces E))
  let differences (y : InfinitePlace E → 𝔰.G₁) :=
    #{v | (S.besselSys v).W .full (y v) ≠ (S.besselSys v).W .cut (y v)}
  have agrees (y : InfinitePlace E → 𝔰.G₁) (zero : differences y = 0) (v : InfinitePlace E) :
      (S.besselSys v).W .full (y v) = (S.besselSys v).W .cut (y v) := by
    by_contra different
    have positive : 0 < differences y := Finset.card_pos.2 ⟨v, by simpa using different⟩
    exact positive.ne' zero
  have p (γ : S.G E) (y : InfinitePlace E → 𝔰.G₁) :
      let z := (S.ratToInf γ)⁻¹ * y
      let majorant := (∏ v, A v (y v)) * ∏ v, A v (z v)
      ‖S.besselKernel (σ := side) γ y - S.besselKernel (σ := .cut) γ y‖ₑ ≤
        penalty⁻¹ * (majorant + majorant) := by
    intro z majorant
    have one : 1 ≤ penalty := o
    by_cases equal : differences y + differences z = 0
    · have left : differences y = 0 := (Nat.add_eq_zero_iff.1 equal).1
      have right : differences z = 0 := (Nat.add_eq_zero_iff.1 equal).2
      have shifted (v : InfinitePlace E) :
          (S.besselSys v).W .full ((S.ratToInf γ v)⁻¹ * y v) =
            (S.besselSys v).W .cut ((S.ratToInf γ v)⁻¹ * y v) := agrees z right v
      have kernels : S.besselKernel (σ := side) γ y = S.besselKernel (σ := .cut) γ y := by
        cases side <;> ext <;> simp [besselKernel, besselFn, agrees y left, shifted]
      rw [kernels, sub_self, eNorm_zero]
      exact zero_le
    · have power : penalty ≤ penalty ^ (differences y + differences z) := le_self_pow one equal
      have apply (τ : Side) : penalty * ‖S.besselKernel (σ := τ) γ y‖ₑ ≤ majorant := by
        rw [enorm_besselKernel]
        refine (mul_le_mul' power le_rfl).trans ?_
        rw [pow_add, ← mul_mul_mul_comm]
        exact mul_le_mul' (e τ y) (e τ z)
      apply (mul_le_iff_le_inv (one_pos.trans_le one).ne' ofReal_ne_top).1
      calc
        _ ≤ penalty * (‖S.besselKernel (σ := side) γ y‖ₑ +
            ‖S.besselKernel (σ := .cut) γ y‖ₑ) := mul_le_mul' le_rfl (eNorm_sub_le ..)
        _ = _ := mul_add _ _ _
        _ ≤ _ := add_le_add (apply side) (apply .cut)
  have majorizes (t : Side) (y : InfinitePlace E → 𝔰.G₁) :
      (∏ v, ‖(S.besselSys v).W t (y v)‖ₑ) ≤ ∏ v, A v (y v) :=
    (le_mul_of_one_le_left' (one_le_pow₀ o)).trans (e t y)
  refine ⟨fun d ↦ ⟨?_, ?_⟩, ?_⟩
  · let V := (⊤ : Submodule ℝ (InfinitePlace E → Fin (𝔰.ϱ + 1) →
      EuclideanSpace ℂ 𝔰.BesselIndex))
    let bound := ENNReal.ofReal (S.b ^ (6 * 𝔰.n ^ 2 * Module.finrank ℝ V)) *
      (Measure.pi m) Set.univ
    have finite : bound ≠ ∞ := by dsimp only [bound]; finiteness
    refine ⟨bound.toNNReal, fun y ↦ ?_⟩
    rw [coe_toNNReal finite]
    calc
      _ ≤ ∑' γ : X d, S.classCutoff d ((S.ratToInf γ)⁻¹ * y) *
          ∏ v, A v (((S.ratToInf γ)⁻¹ * y) v) := by
        refine tsum_le_tsum fun γ ↦ ?_
        exact mul_le_mul' le_rfl (majorizes side _)
      _ ≤ _ := (le_tsum _ d).trans (n y)
  · calc
      _ ≤ ∑' γ : X d, ∫⁻ y, S.classCutoff c y * S.classCutoff d ((S.ratToInf γ)⁻¹ * y) *
          ((∏ v, A v (y v)) * ∏ v, A v (((S.ratToInf γ)⁻¹ * y) v)) := by
        refine tsum_le_tsum fun γ ↦ lintegral_mono fun y ↦ ?_
        rw [enorm_besselKernel]
        exact mul_le_mul' le_rfl (mul_le_mul' (majorizes side _) (majorizes side _))
      _ < ∞ := (le_tsum _ d).trans_lt (h1.trans_lt (by finiteness))
  · dsimp only at p
    grw [p]
    simp (disch := finiteness) only [mul_left_comm _ (_⁻¹ * _), ← two_mul,
      ← mul_assoc _⁻¹, lintegral_const_mul', ENNReal.tsum_mul_left]
    grw [h1]
    have dimension :
        Module.finrank ℝ (↥(⊤ : Submodule ℝ
          (InfinitePlace E → Fin (𝔰.ϱ + 1) → EuclideanSpace ℂ 𝔰.BesselIndex))) =
          numInfPlaces E * ((𝔰.ϱ + 1) * (2 * 𝔰.r)) := by
      simp [finrank_real_of_complex, Shape.r]
    let m := 6 * 𝔰.n ^ 2 * (numInfPlaces E * ((𝔰.ϱ + 1) * (2 * 𝔰.r)))
    have exponent : 2 + m + (2 * 𝔰.r ^ 3) * numInfPlaces E +
        2 * 𝔰.k * numInfPlaces E + 𝔰.k ^ 3 * numInfPlaces E ≤
        3 * 𝔰.r ^ 3 * numInfPlaces E := by
      simpa [m, ← k, Shape.r, Nat.mul_assoc] using (cutoff_exponent_le 𝔰 k f)
    simpa only [penalty, m, dimension, card_univ, Nat.mul_assoc, mul_assoc] using cutoff_majorant_le
      ‹2 ≤ S.b› S.unipCovolume_pos.le m (2 * 𝔰.r ^ 3) (numInfPlaces E)
      (𝔰.k ^ 3 * numInfPlaces E) (3 * 𝔰.r ^ 3 * numInfPlaces E)
      (2 * 𝔰.k * numInfPlaces E) (Fintype.card S.BesselCoord)
      IsAdmissible.card_besselCoord_le exponent

/-- Under the standing hypotheses, for any set T of rational elements, the amplitudes of the
terms of T over (c, s, c') form a summable family. -/
lemma summable_amplitude : Summable fun γ : ↥(T ∩ S.termsOver c s c') ↦ S.amplitude (σ := side)
  c c' γ :=
  .of_eNorm (ne_of_lt (by
    grw [enorm_amplitude_le, ((amplitudeAbs_lt_top_and_cut_le (side := side) ..).1 _).2]))

variable {T} (hT : S.IsStable T)
include hT

/-- Change of weight: for stable T and measurable φ(γ,y) ≥ 0 of sum 1 on 𝐔_c(g)×𝐔_c'(g)-orbits,
the integrals ∫φ(γ,y)W(y)⊗W(γ⁻¹y)^*dy over terms of T over (c,s,c') converge and sum to
A_T(c,s,c'), and ∑_γ∫φ‖full kernel − cut kernel‖ ≤ νb^(−k³f)/2. -/
lemma hasSum_amplitudeSum_change_of_weight c s c' (φ : _ → _ → _) (h : ∀ γ ∈ T ∩ S.termsOver c s c',
  ∀ y, ∑' u : S.classUnip c × S.classUnip c',
  φ (u.1 * γ * u.2⁻¹) (S.ratToInf u.1 * y) = 1) (hm : ∀ γ, Measurable (φ γ) := by measurability) :
  let X := T ∩ S.termsOver c s c'; HasSum (fun γ : X ↦ ∫ y, (φ γ y).toReal • S.besselKernel (σ
    := side) γ y)
    (S.amplitudeSum (σ := side) T c s c') ∧ (∀ γ : X, Integrable fun y ↦ (φ γ y).toReal •
      S.besselKernel (σ := side) γ
    y) ∧ ∑' γ : X, ∫⁻ y, φ γ y * ‖S.besselKernel (σ := side) γ y - S.besselKernel (σ := .cut) γ
      y‖ₑ ≤
    .ofReal (S.unipCovolume * (S.b ^ (𝔰.k ^ 3 * numInfPlaces E))⁻¹ / 2) := by
  intro X; let Δ := S.classUnip c × S.classUnip c'; let : MeasurableSpace (S.G E) := ⊤
  let : MulAction Δ X := by
    refine { smul := ?_, one_smul := ?_, mul_smul := ?_ }
    · intro u γ
      refine ⟨_, (hT _ u.1⁻¹.property.1 _ u.2⁻¹.property.1 _).2 γ.property.1, ?_⟩
      simpa using termsOver.mul (termsOver.mul u.1.property.2 γ.property.2) u.2⁻¹.property.2
    · simp [HSMul.hSMul, Δ]
    · simp [HSMul.hSMul, Δ]
  let Y := InfinitePlace E → 𝔰.G₁
  let : MulAction Δ Y := .compHom _ ((S.ratToInf.domRestrict _).comp (.fst ..)); let := this.toSMul
  let K (choice : Side) := fun ((γ : X), y) ↦ S.besselKernel (σ := choice) γ y
  let ρ := (@count X _).prod (@volume Y _)
  have p (u : Δ) : MeasurePreserving (u • ·) ρ ρ :=
    (measurePreserving_count (MulAction.toPerm u)).prod (measurePreserving_mul_left ..)
  have := MeasurableSMul₂.mk (measurable_from_prod_countable_right (p · |>.measurable))
  have := (((smulInvariantMeasure_tfae Δ ρ).out 7 1).1 p :)
  have k (choice : Side) (u : Δ) p : K choice (u • p) = K choice p := by
    simp +zetaDelta [besselKernel, HSMul.hSMul, besselFn_mul_of_mem_classUnip]
  have mK (choice : Side) : Measurable (K choice) := by fun_prop [besselKernel]
  have b : IsCutoff (@count Δ _) fun ((γ : X), y) ↦
    S.classCutoff c y * S.classCutoff c' ((S.ratToInf γ)⁻¹ * y) :=
    ⟨by fun_prop, by simp +zetaDelta [HSMul.hSMul, tsum_classCutoff_eq_one]⟩
  have q {β} (h : IsCutoff _ β) : _ ∧ _ ∧ _ :=
    have w {F} hF (hi := by simp [k]) := lintegral_withDensity_eq_lintegral_mul ρ h.1 hF ▸
      ((identDistrib_orbitMeasure h hF hi).symm.trans (identDistrib_orbitMeasure b hF
      hi)).lintegral_eq.trans_le ((lintegral_withDensity_le_lintegral_mul _ b.1 F).trans
      ((lintegral_prod_le _).trans_eq (lintegral_count _)))
    have i := integrable_toReal_smul h.1 (by fun_prop)
      ((w (mK side).eNorm).trans_lt ((amplitudeAbs_lt_top_and_cut_le (side := side) ..).1 _).2)
    ⟨by simpa using
      ((h.integral_orbitMeasure (k side) (mK side)).trans (integral_prod _ i) ▸
        hasSum_integral_measure i.integral_prod_left :),
      ae_count_iff.1 i.prod_right_ae, have d := ((mK side).sub (mK .cut)).eNorm
      by simpa [ρ, ↓lintegral_prod _ (h.1.mul d).aemeasurable] using (w d).trans (.trans
        (by exact le_tsum (fun d ↦ ∑' γ : ↑(T ∩ S.termsOver c s d), ∫⁻ y,
        S.classCutoff c y * S.classCutoff d ((S.ratToInf γ)⁻¹ * y) *
        ‖S.besselKernel (σ := side) γ y - S.besselKernel (σ := .cut) γ y‖ₑ) c')
        (amplitudeAbs_lt_top_and_cut_le (side := side) T c s).2)⟩
  exact ((q b).1.tsum_eq ▸ @q (Function.uncurry (φ ·)) ⟨measurable_from_prod_countable_right
    (hm ·), ((lintegral_count _).trans <| h _ ·.1.property _)⟩ :)

/-- Let T be stable, σ over (c,t,c₁) and σ' over (c',t',c₁') lie in S, with γ ∈ T iff σγσ'⁻¹ ∈
T. If a continuous linear L takes the kernel at (γ,y) to that at (σγσ'⁻¹,σy), then A_T(c,
tst'⁻¹, c') = L A_T(c₁,s,c₁') for the amplitude sums. -/
lemma amplitudeSum_move {c t c₁ σ c' t' c₁' σ'} (h : σ ∈ besselS) (o : σ ∈ S.termsOver c t c₁) (h' :
  σ' ∈ besselS) (o' : σ' ∈ S.termsOver c' t' c₁') (e : ∀ γ, γ ∈ T ↔ σ * γ * σ'⁻¹ ∈ T) (L : _ →L[ℂ]
  _) (hL : ∀ γ y, S.besselKernel (σ := side) (σ * γ * σ'⁻¹) (S.ratToInf σ * y) = L
    (S.besselKernel (σ := side) γ y)) s :
  S.amplitudeSum (σ := side) T c (t * s * t'⁻¹) c' = L (S.amplitudeSum (σ := side) T c₁ s c₁')
    := by
  have m {c t d σ c' t' d' τ s γ} o o' : γ ∈ S.termsOver d s d' ↔
    σ * γ * τ⁻¹ ∈ S.termsOver c (t * s * t'⁻¹)
    c' := ⟨fun h ↦ termsOver.mul (termsOver.mul o h) (termsOver.inv o'), by
      intro h
      simpa using termsOver.mul (termsOver.inv o) (termsOver.mul h o')⟩
  have b {c t c₁ σ} h o y := (((MulAut.conj σ).subtypeEquiv (p := (· ∈ S.classUnip c₁)) fun γ ↦
    .trans (.and (besselS_le_normalizer_besselU h γ) (m (t := t) o o)) (by simp; rfl)).tsum_eq
    _).trans (tsum_classCutoff_eq_one c (S.ratToInf σ * y))
  have moved {c : S.Classes} {t : S.GRes} {c₁ : S.Classes} {σ : S.G E}
      (h : σ ∈ besselS) (o : σ ∈ S.termsOver c t c₁) (y : InfinitePlace E → 𝔰.G₁) :
      ∑' u : S.classUnip c₁, S.classCutoff c (S.ratToInf σ * (S.ratToInf u * y)) = 1 := by
    simpa [mul_assoc] using b h o y
  refine (hasSum_amplitudeSum_change_of_weight hT _ s _ (fun γ y ↦
    S.classCutoff c (S.ratToInf σ * y) * S.classCutoff c' (S.ratToInf (σ' * γ⁻¹) * y))
    (by simp [moved h o, moved h' o'])).elim fun k f ↦
    (((.mulRight σ'⁻¹ * Equiv.mulLeft σ).subtypeEquiv
    (by simp [← e, m o o', -mul_assoc])).hasSum_iff.1 ((k.mapL _).congr_fun fun γ ↦
    (integral_mul_left_eq_self _ (S.ratToInf σ)).symm.trans ?_)).tsum_eq
  simp [↓← L.integral_comp_comm (f.1 γ), ← hL]

lemma amplitudeSum_besselU_mul {u u' : S.latStabilizer} (hu : u.val ∈ besselU) (hu' :
  u'.val ∈ besselU) c s c' : S.amplitudeSum (σ := side) T c (S.reduction u * s * (S.reduction
    u')⁻¹) c' =
  ((S.unipotentChar u)⁻¹ * S.unipotentChar u') • S.amplitudeSum (σ := side) T c s c' := by
  obtain ⟨⟨x, _, ⟨k, _⟩, _⟩, _, a', ⟨k', _⟩, _⟩ := exists_rat_approx_unipotentChar_eq c hu,
    exists_rat_approx_unipotentChar_eq c' hu'
  apply amplitudeSum_move hT _ ⟨u * k, _⟩ (mem_unitriGroup_of_mem_besselU a') ⟨u' * k', _⟩
    (hT x⁻¹ _ _ _ · |>.symm) (.lsmul ℂ ℂ _) <;> simp_all [↓besselKernel_besselU_mul]

/-- If T is stable under 𝐔(E⁺) on both sides and s does not agree, that is the character of Ū
differs from its conjugate by s on Ū ∩ sŪs⁻¹, then the sum of amplitudes of T over (c, s,
c') vanishes. -/
lemma amplitudeSum_eq_zero_of_not_agrees (hs : ¬S.Agrees s) : S.amplitudeSum (σ := side) T c s
  c' = 0 :=
  by_contra (hs fun _ _ _ _ _ ↦
  eq_of_inv_mul_eq_one <| smul_left_injective _ · (by simp [← amplitudeSum_besselU_mul, *]))

omit hT

/-- Let T be the group of rational points of the Bessel subgroup 𝐔H. The sum of the amplitudes
of the elements of T over (c, 1, c') has (i, j) entry ν = `Filling.unipCovolume` if
c = c' and i = j, and 0 otherwise. -/
lemma amplitudeSum_besselS_one i j : S.amplitudeSum (σ := .full) (S.ratMiddle E).besselS c 1 c' (i,
  j) = ite (c = c' ∧ i = j) S.unipCovolume 0 := by
  obtain h | rfl := ne_or_eq c c'
  · rw [amplitudeSum, tsum_congr fun γ ↦
      (h (γ.property.elim eq_and_mem_classUnip_of_besselS).1).elim,
    tsum_zero]
    simp [h]
  obtain ⟨k, f, -⟩ := hasSum_amplitudeSum_change_of_weight (side := .full) isStable_besselS c 1 c
    (if 1 = · then S.classCutoff c else 0) fun γ h y ↦ by
    lift γ to S.classUnip c using (h.elim eq_and_mem_classUnip_of_besselS).2
    norm_cast
    simp [ite_apply, ↓eq_mul_inv_iff_mul_eq, tsum_classCutoff_eq_one]
  rw [k.unique (hasSum_single ⟨1, one_mem _, (classUnip ..).one_mem.2⟩ (by aesop)),
    eval_integral_piLp (f _).eval_piLp,
    ← ((measurePreserving_pi_orbitMeasure 𝔰.besselHaar).fubini ((f _).eval_piLp _)).2]
  simp [besselKernel, besselFn, ← prod_mul_distrib, Pi.mul_def,
    ((besselSys ..).tail.isBesselFunction _).map_U, mul_conj', integral_complex_ofReal,
    mul_mul_mul_comm
    _ _ (starRingEnd _ _), apply_ite ofReal, integral_toReal (Measurable.aemeasurable (by fun_prop))
    (ae_lt_top (by fun_prop) (S.lintegral_classCutoff_eq_unipCovolume c _ ▸ ofReal_ne_top)),
    lintegral_classCutoff_eq_unipCovolume, Fintype.prod_boole, (integral_fintype_prod_eq_prod
    _).trans congr(∏ v, $((S.besselSys v).orthonormal ..)), S.unipCovolume_pos.le, funext_iff]

end Filling

end GRH
