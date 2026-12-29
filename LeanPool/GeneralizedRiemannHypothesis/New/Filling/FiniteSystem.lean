/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.FixedLines
public import LeanPool.GeneralizedRiemannHypothesis.Lib.SiegelWeil.OneVector.OneVector

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Phase sums are sharply dominated by local Bessel kernels (see New.Filling.Moments).

This file: One-sided Siegel formula at T; top kernel dominates phase sums nearly sharply. Finite
places carry a local system with sharp bottom value and frequency bounds. -/

@[expose] public section

namespace GRH

seal Finset.univ Finset.sum Finset.prod

open Complex ENNReal Filter Finset Matrix MeasureTheory NNReal OpenAddSubgroup IntegralPlace
  Topology IsStdLevel

/-- At a finite place, let H ≤ GL_n(R) and f ≥ c_z on the H-orbits of all vectors near p_z, z in
a finite set s. Then some compactly supported Φ ≤ f, invariant under H and small
translations, has Φ(p_z) ≥ c_z on s. -/
lemma Filling.exists_step_function {A n : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace
  A] [Fintype n] {G H ι} {p : ι → _} {f : _ → ℝ≥0∞} {s : Finset ι} {c : ι → ℝ≥0} (hf : ∀ z ∈ s, ∀ᶠ
  x in 𝓝 (p z), ∀ k ∈ H, ∀ y, k.val.val *ᵥ y = x → c z ≤ f y) (i : H ≤ (intGL n P.R).subgroupOf G) :
  ∃ Φ : _ → ℝ≥0, HasCompactSupport Φ ∧ (∀ᶠ v in 𝓝 0, ∀ x, Φ (x + v) = Φ x) ∧
  (∀ k ∈ H, ∀ x, Φ (k.val.val *ᵥ x) = Φ x) ∧ (∀ x, Φ x ≤ f x) ∧ ∀ z ∈ s, c z ≤ Φ (p z) := by
  obtain ⟨_, e, u, rfl⟩ := mem_closure_iff_nhds.1 (Measure.dense_of_ae P.ae_isUnit 0) _
    (s.eventually_all.2 fun z k ↦ P.intVectors_open_compact_vol.2.1.eventually_forall_mem (fun b r ↦
    (_ + b • r, b • (p z + b • r))) _ fun _ _ ↦
    prod_mem_nhds (by simpa using! hf z k) (P.intVectors_open_compact_vol.1.mem_nhds (by simp)))
  replace e z k x := e z k (u⁻¹ • (x - p z))
  have M (k : H) (b : Aˣ) x := k.val.val.val.mulVec_smul b x ▸
      mulVec_mem_intVectors_iff (i k.property)
  simp only [SetLike.mem_coe, ← Units.smul_def, smul_inv_smul, add_sub_cancel, Set.mem_prod,
    Set.mem_ofPred_eq, Subtype.forall] at e M
  use fun x ↦ {z ∈ s | ∃ k : H, u⁻¹ • (k.val.val.val *ᵥ x - p z) ∈ intVectors R n}.sup c, .intro
    (P.intVectors_open_compact_vol.2.1.smul u⁻¹) ?_,
    ((P.intVectors_open_compact_vol.1.preimage (continuous_const_smul u⁻¹)).eventually_mem ?_).mono
    (by simp +contextual [add_sub_right_comm, add_mem_cancel_right, M]), fun k l x ↦ sup_congr
    (s.filter_congr fun z _ ↦ (Equiv.mulRight ⟨k, l⟩).exists_congr ?_) ?_, ?_, fun z k ↦ le_sup
    (s.mem_filter.2 ⟨k, 1, ?_⟩) <;> simp_all [Set.mem_inv_smul_set_iff] <;> grind

namespace Filling.IsFillingLevel

variable {E 𝔰} [Field E] [CMType E] [WeilData E] {S : Filling E 𝔰} [ok : S.IsAdmissible] {T :
  Finset _} [T.StarStable] [Fact (↑S.gIdele⁻¹ ∈ integralOff T)] (hT :
  S.latBasis ∈ intGL _ (integralOff T) ∧ (↑S.N)⁻¹ ∈ ratIntegralOff T) [P :
  IntegralPlace (LocProd T)] {F} (hF : S.IsFillingLevel T F) {π : Side} {Z : F.IntermediateGroup}
include hT hF

omit [WeilData E] [T.StarStable] P hT hF in
private lemma tendsto_codifferent_integral
    (b : LocProd T → LocProd T) (continuousB : Continuous b)
    {point : LocProd T} (atPoint : b point = 0)
    {F : selfAdjoint (𝔸f E) → ℂ} (integrable : Integrable F) :
    Tendsto (fun p : (𝔸f E) × LocProd T ↦
      ∫ z, (codifferent E p.1 : Set _).indicator
        (fun z ↦ F z * ψf E ((2⁻¹ : E) * (z.val * -adeleOfLocal T (b p.2)))) z)
      (𝓝 (0, point)) (𝓝 (∫ z, F z)) := by
  let χ (a : LocProd T) (z : selfAdjoint (𝔸f E)) : ℂ :=
    ψf E ((2⁻¹ : E) * (z.val * -adeleOfLocal T (b a)))
  have continuousχ (a : LocProd T) : Continuous (χ a) :=
    continuous_ψf.subtypeVal.comp
      (continuous_const.mul (continuous_subtypeVal.mul continuous_const))
  have χNorm (a : LocProd T) (z : selfAdjoint (𝔸f E)) : ‖χ a z‖ = 1 := Circle.norm_coe _
  refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖F z‖)
    (.of_forall fun p ↦ (integrable.1.mul (continuousχ p.2).aestronglyMeasurable).indicator
      (isOpen_codifferent E p.1).measurableSet)
    (.of_forall fun p ↦ .of_forall fun z ↦ (norm_indicator_le_norm_self ..).trans_eq
      (by erw [norm_mul, χNorm, mul_one])) integrable.norm (.of_forall fun z ↦ ?_)
  have χContinuous : Continuous fun p : (𝔸f E) × LocProd T ↦ χ p.2 z :=
    continuous_ψf.subtypeVal.comp (continuous_const.mul (continuous_const.mul
      (((continuous_adeleOfLocal T).comp continuousB).comp continuous_snd).neg))
  have limit : Tendsto (fun p : (𝔸f E) × LocProd T ↦ F z * χ p.2 z) (𝓝 (0, point))
      (𝓝 (F z)) :=
    by
      have charLimit := χContinuous.tendsto' (0, point) 1 (by simp [χ, atPoint])
      simpa only [mul_one] using charLimit.const_mul (F z)
  apply limit.congr'
  exact ((isOpen_Ô.preimage (continuous_fst.mul continuous_const)).eventually_mem (by simp)).mono
    fun p membership ↦ by
      have mem : z ∈ codifferent E p.1 :=
        fun x hx ↦ ψf_of_mem (mul_mem membership hx)
      exact (Set.indicator_of_mem mem (fun y ↦ F y *
        ψf E ((2⁻¹ : E) * (y.val * -adeleOfLocal T (b p.2))))).symm

omit [WeilData E] ok [Fact (↑S.gIdele⁻¹ ∈ integralOff T)] hT hF in
private lemma siegel_constant_normalization {t : E} (N0 : 0 < S.N) {w : ℕ}
    (d : 1000 * (2 * 𝔰.ϱ + 2) + w = 𝔰.k) :
    let β := (t * star t - (S.N : E) ^ 2) / S.N
    let π : (LocProd T)ˣ := S.piBar.map (evalPlaces T)
    let N : Eˣ := Units.mk0 (S.N : E) (Nat.cast_ne_zero.2 N0.ne')
    P.md (evalPlaces T (algebraMap E (𝔸f E) (N : E))) ^ (2⁻¹ : ℝ) =
      (∏ v, ‖Φ v (N : E)‖ₑ)⁻¹ →
    (π : LocProd T) * star (π : LocProd T) = (S.N : LocProd T) →
    (∀ v, 0 < (Φ v β).re) →
    ∀ C : ℂ,
      (↑(classSum stdRatPoints S.columnLevel 1 * √√|↑(NumberField.discr E)| *
        ∏ v, Real.pi ^ Fintype.card 𝔰.κ / (Fintype.card 𝔰.κ - 1).factorial *
          (Φ v β).re ^ (Fintype.card 𝔰.κ - 1)) : ℂ) = C →
      let r := ENNReal.ofReal ((1 + S.b⁻¹ ^ 6) / (1 + 2⁻¹ ^ 𝔰.n))
      (r * ‖C‖ₑ * (ENNReal.ofReal (1 + 2⁻¹ ^ 𝔰.n) * volÔ E ^ 𝔰.k) * P.md (π : LocProd T)).toReal =
        (1 + S.b⁻¹ ^ 6) * Fintype.card S.Classes * S.siegelConst *
          (∏ v, (‖Φ v t‖ ^ 2 - S.N ^ 2)) ^ (𝔰.k - 1) := by
  intro β π N u hN p C eC r
  simp only [N, Units.val_mk0, map_natCast, ← hN, map_mul, Place.md_star_and_neg, ← sq,
    ← ENNReal.rpow_natCast_mul, Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    mul_inv_cancel₀, ENNReal.rpow_one, prod_const, card_univ] at u
  simp (disch := positivity) [r, u, ← eC, classSum_eq_sum, abs_of_nonneg, abs_of_pos (p _)]
  simp [siegelConst, β, mul_conj', sq, div_pow, ← d, mul_add, prod_pow]
  field

/-- Siegel's formula at T. Let |t|_v > N for all v, and let finitely many (class, y), Ny*y = ttBar −
N², h⁻¹y integral off T, have weights c bounding f below on H∩K(g)-orbits near their points. For
small compact open L: ∑c·vol L ≤ (1+b⁻⁶)·#Cl·`Filling.siegelConst`·∏_v(|t|_v² −
N²)^(|κ|−1)·∫_{h(z,e)∈t+L} f. -/
lemma siegel_sum_le_lintegral_quadric {f s} {t : E} (ht : ∀ v, S.N ^ 2 < ‖Φ v t‖ ^ 2) {c :
  _ → ℝ≥0} : let x (z : S.Classes × _) := z.1.out⁻¹.val.val *ᵥ (↑) ∘ z.2
  (∀ z ∈ s, (S.N * star z.2 ⬝ᵥ z.2 = t * star t - S.N ^ 2 ∧ ∀ i, x z i ∈ integralOff T) ∧ ∀ᶠ e in 𝓝
    (evalPlaces T ∘ tailVector S.piBar t (x z)), ∀ k ∈ besselH ⊓ F.congGroup, ∀ y, k *ᵥ y = e →
    ↑(c z) ≤ f y) → ∀ᶠ L in (𝓝 0).smallSets, IsClopen L → (∑ z ∈ s, ↑(c z)) * volume L ≤ .ofReal
    ((1 + S.b⁻¹ ^ 6) * Fintype.card S.Classes * S.siegelConst * (∏ v,
    (‖Φ v t‖ ^ 2 - S.N ^ 2)) ^ (𝔰.k - 1)) * ∫⁻ e,
    {e | ((S.latMiddle _).splitGram *ᵥ e) (𝔰.besselFrame 𝔰.top) - ratToPlaces T t ∈ L}.indicator f e
    ∂F.floorQuadric 𝔰.top := fun hs ↦ if y0 : ∑ z ∈ s, (c z : ℝ≥0∞) = 0 then by simp [y0] else by
  obtain ⟨N0, ⟨_, d⟩⟩ := S.N_prime.pos, S.ϱ_le_k.dest
  set β := (t * star t - S.N ^ 2) / S.N
  set t' := evalPlaces T t
  let π : (LocProd T)ˣ := S.piBar.map (evalPlaces T)
  have sβ : star β = β := by simp [β, field]
  obtain ⟨u, hN : π * star π.val = _⟩ := P.md_evalPlaces_rpow_half (x := .mk0 _ (by simp)) ⟨by simp,
    hT.2⟩, by simpa using! congr(evalPlaces T $S.piBar_mul_star)
  have p v : 0 < (Φ v β).re := by simpa [β, mul_conj', sq, N0] using ht v
  obtain ⟨Ψ, cf, uf, hk, h2, hy⟩ := exists_step_function (hs · · |>.2) fun _ ↦ (·.2.1)
  let n := LocallyConstant.indicator ⟨(Ψ <| tailVector π t' <| evalPlaces T ∘ ·),
    .comp_continuous (isLocallyConstant_of_eventually_add uf) (by fun_prop)⟩ (isClopen
    ⟨(intVectors ..).toAddSubgroup, isOpen_intVectors (isOpen_integralOff T)⟩)
  have cs : HasCompactSupport n := .of_support_subset_isCompact ((cf.image (f := fun e i ↦
    adeleOfLocal T (((besselLatticeBasis 𝔰 π).val *ᵥ e) (𝔰.indexX₀ i))) (by fun_prop)).add
    stdLattice.isCompact_stdLattice)
    (Set.support_indicator.trans_le fun x ⟨a, h⟩ ↦ ⟨_, ⟨_, subset_closure h, rfl⟩, _,
    (by simpa [tailVector, sub_adeleOfLocal_mem_iff] using a ·), add_sub_cancel ..⟩)
  obtain ⟨sm, key⟩ := classSum_norm_eq (by lia) S.columnLevel n (fun k l x ↦
    if_congr (mulVec_mem_intVectors_iff (by clear * - l; grind [mem_intGL,
    mem_Ô_iff T, show k.val ∈ intGL _ _ from S.hasFiniteType_columnLevel.le l])) (.trans
    (congrArg Ψ (by rw [tailVector_evalPlaces,
    tailVector_evalPlaces]; ext1; erw [← RingHom.map_mulVec]; simp [tailVector, inclHFin,
    toLatBasis, ← mulVec_mulVec, mulVec_mulVec _ (besselLatticeBasis ..).val, toBesselH,
    fromBlocks_mulVec])) (hk (S.toPlaces T _)
    ⟨Membership.mem.map_mem_unitriangularOn _ (inclHFin_mem_besselH k),
    (hF.mem_principalLevel_iff.1 (ok.columnLevel_eq.le l)).2⟩ _)) rfl) cs sβ p
  generalize eC : ofReal (_ * _) = C at key
  let r := ENNReal.ofReal ((1 + S.b⁻¹ ^ 6) / (1 + 2⁻¹ ^ 𝔰.n))
  replace hy := (ENNReal.mul_lt_mul_left y0 (by simp) (by
    grw [one_lt_ofReal, one_lt_div (by positivity), ← pow_six_le, pow_succ]
    bound)).trans_le (mul_le_mul_right (congr(‖$key‖ₑ).le.trans' (by
    simp_rw [classSum_eq_sum, ← NNReal.coe_sum, eNorm_eq_nnNorm, Complex.nnNorm_real,
      NNReal.nnNorm_eq,
      ENNReal.ofNNReal_finsetSum, ENNReal.coe_tsum (sm _)]
    grw [← tsum_prod.trans (tsum_fintype _), ← sum_le_tsum s]
    gcongr with z k
    grw [ite_eq_left (by simp [β, ← (hs z k).1.1]), hy z k, ← tailVector_evalPlaces]
    exact (ite_eq_left (hs z k).1.2).ge)) r)
  obtain ⟨nz, K0 : r * ‖C‖ₑ * (.ofReal (1 + 2⁻¹ ^ 𝔰.n) * volÔ E ^ 𝔰.k) * P.md π ≠ ∞⟩ := by
    simpa using hy.ne_zero, by simp [r, mul_eq_top]
  have iF := Integrable.of_integral_ne_zero nz.2.2
  let b τ := (π * star π)⁻¹.val * τ * star τ - S.N - ratToPlaces T β
  have atTarget : b t' = 0 := by
    rw [sub_eq_zero, sub_eq_iff_eq_add, mul_assoc, Units.inv_mul_eq_iff_eq_mul]
    simpa [t', hN] using congrArg (ratToPlaces T) (by field :
      t * star t = S.N * (β + S.N))
  have integrated := tendsto_codifferent_integral b (by fun_prop [b]) atTarget iF
  obtain ⟨_, _, ha, _, hb, h⟩ := (isLocallyConstant_of_eventually_add uf).continuous,
    eventually_prod_iff.1
      (nhds_prod_eq.ge ((ENNReal.Tendsto.const_mul
        ((integrated.const_mul C).eNorm) (by right; simp [r])).eventually_const_lt hy))
  simp only [integral_indicator (isOpen_codifferent ..).measurableSet,
    ← integral_mul_const, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← mul_add,
    sub_add, sub_neg_eq_add, one_mul] at h
  filter_upwards [eventually_smallSets_forall.2 (.and ((map_add_left_nhds_zero t').le hb) ((by
    fun_prop : Continuous (tailVector π · 0)).tendsto' 0 0 (by simp [tailVector, ← Pi.zero_def])
    uf))] with L hL oL
  refine (le_mul_of_forall_lt (by simp [add_pos, nz]) (.inl K0) fun a k c hc ↦
    ?_).trans (mul_le_mul' (ofReal_toReal K0 ▸ ofReal_le_ofReal (le_of_eq ?_)) (lintegral_mono
    fun e ↦ (ENNReal.coe_indicator ..).trans_le (Set.indicator_le_indicator (h2 e))))
  · as_aux_lemma =>
      obtain ⟨V, hV, d⟩ := eventually_smallSets.1
        (F.eventually_mass_near_quadric_le hN ((oL.preimage
          (by fun_prop)).continuous_indicator ‹_›) (cf.mono (by simp)) hc)
      choose M M0 ha hV using
        mem_nhds_zero_finAdele_iff.1 (ha.and ((continuous_evalPlaces T).tendsto 0 hV))
      obtain ⟨⟨u, i⟩, o, z⟩ := (isUnit_natCast_finAdele (E := E) M0).exists_right_inv,
        Fact.mk ((isCompact_codifferent E (isUnit_natCast_finAdele M0)).measure_lt_top
          (μ := volume)),
        idealZeta_intAdeles_pow_le 𝔰.ϱ.succ
          (S.degree_le.trans' (Nat.mul_le_mul_right _ 𝔰.ϱ.succ_pos))
      obtain ⟨v, _, hv, sp⟩ := P.mass_near_quadric_off_places_le i
        (sβ ▸ star_algebraMap_finAdele β :) (le_two_of_pow_le_ofReal z) (by omega : _ ≤ 𝔰.k)
      grw [← k.le, ← setLIntegral_const, setLIntegral_mono' oL.2.measurableSet fun τ l ↦ ?_,
        setLIntegral_le_lintegral, lintegral_const_mul', (lintegral_add_left_eq_self _ t').trans_le
        (d _ (fun a l ↦ by
          simpa [↓adeleOfLocal_evalPlaces_mul, ← mul_assoc, i] using
            hV (adeleOfLocal T (evalPlaces T u * a))
              (by simpa [↓mem_Ô_iff T, ↓adeleOfLocal_mem_integralOff]))
        (measurable_const_mul (evalPlaces T u) SemilocalField.isCompact_O.measurableSet))]
      rotate_right
      on_goal 1 => grw [(h (ha 1 (by simp)) (hL _ l).1).le, eNorm_mul, mul_one]
      on_goal 1 =>
        erw [enorm_integral_codifferent i ?_
          (by simpa using isFiniteMeasure_withDensity_ofReal ((n.isLocallyConstant.comp
          toReal).continuous.integrable_of_hasCompactSupport (cs.comp_left rfl)).2),
          withDensity_apply', funext (ENNReal.coe_indicator _ _), sp _ (Ψ <| tailVector π t' ·) (by
          fun_prop), add_sub_cancel, lintegral_congr fun y ↦ ?_]
        · simp_rw [← mul_assoc]; rfl
        · rw [← (hL _ l).2, Set.indicator_of_mem (by simpa [t', form_tailVector hN]), tailVector,
            tailVector, ← mulVec_add]; congr; simp [funext_iff, mul_add]
      on_goal 1 =>
        simp [b, sβ, ← adeleOfLocal_star, -Units.val_inv_eq_inv_val, ← Units.coe_star_inv]
        ring_nf
      on_goal 1 =>
        grw [← z, pow_one, ← hv]; simp; ring_nf; rfl
      simp [r, mul_eq_top, o.out.ne, *]
  exact siegel_constant_normalization N0 d u hN p C eC

omit [WeilData E] ok [T.StarStable] P hT hF in
private lemma inv_termPosition_mul (c d d' : S.Classes) (γ γ' : S.G E) :
    (S.termPosition c d γ)⁻¹ * S.termPosition c d' γ' =
      S.termPosition d d' (γ⁻¹ * γ') := by
  simp only [termPosition, map_mul, map_inv]
  group

omit ok hT in
private lemma packet_mass_normalization (Z : F.IntermediateGroup) :
    ∃ D > 0, S.packetConst = D * Fintype.card S.Classes * S.siegelConst ∧ Z.massRatio ≤
    F.measureH F.congGroup * (F.groupMeasure F.congGroup ^ 2 * Fintype.card Z.Cosets) * .ofReal D :=
  ⟨_, S.of_size_bounds (by intros; positivity), rfl, div_le_of_le_mul (by
    grw [measure_mono (t := ⋃ c : Z.Cosets, (· * c.out.val⁻¹) ⁻¹' F.congGroup) fun _ h ↦
      (Z.exists_coset h).elim (by simp +contextual), measure_iUnion_fintype_le,
      ← mul_one (F.groupMeasure _), one_le_pow₀ hF.g_pow_mul_unipotentMass.ge,
      ← mul_one (_ * _ ^ 2), hF.box_eq.2.2.1.ge, hF.box_eq.2.1, ← hF.card_reducedImage_mul (B :=
      besselH ..) (F.measureH_spec.1.mono fun z a ↦ (exists_toPlaces_eq z).imp
      (by clear * - a; grind)) fun _ h ↦
        F.measureH_spec.2.1 _ (Membership.mem.map_mem_unitriangularOn _ h)]
    simp only [measure_preimage_mul_right, sum_const, card_univ, nsmul_eq_mul, Nat.cast_pow,
      Nat.card_eq_fintype_card, mul_one, ↓card_reducedImage_besselS, Nat.cast_nonneg,
      ENNReal.ofReal_mul, ENNReal.ofReal_natCast, ENNReal.ofReal_pow]
    push_cast; ring_nf; rfl)⟩

/-- Take distinct (c, c', nBar, γ), γ fixing all e_a, e*_a, h(z,γz) = t, |t|_v > N at every v,
n_T ∈ Z, integral off T, with common Gram matrix R of the ρ_p·besselCorrelation(w_pγ),
ρ_p·headDensity = r√G, G = ∏_v(|t|_v² − N²)^(k−1). For small compact open L ∋ 0: ∑‖r∑_p
cosetAmplitude(w_pγ)‖² ≤ (1+b⁻⁶)·packetConst·Re ∑R_pq·topKernel(p,q)/(vol L·massRatio).

Phase sums are sharply dominated by local Bessel kernels. -/
lemma sum_blocks_le_topKernel {T₀ : Finset _} {j} [Fintype j] {c c' : j → _} {γ : j → S.G E} {n :
  j → _} {t : Eˣ} (h : (fun i ↦ (c i, c' i, S.reduction (n i), γ i)).Injective) (hu : ∀ i, γ i ∈ GT
  𝔰.ϱ) (hs : ∀ i, S.frameProducts (γ i) 𝔰.top 𝔰.top = t) (ht : ∀ v, S.N ^ 2 < ‖Φ v t.val‖ ^ 2) (hn :
  ∀ i, S.toPlaces T (n i) ∈ Z.val) (ho : ∀ i, S.IsIntegralOff T (S.termPosition (c i) (c' i) (γ i)))
  (i : j) {R : Matrix _ _ ℂ} {ρ : _ → ℝ} {r} : let a (p : Fin 𝔰.ϱ → T₀) := padTuple (p · |>.val) t
  let ω p := Units.map (ratToPlaces T) ∘ a p
  let y i := r ^ 2 * ‖∑ p,
    S.cosetAmplitude (σ := π) T (c i) (S.reduction (n i)) (c' i) (weylElem 𝔰.ϱ (a p) * γ i)‖
      ^ 2
  let G := (∏ v, (‖Φ v t.val‖ ^ 2 - S.N ^ 2)) ^ (𝔰.k - 1)
  (∀ i, R = .gram ℂ fun p ↦ ρ p • besselCorrelation volume (.toLp 2 <| S.besselFn (σ := π)
    ·) (S.ratToInf
    (weylElem 𝔰.ϱ (a p) * γ i))) → (∀ p, ρ p * (F.headDensity 𝔰.ϱ (ω p) 1).toReal = r * √G) →
    (∀ i p, S.IsIntegralOff T (S.termPosition (c i) (c' i) (weylElem 𝔰.ϱ (a p) * γ i))) → ∀ᶠ L in
    (𝓝 0).smallSets, IsOpen L ∧ IsCompact L ∧ 0 ∈ L → ∑ i, y i ≤ (1 + S.b⁻¹ ^ 6) * S.packetConst *
    (∑ p, ∑ q, R p q * (F.topKernel L Z (ω p) (ω q) / volume.real L / Z.massRatio.toReal)).re := by
  intro a ω y G hR w hw
  choose A hA using fun i (b : Z.Cosets) ↦ Z.exists_coset (mul_mem (inv_mem (hn i)) b.out.property)
  choose hL hv hN _ using fun i ↦ hs i ▸ termPosition_floorGroup_spec (hu i) (c i) (c' i)
  obtain ⟨D, _, eD, f⟩ := packet_mass_normalization hF Z
  have : 0 < G := by simp [G, *, prod_pos]
  let g i := (c i, fun j ↦ (γ i).val.val (𝔰.indexX₀ j) 𝔰.z)
  refine (hF.siegel_sum_le_lintegral_quadric hT ht (s := univ.image g) (c := fun z ↦
    (.ofReal G * (Z.massRatio / .ofReal D) * ∑ k with g k = z, .ofReal (y k)).toNNReal)
    (forall_mem_image.2 fun k₀ _ ↦ ⟨⟨hN _, ((mulVec_mem_intVectors_iff (inv_mem hT.1)).1
    (Set.mem_of_eq_of_mem (hv _).symm (by simpa [orbitPoint] using (ho k₀).isIntMatrix · _)) <|
    𝔰.indexX₀ ·)⟩, ?_⟩)).mono fun L k ⟨p, q, z⟩ ↦ by
    obtain ⟨⟨⟨o⟩, l⟩⟩ := lintegral_energy_le_topKernel Z ω p (hR i ▸ posSemidef_gram ..)
      (fun _ ↦ by simp [ω, a, padTuple]; rfl), (massRatio_ne_zero_and_ne_top Z).elim toReal_pos,
      toReal_pos (p.measure_ne_zero volume ⟨_, z⟩) q.measure_ne_top
    replace k := toReal_mono (by finiteness) ((k ⟨q.isClosed, p⟩).trans (mul_le_mul_right l _))
    simp (disch := finiteness) only [toReal_sum, toReal_mul, coe_toReal, coe_toNNReal_eq_toReal,
      toReal_ofReal, toReal_div, siegelConst, ← mul_sum] at k
    rw [sum_fiberwise_of_maps_to (by simp), mul_right_comm, ← siegelConst] at k
    exact le_of_mul_le_mul_left
      (k.trans_eq (by simp [← mul_div_assoc, ← Finset.sum_div, eD, Measure.real]; field))
        (by positivity)
  refine eventually_sum_packets_le_energy Z ω Units.isOpen (NormedRing.inverse_continuousAt 1) ⟨⟨k₀,
    rfl⟩, ⟦1⟧⟩ (n := fun (i, b) ↦ (b, A i b)) (fun θ : {k // g k = g k₀} × Z.Cosets ↦
    ⟨inv_mem (x := S.toPlaces T _) (Membership.mem.map_mem_unitriangularOn _ (hL θ.1)), ?_⟩)
    ?_ |> fun z ↦ by
    filter_upwards [z] with x inequality
    intro k membership vector equation
    have := inequality k membership vector equation
    grw [← this, coe_toNNReal_le_self, div_le_of_le_mul f, sum_subtype _
      mem_filter_univ, Fintype.sum_prod_type, mul_sum, mul_sum]
    congr! 1 with k
    simp only [ω, hR k, star_dotProduct_gram_mulVec, @smul_comm ℂ ℝ,
      hF.correlation_smul_eq_cosetAmplitude (side := π)
      (hu k) (hw ..) ((hA ..).2 rfl), y, smul_smul (ρ _), w, ← smul_sum]
    simp (disch := positivity) [norm_smul, ← Complex.ofReal_pow, mul_pow, Measure.real,
      ofReal_toReal (hF.groupMeasure_ne_top unitaryLevel_le_unitaryLevel_one)]; ring
  · simp_rw [← θ.1.property, g, ← hv]; simp [orbitPoint]; rfl
  rintro ⟨⟨i, q⟩, b⟩ ⟨⟨k, q'⟩⟩ l e
  obtain ⟨⟨rfl, f⟩, q, e⟩ := by simpa [g, funext_iff] using And.intro e (q.trans q'.symm)
  have localProduct (l : j) :
      S.frameProducts (γ l) 𝔰.top 𝔰.top = -(S.N : E) * (γ l).val.val 𝔰.z 𝔰.z := by
    simp [frameGram, splitGram, hyperbolicGram, middleGram, Matrix.mul_apply, Shape.z]
  have entries : (γ i).val.val 𝔰.z 𝔰.z = (γ k).val.val 𝔰.z 𝔰.z := by
    apply mul_left_cancel₀ (neg_ne_zero.2 (Nat.cast_ne_zero.2 S.N_prime.ne_zero))
    exact (localProduct i).symm.trans ((hs i).trans ((hs k).symm.trans (localProduct k)))
  have x := unitriGroup_inf_floorGroup_last.le (inv_mul_mem_of_orbitPoint_eq (hu i) (hu k)
    (by simpa [funext_iff, Unique.forall_iff, orbitPoint, floorGroup_apply (hu _), e,
      Shape.z] using! entries))
  have integral := mul_mem (inv_mem (ho i)) (ho k)
  have reduction := hF.mem_principalLevel_iff
    (x := (S.termPosition (c i) (c' i) (γ i))⁻¹ * S.termPosition (c k) (c' k) (γ k))
  have principal := reduction.2 ⟨integral, by
    simpa only [map_mul, map_inv, inv_inv] using l⟩
  obtain ⟨z, ⟨m⟩⟩ := eq_and_mem_classUnip_of_besselS (mem_unitriGroup_of_mem_floorGroup x)
    (by rw [← q, inv_termPosition_mul] at principal; exact principal)
  simpa using h congr(($q, $z, $((hF.reduction_eq_iff ..).2
    (by simpa using div_mem ((hA i b _).2 rfl) ((hA k b _).2 f))), $(inv_mul_eq_one.1
    (eq_one_of_mem_floorGroup_inf ⟨x, (unipotentBelow_eq_besselU le_rfl).ge m⟩ (by simp)))))

end Filling.IsFillingLevel

open ComplexOrder Level

private lemma normalized_floor_zero_bound {E 𝔰} [Field E] [CMType E]
    {S : Filling E 𝔰} {T : Finset _} [T.StarStable] {P : IntegralPlace (LocProd T)}
    {F} (hF : S.IsFillingLevel T F)
    (Z : F.IntermediateGroup) (Sg : Finset (S.chosenPlaces 0)) (hk :
      let K := unitaryLevel R 1 (S.latMiddle (LocProd T)).splitGram
      F.floorZeroForm Z * F.groupMeasure K * ENNReal.ofReal (S.b ^ (6 * 𝔰.k)) ^ #Sg ≤
        F.floorZeroForm K * F.groupMeasure Z) (Γ : Gauge F) (C : F.IsCut Z.besselVector)
    (p q : ℕ → (LocProd T)ˣ) :
    ‖F.floorForm 0 p q Z.besselVector 1‖ₑ ≤ Z.massRatio *
      ENNReal.ofReal ((1 + S.b⁻¹ ^ 6) / (S.b ^ (6 * 𝔰.k)) ^ #Sg) := by
  have := S.pow_chain
  have := S.one_le_b
  grw [ofReal_div_of_pos (by bound), IntermediateGroup.massRatio,
    ← ENNReal.mul_div_mul_comm, ENNReal.le_div_iff_mul_le (by
      simp only [Fin.isValue, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, not_false_eq_true,
        pow_eq_zero_iff, unipotentMass_ne_zero_and_ne_top, ENNReal.ofReal_eq_zero, false_or,
        not_le, inv_pow, not_or]
      left
      bound),
    ← ENNReal.mul_le_mul_iff_left (P.unitaryLevel_open_compact.1.measure_ne_zero _ ?_)
    (hF.groupMeasure_ne_top le_rfl), ← mul_assoc, Level.enorm_floorForm_le, Level.headDensity,
    prod_range_zero, one_mul, lintegral_mul_const_le, (?_ : lintegral .. ≤ F.floorZeroForm
    Z), mul_right_comm, ENNReal.ofReal_pow (by bound), ← hk.ge, floorZeroForm_le_main_term ⟨_,
    P.unitaryLevel_le_unitaryLevel_one, le_rfl⟩ 0 (by omega), sdiff_le, SemilocalField.volume_O,
    ← hF.box_eq.2.1, add_le_add_left hF.groupMeasure_boxSet_le, ← S.pow_six_le]
  all_goals simp only [pow_succ, zero_le_one, inv_pos, Nat.ofNat_pos, mul_nonneg_iff_of_pos_right,
    inv_nonneg, Nat.ofNat_nonneg, pow_nonneg, ENNReal.ofReal_add, ENNReal.ofReal_one,
    ENNReal.ofReal_mul,
    ENNReal.ofReal_pow, ofReal_inv_of_pos, ENNReal.ofReal_ofNat, zero_add, one_mul, add_assoc,
    ← mul_add, inv_two_add_inv_two, mul_one, pow_zero, OneMemClass.coe_nonempty, Fin.isValue, ne_eq,
    mul_eq_zero, unipotentMass_ne_zero_and_ne_top, or_self, not_false_eq_true, ofReal_ne_top,
    ENNReal.ofReal_eq_zero, not_le]
  · ring_nf
    rfl
  · simp [Level.floorZeroForm, enorm_integral_phase_eq_upperPairing, formModulus, descConv.eq_1,
      weylRatio, ← formIntegrandOne_eq Γ C, formIntegrandOne, ← sq, mul_pow]
  · exact .inl (ENNReal.mul_ne_top (ENNReal.mul_ne_top (F.unipotentMass_ne_zero_and_ne_top.2)
      (F.unipotentMass_ne_zero_and_ne_top.2)) ENNReal.ofReal_ne_top)
  · exact .inl (ENNReal.mul_ne_top (F.unipotentMass_ne_zero_and_ne_top.2)
      (F.unipotentMass_ne_zero_and_ne_top.2))

/-- Let 1/g be integral off T. Some K(g) ≤ Z ≤ K contains k_T whenever k ∈ K reduces into
`Filling.fixingSet` Sg d, and for every compact open subgroup L the normalised forms
`Level.floorForm`, `Level.topKernel` of Z form a `SieveSystem` with bottom bound
(1 + b⁻⁶)/b^(6|κ||Sg|).

Phase sums are sharply dominated by local Bessel kernels. -/
lemma Filling.IsFillingLevel.exists_finite_sieveSystem {E 𝔰} [Field E] [CMType E] [WeilData E] {S :
  Filling E 𝔰} [S.IsAdmissible] {T : Finset _} [T.StarStable] {P : IntegralPlace (LocProd T)} {F}
  (hF : S.IsFillingLevel T F) Sg d [Fact (↑S.gIdele⁻¹ ∈ integralOff T)] : ∃ Z, (∀
  k, S.reduction k ∈ S.fixingSet Sg d → S.toPlaces T k ∈ Z.val) ∧ ∀ L : OpenAddSubgroup (LocProd T),
  IsCompact L.carrier → SieveSystem unitOrOne (ratToPlaces T S.g⁻¹ *
      ·⁻¹.val) 𝔰.ϱ (fun j p q ↦ (if j ≤
  𝔰.ϱ then F.floorForm j p q Z.besselVector 1 else F.topKernel L Z p q / volume.real L.carrier) /
  Z.massRatio.toReal) (S.charOnPlaces T) ((1 + S.b⁻¹ ^ 6) / (S.b ^ (6 * 𝔰.k)) ^ #Sg) (finHeadWeight
  (𝔰.n ^ 6)) (S.frequencyGain T) := (hF.exists_intermediateGroup_lines Sg d).imp fun Z ⟨hm, hk⟩ ↦ by
  obtain ⟨n, _, _, Γ, C⟩ := S.pow_chain, S.k_le_f, S.one_le_b, hF.gauge, isCut_besselVector Z
  have N {x : ℂ} {D} d h : ‖x / Z.massRatio.toReal‖ ≤ _ :=
    (toReal_mono d (@ENNReal.div_le_of_le_mul' ‖x‖ₑ Z.massRatio D h)).trans' (by simp)
  have Er {j p q ξ ω} hj (k : IsUnit ξ) H : ‖F.floorForm j p q _ ω / _‖ ≤ S.frequencyGain T ξ * _ :=
    .trans' (by
    simp (disch := positivity) only [IsUnit.unit_spec, md_g, finHeadWeight, ENNReal.ofReal_mul,
      toReal_mul, toReal_pow, toReal_ofReal, toReal_inv, toReal_natCast, inv_pow, toReal_div,
      toReal_ofNat, div_inv_eq_mul, frequencyGain]
    gcongr _ * ?_ * _
    grw [g_le_b_pow, (by linarith [S.thousand_le_b] : 2 ≤ S.b), pow_add _ 6 3, mul_assoc, pow_mul',
      ← pow_mul, ← pow_mul, ← pow_succ']
    gcongr; grw [Shape.n, ← S.ϱ_le]; omega) (N (by simp [denomIndex_ne_zero, mul_eq_top,
    div_eq_top_iff]) (IsStdLevel.enorm_floorForm_le (ξ := k.unit) Z _ hj (by omega) n.1 H))
  refine hF.psi_eq ▸ ⟨hm, fun L hl ↦ ⟨by simp, fun j p q ξ a ↦ ?_, by
    simp only [add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte,
      div_eq_inv_mul, ← mul_assoc]
    exact fun a t e ↦ .smul (α := ℂ) ⟨.ext (by simp [topKernel, ← integral_conj, e]),
      fun x ↦ by simpa [x.sum_fintype, mul_right_comm] using!
      (lintegral_energy_le_topKernel Z _ L.isOpen' (Matrix.posSemidef_vecMulVec_star_self
      x) e).1⟩ (by positivity), by simpa [div_div] using! (continuous_topKernel ..).div_const _,
    fun p q ↦ (N ofReal_ne_top (by
      rw [ite_eq_left (Nat.zero_le 𝔰.ϱ)]
      exact normalized_floor_zero_bound hF Z Sg hk Γ C p q)).trans_eq
        (toReal_ofReal (by positivity)), fun j p q a ↦
    (ite_eq_left a ▸ Er a · (.inr ⟨j, rfl, rfl, hF.g_eq ▸ (mul_sub ..).symm⟩))⟩⟩
  split_ifs with b <;> [simp_rw [div_eq_inv_mul] at *; simp_rw [← mul_div_assoc, integral_div]]
  · exact (Γ.integral_floorForm_succ C ⟨j, b⟩ _ ξ (hF.lintegral_formMajorant_ne_top Z 0 a
      (by omega))).rec fun i s ↦ s.symm ▸ ⟨i, (by simp [·, Pi.one_def]), (Er a · (.inl rfl))⟩
  as_aux_lemma =>
    -- the top floor is the integral of the top kernel, up to the mean of ψ over L
    obtain ⟨rfl, ⟨i, e⟩, o⟩ := a.eq_of_not_lt' b, hF.toIsStdLevel.floorForm_top_eq_integral Z p q ξ,
      L.isOpen'.measurableSet
    have ⟨I, s⟩ := integral_skew_product (volume.map_sub_left_eq_self <|
      (S.latMiddle _).frameGram ·⁻¹.val 𝔰.top 𝔰.top) (i.mul_prod (((by fun_prop : ContinuousOn
      (P.ψ <| -ξ * ·) L).integrableOn_compact hl).integrable_indicator o)) (by fun_prop [frameGram])
    refine (fun k ↦ ⟨((I.congr k).div_const _).div_const _, .symm ⟨fun u ↦ ?_, ?_⟩⟩)
      (P.ae_isUnit.mono fun | _, ⟨t, rfl⟩ => ?_)
    any_goals simp_rw [← integral_congr_ae k, s, integral_const_mul, integral_mul_const, ← e]
    on_goal 1 =>
      grw [div_right_comm, mul_div_right_comm, norm_div, norm_mul, norm_integral_le_integral_norm,
        Er a u (by left; rfl)]
    iterate 2 simp +contextual [norm_indicator_eq_indicator_norm, o, Pi.one_def, finHeadWeight,
      Measure.real, toReal_eq_zero_iff, hl.measure_ne_top, L.isOpen'.measure_ne_zero _ ⟨0,
      L.zero_mem⟩]
    erw [topKernel, ← integral_indicator (o.preimage (by fun_prop [frameGram]))]
    simp [← integral_const_mul, Set.indicator, mul_sub, mul_right_comm _ _ (P.ψ _),
      ← P.ψ.map_add_eq_mul, correlation, Level.headDensity, prod_range, ne_of_lt]

end GRH
