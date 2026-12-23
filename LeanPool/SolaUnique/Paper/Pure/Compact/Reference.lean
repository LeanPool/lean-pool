/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.Compact.ReferenceNorm
public import LeanPool.SolaUnique.Paper.Pure.Stablem
public import LeanPool.SolaUnique.Paper.Pure.PureEq.UnitBump
public import LeanPool.SolaUnique.Frozen.Solution.IsNeumannBalanced
import LeanPool.SolaUnique.Paper.Prelim.Energylem.Neumann
import LeanPool.SolaUnique.Paper.Prelim.Energylem.Dirichlet
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ProductIdentity
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Compact: Reference -/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Paper

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
variable {p : ℝ} [Fact (1 ≤ p)]

local notation "X" => (Fin n → ℝ)
local notation "W" => SobolevSpace Ω p
local notation "mΩ" => volume.restrict (Ω : Set X)
local notation "pr" => ENNReal.ofReal p
local notation "qr" => ENNReal.ofReal (p / (p - 1))

private theorem energy_of_pairing (P : Problem) (hb : Bornology.IsBounded (Ω : Set X))
    (hL : IsLipschitzDomain (Ω : Set X)) (lam : SignedMeasure ↥(P.carrier Ω))
    (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (h : IsEnergyPairing P Ω hb hL p lam L) :
    IsEnergyMeasure P Ω hb p lam := by
  refine ⟨‖L‖, fun f hf => ?_⟩
  obtain ⟨w, hw, hi, he⟩ := h f hf
  refine ⟨w, hw, hi, ?_⟩
  rw [← he, ← Real.norm_eq_abs]
  exact @ContinuousLinearMap.le_opNorm ℝ ℝ ↥(P.testSubmodule Ω p) ℝ _ _ _ _
    (Submodule.normedSpace _) _ _ _ L w

private theorem zero_energy_pairing (P : Problem) (hb : Bornology.IsBounded (Ω : Set X))
    (hL : IsLipschitzDomain (Ω : Set X)) (lam : SignedMeasure ↥(P.carrier Ω))
    (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (h : IsEnergyPairing P Ω hb hL p lam L) :
    IsEnergyPairing P Ω hb hL p 0 0 := by
  intro f hf
  obtain ⟨w, hw, hi, _⟩ := h f hf
  refine ⟨w, hw, ?_, by simp⟩
  change Integrable _ (0 : SignedMeasure ↥(P.carrier Ω)).variation
  rw [VectorMeasure.variation_zero]
  exact integrable_zero_measure

private theorem exists_reference_bump_dual
    (hb : Bornology.IsBounded (Ω : Set X)) (hp : 1 < p)
    (η : X → ℝ) (hη : IsUnitBump Ω η) :
    ∃ D : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ,
      (∀ w, D w = ∫ x, η x * (w : W).value x ∂mΩ) ∧
        D ⟨oneSobolev Ω hb p, Submodule.mem_top⟩ = 1 := by
  let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  let : Fact (1 ≤ qr) := ⟨ENNReal.one_le_ofReal.2 ((one_le_div (sub_pos.mpr hp)).2 (by linarith))⟩
  let : ENNReal.HolderConjugate qr pr := (Real.HolderConjugate.conjExponent hp).symm.ennrealOfReal
  let proj : W →L[ℝ] Lp ℝ pr mΩ :=
    (WithLp.fstL pr ℝ _ _).comp (sobolevSubmodule Ω p).subtypeL
  obtain ⟨M, hM⟩ := hη.1.continuous.bounded_above_of_compact_support hη.2.1
  have hηLp : MemLp η qr mΩ :=
    (memLp_const M).of_le hη.1.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => by
        exact (hM x).trans (Real.le_norm_self _))
  let ip : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := innerSL ℝ
  let D := (ip.lpPairing mΩ qr pr (hηLp.toLp η)).comp
    (proj.comp (Problem.neumann.testSubmodule Ω p).subtypeL)
  have he (w : ↥(Problem.neumann.testSubmodule Ω p)) : D w = ∫ x, η x * (w : W).value x ∂mΩ := by
    change ip.lpPairing mΩ qr pr (hηLp.toLp η) (proj (w : W)) = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hηLp.coeFn_toLp] with x hx
    change inner ℝ (hηLp.toLp η x) ((w : W).value x) = _
    rw [hx, Real.inner_apply, mul_comm]
  refine ⟨D, he, ?_⟩
  rw [he, ← hη.2.2.2.2]
  apply integral_congr_ae
  have h1 : ⇑(oneSobolev Ω hb p).value =ᵐ[mΩ] fun _ => (1 : ℝ) :=
    (memLp_const (1 : ℝ)).coeFn_toLp
  filter_upwards [h1] with x hx
  rw [hx, mul_one]

private theorem exists_reference_bump_measure
    (hb : Bornology.IsBounded (Ω : Set X)) (η : X → ℝ) (hη : IsUnitBump Ω η) :
    ∃ ρ : SignedMeasure ↥(Problem.neumann.carrier Ω),
      ρ.totalVariation Set.univ = 1 ∧
      (∀ E, MeasurableSet E →
        ρ E = (∫⁻ x in (Subtype.val '' E) ∩ (Ω : Set X), ENNReal.ofReal (η x)).toReal) ∧
      ∀ f : X → ℝ, Continuous f →
        ρ.Integrable (fun x => f (x : X)) ∧
        (∫ᵛ x, f (x : X) ∂<•ρ) = ∫ x, η x * f x ∂mΩ := by
  let d : X → NNReal := fun x => ⟨η x, hη.2.2.2.1 x⟩
  have hd : Measurable d := hη.1.continuous.measurable.subtype_mk
  have hdval : ∀ x, (d x : ENNReal) = ENNReal.ofReal (η x) :=
    fun x => (ENNReal.ofReal_eq_coe_nnreal (hη.2.2.2.1 x)).symm
  let S := Problem.neumann.carrier Ω
  have hS : MeasurableSet S := isClosed_closure.measurableSet
  have hΩS : (Ω : Set X) ⊆ S := subset_closure
  let ρΩ := (mΩ).withDensity (fun x => (d x : ENNReal))
  let ρS : Measure S := ρΩ.comap Subtype.val
  have hρ (E : Set S) (hE : MeasurableSet E) :
      ρS E = ∫⁻ x in (Subtype.val '' E) ∩ (Ω : Set X), ENNReal.ofReal (η x) := by
    have himg := (MeasurableEmbedding.subtype_coe hS).measurableSet_image' hE
    rw [MeasurableEmbedding.comap_apply (MeasurableEmbedding.subtype_coe hS), withDensity_apply
        _ himg]
    rw [Measure.restrict_restrict himg]
    simp only [hdval]
  have hmass : ρS Set.univ = 1 := by
    rw [hρ _ MeasurableSet.univ, Set.image_univ, Subtype.range_coe,
      Set.inter_eq_right.mpr hΩS,
      ← ofReal_integral_eq_lintegral_ofReal
        (hη.1.continuous.integrable_of_hasCompactSupport hη.2.1).restrict
        (ae_of_all _ hη.2.2.2.1), hη.2.2.2.2, ENNReal.ofReal_one]
  let : IsFiniteMeasure ρS := ⟨by rw [hmass]; exact ENNReal.one_lt_top⟩
  refine ⟨ρS.toSignedMeasure, ?_, ?_, ?_⟩
  · rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure, hmass]
  · intro E hE
    rw [Measure.toSignedMeasure_apply_measurable hE, Measure.real, hρ E hE]
  · intro f hf
    have hfc : Continuous fun x : S => f (x : X) := hf.comp continuous_subtype_val
    have hSc : IsCompact S := hb.isCompact_closure
    let : CompactSpace S := isCompact_iff_compactSpace.1 hSc
    constructor
    · change Integrable _ ρS.toSignedMeasure.variation
      rw [Measure.variation_toSignedMeasure]
      exact hfc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · rw [VectorMeasure.integral_toSignedMeasure, integral_subtype_comap hS]
      change (∫ x, f x ∂ρΩ.restrict S) = _
      rw [restrict_withDensity hS, Measure.restrict_restrict hS,
        Set.inter_eq_right.mpr hΩS, integral_withDensity_eq_integral_smul hd]
      rfl

private theorem reference_subcritical_bound (hb : Bornology.IsBounded (Ω : Set X))
    (s : ℝ) (hs : 1 ≤ s) (hsp : s ≤ p) (U H : ℕ → W)
    (hH : ∃ M : ℝ, ∀ j, ‖H j‖ ≤ M)
    (hD : ∃ C : ENNReal, C < ⊤ ∧ ∀ j,
      eLpNorm (⇑(U j - H j).value) (ENNReal.ofReal s) mΩ +
        eLpNorm (⇑(U j - H j).grad) (ENNReal.ofReal s) mΩ ≤ C) :
    (⨆ j, eLpNorm (⇑(U j).value) (ENNReal.ofReal s) mΩ +
      eLpNorm (⇑(U j).grad) (ENNReal.ofReal s) mΩ) < ⊤ := by
  obtain ⟨M, hM⟩ := hH
  obtain ⟨C, hC, hD⟩ := hD
  let d := mΩ Set.univ ^ (1 / (ENNReal.ofReal s).toReal - 1 / (pr).toReal)
  have hd : d ≠ ⊤ := by
    have he : 0 ≤ 1 / (ENNReal.ofReal s).toReal - 1 / (pr).toReal := by
      rw [ENNReal.toReal_ofReal (zero_le_one.trans hs), ENNReal.toReal_ofReal
        (zero_le_one.trans (hs.trans hsp))]
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (zero_lt_one.trans_le hs) hsp)
    apply ENNReal.rpow_ne_top_of_nonneg he
    rw [Measure.restrict_apply_univ]
    exact hb.measure_lt_top.ne
  have hsₑ : 1 ≤ ENNReal.ofReal s := ENNReal.one_le_ofReal.mpr hs
  have hspₑ : ENNReal.ofReal s ≤ pr := ENNReal.ofReal_le_ofReal hsp
  have hTriangle {E : Type} [NormedAddCommGroup E] (a b : Lp E pr mΩ) :
      eLpNorm (⇑a) (ENNReal.ofReal s) mΩ ≤ eLpNorm (⇑(a - b)) (ENNReal.ofReal s) mΩ +
        eLpNorm (⇑b) (ENNReal.ofReal s) mΩ := by
    have hEq : ⇑a =ᵐ[mΩ] ⇑(a - b) + ⇑b := by
      filter_upwards [Lp.coeFn_sub a b] with x hx
      rw [Pi.add_apply, hx, Pi.sub_apply, sub_add_cancel]
    rw [eLpNorm_congr_ae hEq]
    exact eLpNorm_add_le hsₑ
  have hHval (j : ℕ) : eLpNorm (⇑(H j).value) (ENNReal.ofReal s) mΩ ≤ ENNReal.ofReal M * d := by
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hspₑ (Lp.aestronglyMeasurable _)).trans ?_
    rw [← Lp.eNorm_def, ← ofReal_norm]
    gcongr
    exact (WithLp.norm_fst_le _ (H j).1).trans (hM j)
  have hHgrad (j : ℕ) : eLpNorm (⇑(H j).grad) (ENNReal.ofReal s) mΩ ≤ ENNReal.ofReal M * d := by
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hspₑ (Lp.aestronglyMeasurable _)).trans ?_
    rw [← Lp.eNorm_def, ← ofReal_norm]
    gcongr
    exact (WithLp.norm_snd_le _ (H j).1).trans (hM j)
  refine (iSup_le (a := C + (ENNReal.ofReal M * d + ENNReal.ofReal M * d)) fun j => ?_).trans_lt ?_
  · have h := add_le_add (hTriangle (U j).value (H j).value) (hTriangle (U j).grad (H j).grad)
    change _ ≤ (eLpNorm (⇑(U j - H j).value) _ _ + _) +
      (eLpNorm (⇑(U j - H j).grad) _ _ + _) at h
    exact h.trans ((le_of_eq (add_add_add_comm _ _ _ _)).trans
      (add_le_add (hD j) (add_le_add (hHval j) (hHgrad j))))
  · exact ENNReal.add_lt_top.2 ⟨hC, ENNReal.add_lt_top.2
      ⟨(ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd).lt_top,
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd).lt_top⟩⟩

omit [Fact (1 ≤ p)] in
private theorem reference_flux_bound (hb : Bornology.IsBounded (Ω : Set X))
    {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {hν : 0 < ν} {hνΛ : ν < Λ}
    {B : X → X → X} (hB : IsCaratheodory Ω B)
    (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    (U : ℕ → W)
    (hW : ∀ s : ℝ, 1 ≤ s → s < sStar n p hp hpn →
      (⨆ j, eLpNorm (⇑(U j).value) (ENNReal.ofReal s) mΩ +
        eLpNorm (⇑(U j).grad) (ENNReal.ofReal s) mΩ) < ⊤) :
    ∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
      (⨆ j, eLpNorm (fun x => len (B x (WithLp.ofLp ((U j).grad x)))) (ENNReal.ofReal q) mΩ) < ⊤
          := by
  intro q hq hqn
  let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hΛ : 0 ≤ Λ := (hν.trans hνΛ).le
  have hp₁ : 0 < p - 1 := by linarith
  let r := q * (p - 1)
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le hq (by linarith)
  have hrs : r < sStar n p hp hpn := by
    unfold r sStar
    rw [← div_mul_eq_mul_div]
    exact mul_lt_mul_of_pos_right hqn hp₁
  let C := ⨆ j, eLpNorm (⇑(U j).value) (ENNReal.ofReal r) mΩ +
    eLpNorm (⇑(U j).grad) (ENNReal.ofReal r) mΩ
  let N := eLpNorm (fun _ : X => (1 : ℝ)) (ENNReal.ofReal q) mΩ
  have hN : N ≠ ⊤ := (memLp_const (1 : ℝ)).eLpNorm_ne_top
  have hC : C < ⊤ := hW r hr hrs
  have hqr : ENNReal.ofReal q * ENNReal.ofReal (p - 1) = ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_mul (zero_le_one.trans hq)]
  have he : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
  refine (iSup_le (a := ENNReal.ofReal Λ * (N + C ^ (p - 1))) fun j => ?_).trans_lt ?_
  · have hD := Lp.aestronglyMeasurable (U j).grad
    have hF := aestronglyMeasurable_caratheodory_comp hB
      ((PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable hD)
    calc
      _ ≤ eLpNorm (Λ • ((fun _ : X => (1 : ℝ)) +
          fun x => ‖(U j).grad x‖ ^ (p - 1))) (ENNReal.ofReal q) mΩ := by
        apply eLpNorm_mono_ae (continuous_len.comp_aestronglyMeasurable hF)
        filter_upwards [hg] with x hx
        rw [Real.norm_of_nonneg (len_nonneg _), Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          Real.norm_of_nonneg (mul_nonneg hΛ (by positivity)), norm_ofLp_eq_len]
        exact (hx (WithLp.ofLp ((U j).grad x)) 0 0).1
      _ ≤ _ := by
        rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hΛ]
        gcongr
        have h := eLpNorm_add_le (f := fun _ : X => (1 : ℝ))
          (g := fun x => ‖(U j).grad x‖ ^ (p - 1)) (μ := mΩ) he
        rw [eLpNorm_norm_rpow _ hD hp₁, hqr] at h
        apply h.trans
        apply add_le_add_right
        apply ENNReal.rpow_le_rpow _ hp₁.le
        exact le_trans le_add_self (le_iSup (fun i => eLpNorm (⇑(U i).value)
          (ENNReal.ofReal r) mΩ + eLpNorm (⇑(U i).grad) (ENNReal.ofReal r) mΩ) j)
  · exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨hN, ENNReal.rpow_ne_top_of_nonneg hp₁.le hC.ne⟩)).lt_top

private theorem reference_load_bound (P : Problem)
    (ℒ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (ℒs : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (hℒ : Tendsto ℒs atTop (𝓝 ℒ)) :
    ∃ M : ℝ, ∀ j, ‖ℒs j‖ ≤ M := by
  let : NormedSpace ℝ ↥(P.testSubmodule Ω p) := Submodule.normedSpace _
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto ℒs hℒ).exists_norm_le
  exact ⟨M, fun j => hM _ (Set.mem_range_self j)⟩

private theorem reference_pairing_add_bump (hb : Bornology.IsBounded (Ω : Set X))
    (hL : IsLipschitzDomain (Ω : Set X)) (η : X → ℝ)
    (ρ lam : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (D L : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (hD : ∀ w, D w = ∫ x, η x * (w : W).value x ∂mΩ)
    (hρ : ∀ f : X → ℝ, Continuous f →
      ρ.Integrable (fun x => f (x : X)) ∧
        (∫ᵛ x, f (x : X) ∂<•ρ) = ∫ x, η x * f x ∂mΩ)
    (hLlam : IsEnergyPairing .neumann Ω hb hL p lam L) (a : ℝ) :
    IsEnergyPairing .neumann Ω hb hL p (lam + a • ρ) (L + a • D) := by
  intro f hf
  obtain ⟨w, hw, hi, he⟩ := hLlam f hf
  have hfcont : ContDiff ℝ ∞ f := hf
  obtain ⟨hif, hef⟩ := hρ f hfcont.continuous
  refine ⟨w, hw, hi.add_vectorMeasure (hif.smul_vectorMeasure a), ?_⟩
  rw [VectorMeasure.integral_add_vectorMeasure hi (hif.smul_vectorMeasure a),
    VectorMeasure.integral_smul_vectorMeasure, hef]
  change L w + a * D w = _
  rw [he, hD w]
  congr 1
  apply congrArg (a * ·)
  exact integral_congr_ae (hw.mono fun _ hx => congrArg (fun t => η _ * t) hx)

private theorem reference_bump_variation (hb : Bornology.IsBounded (Ω : Set X))
    (ρ lam : SignedMeasure ↥(Problem.neumann.carrier Ω)) (hρ : ρ.totalVariation Set.univ = 1)
    (L : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ) (hL : IsNeumannBalanced Ω hb p lam L) :
    (lam + L ⟨oneSobolev Ω hb p, Submodule.mem_top⟩ • ρ).totalVariation Set.univ ≤
      2 * lam.totalVariation Set.univ := by
  let a := L ⟨oneSobolev Ω hb p, Submodule.mem_top⟩
  have ha : a = -lam Set.univ := eq_neg_of_add_eq_zero_right hL
  have hvar : ‖a‖ₑ ≤ lam.totalVariation Set.univ := by
    rw [ha, eNorm_neg, SignedMeasure.totalVariation_eq_variation]
    exact VectorMeasure.eNorm_measure_le_variation lam Set.univ
  simp only [SignedMeasure.totalVariation_eq_variation] at hρ hvar ⊢
  change (lam + a • ρ).variation Set.univ ≤ 2 * lam.variation Set.univ
  calc
    _ ≤ (lam.variation + (a • ρ).variation) Set.univ := VectorMeasure.variation_add_le _
    _ = lam.variation Set.univ + ‖a‖ₑ := by
      rw [add_apply, VectorMeasure.variation_smul, smul_apply,
        Measure.nnreal_smul_coe_apply, hρ, mul_one, eNorm_eq_nnNorm]
    _ ≤ _ := by
      rw [two_mul]
      exact add_le_add le_rfl hvar

private theorem reference_neumann_existence
    (hb : Bornology.IsBounded (Ω : Set X)) (hc : IsConnected (Ω : Set X))
    (hL : IsLipschitzDomain (Ω : Set X)) {hp : 2 < p} {hpn : p < n}
    {ν Λ : ℝ} {hν : 0 < ν} {hνΛ : ν < Λ}
    {B : X → X → X} (hB : IsCaratheodory Ω B) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    (F : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (hF : F ⟨oneSobolev Ω hb p, Submodule.mem_top⟩ = 0)
    (hzero : IsEnergyPairing .neumann Ω hb hL p 0 0) :
    ∃ H : W, (∫ x, H.value x ∂mΩ) = 0 ∧
      IsEnergySolutionFor .neumann Ω hb hL p hp hpn ν Λ hν hνΛ B hB hg 0
        (energy_of_pairing .neumann hb hL 0 0 hzero) F H ∧
      ∀ w : ↥(Problem.neumann.testSubmodule Ω p),
        (∫ x, dot (B x (WithLp.ofLp (H.grad x))) (WithLp.ofLp ((w : W).grad x)) ∂mΩ) = F w := by
  let e : ↥(Problem.neumann.testSubmodule Ω p) ≃L[ℝ] W := Submodule.topContEquiv
  let F' := F.comp e.symm.toContinuousLinearMap
  have hF' : F' (oneSobolev Ω hb p) = 0 := hF
  obtain ⟨H, ⟨hmean, hEq⟩, _⟩ :=
    ((energylem.neumann Ω p hb hc hL hp hpn ν Λ hν hνΛ B hB hg F').1 hF').1
  have hEqTest (w : ↥(Problem.neumann.testSubmodule Ω p)) :
      (∫ x, dot (B x (WithLp.ofLp (H.grad x))) (WithLp.ofLp ((w : W).grad x)) ∂mΩ) = F w := by
    have hew : e w = (w : W) := rfl
    have hr := hEq (e w)
    change (∫ x, dot (B x (WithLp.ofLp (H.grad x)))
      (WithLp.ofLp ((e w).grad x)) ∂mΩ) = F (e.symm (e w)) at hr
    rw [ContinuousLinearEquiv.symm_apply_apply, hew] at hr
    exact hr
  refine ⟨H, hmean, ⟨0, hzero, fun w => ⟨?_, ?_⟩⟩, hEqTest⟩
  · let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
    have hgrow : ∀ᵐ x ∂mΩ, ∀ z, len (B x z) ≤ Λ * (1 + len z ^ (p - 1)) := by
      filter_upwards [hg] with x hx z
      exact (hx z 0 0).1
    have hf := memLp_flux (one_lt_two.trans hp) hB.1 hB.2 (memLp_const (1 : ℝ)) hgrow
      (Lp.memLp H.grad)
    exact DMOP.DE1_integrable_dot (one_lt_two.trans hp)
      ((EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp' hf)
      (memSobolev_of_sobolevSpace (w : W)).2.1
  · simpa only [zero_apply, zero_add] using hEqTest w

private theorem dirichlet_reference_equations {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hB : IsCaratheodory Ω B) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ) (ℒs : ℕ →
        ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
    (lams : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hlams : ∀ j, IsEnergyMeasure .dirichlet Ω hΩb p (lams j))
    (U : ℕ → SobolevSpace Ω p)
    (hU : ∀ j, IsEnergySolutionFor .dirichlet Ω hΩb hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth (lams j)
      (hlams j) (ℒs j) (U j))
    (hℒ : Tendsto ℒs atTop (𝓝 ℒ)) :
    ∃ (H : ℕ → SobolevSpace Ω p) (h0 : IsEnergyMeasure .dirichlet Ω hΩb p 0),
      (∀ j, IsEnergySolutionFor .dirichlet Ω hΩb hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth
        0 h0 (ℒs j) (H j)) ∧
      (∀ j, (Submodule.Quotient.mk (H j) : TraceSpace Ω hΩb hΩL p) = Submodule.Quotient.mk (U j)) ∧
      (∃ R : ℝ, ∀ j, ‖ℒs j‖ ≤ R) ∧
      ∀ j (w : ↥(Problem.dirichlet.testSubmodule Ω p)),
        (∫ x in (Ω : Set (Fin n → ℝ)), dot (B x (WithLp.ofLp ((H j).grad x)))
          (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))) = ℒs j w := by
  classical
  obtain ⟨L, hL, _⟩ := hU 0
  have hZeroPair := zero_energy_pairing .dirichlet hΩb hΩL (lams 0) L hL
  let h0 := energy_of_pairing .dirichlet hΩb hΩL 0 0 hZeroPair
  let g (j : ℕ) : TraceSpace Ω hΩb hΩL p := Submodule.Quotient.mk (U j)
  choose H hHg hHEq using fun j =>
    ((energylem.dirichlet Ω p hΩb hΩc hΩL hp hpn ν Λ hν hνΛ B hB hgrowth (ℒs j) (g j)).2).exists
  have hEq (j : ℕ) (w : ↥(Problem.dirichlet.testSubmodule Ω p)) :
      Integrable (fun x => dot (B x (WithLp.ofLp ((H j).grad x)))
        (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      (∫ x in (Ω : Set (Fin n → ℝ)), dot (B x (WithLp.ofLp ((H j).grad x)))
        (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))) = ℒs j w := hHEq j w
  refine ⟨H, h0, ?_, hHg, reference_load_bound .dirichlet ℒ ℒs hℒ, fun j w => (hEq j w).2⟩
  intro j
  refine ⟨0, hZeroPair, fun w => ⟨(hEq j w).1, ?_⟩⟩
  rw [zero_apply, zero_add]
  exact (hEq j w).2

private theorem corrected_load_norm_bound {V : Type} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (L D : V →L[ℝ] ℝ) (one : V) {M : ℝ} (hM : ‖L‖ ≤ M) :
    ‖L - L one • D‖ ≤ M + M * ‖one‖ * ‖D‖ := by
  refine (norm_sub_le L (L one • D)).trans ?_
  rw [norm_smul]
  exact add_le_add hM (mul_le_mul_of_nonneg_right
    ((L.le_opNorm one).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))) (norm_nonneg _))

private theorem corrected_load_norm_bound_all
    (L : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (D : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (one : ↥(Problem.neumann.testSubmodule Ω p)) {M : ℝ} (hM : ∀ j, ‖L j‖ ≤ M) :
    ∃ R : ℝ, ∀ j, ‖L j - L j one • D‖ ≤ R := by
  let : NormedSpace ℝ ↥(Problem.neumann.testSubmodule Ω p) := Submodule.normedSpace _
  exact ⟨M + M * ‖one‖ * ‖D‖, fun j =>
    @corrected_load_norm_bound _ _ (Submodule.normedSpace _) (L j) D one M (hM j)⟩

private theorem corrected_energy_equation
    (hb : Bornology.IsBounded (Ω : Set X)) (hL : IsLipschitzDomain (Ω : Set X))
    (B : X → X → X) (U : W)
    (lam ρ : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (L M D : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (a : ℝ) (hPair : IsEnergyPairing .neumann Ω hb hL p (lam + a • ρ) (M + a • D))
    (hEq : ∀ w : ↥(Problem.neumann.testSubmodule Ω p),
      let f := fun x => dot (B x (WithLp.ofLp (U.grad x))) (WithLp.ofLp ((w : W).grad x))
      Integrable f mΩ ∧ (∫ x, f x ∂mΩ) = M w + L w) :
    SatisfiesEnergyEquation .neumann Ω hb hL p B (lam + a • ρ) (L - a • D) U := by
  refine ⟨M + a • D, hPair, fun w => ⟨(hEq w).1, (hEq w).2.trans ?_⟩⟩
  change M w + L w = M w + a * D w + (L w - a * D w)
  ring

private theorem neumann_reference_equations {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hB : IsCaratheodory Ω B) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ) (ℒs : ℕ → ↥(Problem.neumann.testSubmodule
        Ω p) →L[ℝ] ℝ)
    (lams : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
    (hlams : ∀ j, IsEnergyMeasure .neumann Ω hΩb p (lams j))
    (U : ℕ → SobolevSpace Ω p)
    (hU : ∀ j, IsEnergySolutionFor .neumann Ω hΩb hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth (lams j)
      (hlams j) (ℒs j) (U j))
    (hℒ : Tendsto ℒs atTop (𝓝 ℒ))
    (hBalance : ∀ j, IsNeumannBalanced Ω hΩb p (lams j) (ℒs j))
    (η₀ : (Fin n → ℝ) → ℝ) (hη₀ : IsUnitBump Ω η₀) :
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    let one : ↥(Problem.neumann.testSubmodule Ω p) := ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩
    ∃ (H : ℕ → SobolevSpace Ω p)
      (F : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
      (m : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
      (h0 : IsEnergyMeasure .neumann Ω hΩb p 0) (hm : ∀ j, IsEnergyMeasure .neumann Ω hΩb p (m j)),
      (∀ j, IsEnergySolutionFor .neumann Ω hΩb hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth 0 h0 (F j)
          (H j)) ∧
      (∀ j, IsEnergySolutionFor .neumann Ω hΩb hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth (m j)
        (hm j) (F j) (U j)) ∧
      (∀ j w, F j w = ℒs j w - ℒs j one * ∫ x, η₀ x * (w : SobolevSpace Ω p).value x ∂μ) ∧
      (∀ j, F j one = 0) ∧
      (∀ j, ∫ x, (H j).value x ∂μ = 0) ∧
      (∃ ρ : SignedMeasure ↥(Problem.neumann.carrier Ω),
        (∀ E, MeasurableSet E → ρ E =
          (∫⁻ x in Subtype.val '' E ∩ (Ω : Set (Fin n → ℝ)), ENNReal.ofReal (η₀ x)).toReal) ∧
        (∀ j, m j = lams j + ℒs j one • ρ)) ∧
      (∀ j, (m j).totalVariation Set.univ ≤ 2 * (lams j).totalVariation Set.univ) ∧
      (∃ R : ℝ, ∀ j, ‖F j‖ ≤ R) ∧
      (∀ j (w : ↥(Problem.neumann.testSubmodule Ω p)),
        (∫ x, dot (B x (WithLp.ofLp ((H j).grad x)))
          (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)) ∂μ) = F j w) := by
  classical
  intro μ one
  have hp₁ : 1 < p := one_lt_two.trans hp
  let L (j : ℕ) := Classical.choose (hU j)
  have hL (j : ℕ) := (Classical.choose_spec (hU j)).1
  have hEq (j : ℕ) := (Classical.choose_spec (hU j)).2
  have hZeroPair := zero_energy_pairing .neumann hΩb hΩL (lams 0) (L 0) (hL 0)
  let h0 := energy_of_pairing .neumann hΩb hΩL 0 0 hZeroPair
  have hLoadBound := reference_load_bound .neumann ℒ ℒs hℒ
  let M := hLoadBound.choose
  have hM := hLoadBound.choose_spec
  have hBumpD := exists_reference_bump_dual hΩb hp₁ η₀ hη₀
  let D := hBumpD.choose
  have hD := hBumpD.choose_spec.1
  have hD1 := hBumpD.choose_spec.2
  have hRho := exists_reference_bump_measure hΩb η₀ hη₀
  let ρ := hRho.choose
  have hρmass := hRho.choose_spec.1
  have hρsets := hRho.choose_spec.2.1
  have hρint := hRho.choose_spec.2.2
  have hDone : D one = 1 := hD1
  let F := fun j => ℒs j - ℒs j one • D
  let m := fun j => lams j + ℒs j one • ρ
  have hF (j : ℕ) : F j one = 0 := by
    change ℒs j one - ℒs j one * D one = 0
    exact (congrArg (fun r : ℝ => ℒs j one - ℒs j one * r) hDone).trans
      (sub_eq_zero.mpr (mul_one (ℒs j one)).symm)
  have hPair (j : ℕ) := reference_pairing_add_bump hΩb hΩL η₀ ρ (lams j) D (L j)
    hD hρint (hL j) (ℒs j one)
  have hm (j : ℕ) := energy_of_pairing .neumann hΩb hΩL (m j) _ (hPair j)
  have hEx (j : ℕ) := reference_neumann_existence hΩb hΩc hΩL hB hgrowth (F j) (hF j) hZeroPair
  let H (j : ℕ) := (hEx j).choose
  have hMean (j : ℕ) := (hEx j).choose_spec.1
  have hSol (j : ℕ) := (hEx j).choose_spec.2.1
  have hESol (j : ℕ) := (hEx j).choose_spec.2.2
  have hCorrect (j : ℕ) : SatisfiesEnergyEquation .neumann Ω hΩb hΩL p B (m j) (F j) (U j) :=
    corrected_energy_equation hΩb hΩL B (U j) (lams j) ρ (ℒs j) (L j) D (ℒs j one) (hPair j) (hEq j)
  have hVar (j : ℕ) : (m j).totalVariation Set.univ ≤ 2 * (lams j).totalVariation Set.univ :=
    reference_bump_variation hΩb ρ (lams j) hρmass (ℒs j) (hBalance j)
  have hBound : ∃ R : ℝ, ∀ j, ‖F j‖ ≤ R := corrected_load_norm_bound_all (Ω := Ω) (p := p) ℒs D
      one (M := M) hM
  exact ⟨H, F, m, h0, hm, hSol, hCorrect,
    fun j w => congrArg (fun r : ℝ => ℒs j w - ℒs j one * r) (hD w),
    hF, hMean, ⟨ρ, hρsets, fun _ => rfl⟩, hVar, hBound, hESol⟩

private theorem reference_estimates {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ) (P : Problem)
    (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hB : IsCaratheodory Ω B) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    (lams : ℕ → SignedMeasure ↥(P.carrier Ω))
    (hTV : (⨆ j, (lams j).totalVariation Set.univ) < ⊤)
    (U H : ℕ → SobolevSpace Ω p) (F : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (m : ℕ → SignedMeasure ↥(P.carrier Ω))
    (h0 : IsEnergyMeasure P Ω hΩb p 0) (hm : ∀ j, IsEnergyMeasure P Ω hΩb p (m j))
    (hHsol : ∀ j, IsEnergySolutionFor P Ω hΩb hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth 0 h0 (F j) (H j))
    (hUsol : ∀ j, IsEnergySolutionFor P Ω hΩb hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth (m j)
      (hm j) (F j) (U j))
    (hNorm : ∃ M : ℝ, ∀ j, ‖H j‖ ≤ M)
    (hStableP : ∀ j : ℕ, match P with
      | .dirichlet =>
        (Submodule.Quotient.mk (U j) : TraceSpace Ω hΩb hΩL p) = Submodule.Quotient.mk (H j)
      | .neumann =>
        (∫ x in (Ω : Set (Fin n → ℝ)), (U j).value x) = 0 ∧
        (∫ x in (Ω : Set (Fin n → ℝ)), (H j).value x) = 0)
    (hVar : ∀ j, (m j).totalVariation Set.univ ≤ 2 * (lams j).totalVariation Set.univ) :
      (∀ s : ℝ, 1 ≤ s → s < sStar n p hp hpn → ∃ c : ℝ, 0 < c ∧
        ∀ j, eLpNorm (⇑(U j - H j).value) (ENNReal.ofReal s)
            (volume.restrict (Ω : Set (Fin n → ℝ))) +
          eLpNorm (⇑(U j - H j).grad) (ENNReal.ofReal s)
            (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
          ENNReal.ofReal (c * ((lams j).totalVariation Set.univ).toReal ^ (1 / (p - 1)))) ∧
      (∀ s : ℝ, 1 ≤ s → s < sStar n p hp hpn →
        (⨆ j, eLpNorm (⇑(U j).value) (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))) +
          eLpNorm (⇑(U j).grad) (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ)))) < ⊤) ∧
      ∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
        (⨆ j, eLpNorm (fun x => len (B x (WithLp.ofLp ((U j).grad x)))) (ENNReal.ofReal q)
          (volume.restrict (Ω : Set (Fin n → ℝ)))) < ⊤ := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have hap : 0 ≤ 1 / (p - 1) := div_nonneg zero_le_one (by linarith)
  have hDiff (s : ℝ) (hs : 1 ≤ s) (hss : s < sStar n p hp hpn) :
      ∃ c : ℝ, 0 < c ∧ ∀ j,
        eLpNorm (⇑(U j - H j).value) (ENNReal.ofReal s) μ +
        eLpNorm (⇑(U j - H j).grad) (ENNReal.ofReal s) μ ≤
          ENNReal.ofReal (c * ((lams j).totalVariation Set.univ).toReal ^ (1 / (p - 1))) := by
    obtain ⟨c, hc, hS⟩ := stablem Ω hΩb hΩc hΩL p hp hpn ν hν s hs hss
    refine ⟨c * 2 ^ (1 / (p - 1)), mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _), fun j => ?_⟩
    have h := (hS P Λ hνΛ B hB hgrowth (F j) (m j) 0 (hm j) h0 (U j) (H j)
      (hUsol j) (hHsol j) (by cases P <;> exact hStableP j)).2
    have hv := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)) (hVar j)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hv
    have hvp := Real.rpow_le_rpow ENNReal.toReal_nonneg hv hap
    rw [Real.mul_rpow (by norm_num) ENNReal.toReal_nonneg] at hvp
    rw [sub_zero] at h
    exact (le_add_self.trans h).trans (ENNReal.ofReal_le_ofReal (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hvp hc.le))
  have hW (s : ℝ) (hs : 1 ≤ s) (hss : s < sStar n p hp hpn) :
      (⨆ j, eLpNorm (⇑(U j).value) (ENNReal.ofReal s) μ +
        eLpNorm (⇑(U j).grad) (ENNReal.ofReal s) μ) < ⊤ := by
    obtain ⟨c, hc, hD⟩ := hDiff s hs hss
    refine reference_subcritical_bound hΩb s hs (hss.trans (sStar_spec n p hp hpn).2).le U H
      hNorm ⟨ENNReal.ofReal (c * (⨆ j, (lams j).totalVariation Set.univ).toReal ^ (1 / (p - 1))),
        ENNReal.ofReal_lt_top, fun j => (hD j).trans ?_⟩
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ENNReal.toReal_nonneg
        (ENNReal.toReal_mono hTV.ne (le_iSup (fun i => (lams i).totalVariation Set.univ) j))
            hap) hc.le
  exact ⟨hDiff, hW, reference_flux_bound hΩb hB hgrowth U hW⟩

private theorem neumann_reference {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hB : IsCaratheodory Ω B) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ) (ℒs : ℕ → ↥(Problem.neumann.testSubmodule
        Ω p) →L[ℝ] ℝ)
    (lams : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
    (hlams : ∀ j, IsEnergyMeasure .neumann Ω hΩb p (lams j))
    (U : ℕ → SobolevSpace Ω p)
    (hU : ∀ j, IsEnergySolutionFor .neumann Ω hΩb hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth (lams j)
      (hlams j) (ℒs j) (U j))
    (hTV : (⨆ j, (lams j).totalVariation Set.univ) < ⊤)
    (hℒ : Tendsto ℒs atTop (𝓝 ℒ))
    (hBal : ∀ j, IsNeumannBalanced Ω hΩb p (lams j) (ℒs j))
    (hMean : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (U j).value x = 0)
    (η₀ : (Fin n → ℝ) → ℝ) (hη₀ : IsUnitBump Ω η₀) :
    ∃ (H : ℕ → SobolevSpace Ω p) (F : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
      (m : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
      (h0 : IsEnergyMeasure .neumann Ω hΩb p 0) (hm : ∀ j, IsEnergyMeasure .neumann Ω hΩb p (m j)),
      (∀ j, IsEnergySolutionFor .neumann Ω hΩb hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth 0 h0 (F j)
          (H j)) ∧
      (∀ j, IsEnergySolutionFor .neumann Ω hΩb hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth (m j)
        (hm j) (F j) (U j)) ∧
      (let one : ↥(Problem.neumann.testSubmodule Ω p) := ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩;
          (∀ j w, F j w = ℒs j w - ℒs j one *
            ∫ x in (Ω : Set (Fin n → ℝ)), η₀ x * (w : SobolevSpace Ω p).value x) ∧
          (∀ j, F j one = 0) ∧
          (∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (H j).value x = 0) ∧
          ∃ ρ : SignedMeasure ↥(Problem.neumann.carrier Ω),
            (∀ E, MeasurableSet E → ρ E =
              (∫⁻ x in Subtype.val '' E ∩ (Ω : Set (Fin n → ℝ)), ENNReal.ofReal (η₀ x)).toReal) ∧
            (∀ j, m j = lams j + ℒs j one • ρ) ∧
            ∀ j, (m j).totalVariation Set.univ ≤ 2 * (lams j).totalVariation Set.univ) ∧
      (∃ M : ℝ, ∀ j, ‖H j‖ ≤ M) ∧
      (∀ s : ℝ, 1 ≤ s → s < sStar n p hp hpn → ∃ c : ℝ, 0 < c ∧
        ∀ j, eLpNorm (⇑(U j - H j).value) (ENNReal.ofReal s)
            (volume.restrict (Ω : Set (Fin n → ℝ))) +
          eLpNorm (⇑(U j - H j).grad) (ENNReal.ofReal s)
            (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
          ENNReal.ofReal (c * ((lams j).totalVariation Set.univ).toReal ^ (1 / (p - 1)))) ∧
      (∀ s : ℝ, 1 ≤ s → s < sStar n p hp hpn →
        (⨆ j, eLpNorm (⇑(U j).value) (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))) +
          eLpNorm (⇑(U j).grad) (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ)))) < ⊤) ∧
      ∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
        (⨆ j, eLpNorm (fun x => len (B x (WithLp.ofLp ((U j).grad x)))) (ENNReal.ofReal q)
          (volume.restrict (Ω : Set (Fin n → ℝ)))) < ⊤ := by
  obtain ⟨H, F, m, h0, hm, hHsol, hUsol, hFform, hFone, hHmean, ⟨ρ, hρsets, hρform⟩, hVar, hFn,
      hHEq⟩ :=
    neumann_reference_equations Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth
      ℒ ℒs lams hlams U hU hℒ hBal η₀ hη₀
  have hHn := lem_compact.reference_norm Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ .neumann
    B hB hgrowth F H hFn hHEq ⟨hFone, hHmean⟩
  have hb := reference_estimates Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ .neumann B hB hgrowth lams hTV
    U H F m h0 hm hHsol hUsol hHn (fun j => ⟨hMean j, hHmean j⟩) hVar
  exact ⟨H, F, m, h0, hm, hHsol, hUsol, ⟨hFform, hFone, hHmean, ρ, hρsets, hρform, hVar⟩, hHn, hb⟩

/-- `lem:compact#reference`: choose the reference solutions, correct the
Neumann loads and residual measures with the fixed bump, and obtain the comparison and (cp1)
bounds. -/
theorem lem_compact.reference {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ) (P : Problem)
    (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hB : IsCaratheodory Ω B) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    (ℒ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (ℒs : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (lams : ℕ → SignedMeasure ↥(P.carrier Ω))
    (hlams : ∀ j, IsEnergyMeasure P Ω hΩb p (lams j))
    (U : ℕ → SobolevSpace Ω p)
    (hU : ∀ j, IsEnergySolutionFor P Ω hΩb hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth (lams j)
      (hlams j) (ℒs j) (U j))
    (hTV : (⨆ j, (lams j).totalVariation Set.univ) < ⊤)
    (hℒ : Tendsto ℒs atTop (𝓝 ℒ))
    (hP : match P, lams, ℒs with
      | .dirichlet, _, _ =>
          ∃ M : ℝ, ∀ j, ‖(Submodule.Quotient.mk (U j) : TraceSpace Ω hΩb hΩL p)‖ ≤ M
      | .neumann, lams, ℒs =>
          (∀ j, IsNeumannBalanced Ω hΩb p (lams j) (ℒs j)) ∧
            ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (U j).value x = 0)
    (η₀ : (Fin n → ℝ) → ℝ) (hη₀ : P = .neumann → IsUnitBump Ω η₀) :
    ∃ (H : ℕ → SobolevSpace Ω p) (F : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
      (m : ℕ → SignedMeasure ↥(P.carrier Ω))
      (h0 : IsEnergyMeasure P Ω hΩb p 0) (hm : ∀ j, IsEnergyMeasure P Ω hΩb p (m j)),
      (∀ j, IsEnergySolutionFor P Ω hΩb hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth 0 h0 (F j) (H j)) ∧
      (∀ j, IsEnergySolutionFor P Ω hΩb hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth (m j)
        (hm j) (F j) (U j)) ∧
      (match P, F, m, lams, ℒs with
        | .dirichlet, F, m, lams, ℒs =>
          F = ℒs ∧ m = lams ∧ ∀ j,
            (Submodule.Quotient.mk (H j) : TraceSpace Ω hΩb hΩL p) = Submodule.Quotient.mk (U j)
        | .neumann, F, m, lams, ℒs =>
          let one : ↥(Problem.neumann.testSubmodule Ω p) := ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩
          (∀ j w, F j w = ℒs j w - ℒs j one *
            ∫ x in (Ω : Set (Fin n → ℝ)), η₀ x * (w : SobolevSpace Ω p).value x) ∧
          (∀ j, F j one = 0) ∧
          (∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (H j).value x = 0) ∧
          ∃ ρ : SignedMeasure ↥(Problem.neumann.carrier Ω),
            (∀ E, MeasurableSet E → ρ E =
              (∫⁻ x in Subtype.val '' E ∩ (Ω : Set (Fin n → ℝ)), ENNReal.ofReal (η₀ x)).toReal) ∧
            (∀ j, m j = lams j + ℒs j one • ρ) ∧
            ∀ j, (m j).totalVariation Set.univ ≤ 2 * (lams j).totalVariation Set.univ) ∧
      (∃ M : ℝ, ∀ j, ‖H j‖ ≤ M) ∧
      (∀ s : ℝ, 1 ≤ s → s < sStar n p hp hpn → ∃ c : ℝ, 0 < c ∧
        ∀ j, eLpNorm (⇑(U j - H j).value) (ENNReal.ofReal s)
            (volume.restrict (Ω : Set (Fin n → ℝ))) +
          eLpNorm (⇑(U j - H j).grad) (ENNReal.ofReal s)
            (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
          ENNReal.ofReal (c * ((lams j).totalVariation Set.univ).toReal ^ (1 / (p - 1)))) ∧
      (∀ s : ℝ, 1 ≤ s → s < sStar n p hp hpn →
        (⨆ j, eLpNorm (⇑(U j).value) (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))) +
          eLpNorm (⇑(U j).grad) (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ)))) < ⊤) ∧
      ∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
        (⨆ j, eLpNorm (fun x => len (B x (WithLp.ofLp ((U j).grad x)))) (ENNReal.ofReal q)
          (volume.restrict (Ω : Set (Fin n → ℝ)))) < ⊤ := by
  cases P with
  | dirichlet =>
    obtain ⟨H, h0, hHsol, hTrace, hFn, hHEq⟩ :=
      dirichlet_reference_equations Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth ℒ ℒs lams
          hlams U hU hℒ
    obtain ⟨R, hR⟩ := hP
    have hTraceBound : ∃ M : ℝ, ∀ j, ‖(Submodule.Quotient.mk (H j) : TraceSpace Ω hΩb hΩL p)‖ ≤ M :=
      ⟨R, fun j => by rw [hTrace j]; exact hR j⟩
    have hHn := lem_compact.reference_norm Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ .dirichlet
      B hB hgrowth ℒs H hFn hHEq hTraceBound
    have hVar (j : ℕ) : (lams j).totalVariation Set.univ ≤ 2 * (lams j).totalVariation Set.univ
        := by
      rw [two_mul]
      exact le_self_add
    have hb := reference_estimates Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ .dirichlet B hB hgrowth
        lams hTV
      U H ℒs lams h0 hlams hHsol hU hHn (fun j => (hTrace j).symm) hVar
    exact ⟨H, ℒs, lams, h0, hlams, hHsol, hU, ⟨rfl, rfl, hTrace⟩, hHn, hb⟩
  | neumann =>
    exact neumann_reference Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth
      ℒ ℒs lams hlams U hU hTV hℒ hP.1 hP.2 η₀ (hη₀ rfl)

end PLaplace.Paper

end
