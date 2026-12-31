/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module


public import LeanPool.SolaUnique.Paper.Prelim.Centerlem
public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents
public import LeanPool.SolaUnique.Library.Common.Flux
public import LeanPool.SolaUnique.Paper.Prelim.Energylem.Dirichlet
public import LeanPool.SolaUnique.Paper.Pure.BdryE
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
public import LeanPool.SolaUnique.Library.Common.Sobolev.EnergyNorms
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
public import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Levels.MeasureTests
public import LeanPool.SolaUnique.Library.DMOP.ReverseLevels.Tail
public import LeanPool.SolaUnique.Library.Sobolev.Product.CompactSupport
public import LeanPool.SolaUnique.Library.Sobolev.Product.Multiplier

/-! # prop:lift#boundary-flux

Cut off both Jordan parts with the same smooth weight. Compare the resulting
solutions with the centered zero-load solutions on a single boundary neighborhood.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Paper.prop_lift

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
  {p : ℝ} [Fact (1 ≤ p)]


private theorem cut_pos {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (θ : X → ℝ) (hm : Measurable θ) (hb : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1) :
    ∃ P Q : FiniteMeasure X,
      (P : Measure X) = μ.withDensity (fun x => ENNReal.ofReal (θ x)) ∧
      (Q : Measure X) = μ.withDensity (fun x => ENNReal.ofReal (1 - θ x)) ∧
      (P : Measure X) + (Q : Measure X) = μ ∧ (P : Measure X) ≤ μ ∧ (Q : Measure X) ≤ μ := by
  let f := fun x => ENNReal.ofReal (θ x)
  let g := fun x => ENNReal.ofReal (1 - θ x)
  have he : f + g = 1 := by
    funext x
    rw [Pi.add_apply, Pi.one_apply]
    unfold f g
    rw [← ENNReal.ofReal_add (hb x).1 (sub_nonneg.mpr (hb x).2), add_sub_cancel, ENNReal.ofReal_one]
  have h : μ.withDensity f + μ.withDensity g = μ := by
    rw [← withDensity_add_left hm.ennreal_ofReal, he, withDensity_one]
  have ha : μ.withDensity f ≤ μ := (le_add_of_nonneg_right bot_le).trans_eq h
  have hc : μ.withDensity g ≤ μ := (le_add_of_nonneg_left bot_le).trans_eq h
  exact ⟨⟨_, isFiniteMeasure_of_le _ ha⟩, ⟨_, isFiniteMeasure_of_le _ hc⟩, rfl, rfl, h, ha, hc⟩

private theorem weighted_zero {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {S : Set X} (hs : MeasurableSet S) (hf : ∀ x ∈ S, f x = 0) :
    μ.withDensity (fun x => ENNReal.ofReal (f x)) S = 0 := by
  rw [withDensity_apply _ hs]
  rw [← lintegral_zero_fun (μ := μ.restrict S)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs] with x hx
  simp only [hf x hx, ENNReal.ofReal_zero, Pi.zero_apply]

private theorem cut_measure {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] (α : SignedMeasure X) (θ : X → ℝ)
    (ht : Continuous θ) (hb : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1)
    {K S : Set X} (hK : MeasurableSet K) (hS : MeasurableSet S)
    (h1 : ∀ x ∈ K, θ x = 1) (h0 : ∀ x ∉ S, θ x = 0) :
    ∃ γ : SignedMeasure X,
      (∀ E, MeasurableSet E → γ E = ∫ᵛ x in E, θ x ∂<•α) ∧
      γ.totalVariation ≤ α.totalVariation ∧ γ.totalVariation Sᶜ = 0 ∧
      (α - γ).totalVariation Set.univ ≤ α.totalVariation Kᶜ ∧
      ∀ φ : X → ℝ, Continuous φ → (∃ C, ∀ x, ‖φ x‖ ≤ C) →
        γ.Integrable φ ∧ (∫ᵛ x, φ x ∂<•γ) = ∫ᵛ x, θ x * φ x ∂<•α := by
  let P := α.toJordanDecomposition.posPart
  let Q := α.toJordanDecomposition.negPart
  have ha : P.toSignedMeasure - Q.toSignedMeasure = α :=
    SignedMeasure.toSignedMeasure_toJordanDecomposition α
  obtain ⟨A, B, hA, hB, hAB, hAP, hBP⟩ := cut_pos P θ ht.measurable hb
  obtain ⟨C, D, hC, hD, hCD, hCQ, hDQ⟩ := cut_pos Q θ ht.measurable hb
  let γ := (A : Measure X).toSignedMeasure - (C : Measure X).toSignedMeasure
  have hγ : γ.totalVariation ≤ (A : Measure X) + (C : Measure X) := by
    rw [SignedMeasure.totalVariation_eq_variation]
    exact VectorMeasure.variation_sub_le.trans (by simp)
  have hd : (α - γ).totalVariation ≤ (B : Measure X) + (D : Measure X) := by
    have e : α - γ = (B : Measure X).toSignedMeasure - (D : Measure X).toSignedMeasure := by
      have eP := Measure.toSignedMeasure_eq_toSignedMeasure_iff.mpr hAB
      have eQ := Measure.toSignedMeasure_eq_toSignedMeasure_iff.mpr hCD
      rw [← ha, ← eP, ← eQ, Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
      unfold γ
      abel
    rw [e, SignedMeasure.totalVariation_eq_variation]
    exact VectorMeasure.variation_sub_le.trans (by simp)
  refine ⟨γ, ?_, hγ.trans (add_le_add hAP hCQ), ?_, ?_, ?_⟩
  · intro E hE
    have hP : P.toSignedMeasure.Integrable θ := by
      change Integrable θ P.toSignedMeasure.variation
      rw [Measure.variation_toSignedMeasure]
      exact (integrable_const 1).mono' ht.aestronglyMeasurable
        (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hb x).1]; exact (hb x).2)
    have hQ : Q.toSignedMeasure.Integrable θ := by
      change Integrable θ Q.toSignedMeasure.variation
      rw [Measure.variation_toSignedMeasure]
      exact (integrable_const 1).mono' ht.aestronglyMeasurable
        (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hb x).1]; exact (hb x).2)
    rw [← VectorMeasure.integral_indicator hE, ← ha,
      VectorMeasure.integral_sub_vectorMeasure (hP.indicator hE) (hQ.indicator hE),
      VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure,
      integral_indicator hE, integral_indicator hE]
    unfold γ
    rw [sub_apply, Measure.toSignedMeasure_apply_measurable hE,
      Measure.toSignedMeasure_apply_measurable hE, hA, hC]
    simp only [measureReal_def, withDensity_apply _ hE,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => (hb x).1)
        ht.aestronglyMeasurable]
  · refine nonpos_iff_eq_zero.mp ((hγ Sᶜ).trans ?_)
    rw [add_apply, hA, hC, weighted_zero hS.compl h0, weighted_zero hS.compl h0, add_zero]
  · have hZ : (α - γ).totalVariation K = 0 := by
      have hh : ∀ x ∈ K, 1 - θ x = 0 := fun x hx => sub_eq_zero.mpr (h1 x hx).symm
      refine nonpos_iff_eq_zero.mp ((hd K).trans ?_)
      rw [add_apply, hB, hD, weighted_zero hK hh, weighted_zero hK hh, add_zero]
    rw [← measure_add_measure_compl (μ := (α - γ).totalVariation) hK, hZ, zero_add]
    exact (hd.trans (add_le_add hBP hDQ)) _
  · rintro φ hφ ⟨M, hM⟩
    obtain ⟨hi, he⟩ := DMOP.DL1_integral_jordan (A : Measure X) (C : Measure X) hφ
      (fun x => (Real.norm_eq_abs _).symm.le.trans (hM x))
    refine ⟨hi, ?_⟩
    have he' := (DMOP.DL1_integral_jordan P Q (f := fun x => θ x * φ x) (ht.mul hφ) (C := M) (by
      intro x
      rw [← Real.norm_eq_abs, norm_mul, Real.norm_of_nonneg (hb x).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hb x).2).trans (hM x))).2
    rw [ha] at he'
    rw [he, he', hA, hC,
      integral_withDensity_eq_integral_toReal_smul₀ ht.measurable.aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ ht.measurable.aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hb _).1, smul_eq_mul]

variable {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
  {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))}
  {a b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
  {g : TraceSpace Ω hΩb hΩL p}
  {ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ}

private theorem energy_cut {α γ : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    {L : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ}
    (hL : IsEnergyPairing .dirichlet Ω hΩb hΩL p α L)
    {θ : (Fin n → ℝ) → ℝ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    (hs : tsupport θ ⊆ (Ω : Set (Fin n → ℝ)))
    (he : ∀ φ : ↥(Problem.dirichlet.carrier Ω) → ℝ, Continuous φ → (∃ C, ∀ x, ‖φ x‖ ≤ C) →
      γ.Integrable φ ∧ (∫ᵛ x, φ x ∂<•γ) = ∫ᵛ x, θ x * φ x ∂<•α) :
    IsEnergyMeasure .dirichlet Ω hΩb p γ ∧
    ∃ F, IsEnergyPairing .dirichlet Ω hΩb hΩL p γ F := by
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  have hθ' : MemLp θ ⊤ m := (hθ.continuous.memLp_of_hasCompactSupport (μ := volume) hc).restrict _
  have hG : MemLp (fun x => WithLp.ofLp (smoothGradient θ x)) ⊤ m :=
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp'
      (((continuous_smoothGradient hθ).memLp_of_hasCompactSupport (μ := volume)
        (hasCompactSupport_smoothGradient hc)).restrict _)
  obtain ⟨M, hM, -⟩ := exists_mul_w1infty (r := p) hθ' hG
    (hasWeakGradient_smooth_compactSupport hθ hc)
  let V := Problem.dirichlet.testSubmodule Ω p
  have hm (w : SobolevSpace Ω p) : M w ∈ V :=
    mem_zeroTraceSubspace_of_isCompact _ hc hs
      ((hM w).1.mono fun x hx hx' => by
        simp only [hx, image_eq_zero_of_notMem_tsupport hx', zero_mul])
  let T := (M.codRestrict V hm).comp V.subtypeL
  let F := L.comp T
  have hF : IsEnergyPairing .dirichlet Ω hΩb hΩL p γ F := by
    intro φ hφ
    change ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) at hφ
    obtain ⟨w, hw, hv, -⟩ := exists_zeroTrace_of_smooth_compactSupport Ω p φ hφ.1 hφ.2.1 hφ.2.2
    obtain ⟨C, hC⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2.1
    obtain ⟨hi, hI⟩ := he (fun x => φ x) (hφ.1.continuous.comp continuous_subtypeVal)
      ⟨C, fun x => hC x⟩
    obtain ⟨z, hz, -, hLz⟩ := hL (θ * φ) ⟨hθ.mul hφ.1, hφ.2.1.mul_left,
      tsupport_mul_subset_right.trans hφ.2.2⟩
    let y : ↥V := ⟨w, hw⟩
    have hz' : (M w).value =ᵐ[m] (z : SobolevSpace Ω p).value := by
      filter_upwards [(hM w).1, hv, hz] with x hx hy hz
      rw [hx, hy, hz, Pi.mul_apply]
    have heq : T y = z := by
      apply Subtype.ext
      apply Subtype.ext
      apply WithLp.ofLp_injective
      exact Prod.ext (Lp.ext hz') (Lp.ext (sobolev_grad_ae_eq hz'))
    refine ⟨y, hv, hi, ?_⟩
    change L (T y) = _
    rw [heq, hLz, hI]
    rfl
  refine ⟨⟨‖F‖, ?_⟩, F, hF⟩
  intro φ hφ
  obtain ⟨w, hw, hi, hI⟩ := hF φ hφ
  refine ⟨w, hw, hi, ?_⟩
  rw [← hI, ← Real.norm_eq_abs]
  let iS : NormedSpace ℝ ↥V := inferInstanceAs (NormedSpace ℝ ↥(zeroTraceSubspace Ω p))
  exact @ContinuousLinearMap.le_opNorm ℝ ℝ ↥V ℝ _ _ _ _ iS _ _ _ F w

omit [Fact (1 ≤ p)] in
private theorem center (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ))) (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (hp : 2 < p) (hpn : p < n) {ν Λ : ℝ} {hν : 0 < ν} {hνΛ : ν < Λ}
    (ha : IsCaratheodory Ω a) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a) :
    ∃ b C, IsCenteredField Ω p hp hpn b ∧ 0 < C ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z, len (a x z - b x z) ≤ C := by
  obtain ⟨ν', Λ', C, hν', hν₁, hΛ₁, hC, _, _, _, _, h⟩ := centerlem p hp ν Λ hν hνΛ
  obtain ⟨B, P, hh, -, -⟩ := h hpn Ω hΩb hΩc hΩL a ha hg (fun _ => 1)
    aemeasurable_const (fun _ _ => le_rfl)
  obtain ⟨hb, -, he⟩ := hh (fun _ => 0) aemeasurable_const
    (fun _ _ => by rw [len_zero]; exact zero_le_one)
  refine ⟨B (fun _ => 0), C, ⟨ν', Λ', hb, hν', hν₁, hΛ₁, ?_⟩, zero_lt_one.trans_le hC, ?_⟩
  · exact he.mono fun _ hx z y w => ⟨(hx z y w).2.1, (hx z y w).2.2.1⟩
  filter_upwards [he] with x hx z
  obtain ⟨heq, -, -, hle⟩ := hx z z z
  rw [zero_add] at heq
  rw [heq, add_sub_cancel_left]
  simpa only [Real.one_rpow, mul_one] using hle

omit [Fact (1 ≤ p)] in
private theorem centered_growth (hp : 2 < p) (hpn : p < n) (hb : IsCenteredField Ω p hp hpn b) :
    ∃ (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ),
      IsCaratheodory Ω b ∧ SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ b := by
  obtain ⟨ν, Λ, hc, hν, hν1, hΛ1, h⟩ := hb
  refine ⟨ν, Λ + 1, hν, by linarith, hc, ?_⟩
  filter_upwards [h] with x hx z y w
  refine ⟨(hx z y w).1.trans ?_, (hx z y w).2⟩
  have := len_nonneg z
  have hΛ : 0 ≤ Λ := by linarith
  gcongr <;> linarith

private theorem comparison (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hp : 2 < p) (hpn : p < n) {ν Λ : ℝ} {hν : 0 < ν} {hνΛ : ν < Λ}
    (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    {C : ℝ} (hC : 0 < C)
    (hP : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z, len (a x z - b x z) ≤ C)
    (Gℒ : (Fin n → ℝ) → (Fin n → ℝ))
    (hGℒ : MemLp Gℒ (ENNReal.ofReal (conjExponent n p hp hpn))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hGℒeq : ∀ φ : ↥(Problem.dirichlet.testSubmodule Ω p),
      ℒ φ = ∫ x in (Ω : Set (Fin n → ℝ)),
        dot (Gℒ x) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) :
    let solves := fun (A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
        (F : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ) (U : SobolevSpace Ω p) =>
      ∀ φ : ↥(Problem.dirichlet.testSubmodule Ω p),
        Integrable (fun x => dot (A x (WithLp.ofLp (U.grad x)))
          (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (A x (WithLp.ofLp (U.grad x)))
          (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) = F φ
    ∃ B : ℝ, 0 < B ∧ ∀ (L : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
      (Y W : SobolevSpace Ω p),
      (Submodule.Quotient.mk Y : SobolevSpace Ω p ⧸ zeroTraceSubspace Ω p) =
        Submodule.Quotient.mk W →
      solves a (L + ℒ) Y → solves b L W → ‖(Y - W).grad‖ ≤ B := by
  intro solves
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  have hp0 : 0 < p := by linarith
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent (by linarith)
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    hpq.symm.ennrealOfReal
  obtain ⟨K, hK, hY⟩ := young_mul_le_with_constant hpq (show 0 < ν / 4 by positivity)
  let E := fun x => K * len (Gℒ x) ^ (p / (p - 1)) + K * C ^ (p / (p - 1))
  change MemLp Gℒ (ENNReal.ofReal (p / (p - 1))) m at hGℒ
  have hE : Integrable E m := by
    have hq := hpq.symm.pos
    have hi := (DMOP.DR1_memLp_len hGℒ).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq).ne'
      ENNReal.ofReal_ne_top
    simp only [ENNReal.toReal_ofReal hq.le, Real.norm_eq_abs, abs_of_nonneg (len_nonneg _)] at hi
    exact (hi.const_mul _).add (integrable_const _)
  let A := ∫ x, E x ∂m
  refine ⟨((1 + |A|) / (ν / 2)) ^ p⁻¹, by positivity, ?_⟩
  intro L Y W htr hy hw
  let Z := Y - W
  let z : ↥(Problem.dirichlet.testSubmodule Ω p) :=
    ⟨Z, (Submodule.Quotient.eq _).mp htr⟩
  obtain ⟨hiy, hey⟩ := hy z
  obtain ⟨hiw, hew⟩ := hw z
  have hiG : Integrable (fun x => dot (Gℒ x) (WithLp.ofLp (Z.grad x))) m :=
    integrable_dot (show MemLp Gℒ (ENNReal.ofReal (p / (p - 1))) m from hGℒ)
      ((EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp Z.grad)
  have ht : ν / 2 * ‖Z.grad‖ ^ p ≤ A := by
    have hgrad : Z.grad =ᵐ[m] fun x => Y.grad x - W.grad x := Lp.coeFn_sub _ _
    have hi := integral_mono_ae ((DMOP.DR1_integrable_norm_rpow hp0 Z.grad).const_mul (ν / 2))
      (((hiy.sub hiw).sub hiG).add hE) (by
        filter_upwards [hgrad, hg, hP] with x hx h1 h2
        let y := WithLp.ofLp (Y.grad x)
        let w := WithLp.ofLp (W.grad x)
        change ν / 2 * ‖Z.grad x‖ ^ p ≤ dot (a x y) (WithLp.ofLp (Z.grad x)) -
          dot (b x w) (WithLp.ofLp (Z.grad x)) - dot (Gℒ x) (WithLp.ofLp (Z.grad x)) + E x
        rw [hx, norm_ofLp_eq_len, WithLp.ofLp_sub]
        have hmon := (h1 y y w).2
        rw [dot_sub_left] at hmon
        have hdiff := (abs_dot_le (a x w - b x w) (y - w)).trans
          (mul_le_mul_of_nonneg_right (h2 w) (len_nonneg _))
        rw [dot_sub_left] at hdiff
        have hd := dot_le (Gℒ x) (y - w)
        have h₁ := hY (len (y - w)) C (len_nonneg _) hC.le
        have h₂ := hY (len (y - w)) (len (Gℒ x)) (len_nonneg _) (len_nonneg _)
        unfold E
        linarith only [hmon, (abs_le.mp hdiff).1, hd, h₁, h₂])
    rw [integral_const_mul, ← DMOP.DR1_norm_rpow_eq hp0,
      integral_add' ((hiy.sub hiw).sub hiG) hE, integral_sub' (hiy.sub hiw) hiG, integral_sub'
          hiy hiw,
      hey, hew, add_apply, add_sub_cancel_left] at hi
    change ν / 2 * ‖Z.grad‖ ^ p ≤ ℒ z - (∫ x in (Ω : Set (Fin n → ℝ)),
      dot (Gℒ x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x))) + A at hi
    rwa [← hGℒeq z, sub_self, zero_add] at hi
  have hb : ‖Z.grad‖ ^ p ≤ (1 + |A|) / (ν / 2) :=
    (le_div_iff₀ (by positivity)).mpr (by
      rw [mul_comm]
      exact ht.trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)))
  have hh := Real.rpow_le_rpow (by positivity) hb (by positivity : 0 ≤ p⁻¹)
  rwa [Real.rpow_rpow_inv (norm_nonneg _) hp0.ne'] at hh

omit [Fact (1 ≤ p)] in
private theorem local_gradient (hp : 1 < p)
    (U : Set (Fin n → ℝ)) (hU : MeasurableSet U)
    (χ : (Fin n → ℝ) → ℝ) (hχ : ∀ x ∈ U, χ x = 1)
    (W Y : SobolevSpace Ω p) {A : ENNReal}
    (hA : (∫⁻ x in (Ω : Set (Fin n → ℝ)),
      ENNReal.ofReal (χ x ^ p * len (WithLp.ofLp (W.grad x)) ^ p)) ≤ A)
    {B : ℝ} (hB : ‖(Y - W).grad‖ ≤ B) :
    eLpNorm (⇑Y.grad) (ENNReal.ofReal p) ((volume.restrict (Ω : Set (Fin n → ℝ))).restrict U) ≤
      ENNReal.ofReal B + A ^ (1 / p) := by
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  have hp0 : 0 < p := by linarith
  have hw : eLpNorm (⇑W.grad) (ENNReal.ofReal p) (m.restrict U) ≤ A ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable W.grad).restrict, ENNReal.toReal_ofReal hp0.le]
    refine ENNReal.rpow_le_rpow (le_trans ?_ hA) (by positivity)
    refine le_trans ?_ (setLIntegral_le_lintegral U _)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hU] with x hx
    rw [hχ x hx, Real.one_rpow, one_mul, ← norm_ofLp_eq_len,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
  have hd : (⇑Y.grad) =ᵐ[m.restrict U] (⇑(Y - W).grad) + (⇑W.grad) := by
    have hh : (Y - W).grad =ᵐ[m] fun x => Y.grad x - W.grad x := Lp.coeFn_sub _ _
    filter_upwards [ae_restrict_of_ae hh] with x hx
    rw [Pi.add_apply, hx, sub_add_cancel]
  rw [eLpNorm_congr_ae hd]
  refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp.le)).trans
    (add_le_add ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_) hw)
  rw [Lp.norm_def] at hB
  exact (ENNReal.ofReal_toReal (Lp.memLp (Y - W).grad).eLpNorm_ne_top).symm.le.trans
    (ENNReal.ofReal_le_ofReal hB)

omit [Fact (1 ≤ p)] in
private theorem local_flux
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hp : 2 < p) (hpn : p < n) {ν Λ : ℝ} {hν : 0 < ν} {hνΛ : ν < Λ}
    (ha : IsCaratheodory Ω a) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (G : (Fin n → ℝ) → (Fin n → ℝ))
    (hG : MemLp G (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (U : Set (Fin n → ℝ)) {C : ENNReal} (hC : C < ⊤) :
    let m := (volume.restrict (Ω : Set (Fin n → ℝ))).restrict U
    ∃ B : ENNReal, B < ⊤ ∧ ∀ Y : SobolevSpace Ω p, eLpNorm (⇑Y.grad) (ENNReal.ofReal p) m ≤ C →
      eLpNorm (fun x => a x (WithLp.ofLp (Y.grad x)) - G x) (ENNReal.ofReal (p / (p - 1))) m ≤ B
          := by
  intro m
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  let q := ENNReal.ofReal (p / (p - 1))
  have hp0 : 0 < p - 1 := by linarith
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mpr (by rw [le_div_iff₀ hp0]; linarith)
  have hc : MemLp (fun _ => (1 : ℝ)) q m := memLp_const _
  refine ⟨‖Λ‖ₑ * (eLpNorm (fun _ => (1 : ℝ)) q m + C ^ (p - 1)) + eLpNorm G q m,
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (eNorm_lt_top)
      (ENNReal.add_lt_top.mpr ⟨hc.eLpNorm_lt_top,
        ENNReal.rpow_lt_top_of_nonneg hp0.le hC.ne⟩),
      (hG.restrict U).eLpNorm_lt_top⟩, ?_⟩
  intro Y hY
  refine (eLpNorm_sub_le (f := fun x => a x (WithLp.ofLp (Y.grad x))) (g := G) hq).trans
    (add_le_add ?_ le_rfl)
  have hm := aestronglyMeasurable_comp_of_caratheodory ha.1 ha.2
    ((PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable Y.grad))
  refine (eLpNorm_mono_ae (g := Λ • ((fun _ => (1 : ℝ)) + (fun x => ‖Y.grad x‖ ^ (p - 1))))
    hm.restrict ?_).trans ?_
  · filter_upwards [ae_restrict_of_ae hg] with x hx
    have h := (hx (WithLp.ofLp (Y.grad x)) 0 0).1
    rw [← norm_ofLp_eq_len (Y.grad x)] at h
    change _ ≤ ‖Λ * (1 + ‖Y.grad x‖ ^ (p - 1))‖
    rw [Real.norm_eq_abs]
    exact (norm_le_len _).trans (h.trans (le_abs_self _))
  rw [eLpNorm_const_smul]
  refine mul_le_mul' le_rfl ((eLpNorm_add_le hq).trans (add_le_add le_rfl ?_))
  rw [eLpNorm_norm_rpow _ (Lp.aestronglyMeasurable Y.grad).restrict hp0,
    show q * ENNReal.ofReal (p - 1) = ENNReal.ofReal p by
      unfold q
      rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hp0.ne']]
  exact ENNReal.rpow_le_rpow hY hp0.le

private theorem on_tube
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ))) (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
    (Gℒ : (Fin n → ℝ) → (Fin n → ℝ))
    (hGℒ : MemLp Gℒ (ENNReal.ofReal (conjExponent n p hp hpn))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hGℒeq : ∀ φ : ↥(Problem.dirichlet.testSubmodule Ω p),
      ℒ φ = ∫ x in (Ω : Set (Fin n → ℝ)),
        dot (Gℒ x) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
    (g : TraceSpace Ω hΩb hΩL p)
    (S : Set (Fin n → ℝ)) (hS : IsCompact S) (hSΩ : S ⊆ (Ω : Set (Fin n → ℝ)))
    (γ : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hγ : ∀ j, IsEnergyMeasure .dirichlet Ω hΩb p (γ j))
    (hL : ∀ j, ∃ L, IsEnergyPairing .dirichlet Ω hΩb hΩL p (γ j) L)
    (hs : ∀ j, (γ j).totalVariation {x | (x : Fin n → ℝ) ∉ S} = 0)
    (hb : (⨆ j, (γ j).totalVariation Set.univ) < ⊤) :
    ∃ (U : Set (Fin n → ℝ)) (Y : ℕ → SobolevSpace Ω p) (B : ENNReal),
      IsOpen U ∧ frontier (Ω : Set (Fin n → ℝ)) ⊆ U ∧ Disjoint U S ∧ B < ⊤ ∧
      ∀ j : ℕ, IsEnergyDirichletSolution Ω hΩb hΩL p a (γ j) ℒ g (Y j) ∧
        eLpNorm (fun x => a x (WithLp.ofLp ((Y j).grad x)) - Gℒ x)
          (ENNReal.ofReal (conjExponent n p hp hpn))
          ((volume.restrict (Ω : Set (Fin n → ℝ))).restrict U) ≤ B := by
  obtain ⟨b, C, hbc, hC, hP⟩ := center hΩb hΩc hΩL hp hpn ha hg
  obtain ⟨ν', Λ', hν', hνΛ', hb', hg'⟩ := centered_growth hp hpn hbc
  obtain ⟨D, -, hD⟩ := comparison hΩb hp hpn hg hC hP Gℒ hGℒ hGℒeq
  choose L hL using hL
  have he := energylem.dirichlet Ω p hΩb hΩc hΩL hp hpn ν Λ hν hνΛ a ha hg
  have he' := energylem.dirichlet Ω p hΩb hΩc hΩL hp hpn ν' Λ' hν' hνΛ' b hb' hg'
  choose Y hY using fun j => (he (L j + ℒ) g).2.exists
  choose W hW using fun j => (he' (L j) g).2.exists
  have hsol (j : ℕ) : IsEnergyDirichletSolution Ω hΩb hΩL p b (γ j) 0 g (W j) := by
    refine ⟨⟨L j, hL j, fun φ => ⟨((hW j).2 φ).1, ?_⟩⟩, (hW j).1⟩
    simpa only [zero_apply, add_zero] using! ((hW j).2 φ).2
  obtain ⟨ψ, hψ, -, hψΩ, hbψ, T, hT, hST, -, hψT⟩ :=
    exists_smooth_cutoff_eq_one Ω.isOpen hS hSΩ
  let χ := fun x => 1 - ψ x
  let U := (tsupport ψ)ᶜ
  have hu : IsOpen U := (isClosed_tsupport ψ).isOpen_compl
  have hΓ : frontier (Ω : Set (Fin n → ℝ)) ⊆ U := by
    intro x hx h
    exact hx.2 (by rw [Ω.isOpen.interior_eq]; exact hψΩ h)
  have hχ (x) (hx : x ∈ U) : χ x = 1 := by
    unfold χ
    rw [image_eq_zero_of_notMem_tsupport hx, sub_zero]
  have hA := (lem_bdry_E Ω hΩb hΩc hΩL p hp hpn b hbc S hS hSΩ χ
    (contDiff_const.sub hψ) (fun x => ⟨sub_nonneg.mpr (hbψ x).2,
      sub_le_self _ (hbψ x).1⟩) ⟨T, hT, hST, fun x hx => sub_eq_zero.mpr (hψT x hx).symm⟩
    ⟨U, hu, hΓ, hχ⟩ γ hγ hs hb (fun _ => g)
    (by rw [Set.range_const]; exact Bornology.isBounded_singleton) W hsol).1
  obtain ⟨B, hB, hloc⟩ := local_flux hΩb hp hpn ha hg Gℒ hGℒ U
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top (r := D),
      ENNReal.rpow_lt_top_of_nonneg (by positivity : 0 ≤ 1 / p) hA.ne⟩)
  refine ⟨U, Y, B, hu, hΓ, Set.disjoint_left.mpr ?_, hB, ?_⟩
  · intro x hx hs'
    have h := hχ x hx
    unfold χ at h
    rw [hψT x (hST hs')] at h
    norm_num at h
  intro j
  refine ⟨⟨⟨L j, hL j, (hY j).2⟩, (hY j).1⟩, hloc (Y j) ?_⟩
  exact local_gradient (one_lt_two.trans hp) U hu.measurableSet χ hχ (W j) (Y j) (le_iSup
    (fun i => ∫⁻ x in (Ω : Set (Fin n → ℝ)),
      ENNReal.ofReal (χ x ^ p * len (WithLp.ofLp ((W i).grad x)) ^ p)) j)
    (hD (L j) (Y j) (W j) ((hY j).1.trans (hW j).1.symm) (hY j).2 (hW j).2)

/-- prop:lift#boundary-flux. One cutoff and one boundary tube work
for every positive integer height. The index `j` of the cut problem corresponds to
height `j+1`. The original energy pairing is the one supplied by (sh1). -/
theorem boundary_flux
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ))) (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
    (Gℒ : (Fin n → ℝ) → (Fin n → ℝ))
    (hGℒ : MemLp Gℒ (ENNReal.ofReal (conjExponent n p hp hpn))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hGℒeq : ∀ φ : ↥(Problem.dirichlet.testSubmodule Ω p),
      ℒ φ = ∫ x in (Ω : Set (Fin n → ℝ)),
        dot (Gℒ x) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
    (g : TraceSpace Ω hΩb hΩL p)
    (α : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hM : ∃ M : ENNReal, M < ⊤ ∧ ∀ j : ℕ, 0 < j → (α j).totalVariation Set.univ ≤ M)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set ↥(Problem.dirichlet.carrier Ω), IsCompact K ∧
      ∀ j : ℕ, 0 < j → (α j).totalVariation Kᶜ ≤ ENNReal.ofReal ε)
    (hL : ∀ j : ℕ, 0 < j → ∃ L, IsEnergyPairing .dirichlet Ω hΩb hΩL p (α j) L) :
    ∀ ε : ℝ, 0 < ε → ∃ (K : Set ↥(Problem.dirichlet.carrier Ω))
      (θ : (Fin n → ℝ) → ℝ) (γ : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω)),
      IsCompact K ∧
      (∀ j : ℕ, 0 < j → (α j).totalVariation Kᶜ ≤ ENNReal.ofReal ε) ∧
      ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ (Ω : Set (Fin n → ℝ)) ∧
      (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧ (∀ x ∈ K, θ (x : Fin n → ℝ) = 1) ∧
      (∀ j : ℕ,
        (∀ E, MeasurableSet E → γ j E = ∫ᵛ x in E, θ (x : Fin n → ℝ) ∂<•(α (j+1))) ∧
        IsEnergyMeasure .dirichlet Ω hΩb p (γ j) ∧
        (γ j).totalVariation ≤ (α (j+1)).totalVariation ∧
        (γ j).totalVariation {x | (x : Fin n → ℝ) ∉ tsupport θ} = 0 ∧
        (α (j+1) - γ j).totalVariation Set.univ ≤ ENNReal.ofReal ε) ∧
    ∃ (U : Set (Fin n → ℝ)) (Y : ℕ → SobolevSpace Ω p) (B : ENNReal),
      IsOpen U ∧ frontier (Ω : Set (Fin n → ℝ)) ⊆ U ∧ Disjoint U (tsupport θ) ∧ B < ⊤ ∧
      ∀ j : ℕ, IsEnergyDirichletSolution Ω hΩb hΩL p a (γ j) ℒ g (Y j) ∧
        eLpNorm (fun x => a x (WithLp.ofLp ((Y j).grad x)) - Gℒ x)
          (ENNReal.ofReal (conjExponent n p hp hpn))
          ((volume.restrict (Ω : Set (Fin n → ℝ))).restrict U) ≤ B := by
  intro ε hε
  obtain ⟨K, hK, htail⟩ := htight ε hε
  obtain ⟨θ, hθ, hc, hs, hb, T, -, hKT, -, hθT⟩ := exists_smooth_cutoff_eq_one Ω.isOpen
    (hK.image continuous_subtypeVal) (by rintro x ⟨y, -, rfl⟩; exact y.property)
  have he (x : ↥(Problem.dirichlet.carrier Ω)) (hx : x ∈ K) : θ x = 1 :=
    hθT x (hKT (Set.mem_image_of_mem _ hx))
  let S := {x : ↥(Problem.dirichlet.carrier Ω) | (x : Fin n → ℝ) ∈ tsupport θ}
  have hS : MeasurableSet S := (isClosed_tsupport θ).measurableSet.preimage measurable_subtypeVal
  choose γ hγ using fun j : ℕ => cut_measure (α (j+1)) (fun x => θ x)
    (hθ.continuous.comp continuous_subtypeVal) (fun x => hb x) hK.measurableSet hS he
    (fun x hx => image_eq_zero_of_notMem_tsupport hx)
  have hP (j : ℕ) : IsEnergyMeasure .dirichlet Ω hΩb p (γ j) ∧
      ∃ L, IsEnergyPairing .dirichlet Ω hΩb hΩL p (γ j) L := by
    obtain ⟨L, h⟩ := hL _ (Nat.succ_pos j)
    exact energy_cut h hθ hc hs (hγ j).2.2.2.2
  obtain ⟨M, hM, hM'⟩ := hM
  have hm : (⨆ j, (γ j).totalVariation Set.univ) < ⊤ :=
    lt_of_le_of_lt (iSup_le fun j => ((hγ j).2.1 Set.univ).trans (hM' _ (Nat.succ_pos j))) hM
  refine ⟨K, θ, γ, hK, htail, hθ, hc, hs, hb, he, ?_, ?_⟩
  · intro j
    exact ⟨(hγ j).1, (hP j).1, (hγ j).2.1, (hγ j).2.2.1,
      (hγ j).2.2.2.1.trans (htail _ (Nat.succ_pos j))⟩
  exact on_tube hΩb hΩc hΩL hp hpn ν Λ hν hνΛ a ha hg ℒ Gℒ hGℒ hGℒeq g
    (tsupport θ) hc hs γ (fun j => (hP j).1) (fun j => (hP j).2)
    (fun j => (hγ j).2.2.1) hm

end PLaplace.Paper.prop_lift

end
