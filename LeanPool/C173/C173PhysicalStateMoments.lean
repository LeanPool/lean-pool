/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173PalomarModel
public import LeanPool.C173.C173InitialNoiseMoments
public import LeanPool.C173.C173PathwiseIntegral
public import LeanPool.C173.C173StateMoment
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! Uniform finite-horizon energy moments for the Gibbs-started additive-noise model of C173. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace C173

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

private theorem finiteSum_rpow_moment {μ : Measure Ω} {f : ι → Ω → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hfm : ∀ i, AEStronglyMeasurable (f i) μ) (hfn : ∀ i w, 0 ≤ f i w)
    (hfi : ∀ i, Integrable (fun w => f i w ^ q) μ) :
    Integrable (fun w => (∑ i, f i w) ^ q) μ ∧
    (∫ w, (∑ i, f i w) ^ q ∂μ) ≤
      (Fintype.card ι : ℝ) ^ (q - 1) * ∑ i, ∫ w, f i w ^ q ∂μ := by
  let c := (Fintype.card ι : ℝ) ^ (q - 1)
  have hsum : Integrable (fun w => ∑ i, f i w ^ q) μ :=
    integrable_finsetSum Finset.univ (fun i _ => hfi i)
  have hI : Integrable (fun w => c * ∑ i, f i w ^ q) μ := hsum.const_mul _
  have hmeas : AEStronglyMeasurable (fun w => ∑ i, f i w) μ :=
    Finset.univ.aestronglyMeasurable_fun_sum (fun i _ => hfm i)
  have hle (w : Ω) : (∑ i, f i w) ^ q ≤ c * ∑ i, f i w ^ q := by
    simpa only [c, Finset.card_univ] using Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
      (s := Finset.univ) (f := fun i => f i w) hq (fun i _ => hfn i w)
  have h0 (w : Ω) : 0 ≤ (∑ i, f i w) ^ q :=
    Real.rpow_nonneg (Finset.sum_nonneg (fun i _ => hfn i w)) _
  have hi : Integrable (fun w => (∑ i, f i w) ^ q) μ := by
    refine hI.mono' ((Real.continuous_rpow_const (zero_le_one.trans hq)).comp_aestronglyMeasurable
      hmeas) (Filter.Eventually.of_forall (fun w => ?_))
    rw [Real.norm_of_nonneg (h0 w)]
    exact hle w
  refine ⟨hi, (integral_mono hi hI hle).trans_eq ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hfi i)]

private theorem brownianEvenSum_moment {μ : Measure Ω} {W : ι → ℝ≥0 → Ω → ℝ}
    (hW : ∀ i, IsPreBrownianReal (W i) μ) (T : ℝ) (H : ℝ)
    {p : ℕ} (hp : Even p) {q : ℝ} (hq : 1 ≤ q) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ u : ℝ, u ≤ H →
        Integrable (fun w => (∑ i, additiveNoise W T w u i ^ p) ^ q) μ ∧
        (∫ w, (∑ i, additiveNoise W T w u i ^ p) ^ q ∂μ) ≤ M) := by
  let c := Real.sqrt (2 * T)
  let B := (|c| * Real.sqrt (H.toNNReal : ℝ)) ^ ((p : ℝ) * q) *
    ∫ x, |x| ^ ((p : ℝ) * q) ∂gaussianReal 0 1
  let M := (Fintype.card ι : ℝ) ^ (q - 1) * ((Fintype.card ι : ℝ) * B)
  have hB : 0 ≤ B :=
    mul_nonneg (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) _)
      (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _))
  refine ⟨M, mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (mul_nonneg (by positivity) hB), fun u hu => ?_⟩
  have htime : u.toNNReal ≤ H.toNNReal := Real.toNNReal_mono hu
  have hpn (a : ℝ) : (a ^ p) ^ q = |a| ^ ((p : ℝ) * q) := by
    rw [Real.rpow_mul (abs_nonneg _), Real.rpow_natCast, pow_abs, abs_of_nonneg (hp.pow_nonneg a)]
  have hfm (i : ι) : AEStronglyMeasurable (fun w => additiveNoise W T w u i ^ p) μ := by
    have h := ((hW i).hasLaw_eval u.toNNReal).aemeasurable
    change AEStronglyMeasurable (fun w => (c * W i u.toNNReal w) ^ p) μ
    exact ((h.const_mul c).pow_const p).aestronglyMeasurable
  have hfi (i : ι) := scaledBrownian_abs_rpow_moment (hW i) c
    (q := (p : ℝ) * q) (mul_nonneg (by positivity) (zero_le_one.trans hq)) htime
  have hi (i : ι) : Integrable (fun w => (additiveNoise W T w u i ^ p) ^ q) μ := by
    simpa only [additiveNoise, hpn, c] using (hfi i).1
  have hb (i : ι) : (∫ w, (additiveNoise W T w u i ^ p) ^ q ∂μ) ≤ B := by
    simpa only [additiveNoise, hpn, B, c] using (hfi i).2
  obtain ⟨hI, hIbound⟩ := finiteSum_rpow_moment hq hfm
    (fun i w => hp.pow_nonneg (additiveNoise W T w u i)) hi
  refine ⟨hI, hIbound.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _))⟩
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) => hb i)

private theorem product_integrable_of_uniform_rpow {μ : Measure Ω} [IsFiniteMeasure μ]
    {ν : Measure ℝ} [IsFiniteMeasure ν] {F : Ω × ℝ → ℝ} {q M : ℝ} (hq : 1 ≤ q)
    (hf : AEStronglyMeasurable F (μ.prod ν))
    (hM : ∀ᵐ s ∂ν, Integrable (fun w => ‖F (w, s)‖ ^ q) μ ∧
      (∫ w, ‖F (w, s)‖ ^ q ∂μ) ≤ M) :
    Integrable F (μ.prod ν) ∧ Integrable (fun z => ‖F z‖ ^ q) (μ.prod ν) := by
  let p : Ω × ℝ → ℝ := fun z => ‖F z‖ ^ q
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hpn (z : Ω × ℝ) : 0 ≤ p z := Real.rpow_nonneg (norm_nonneg _) _
  have hp : AEStronglyMeasurable p (μ.prod ν) :=
    ((Real.continuous_rpow_const hq0).comp continuous_norm).comp_aestronglyMeasurable hf
  have hJ : Integrable (fun s => ∫ w, p (w, s) ∂μ) ν := by
    refine (integrable_const M).mono' hp.prod_swap.integral_prod_right' ?_
    filter_upwards [hM] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg (fun w => hpn (w, s)))]
    exact hs.2
  have hpI : Integrable p (μ.prod ν) := by
    refine (integrable_prod_iff' hp).2 ⟨hM.mono (fun _ hs => hs.1), ?_⟩
    simpa only [Real.norm_of_nonneg (hpn _)] using hJ
  refine ⟨(integrable_norm_iff hf).mp ?_, hpI⟩
  simpa only [Real.rpow_one] using integrable_norm_rpow_of_le hf zero_le_one hq0 hq hpI

/-- Uniform energy moments on a finite horizon for the literal shifted quartic path driven by
scaled Brownian motions and started at the printed Gibbs law. The joint measurability and a.s.
pathwise solution premises state the remaining stochastic existence obligations. -/
theorem gibbsBrownian_stateEnergy_uniform {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ι → ℝ≥0 → Ω → ℝ} (hW : ∀ i, IsPreBrownianReal (W i) μ)
    (g h : ι → ℝ) (K : ι → ι → ℝ) (hg : ∀ i, 0 < g i) {T : ℝ} (hT : 0 < T)
    (y : Ω → ℝ → ι → ℝ) (hStart : HasLaw (fun w => y w 0) (gibbsMeasure g h K T) μ)
    {H : ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hNoise : AEStronglyMeasurable (fun z : Ω × ℝ => additiveNoise W T z.1 z.2)
      (μ.prod (volume.restrict (Ioc 0 H))))
    (hState : ∀ t ∈ Icc 0 H, AEStronglyMeasurable (fun w => y w t + additiveNoise W T w t) μ)
    (hPath : ∀ᵐ w ∂μ, ContinuousOn (additiveNoise W T w) (Icc 0 H) ∧
      ∀ s ∈ Icc 0 H, ∀ i, HasDerivAt (fun v => y w v i)
        (Pathwise.drift K g h (y w s + additiveNoise W T w s) i) s) :
    ∃ M : ℝ, ∀ t ∈ Icc 0 H,
      Integrable (fun w => (∑ i, (y w t i + additiveNoise W T w t i) ^ 2) ^ q) μ ∧
      (∫ w, (∑ i, (y w t i + additiveNoise W T w t i) ^ 2) ^ q ∂μ) ≤ M := by
  obtain ⟨C, hC0, henergy⟩ := Pathwise.unshifted_energy_le_integral K g h hg
  obtain ⟨M2, hM2, hnoise2⟩ := brownianEvenSum_moment hW T H (p := 2) (by decide) hq
  obtain ⟨M4, hM4, hnoise4⟩ := brownianEvenSum_moment hW T H (p := 4) (by decide) hq
  let c := (2 : ℝ) ^ q * (3 : ℝ) ^ (q - 1)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let A (w : Ω) : ℝ := ∑ i, y w 0 i ^ 2
  let D (t : ℝ) (w : Ω) : ℝ := ∑ i, additiveNoise W T w t i ^ 2
  let P4 (z : Ω × ℝ) : ℝ := ∑ i, additiveNoise W T z.1 z.2 i ^ 4
  let F (z : Ω × ℝ) : ℝ := C * (1 + P4 z)
  let B : ℝ := C ^ q * (c * (1 + M4))
  have hB : 0 ≤ B := mul_nonneg (Real.rpow_nonneg hC0 _) (mul_nonneg hc (by linarith))
  have hq0 := (zero_le_one : (0 : ℝ) ≤ 1).trans hq
  have hAi : Integrable (fun w => A w ^ q) μ := integrable_initialEnergy_rpow g h K hg hT hStart hq0
  have hF0 (z : Ω × ℝ) : 0 ≤ F z :=
    mul_nonneg hC0 (add_nonneg zero_le_one (Finset.sum_nonneg (fun _ _ => by positivity)))
  have hmeasure (t : ℝ) (htH : t ≤ H) :
      μ.prod (volume.restrict (Ioc 0 t)) ≤ μ.prod (volume.restrict (Ioc 0 H)) :=
    Measure.prod_mono le_rfl (Measure.restrict_mono_set _ (fun _ hst => ⟨hst.1, hst.2.trans htH⟩))
  have hp4m : Continuous (fun x : ι → ℝ => ∑ i, x i ^ 4) := by fun_prop
  have hFm : Continuous (fun x : ι → ℝ => C * (1 + ∑ i, x i ^ 4)) := by fun_prop
  have hFs (s : ℝ) (hs : s ≤ H) :
      Integrable (fun w => ‖F (w, s)‖ ^ q) μ ∧ (∫ w, ‖F (w, s)‖ ^ q ∂μ) ≤ B := by
    have hz : AEStronglyMeasurable (fun w : Ω => additiveNoise W T w s) μ := by
      apply AEMeasurable.aestronglyMeasurable
      apply AEMeasurable.of_eval
      intro i
      exact ((hW i).hasLaw_eval _).aemeasurable.const_mul _
    obtain ⟨h4i, h4b⟩ := hnoise4 s hs
    have h4n (w : Ω) : 0 ≤ P4 (w, s) := Finset.sum_nonneg (fun _ _ => by positivity)
    have h1 : Integrable (fun _ : Ω => (1 : ℝ) ^ q) μ := integrable_const _
    have h0 : Integrable (fun _ : Ω => (0 : ℝ) ^ q) μ := integrable_const _
    have hZ (w : Ω) : 1 + P4 (w, s) ≤ 2 * 1 + 2 * P4 (w, s) + 2 * 0 := by linarith [h4n w]
    obtain ⟨hFi, hFb⟩ := stateEnergy_moment_of_majorization hq
      ((continuous_const.add hp4m).comp_aestronglyMeasurable hz)
      (Filter.Eventually.of_forall
        (fun w => ⟨add_nonneg zero_le_one (h4n w), zero_le_one, h4n w, le_rfl⟩))
      (Filter.Eventually.of_forall hZ) h1 h4i h0
    have heq (w : Ω) : ‖F (w, s)‖ ^ q = C ^ q * (1 + P4 (w, s)) ^ q := by
      rw [Real.norm_of_nonneg (hF0 (w, s))]
      exact Real.mul_rpow hC0 (add_nonneg zero_le_one (h4n w))
    have hFi' : Integrable (fun w => (1 + P4 (w, s)) ^ q) μ := hFi
    refine ⟨by simpa only [heq] using hFi'.const_mul (C ^ q), ?_⟩
    simp only [heq, integral_const_mul]
    refine mul_le_mul_of_nonneg_left (hFb.trans ?_) (Real.rpow_nonneg hC0 _)
    have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
    simp only [Real.one_rpow, Real.zero_rpow hqpos.ne', integral_const, probReal_univ,
      smul_eq_mul, mul_one, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (add_le_add_right h4b _) hc
  have hampl0 : ∀ᵐ w ∂μ, additiveNoise W T w 0 = 0 := by
    have h := Filter.eventually_all.2 (fun i : ι => (hW i).eval_zero_ae_eq_zero)
    filter_upwards [h] with w hw
    ext i
    simp [additiveNoise, hw i]
  let M := max (∫ w, A w ^ q ∂μ) (c * ((∫ w, A w ^ q ∂μ) + H ^ q * B + M2))
  refine ⟨M, fun t ht => ?_⟩
  rcases ht.1.eq_or_lt with heq | htp
  · subst t
    have hx0 : (fun w => (∑ i, (y w 0 i + additiveNoise W T w 0 i) ^ 2) ^ q) =ᵐ[μ]
        (fun w => A w ^ q) := by
      filter_upwards [hampl0] with w hw
      simp [A, hw]
    exact ⟨hAi.congr hx0.symm, (integral_congr_ae hx0).le.trans (le_max_left _ _)⟩
  · have hm := hmeasure t ht.2
    have hFint := product_integrable_of_uniform_rpow hq
      (hFm.comp_aestronglyMeasurable (hNoise.mono_measure hm))
      ((ae_restrict_mem measurableSet_Ioc).mono (fun s hs => hFs s (hs.2.trans ht.2)))
    obtain ⟨hDi, hDb⟩ := hnoise2 t ht.2
    have hsq : Continuous (fun x : ι → ℝ => ∑ i, x i ^ 2) := by fun_prop
    have hne : ∀ᵐ w ∂μ, 0 ≤ (∑ i, (y w t i + additiveNoise W T w t i) ^ 2) ∧
        0 ≤ A w ∧ 0 ≤ (∫ s in 0..t, F (w, s)) ∧ 0 ≤ D t w :=
      Filter.Eventually.of_forall (fun w => ⟨Finset.sum_nonneg (fun _ _ => sq_nonneg _),
        Finset.sum_nonneg (fun _ _ => sq_nonneg _),
        intervalIntegral.integral_nonneg_of_forall htp.le (fun s => hF0 (w, s)),
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)⟩)
    have henv : ∀ᵐ w ∂μ, (∑ i, (y w t i + additiveNoise W T w t i) ^ 2) ≤
        2 * A w + 2 * (∫ s in 0..t, F (w, s)) + 2 * D t w := by
      filter_upwards [hPath] with w hw
      have hsub : Icc (0 : ℝ) t ⊆ Icc 0 H := fun _ hx => ⟨hx.1, hx.2.trans ht.2⟩
      exact henergy (y w) (additiveNoise W T w) 0 t htp.le (hw.1.mono hsub)
        (fun s hs => hw.2 s (hsub hs))
    obtain ⟨hI, hbound⟩ := stateEnergy_moment_of_interval_envelope htp ht.2 hq hB
      (hsq.comp_aestronglyMeasurable (hState t ht)) hne henv hAi hDi hFint.1 hFint.2
      ((ae_restrict_mem measurableSet_Ioc).mono (fun s hs => (hFs s (hs.2.trans ht.2)).2))
    refine ⟨hI, hbound.trans ((mul_le_mul_of_nonneg_left ?_ hc).trans (le_max_right _ _))⟩
    exact add_le_add_right hDb _

end C173
