/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.DhI
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.QC.MRMT.SmoothCase.Stability
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.Analysis.WeakLimits.WeakCompactness

/-! # Weak limits of invariant coefficients

`sel`: a sequence of coefficients with a common bound and a common bounded support has a weakly
convergent subsequence. `cau`: the Cauchy transforms then converge locally uniformly. `weakLim :
Ly.WeakLim`: invariance under a convergent sequence of holomorphic maps passes to the limit.
-/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ComplexConjugate ENNReal

noncomputable section
namespace MLC.Dh
open MLC.BersR MLC.Mr MLC.Str NoWanderingDomains

variable {C R : ℝ}

lemma Bm.mulInt {ν : ℂ → ℂ} (H : Bm ν C R) {Φ : ℂ → ℂ} (h : Integrable Φ) :
    Integrable fun z => ν z * Φ z :=
  h.bdd_mul (c := C) H.meas.aestronglyMeasurable (.of_forall H.bd)

/-- weak convergence against `L²` gives weak convergence against `L¹` -/
lemma w1 {ν : ℕ → ℂ → ℂ} {ω : ℂ → ℂ} (H : ∀ n, Bm (ν n) C R) (H' : Bm ω C R)
    (h : ∀ Φ : ℂ → ℂ, MemLp Φ 2 volume → Tendsto (fun n => ∫ z, ν n z * Φ z)
    atTop (𝓝 (∫ z, ω z * Φ z))) {Φ : ℂ → ℂ} (hΦ : Integrable Φ) :
    Tendsto (fun n => ∫ z, ν n z * Φ z) atTop (𝓝 (∫ z, ω z * Φ z)) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (H'.bd 0)
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨Ψ, a1, a2, a3, a4⟩ := hΦ.exists_hasCompactSupport_integral_sub_le (ε :=
      ε / (3 * (C + 1))) (by positivity)
  have key : ∀ u, Bm u C R → ‖(∫ z, u z * Φ z) - ∫ z, u z * Ψ z‖ ≤ ε / 3 := fun u hu => by
    rw [← integral_sub (hu.mulInt hΦ) (hu.mulInt a4)]
    calc ‖∫ z, (u z * Φ z - u z * Ψ z)‖ ≤ ∫ z, C * ‖Φ z - Ψ z‖ :=
        norm_integral_le_of_norm_le ((hΦ.sub a4).norm.const_mul C) (.of_forall fun z => by
          rw [← mul_sub, norm_mul]; exact mul_le_mul_of_nonneg_right (hu.bd z) (norm_nonneg _))
      _ = C * ∫ z, ‖Φ z - Ψ z‖ := integral_const_mul _ _
      _ ≤ C * (ε / (3 * (C + 1))) := mul_le_mul_of_nonneg_left a2 hC
      _ ≤ ε / 3 := by rw [mul_div_assoc', div_le_div_iff₀ (by positivity)
          (by positivity)]; nlinarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (h Ψ (a3.memLp_of_hasCompactSupport a1))
      (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have b1 := key _ (H n)
  have b2 := key _ H'
  have b3 := hN n hn
  rw [dist_eq_norm] at b3 ⊢
  rw [show (∫ z, ν n z * Φ z) - ∫ z, ω z * Φ z = ((∫ z, ν n z * Φ z) - ∫ z, ν n z * Ψ z)
      + ((∫ z, ν n z * Ψ z) - ∫ z, ω z * Ψ z) - ((∫ z, ω z * Φ z) - ∫ z, ω z * Ψ z) by ring]
  refine (norm_sub_le _ _).trans_lt ?_
  linarith [norm_add_le ((∫ z, ν n z * Φ z) - ∫ z, ν n z * Ψ z) ((∫ z, ν n z * Ψ z) - ∫ z,
      ω z * Ψ z)]

/-- a weak limit keeps the bound -/
lemma w_bd {ν : ℕ → ℂ → ℂ} {ω : ℂ → ℂ} {b : ℂ → ℝ} (hb : LocallyIntegrable b)
    (hν : ∀ n z, ‖ν n z‖ ≤ b z) (hω : MemLp ω 2 volume) (hωm : Measurable ω)
    (h :
      ∀ Φ : ℂ → ℂ,
        MemLp Φ 2 volume → Tendsto (fun n => ∫ z, ν n z * Φ z) atTop (𝓝 (∫ z, ω z * Φ z))) :
    ∀ᵐ z, ‖ω z‖ ≤ b z :=
  by
  have key : ∀ m : ℕ, ∀ᵐ z ∂(volume.restrict (closedBall (0 : ℂ) m)), ‖ω z‖ ≤ b z :=
    fun m =>
    by
    have hfin : volume (closedBall (0 : ℂ) m) < ⊤ :=
      (isCompact_closedBall _ _).measure_lt_top
    have hbi : IntegrableOn b (closedBall (0 : ℂ) m) :=
      hb.integrableOn_isCompact (isCompact_closedBall _ _)
    have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) m)) :=
      ⟨by rwa [Measure.restrict_apply_univ]⟩
    have hωi : IntegrableOn ω (closedBall (0 : ℂ) m) :=
      (hω.restrict _).integrable (by norm_num)
    refine ae_le_of_forall_setIntegral_le hωi.norm hbi fun s hs _ => ?_
    rw [Measure.restrict_restrict hs]
    set S := s ∩ closedBall (0 : ℂ) m with hS
    have hSm : MeasurableSet S := hs.inter measurableSet_closedBall
    have hSf : volume S ≠ ⊤ := ((measure_mono inter_subset_right).trans_lt hfin).ne
    set Φ : ℂ → ℂ := S.indicator fun z => conj (ω z) / ‖ω z‖ with hΦ
    have hΦm : Measurable Φ :=
      (((continuous_conj.measurable.comp hωm)).div
            (measurable_ofReal.comp hωm.norm)).indicator
        hSm
    have hΦ1 : ∀ z, ‖Φ z‖ ≤ ‖S.indicator (fun _ => (1 : ℝ)) z‖ := fun z =>
      by
      by_cases hz : z ∈ S
      · rw [hΦ, indicator_of_mem hz, indicator_of_mem hz, norm_div, RCLike.norm_conj,
          norm_real, norm_norm, norm_one];
        exact div_self_le_one _
      · rw [hΦ, indicator_of_notMem hz, norm_zero]; exact norm_nonneg _
    have hI : MemLp (S.indicator fun _ => (1 : ℝ)) 2 volume :=
      memLp_indicator_const 2 hSm.nullMeasurableSet (1 : ℝ) (.inr hSf)
    have h1 := h Φ (MemLp.of_le hI hΦm.aestronglyMeasurable (.of_forall hΦ1))
    have e1 : ∫ z, ω z * Φ z = ((∫ z in S, ‖ω z‖ : ℝ) : ℂ) :=
      by
      rw [← integral_complex_ofReal, ← integral_indicator hSm]
      congr 1; funext z
      by_cases hz : z ∈ S
      · rw [hΦ, indicator_of_mem hz, indicator_of_mem hz, mul_div_assoc', mul_conj,
          normSq_eq_norm_sq]
        rcases eq_or_ne (‖ω z‖) 0 with h2 | h2
        · simp [h2]
        · push_cast; field_simp
      · rw [hΦ, indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]
    have e2 : ∀ n, ‖∫ z, ν n z * Φ z‖ ≤ ∫ z in S, b z := fun n =>
      by
      rw [← integral_indicator hSm]
      refine
        norm_integral_le_of_norm_le
          ((hbi.mono_set inter_subset_right).integrable_indicator hSm)
          (.of_forall fun z => ?_)
      by_cases hz : z ∈ S
      · have := hΦ1 z
        rw [indicator_of_mem hz, norm_one] at this
        rw [indicator_of_mem hz, norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) this).trans (hν n z)
      · rw [hΦ, indicator_of_notMem hz, indicator_of_notMem hz, mul_zero, norm_zero]
    have h2 := le_of_tendsto h1.norm (.of_forall e2)
    rw [e1, norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at h2
    exact h2
  have h1 : ∀ᵐ z, ∀ m : ℕ, z ∈ closedBall (0 : ℂ) m → ‖ω z‖ ≤ b z :=
    ae_all_iff.2 fun m => (ae_restrict_iff' measurableSet_closedBall).1 (key m)
  filter_upwards [h1] with z hz
  obtain ⟨m, hm⟩ := exists_nat_ge ‖z‖
  exact hz m (mem_closedBall_zero_iff.2 hm)

/-- **weak compactness** of the coefficients with a common bound and a common support -/
theorem sel {ν : ℕ → ℂ → ℂ} (H : ∀ n, Bm (ν n) C R) :
    ∃ (φ : ℕ → ℕ) (ω : ℂ → ℂ),
      StrictMono φ ∧
        Bm ω C R ∧
          ∀ Φ : ℂ → ℂ,
            Integrable Φ →
              Tendsto (fun n => ∫ z, ν (φ n) z * Φ z) atTop (𝓝 (∫ z, ω z * Φ z)) :=
  by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have hC : 0 ≤ C := (norm_nonneg _).trans ((H 0).bd 0)
  obtain ⟨V, hV, hVb⟩ := lp_bd (p := 2) R
  obtain ⟨φ, x, hφ, hx⟩ :=
    exists_weak_subseq_of_bounded (𝕜 := ℂ) (x := fun n => ((H n).memLp 2).toLp (ν n)) (C :=
      C * V) fun n => by
      rw [Lp.norm_toLp]
      exact
        ENNReal.toReal_le_of_le_ofReal (by positivity)
          (hVb _ _ (H n).meas (H n).bd (H n).supp).2
  have hxm : Measurable (x : ℂ → ℂ) := (Lp.stronglyMeasurable x).measurable
  have hw :
    ∀ Φ : ℂ → ℂ,
      MemLp Φ 2 volume →
        Tendsto (fun n => ∫ z, ν (φ n) z * Φ z) atTop (𝓝 (∫ z, x z * Φ z)) :=
    fun Φ hΦ => by
    have hΦ' : MemLp (fun z => conj (Φ z)) 2 volume := hΦ.star
    have e :
      ∀ (u : Lp ℂ 2 (volume : Measure ℂ)) (v : ℂ → ℂ),
        u =ᵐ[volume] v → inner ℂ u (hΦ'.toLp _) = conj (∫ z, v z * Φ z) :=
      fun u v huv => by
      rw [L2.inner_def, ← integral_conj]
      refine integral_congr_ae ?_
      filter_upwards [huv, hΦ'.coeFn_toLp] with z a1 a2
      rw [a1, a2, RCLike.inner_apply, map_mul]; ring
    have h1 := hx (hΦ'.toLp _)
    rw [e x x (EventuallyEq.refl _ _)] at h1
    have h2 := (continuous_conj.tendsto _).comp h1
    rw [conj_conj] at h2
    refine h2.congr fun n => ?_
    dsimp only [Function.comp]
    rw [e _ (ν (φ n)) (MemLp.coeFn_toLp _), conj_conj]
  set b : ℂ → ℝ := (closedBall (0 : ℂ) R).indicator fun _ => C with hb
  have hbi : Integrable b :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have hxb :=
    w_bd hbi.locallyIntegrable
      (fun n z => by
        by_cases hz : z ∈ closedBall (0 : ℂ) R
        · rw [hb, indicator_of_mem hz]; exact (H (φ n)).bd z
        · rw [hb, indicator_of_notMem hz,
            (H (φ n)).supp z (by rwa [mem_closedBall_zero_iff, not_le] at hz), norm_zero])
      (Lp.memLp x) hxm hw
  set T : Set ℂ := {z | ‖x z‖ ≤ C} ∩ closedBall 0 R with hT
  have hTm : MeasurableSet T :=
    (measurableSet_le hxm.norm measurable_const).inter measurableSet_closedBall
  have he : T.indicator (x : ℂ → ℂ) =ᵐ[volume] x :=
    by
    filter_upwards [hxb] with z hz
    by_cases h1 : z ∈ closedBall (0 : ℂ) R
    · rw [hb, indicator_of_mem h1] at hz
      exact indicator_of_mem (show z ∈ T from ⟨hz, h1⟩) _
    · rw [hb, indicator_of_notMem h1] at hz
      rw [indicator_of_notMem fun h : z ∈ T => h1 h.2, norm_le_zero_iff.1 hz]
  have hω : Bm (T.indicator (x : ℂ → ℂ)) C R :=
    by
    refine
      ⟨hxm.indicator hTm, fun z => ?_, fun z hz =>
        indicator_of_notMem (fun h : z ∈ T => hz.not_ge (mem_closedBall_zero_iff.1 h.2)) _⟩
    by_cases h1 : z ∈ T
    · rw [indicator_of_mem h1]; exact h1.1
    · rw [indicator_of_notMem h1, norm_zero]; exact hC
  refine ⟨φ, _, hφ, hω, fun Φ hΦ => w1 (fun n => H (φ n)) hω (fun Φ hΦ => ?_) hΦ⟩
  have e : ∫ z, T.indicator (x : ℂ → ℂ) z * Φ z = ∫ z, x z * Φ z :=
    integral_congr_ae (by filter_upwards [he] with z hz; rw [hz])
  rw [e]; exact hw Φ hΦ

/-- **the Cauchy transforms converge locally uniformly** -/
theorem cau {ν : ℕ → ℂ → ℂ} {ω : ℂ → ℂ} (H : ∀ n, Bm (ν n) C R) (H' : Bm ω C R)
    (h :
      ∀ Φ : ℂ → ℂ,
        Integrable Φ → Tendsto (fun n => ∫ z, ν n z * Φ z) atTop (𝓝 (∫ z, ω z * Φ z))) :
    TendstoLocallyUniformly (fun n => cauchyTransform (ν n)) (cauchyTransform ω) atTop :=
  by
  have hC : 0 ≤ C := (norm_nonneg _).trans (H'.bd 0)
  have hB1 : Bm ((closedBall (0 : ℂ) R).indicator fun _ => (1 : ℂ)) 1 R :=
    ⟨measurable_const.indicator measurableSet_closedBall, fun z =>
      (norm_indicator_le_norm_self _ _).trans (by simp), fun z hz =>
      indicator_of_notMem (fun h => hz.not_ge (mem_closedBall_zero_iff.1 h)) _⟩
  have hpt :
    ∀ z, Tendsto (fun n => cauchyTransform (ν n) z) atTop (𝓝 (cauchyTransform ω z)) :=
    fun z =>
    by
    have h1 :=
      h _
        (integrable_div_sub_of_memLp_of_support (p := 4) (by norm_num) (by norm_num)
          (hB1.memLp 4) hB1.supp z)
    have e :
      ∀ u,
        Bm u C R →
          cauchyTransform u z =
            -(1 / (Real.pi : ℂ)) *
              ∫ ζ,
                u ζ * ((closedBall (0 : ℂ) R).indicator (fun _ => (1 : ℂ)) ζ / (ζ - z)) :=
      fun u hu => by
      rw [cauchyTransform]
      congr 2; funext ζ
      by_cases hz : ζ ∈ closedBall (0 : ℂ) R
      · rw [indicator_of_mem hz]; ring
      · rw [hu.supp ζ (by rwa [mem_closedBall_zero_iff, not_le] at hz)]; ring
    rw [e ω H']
    exact (h1.const_mul _).congr fun n => (e _ (H n)).symm
  obtain ⟨A, hA, hAb⟩ :=
    cauchyTransform_sub_le_holder_uniform (p := 4) (R := R) (by norm_num) (by norm_num)
  obtain ⟨V, hV, hVb⟩ := lp_bd (p := 4) R
  have ho :
    ∀ u,
      Bm u C R →
        ∀ z₁ z₂,
          ‖cauchyTransform u z₁ - cauchyTransform u z₂‖ ≤
            A * (C * V) * ‖z₁ - z₂‖ ^ (1 / 2 : ℝ) :=
    fun u hu z₁ z₂ =>
    by
    refine (hAb u (hu.memLp 4) hu.supp z₁ z₂).trans ?_
    rw [show (1 - 2 / (4 : ℝ≥0∞).toReal : ℝ) = 1 / 2 by norm_num]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hA) (by positivity)
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hVb _ _ hu.meas hu.bd hu.supp).2
  refine Metric.tendstoLocallyUniformly_iff.2 fun ε hε x => ?_
  have h1 : Tendsto (fun y : ℂ => A * (C * V) * ‖y - x‖ ^ (1 / 2 : ℝ)) (𝓝 x) (𝓝 0) :=
    by
    have : Continuous fun y : ℂ => A * (C * V) * ‖y - x‖ ^ (1 / 2 : ℝ) := by
      refine
        continuous_const.mul
          (Continuous.rpow_const (by fun_prop) fun _ => .inr (by norm_num))
    have h2 := this.tendsto x
    simpa using h2
  refine ⟨_, h1.eventually_lt_const (show (0 : ℝ) < ε / 3 by positivity), ?_⟩
  filter_upwards [Metric.tendsto_nhds.1 (hpt x) (ε / 3) (by positivity)] with n hn y hy
  have b1 := (ho _ (H n) y x).trans_lt hy
  have b2 := (ho _ H' y x).trans_lt hy
  rw [dist_eq_norm] at hn ⊢
  rw [show
      cauchyTransform ω y - cauchyTransform (ν n) y =
        (cauchyTransform ω y - cauchyTransform ω x) -
            (cauchyTransform (ν n) x - cauchyTransform ω x) -
          (cauchyTransform (ν n) y - cauchyTransform (ν n) x)
      by ring]
  linarith [norm_sub_le
      ((cauchyTransform ω y - cauchyTransform ω x) -
        (cauchyTransform (ν n) x - cauchyTransform ω x))
      (cauchyTransform (ν n) y - cauchyTransform (ν n) x),
    norm_sub_le (cauchyTransform ω y - cauchyTransform ω x)
      (cauchyTransform (ν n) x - cauchyTransform ω x)]

end MLC.Dh
