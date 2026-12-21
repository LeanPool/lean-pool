/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import LeanPool.LiYau.SmallTimes

/-!
# Paper, Lemma `LY-delta-lower-bound`

If `X` has two points and the kernel inequality holds with `0 < δ` for `0 < t < T`, then
`δ ≥ 1`.

Two further inputs from the literature are recorded as fields of `ShortTimeKernel`:
* `davies_gaffney_avg`: the Davies–Gaffney estimate (ana-Davies-Gaffney) [Sturm95, Thm 1.8],
  `⟨1_E, P_s 1_F⟩ ≤ √(μ(E)μ(F)) e^{-D²/(4s)}`, in the averaged form: a lower bound `c` for
  `w ↦ ∫_E p_s(z,w) dμ(z)` on `F` satisfies `c μ(F) ≤ √(μ(E)μ(F)) e^{-D²/(4s)}`;
* `inner_tendsto`: `⟨1_E, P_s 1_E⟩ → μ(E)` as `s ↓ 0`, by strong continuity of `P_s` on
  `L²(X,μ)` [FOT, Lemma 1.3.2].

Proof (paper): with `c < 1 - δ` and `κ = δ/(1-c) < 1`, Lemma `Harnack-form` on `(0,T)` gives
`p_{ct}(z,x) ≤ C e^{κ d(x,y)²/(4t)} p_t(z,y)`; this is the paper's comparison
(LY-delta-comparison) with `b = c`, `a = 1/κ`. Integrating over `z, x ∈ E = B(x₀,ε)` and using
Davies–Gaffney between `E` and `F = B(y₀,ε)` gives
`⟨1_E,P_{ct}1_E⟩ ≤ C' exp((κ(D+2ε)² - (D-2ε)²)/(4t)) → 0`, while the left side tends to `μ(E) > 0`.

Scope: here `δ > 0`; the cases `δ < 0` and `δ = 0` are in `DeltaNeg.lean`
(`one_le_delta_real`, every real `δ`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric

namespace LiYau

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- A heat kernel with the short-time inputs of Lemma `LY-delta-lower-bound`. -/
structure ShortTimeKernel (X : Type*) [MetricSpace X] [MeasurableSpace X]
    extends HeatKernelSpace X where
  /-- Davies–Gaffney [Sturm95, Thm 1.8], averaged form of (ana-Davies-Gaffney). -/
  davies_gaffney_avg : ∀ (E F : Set X), MeasurableSet E → MeasurableSet F → μ E < ⊤ →
    μ F < ⊤ → ∀ s > 0, ∀ D ≥ 0, (∀ z ∈ E, ∀ w ∈ F, D ≤ dist z w) →
    ∀ c : ℝ, (∀ w ∈ F, c ≤ ∫ z in E, p s z w ∂μ) →
    c * (μ F).toReal ≤ Real.sqrt ((μ E).toReal * (μ F).toReal) * Real.exp (-D ^ 2 / (4 * s))
  /-- Strong continuity of `P_s` on `L²` [FOT, Lemma 1.3.2]: `⟨1_E, P_s 1_E⟩ → μ(E)`. -/
  inner_tendsto : ∀ E : Set X, MeasurableSet E → μ E < ⊤ →
    Tendsto (fun s => ∫ x in E, ∫ z in E, p s z x ∂μ ∂μ) (𝓝[>] 0) (𝓝 (μ E).toReal)

/-- Choice of `ε`: `κ (D+2ε)² < (D-2ε)²` and `2ε < D`. -/
lemma exists_eps {κ D : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hD : 0 < D) :
    ∃ ε : ℝ, 0 < ε ∧ 2 * ε < D ∧ κ * (D + 2 * ε) ^ 2 < (D - 2 * ε) ^ 2 := by
  set r := Real.sqrt κ with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg κ
  have hr1 : r < 1 := by
    rw [hr, show (1:ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt hκ0 hκ1
  have hrr : r ^ 2 = κ := Real.sq_sqrt hκ0
  refine ⟨D * (1 - r) / (4 * (1 + r)), by positivity, ?_, ?_⟩
  · rw [show 2 * (D * (1 - r) / (4 * (1 + r))) = D * ((1 - r) / (2 * (1 + r))) by
      field_simp; ring]
    have : (1 - r) / (2 * (1 + r)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    nlinarith
  · set ε := D * (1 - r) / (4 * (1 + r)) with hε
    have h2 : 2 * ε * (1 + r) = D * (1 - r) / 2 := by rw [hε]; field_simp; ring
    have h3 : D - 2 * ε - r * (D + 2 * ε) = D * (1 - r) / 2 := by
      rw [show D - 2 * ε - r * (D + 2 * ε) = D * (1 - r) - 2 * ε * (1 + r) by ring, h2]; ring
    have h4 : 0 < D * (1 - r) / 2 := by
      have : 0 < 1 - r := by linarith
      positivity
    have hε0 : 0 ≤ ε := by rw [hε]; positivity
    have h5 : 0 ≤ r * (D + 2 * ε) := by positivity
    have h6 : r * (D + 2 * ε) < D - 2 * ε := by linarith
    rw [← hrr, show r ^ 2 * (D + 2 * ε) ^ 2 = (r * (D + 2 * ε)) ^ 2 by ring]
    nlinarith

/-- The Harnack gap at times `ct < t`, bounded for `d ≤ R`. -/
lemma gap_le {A Λ δ c t d R : ℝ} (hδ : 0 < δ) (hc0 : 0 < c) (hc1 : c < 1) (ht : 0 < t)
    (hd : 0 ≤ d) (hdR : d ≤ R) :
    harnackGap A Λ δ (c * t) t d ≤
      A / δ * Real.log (1 / c) + Λ * ((1 - c) * t) / δ + δ * R ^ 2 / (4 * ((1 - c) * t)) := by
  unfold harnackGap
  have e1 : t / (c * t) = 1 / c := by field_simp
  have e2 : t - c * t = (1 - c) * t := by ring
  rw [e1, e2]
  have hpos : 0 < 4 * ((1 - c) * t) := by
    have : 0 < 1 - c := by linarith
    positivity
  have hd2 : d ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hd hdR 2
  have : δ * d ^ 2 / (4 * ((1 - c) * t)) ≤ δ * R ^ 2 / (4 * ((1 - c) * t)) :=
    (div_le_div_iff_of_pos_right hpos).mpr (mul_le_mul_of_nonneg_left hd2 hδ.le)
  linarith

namespace ShortTimeKernel

variable (K : ShortTimeKernel X)
variable [OpensMeasurableSpace X] [SecondCountableTopology X] [GeodesicSpace X]

/-- The comparison (LY-delta-comparison): `p_{ct}(z,x) ≤ p_t(z,y) e^{gap}` for `0 < t < T`. -/
lemma comparison {A Λ δ T c t : ℝ} (hδ : 0 < δ)
    (hsmall : K.toHeatKernelSpace.LYBelow A Λ δ T) (hc0 : 0 < c) (hc1 : c < 1)
    (ht : 0 < t) (htT : t < T) (z x y : X) :
    K.p (c * t) z x ≤ K.p t z y * Real.exp (harnackGap A Λ δ (c * t) t (dist x y)) := by
  have hct : 0 < c * t := mul_pos hc0 ht
  have hlt : c * t < t := by nlinarith
  have h1 := K.toHeatKernelSpace.harnack_below hδ hsmall z (c * t) ⟨hct, by linarith⟩ t
    ⟨ht, htT⟩ hlt x y
  have e1 : K.p (c * t) z x = Real.exp (K.toHeatKernelSpace.logp z (c * t) x) :=
    (Real.exp_log (K.pos _ hct z x)).symm
  have e2 : K.p t z y = Real.exp (K.toHeatKernelSpace.logp z t y) :=
    (Real.exp_log (K.pos t ht z y)).symm
  rw [e1, e2, ← Real.exp_add]
  exact Real.exp_le_exp.mpr h1

omit [SecondCountableTopology X] [GeodesicSpace X] in
/-- The averaged inequality from a general comparison. -/
lemma inner_le_of {c κ K0 t ε : ℝ} (hc0 : 0 < c) (hκ : 0 ≤ κ) (ht : 0 < t)
    (hcomp : ∀ z x y, K.p (c * t) z x ≤ K.p t z y * Real.exp (K0 + κ * dist x y ^ 2 / (4 * t)))
    {x₀ y₀ : X} (hε : 0 < ε) (h2ε : 2 * ε < dist x₀ y₀) :
    ∫ x in ball x₀ ε, ∫ z in ball x₀ ε, K.p (c * t) z x ∂K.μ ∂K.μ ≤
      (K.μ (ball x₀ ε)).toReal * Real.sqrt ((K.μ (ball x₀ ε)).toReal * (K.μ (ball y₀ ε)).toReal)
        / (K.μ (ball y₀ ε)).toReal *
      Real.exp (K0 + κ * (dist x₀ y₀ + 2 * ε) ^ 2 / (4 * t)
        + -(dist x₀ y₀ - 2 * ε) ^ 2 / (4 * t)) := by
  set D := dist x₀ y₀
  set E := ball x₀ ε
  set F := ball y₀ ε
  have hEm : MeasurableSet E := measurableSet_ball
  have hFm : MeasurableSet F := measurableSet_ball
  have hEf : K.μ E < ⊤ := K.measure_ball_lt_top x₀ ε
  have hFf : K.μ F < ⊤ := K.measure_ball_lt_top y₀ ε
  have := K.isOpenPosMeasure
  have hE0 : 0 < (K.μ E).toReal := ENNReal.toReal_pos (measure_ball_pos K.μ x₀ hε).ne' hEf.ne
  have hF0 : 0 < (K.μ F).toReal := ENNReal.toReal_pos (measure_ball_pos K.μ y₀ hε).ne' hFf.ne
  set Gap := K0 + κ * (D + 2 * ε) ^ 2 / (4 * t)
  set M := Real.exp Gap
  have hM : 0 < M := Real.exp_pos _
  have hct : 0 < c * t := mul_pos hc0 ht
  have hdEF : ∀ x ∈ E, ∀ y ∈ F, dist x y ≤ D + 2 * ε := by
    intro x hx y hy
    have := dist_triangle4 x x₀ y₀ y
    rw [mem_ball] at hx hy
    rw [dist_comm] at hy
    linarith
  have hsep : ∀ z ∈ E, ∀ w ∈ F, D - 2 * ε ≤ dist z w := by
    intro z hz w hw
    have := dist_triangle4 x₀ z w y₀
    rw [mem_ball] at hz hw
    rw [dist_comm] at hz
    linarith
  have hint : ∀ y, IntegrableOn (fun z => K.p t z y) E K.μ := by
    intro y
    have : (fun z => K.p t z y) = K.p t y := funext fun z => K.symm t z y
    rw [this]; exact (K.integrable t ht y).integrableOn
  have hin : ∀ y ∈ F, ∀ x ∈ E,
      ∫ z in E, K.p (c * t) z x ∂K.μ ≤ M * ∫ z in E, K.p t z y ∂K.μ := by
    intro y hy x hx
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => (K.pos _ hct z x).le)
      ((hint y).const_mul M) (Eventually.of_forall fun z => ?_)
    have h1 := hcomp z x y
    have hd2 : dist x y ^ 2 ≤ (D + 2 * ε) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (hdEF x hx y hy) 2
    have h2 : K0 + κ * dist x y ^ 2 / (4 * t) ≤ Gap := by
      have : κ * dist x y ^ 2 / (4 * t) ≤ κ * (D + 2 * ε) ^ 2 / (4 * t) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd2 hκ) (by positivity)
      simp only [Gap]; linarith
    have h3 : Real.exp (K0 + κ * dist x y ^ 2 / (4 * t)) ≤ M := Real.exp_le_exp.mpr h2
    have h4 := mul_le_mul_of_nonneg_left h3 (K.pos t ht z y).le
    change K.p (c * t) z x ≤ M * K.p t z y
    linarith
  set I1 := ∫ x in E, ∫ z in E, K.p (c * t) z x ∂K.μ ∂K.μ
  have hout : ∀ y ∈ F, I1 ≤ (K.μ E).toReal * (M * ∫ z in E, K.p t z y ∂K.μ) := by
    intro y hy
    have hc : IntegrableOn (fun _ : X => M * ∫ z in E, K.p t z y ∂K.μ) E K.μ :=
      integrableOn_const hEf.ne
    calc I1 ≤ ∫ _ in E, M * ∫ z in E, K.p t z y ∂K.μ ∂K.μ :=
          integral_mono_of_nonneg
            (Eventually.of_forall fun x => setIntegral_nonneg hEm fun z _ => (K.pos _ hct z x).le)
            hc ((ae_restrict_iff' hEm).mpr (Eventually.of_forall fun x hx => hin y hy x hx))
      _ = (K.μ E).toReal * (M * ∫ z in E, K.p t z y ∂K.μ) := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def]
  have hpos : 0 < (K.μ E).toReal * M := mul_pos hE0 hM
  have hDG := K.davies_gaffney_avg E F hEm hFm hEf hFf t ht (D - 2 * ε) (by linarith) hsep
    (I1 / ((K.μ E).toReal * M)) (fun w hw => by
      rw [div_le_iff₀ hpos]
      have := hout w hw
      linarith)
  set S := Real.sqrt ((K.μ E).toReal * (K.μ F).toReal)
  have hMe : M * Real.exp (-(D - 2 * ε) ^ 2 / (4 * t)) =
      Real.exp (Gap + -(D - 2 * ε) ^ 2 / (4 * t)) := by
    rw [Real.exp_add]
  rw [← hMe]
  calc I1 = I1 / ((K.μ E).toReal * M) * (K.μ F).toReal * ((K.μ E).toReal * M / (K.μ F).toReal) := by
        field_simp
    _ ≤ S * Real.exp (-(D - 2 * ε) ^ 2 / (4 * t)) * ((K.μ E).toReal * M / (K.μ F).toReal) :=
        mul_le_mul_of_nonneg_right hDG (by positivity)
    _ = (K.μ E).toReal * S / (K.μ F).toReal * (M * Real.exp (-(D - 2 * ε) ^ 2 / (4 * t))) := by
        ring

/-- The averaged inequality: for `t ∈ (0,T)`, `⟨1_E, P_{ct} 1_E⟩ ≤ C' e^{G(t)}`. -/
lemma inner_le {A Λ δ T c t ε : ℝ} (hδ : 0 < δ)
    (hsmall : K.toHeatKernelSpace.LYBelow A Λ δ T) (hc0 : 0 < c) (hc1 : c < 1)
    (ht : 0 < t) (htT : t < T) {x₀ y₀ : X} (hε : 0 < ε) (h2ε : 2 * ε < dist x₀ y₀) :
    ∫ x in ball x₀ ε, ∫ z in ball x₀ ε, K.p (c * t) z x ∂K.μ ∂K.μ ≤
      (K.μ (ball x₀ ε)).toReal * Real.sqrt ((K.μ (ball x₀ ε)).toReal * (K.μ (ball y₀ ε)).toReal)
        / (K.μ (ball y₀ ε)).toReal *
      Real.exp (A / δ * Real.log (1 / c) + Λ * ((1 - c) * t) / δ
        + δ * (dist x₀ y₀ + 2 * ε) ^ 2 / (4 * ((1 - c) * t))
        + -(dist x₀ y₀ - 2 * ε) ^ 2 / (4 * t)) := by
  have hsub : 0 < 1 - c := sub_pos.mpr hc1
  have htime : t - c * t = (1 - c) * t := by ring
  have hratio : t / (c * t) = 1 / c := by field_simp [hc0.ne', ht.ne']
  have hspatial (d : ℝ) : δ / (1 - c) * d ^ 2 / (4 * t) =
      δ * d ^ 2 / (4 * ((1 - c) * t)) := by
    field_simp [hsub.ne', ht.ne']
  have hcompare z x y := K.comparison hδ hsmall hc0 hc1 ht htT z x y
  simp only [harnackGap, htime, hratio, ← hspatial] at hcompare
  simpa only [hspatial] using
    K.inner_le_of hc0 (div_nonneg hδ.le hsub.le) ht hcompare hε h2ε

/-- Paper, Lemma `LY-delta-lower-bound` (for `δ > 0`): if `X` has two distinct points and the
kernel inequality holds with constants `A, Λ, δ` for `0 < t < T`, then `δ ≥ 1`. -/
theorem one_le_delta {A Λ δ T : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hsmall : K.toHeatKernelSpace.LYBelow A Λ δ T) {x₀ y₀ : X} (hxy : x₀ ≠ y₀) : 1 ≤ δ := by
  by_contra hlt
  replace hlt : δ < 1 := not_le.mp hlt
  set D := dist x₀ y₀ with hD_def
  have hD : 0 < D := dist_pos.mpr hxy
  obtain ⟨c, hc0, hc1, hκ⟩ : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ δ / (1 - c) < 1 :=
    ⟨(1 - δ) / 2, by linarith, by linarith, by rw [div_lt_one (by linarith)]; linarith⟩
  have h1c : 0 < 1 - c := by linarith
  obtain ⟨ε, hε, h2ε, hkey⟩ := exists_eps (div_nonneg hδ.le h1c.le) hκ hD
  set E := ball x₀ ε
  set F := ball y₀ ε
  have hEm : MeasurableSet E := measurableSet_ball
  have hEf : K.μ E < ⊤ := K.measure_ball_lt_top x₀ ε
  have := K.isOpenPosMeasure
  have hE0 : 0 < (K.μ E).toReal := ENNReal.toReal_pos (measure_ball_pos K.μ x₀ hε).ne' hEf.ne
  set Cst := (K.μ E).toReal * Real.sqrt ((K.μ E).toReal * (K.μ F).toReal) / (K.μ F).toReal
  set α := A / δ * Real.log (1 / c)
  set lam := Λ * (1 - c) / δ
  set β := ((D - 2 * ε) ^ 2 - δ / (1 - c) * (D + 2 * ε) ^ 2) / 4
  have hβ : 0 < β := by simp only [β]; linarith
  -- the exponent
  have hG : ∀ t, 0 < t → A / δ * Real.log (1 / c) + Λ * ((1 - c) * t) / δ
      + δ * (D + 2 * ε) ^ 2 / (4 * ((1 - c) * t)) + -(D - 2 * ε) ^ 2 / (4 * t)
      = (α + lam * t) + -(β * t⁻¹) := by
    intro t ht
    simp only [α, lam, β]
    field_simp
    ring
  -- limits
  have hR : Tendsto (fun t : ℝ => Cst * Real.exp ((α + lam * t) + -(β * t⁻¹))) (𝓝[>] 0)
      (𝓝 (Cst * 0)) := by
    have hlin : Tendsto (fun t : ℝ => α + lam * t) (𝓝[>] 0) (𝓝 (α + lam * 0)) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).tendsto' 0 _ rfl).mono_left
        nhdsWithin_le_nhds
    have hinv : Tendsto (fun t : ℝ => -(β * t⁻¹)) (𝓝[>] 0) atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hβ)
    exact ((Real.tendsto_exp_atBot.comp (hlin.add_atBot hinv))).const_mul Cst
  rw [mul_zero] at hR
  have hct : Tendsto (fun t : ℝ => c * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun t ht =>
      mul_pos hc0 ht⟩
    have hc : Tendsto (fun t : ℝ => c * t) (𝓝 0) (𝓝 0) := by
      have h2 : Tendsto (fun t : ℝ => c * t) (𝓝 0) (𝓝 (c * 0)) :=
        tendsto_const_nhds.mul tendsto_id
      rwa [mul_zero] at h2
    exact hc.mono_left nhdsWithin_le_nhds
  have hI := (K.inner_tendsto E hEm hEf).comp hct
  have hhalf : 0 < (K.μ E).toReal / 2 := by positivity
  have e1 : ∀ᶠ t in 𝓝[>] (0:ℝ), (K.μ E).toReal / 2 <
      ∫ x in E, ∫ z in E, K.p (c * t) z x ∂K.μ ∂K.μ :=
    hI.eventually (lt_mem_nhds (half_lt_self hE0))
  have e2 : ∀ᶠ t in 𝓝[>] (0:ℝ), Cst * Real.exp ((α + lam * t) + -(β * t⁻¹)) <
      (K.μ E).toReal / 2 := hR.eventually (gt_mem_nhds hhalf)
  have e3 : ∀ᶠ t in 𝓝[>] (0:ℝ), t < T := nhdsWithin_le_nhds (gt_mem_nhds hT)
  have e4 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, h1, h2, h3, h4⟩ := (e1.and (e2.and (e3.and e4))).exists
  have hle := K.inner_le hδ hsmall hc0 hc1 h4 h3 hε h2ε
  rw [hG t h4] at hle
  linarith

end ShortTimeKernel

end LiYau
