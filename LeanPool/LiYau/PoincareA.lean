/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import LeanPool.LiYau.RemoveDilation
public import LeanPool.LiYau.LocalPI

/-!
# Theorem A(d): the scale-invariant local Poincaré inequality

Assembly of Lemma `ana-local-PI` (`local_PI`, dilated), the volume growth estimate
(`volume_growth'`, Theorem A(b)) and the abstract Lemma `remove-dilation`
(`remove_dilation`). Lebesgue differentiation along chains of closed balls comes from
Mathlib (`IsUnifLocDoublingMeasure.ae_tendsto_average`), for which we derive the uniform
local doubling property of `μ` from `volume_growth'`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau



/-- The volume-growth factor `4 (1 + δ/(4θ) q²)^{A/δ} e^{L + 1/2}`. -/
noncomputable def vg (A δ θ q L : ℝ) : ℝ :=
  4 * (1 + δ / (4 * θ) * q ^ 2) ^ (A / δ) * Real.exp (L + 1 / 2)

lemma vg_pos {A δ θ : ℝ} (hδ : 0 < δ) (hθ : 0 < θ) (q L : ℝ) : 0 < vg A δ θ q L := by
  unfold vg
  have : 0 < 1 + δ / (4 * θ) * q ^ 2 := by positivity
  positivity

lemma vg_mono {A δ θ q q' L L' : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (hθ : 0 < θ) (hq' : 0 ≤ q')
    (hq : q' ≤ q) (hL : L' ≤ L) : vg A δ θ q' L' ≤ vg A δ θ q L := by
  unfold vg
  have h1 : 0 ≤ δ / (4 * θ) := by positivity
  have h2 : q' ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ hq' hq 2
  have h3 : (1 + δ / (4 * θ) * q' ^ 2) ^ (A / δ) ≤ (1 + δ / (4 * θ) * q ^ 2) ^ (A / δ) :=
    Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
  have h4 : Real.exp (L' + 1 / 2) ≤ Real.exp (L + 1 / 2) := Real.exp_le_exp.mpr (by linarith)
  exact mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num)) h4 (Real.exp_pos _).le
    (by positivity)

/-- Geodesic spaces have the geodesic step property used in `exists_chain`. -/
theorem geo_step {X : Type*} [MetricSpace X] [GeodesicSpace X] (y x : X) (t : ℝ) (ht : 0 ≤ t) :
    ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0 := by
  by_cases hd : dist y x ≤ t
  · exact ⟨x, hd, by rw [dist_self]; exact le_max_right _ _⟩
  · push Not at hd
    obtain ⟨γ, h0, h1, hL⟩ := GeodesicSpace.exists_curve y x
    set d := dist y x with hdd
    have hd0 : 0 < d := lt_of_le_of_lt ht hd
    have htd : t / d ≤ 1 := (div_le_one hd0).mpr hd.le
    refine ⟨γ (t / d), ?_, ?_⟩
    · have := hL 0 (t / d)
      rw [h0] at this
      calc dist y (γ (t / d)) ≤ d * |0 - t / d| := this
        _ = t := by
          rw [zero_sub, abs_neg, abs_of_nonneg (div_nonneg ht hd0.le)]
          field_simp
    · have := hL (t / d) 1
      rw [h1] at this
      refine this.trans (le_trans (le_of_eq ?_) (le_max_left _ _))
      rw [abs_of_nonpos (by linarith)]
      field_simp; ring

namespace PoincareKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : PoincareKernel X)

/-- Volume growth in measure form: for `0 < s ≤ R`, `R/s ≤ q` and `√Λ R ≤ L`,
`μ(B(x,R)) ≤ vg(q,L) μ(B(x,s))`. -/
theorem vol_le {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ) (x : X) {s R q L : ℝ}
    (hs : 0 < s) (hsR : s ≤ R) (hq : R / s ≤ q) (hL : Real.sqrt Λ * R ≤ L) :
    G.μ (ball x R) ≤ ENNReal.ofReal (vg A δ θ q L) * G.μ (ball x s) := by
  have h := G.volume_growth' hA hΛ hδ hθ hθA hLY x hs hsR
  have hle : vg A δ θ (R / s) (Real.sqrt Λ * R) ≤ vg A δ θ q L :=
    vg_mono hA.le hδ hθ (div_nonneg (hs.le.trans hsR) hs.le) hq hL
  have h' : G.V x R ≤ vg A δ θ q L * G.V x s := by
    have hV0 : 0 ≤ G.V x s := ENNReal.toReal_nonneg
    exact h.trans (mul_le_mul_of_nonneg_right hle hV0)
  have eR : G.μ (ball x R) = ENNReal.ofReal (G.V x R) :=
    (ENNReal.ofReal_toReal (G.measure_ball_lt_top x R).ne).symm
  have es : G.μ (ball x s) = ENNReal.ofReal (G.V x s) :=
    (ENNReal.ofReal_toReal (G.measure_ball_lt_top x s).ne).symm
  rw [eR, es, ← ENNReal.ofReal_mul (vg_pos hδ hθ q L).le]
  exact ENNReal.ofReal_le_ofReal h'

/-- `μ` is uniformly locally doubling (needed for Lebesgue differentiation). -/
theorem unifLocDoubling {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ) :
    IsUnifLocDoublingMeasure G.μ := by
  refine ⟨⟨(vg A δ θ 3 (3 * Real.sqrt Λ)).toNNReal, ?_⟩⟩
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds one_pos), self_mem_nhdsWithin]
    with ε h1 h0 x
  have h1 : ε < 1 := h1
  have h0 : 0 < ε := h0
  have hv := G.vol_le hA hΛ hδ hθ hθA hLY x (s := ε) (R := 3 * ε) (q := 3)
    (L := 3 * Real.sqrt Λ) h0 (by linarith) (by rw [mul_div_assoc, div_self h0.ne', mul_one])
    (by nlinarith [Real.sqrt_nonneg Λ])
  calc G.μ (closedBall x (2 * ε)) ≤ G.μ (ball x (3 * ε)) :=
        measure_mono (closedBall_subset_ball (by linarith))
    _ ≤ ENNReal.ofReal (vg A δ θ 3 (3 * Real.sqrt Λ)) * G.μ (ball x ε) := hv
    _ ≤ _ := mul_le_mul' le_rfl (measure_mono ball_subset_closedBall)

variable [BorelSpace X]

/-- Lebesgue differentiation along chains of closed balls inside `B(o,r)`. -/
theorem lebesgue_chain {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ) {o : X} {r : ℝ}
    {f : X → ℝ} (hf : IntegrableOn f (ball o r) G.μ) (ε : ℝ) :
    ∀ᵐ x ∂G.μ, x ∈ ball o r → ∀ (w : ℕ → X) (δ' : ℕ → ℝ), (∀ j, 0 < δ' j) →
      Tendsto δ' atTop (𝓝 0) → (∀ j, dist (w j) x ≤ δ' j / ε) →
      (∀ j, closedBall (w j) (δ' j) ⊆ ball o r) →
      Tendsto (fun j => ⨍ y in closedBall (w j) (δ' j), f y ∂G.μ) atTop (𝓝 (f x)) := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have := G.unifLocDoubling hA hΛ hδ hθ hθA hLY
  have hf' : LocallyIntegrable ((ball o r).indicator f) G.μ :=
    (hf.integrable_indicator measurableSet_ball).locallyIntegrable
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average (μ := G.μ) hf' (1 / ε)]
    with x hx hxB w δ' hδpos hδ hdist hsub
  have h1 : Tendsto δ' atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hδ, Eventually.of_forall hδpos⟩
  have h2 : ∀ᶠ j in atTop, x ∈ closedBall (w j) ((1 / ε) * δ' j) :=
    Eventually.of_forall fun j => by
      rw [mem_closedBall, dist_comm, one_div, inv_mul_eq_div]; exact hdist j
  have := hx w δ' h1 h2
  rw [Set.indicator_of_mem hxB] at this
  refine this.congr fun j => ?_
  rw [setAverage_eq, setAverage_eq,
    setIntegral_congr_fun measurableSet_closedBall
      (fun y hy => Set.indicator_of_mem (hsub j hy) f)]

/-- **Theorem A(d)**: the scale-invariant local Poincaré inequality. Let `θ > 0` with
`θ + 2√(Aθ) ≤ 1/2`, `B = B(o,r)` with `Λ r² ≤ 1`, and `f ∈ 𝓕_loc(B)`. Then for `p ≥ 1`
`∫_B |f - f_B|^p dμ ≤ (8 C_P r)^p M D ∫_B Γ(f)^{p/2} dμ`, with `C_P = 4(1+2√A)/m₀`,
`M = vg(12λ, 3)`, `D = vg(2, 4)`, constants depending only on `A, δ, θ`. -/
theorem poincare_A {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ) {o : X} {r : ℝ}
    (hr : 0 < r) (hΛr : Λ * r ^ 2 ≤ 1) {f : X → ℝ} (hfm : Measurable f)
    (hf : G.Floc (ball o r) f) (hfB : IntegrableOn f (ball o r) G.μ) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ x in ball o r, ENNReal.ofReal |f x - ⨍ y in ball o r, f y ∂G.μ| ^ p ∂G.μ ≤
      ENNReal.ofReal (8 * (4 * (1 + 2 * Real.sqrt A) / m0 A δ) * r) ^ p *
        (ENNReal.ofReal (vg A δ θ (12 * lam A δ) 3) * ENNReal.ofReal (vg A δ θ 2 4)) *
        ∫⁻ z in ball o r, ENNReal.ofReal (Real.sqrt (G.Γ f z)) ^ p ∂G.μ := by
  have := G.isOpenPosMeasure
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have hm0 := m0_pos A δ
  have hlam : 1 ≤ lam A δ := by
    unfold lam
    have : 0 ≤ 4 * (1 + 2 * Real.sqrt A) / m0 A δ := div_nonneg (by positivity) hm0.le
    linarith
  have hlam0 : 0 < lam A δ := by linarith
  set ε := 1 / (4 * lam A δ) with hεdef
  have hε : 0 < ε := by rw [hεdef]; exact div_pos one_pos (by linarith)
  have hel : 4 * lam A δ * ε ≤ 1 := by
    rw [hεdef, mul_one_div, div_self (by linarith)]
  have hε1 : ε ≤ 1 := by
    rw [hεdef, div_le_one (by linarith)]; linarith
  have hsΛ : Real.sqrt Λ * r ≤ 1 := by
    have hs2 : (Real.sqrt Λ * r) ^ 2 ≤ 1 := by rw [mul_pow, Real.sq_sqrt hΛ]; exact hΛr
    nlinarith [Real.sqrt_nonneg Λ, mul_nonneg (Real.sqrt_nonneg Λ) hr.le]
  have hsq0 := Real.sqrt_nonneg Λ
  have hg : Measurable fun z => ENNReal.ofReal (Real.sqrt (G.Γ f z)) :=
    ENNReal.measurable_ofReal.comp (G.Γ_measurable f).sqrt
  refine remove_dilation (μ := G.μ) (fun y x t ht => geo_step y x t ht) hr hε hlam hel
    (div_nonneg (by positivity) hm0.le) (fun z ρ hρ => (measure_ball_pos G.μ z hρ).ne')
    (fun z ρ => (G.measure_ball_lt_top z ρ).ne) ?_ ?_ hfB hg hp ?_
    (G.lebesgue_chain hA hΛ hδ hθ hθA hLY hfB ε)
  · -- hV
    intro z ρ hρ hρr
    refine G.vol_le hA hΛ hδ hθ hθA hLY z (mul_pos hε hρ) (by nlinarith) ?_ ?_
    · have : 3 * ρ / (ε * ρ) = 12 * lam A δ := by
        rw [hεdef]; field_simp; ring
      rw [this]
    · have : Real.sqrt Λ * ρ ≤ Real.sqrt Λ * r := mul_le_mul_of_nonneg_left hρr hsq0
      nlinarith
  · -- hD
    intro x z ρ hρ hρ2 hxz
    have hsub : ball z ρ ⊆ ball x (2 * ρ) := by
      intro y hy; rw [mem_ball] at hy ⊢
      calc dist y x ≤ dist y z + dist z x := dist_triangle _ _ _
        _ < 2 * ρ := by rw [dist_comm z x]; linarith
    refine (measure_mono hsub).trans (G.vol_le hA hΛ hδ hθ hθA hLY x hρ (by linarith) ?_ ?_)
    · rw [mul_div_assoc, div_self hρ.ne', mul_one]
    · have : Real.sqrt Λ * ρ ≤ Real.sqrt Λ * (2 * r) := mul_le_mul_of_nonneg_left hρ2 hsq0
      nlinarith
  · -- hPI
    intro c s hs0 hs hsub
    have hsr : s ≤ r := by
      have : 2 * ε * r ≤ r := by
        have : 2 * ε ≤ 1 := by
          rw [hεdef, mul_one_div, div_le_one (by linarith)]; linarith
        nlinarith
      linarith
    have hΛs : Λ * s ^ 2 ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.le hsr 2) hΛ) hΛr
    have hcs : ball c s ⊆ ball o r := fun y hy =>
      hsub (mem_closedBall.mpr ((mem_ball.mp hy).le.trans
        (le_mul_of_one_le_left hs0.le hlam)))
    exact G.local_PI hA hΛ hδ hLY hs0 hΛs hfm isOpen_ball hf hsub (hfB.mono_set hcs) hp

/-- **Theorem A(d)** for balls with `Λ r² ≤ K²` and `K ≥ 1`. The constants depend on `√Λ r`.
Let `θ > 0` with
`θ + 2√(Aθ) ≤ 1/2`, `B = B(o,r)` with `Λ r² ≤ 1`, and `f ∈ 𝓕_loc(B)`. Then for `p ≥ 1`
`∫_B |f - f_B|^p dμ ≤ (8 C_P r)^p M D ∫_B Γ(f)^{p/2} dμ`, with `C_P = 4(1+2√A)/m₀`,
`M = vg(12λ, 3)`, `D = vg(2, 4)`, constants depending only on `A, δ, θ`. -/
theorem poincare_A_K {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ) {o : X} {r : ℝ}
    {K : ℝ} (hK : 1 ≤ K) (hr : 0 < r) (hΛr : Λ * r ^ 2 ≤ K ^ 2) {f : X → ℝ} (hfm : Measurable f)
    (hf : G.Floc (ball o r) f) (hfB : IntegrableOn f (ball o r) G.μ) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ x in ball o r, ENNReal.ofReal |f x - ⨍ y in ball o r, f y ∂G.μ| ^ p ∂G.μ ≤
      ENNReal.ofReal (8 * (4 * (1 + 2 * Real.sqrt A) / m0 A δ) * r) ^ p *
        (ENNReal.ofReal (vg A δ θ (12 * lam A δ * K) (3 * K)) *
          ENNReal.ofReal (vg A δ θ 2 (4 * K))) *
        ∫⁻ z in ball o r, ENNReal.ofReal (Real.sqrt (G.Γ f z)) ^ p ∂G.μ := by
  have := G.isOpenPosMeasure
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have hm0 := m0_pos A δ
  have hlam : 1 ≤ lam A δ := by
    unfold lam
    have : 0 ≤ 4 * (1 + 2 * Real.sqrt A) / m0 A δ := div_nonneg (by positivity) hm0.le
    linarith
  have hlam0 : 0 < lam A δ := by linarith
  have hK0 : 0 < K := by linarith
  set ε := 1 / (4 * lam A δ * K) with hεdef
  have h4lK : 0 < 4 * lam A δ * K := by positivity
  have hε : 0 < ε := by rw [hεdef]; exact div_pos one_pos h4lK
  have hεK : ε * (4 * lam A δ * K) = 1 := by rw [hεdef, one_div, inv_mul_cancel₀ h4lK.ne']
  have hel : 4 * lam A δ * ε ≤ 1 := by
    have h1 : 4 * lam A δ * ε * K = 1 := by linarith [hεK]
    have h2 : 4 * lam A δ * ε * 1 ≤ 4 * lam A δ * ε * K :=
      mul_le_mul_of_nonneg_left hK (by positivity)
    linarith
  have hε1 : ε ≤ 1 := by
    have h1 : 1 * 1 ≤ lam A δ * K := mul_le_mul hlam hK zero_le_one (by linarith)
    have : 1 ≤ 4 * lam A δ * K := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hε.le]
  have hsΛ : Real.sqrt Λ * r ≤ K := by
    have hs2 : (Real.sqrt Λ * r) ^ 2 ≤ K ^ 2 := by rw [mul_pow, Real.sq_sqrt hΛ]; exact hΛr
    nlinarith [Real.sqrt_nonneg Λ, mul_nonneg (Real.sqrt_nonneg Λ) hr.le]
  have hsq0 := Real.sqrt_nonneg Λ
  have hg : Measurable fun z => ENNReal.ofReal (Real.sqrt (G.Γ f z)) :=
    ENNReal.measurable_ofReal.comp (G.Γ_measurable f).sqrt
  refine remove_dilation (μ := G.μ) (fun y x t ht => geo_step y x t ht) hr hε hlam hel
    (div_nonneg (by positivity) hm0.le) (fun z ρ hρ => (measure_ball_pos G.μ z hρ).ne')
    (fun z ρ => (G.measure_ball_lt_top z ρ).ne) ?_ ?_ hfB hg hp ?_
    (G.lebesgue_chain hA hΛ hδ hθ hθA hLY hfB ε)
  · -- hV
    intro z ρ hρ hρr
    refine G.vol_le hA hΛ hδ hθ hθA hLY z (mul_pos hε hρ) (by nlinarith) ?_ ?_
    · have : 3 * ρ / (ε * ρ) = 12 * lam A δ * K := by
        rw [hεdef]; field_simp; ring
      rw [this]
    · have : Real.sqrt Λ * ρ ≤ Real.sqrt Λ * r := mul_le_mul_of_nonneg_left hρr hsq0
      nlinarith
  · -- hD
    intro x z ρ hρ hρ2 hxz
    have hsub : ball z ρ ⊆ ball x (2 * ρ) := by
      intro y hy; rw [mem_ball] at hy ⊢
      calc dist y x ≤ dist y z + dist z x := dist_triangle _ _ _
        _ < 2 * ρ := by rw [dist_comm z x]; linarith
    refine (measure_mono hsub).trans (G.vol_le hA hΛ hδ hθ hθA hLY x hρ (by linarith) ?_ ?_)
    · rw [mul_div_assoc, div_self hρ.ne', mul_one]
    · have : Real.sqrt Λ * ρ ≤ Real.sqrt Λ * (2 * r) := mul_le_mul_of_nonneg_left hρ2 hsq0
      nlinarith
  · -- hPI
    intro c s hs0 hs hsub
    have hKs : K * s ≤ r := by
      have h1 : K * (2 * ε * r) ≤ r := by
        have : K * (2 * ε) ≤ 1 := by
          have e1 : 2 * ε * K * (2 * lam A δ) = 1 := by linarith [hεK]
          nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 * lam A δ - 1)
            (by positivity : (0:ℝ) ≤ 2 * ε * K)]
        nlinarith [mul_le_mul_of_nonneg_right this hr.le]
      nlinarith [mul_le_mul_of_nonneg_left hs hK0.le]
    have hΛs : Λ * s ^ 2 ≤ 1 := by
      have h1 : Λ * (K * s) ^ 2 ≤ Λ * r ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hKs 2) hΛ
      have e : Λ * (K * s) ^ 2 = Λ * s ^ 2 * K ^ 2 := by ring
      have h2 : Λ * s ^ 2 * K ^ 2 ≤ 1 * K ^ 2 := by linarith
      exact le_of_mul_le_mul_right h2 (by positivity)
    have hcs : ball c s ⊆ ball o r := fun y hy =>
      hsub (mem_closedBall.mpr ((mem_ball.mp hy).le.trans
        (le_mul_of_one_le_left hs0.le hlam)))
    exact G.local_PI hA hΛ hδ hLY hs0 hΛs hfm isOpen_ball hf hsub (hfB.mono_set hcs) hp


end PoincareKernel

end LiYau
