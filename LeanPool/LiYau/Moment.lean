/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import LeanPool.LiYau.Gradients

/-!
# First variation, conservativity and the first-moment bound
(paper, Lemma `first-variation`(b), Proposition `ana-moment`, Theorem A(a)(b))
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric

namespace LiYau



namespace GradientKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (G : GradientKernel X)

/-- `√(a + b) ≤ √a + √b`. -/
lemma sqrt_add_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (by positivity)]
  · nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
      mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

omit [OpensMeasurableSpace X] in
/-- The pointwise bound `|Γ(p_r(x,·), h)| ≤ H_r(x,·)` for a 1-Lipschitz `h`. -/
lemma Γb_le_Hk {A Λ δ : ℝ} (hLY : G.LY A Λ δ) {h : X → ℝ} (hL : LipschitzWith 1 h)
    {r : ℝ} (hr : 0 < r) (x : X) :
    ∀ᵐ z ∂G.μ, |G.Γb (G.p r x) h z| ≤ G.Hk A Λ δ r x z := by
  have hΓh := (G.lipschitz isOpen_univ (hL.lipschitzOnWith (s := univ))).2
  rw [Measure.restrict_univ] at hΓh
  filter_upwards [G.cs (G.p r x) h, hΓh, G.chain_log r hr x, (hLY r hr x).2] with z h1 h2 h3 h4
  have hp := (G.pos r hr x z).le
  have hsq1 : Real.sqrt (G.Γ h z) ≤ 1 := by
    rw [Real.sqrt_le_one]; simpa using h2
  refine h1.trans ?_
  calc Real.sqrt (G.Γ (G.p r x) z) * Real.sqrt (G.Γ h z)
      ≤ Real.sqrt (G.Γ (G.p r x) z) * 1 :=
        mul_le_mul_of_nonneg_left hsq1 (Real.sqrt_nonneg _)
    _ = Real.sqrt (G.p r x z ^ 2 * G.Γ (fun y => Real.log (G.p r x y)) z) := by rw [h3, mul_one]
    _ ≤ G.Hk A Λ δ r x z := by
        unfold Hk q
        apply Real.sqrt_le_sqrt
        have : G.Γ (fun y => Real.log (G.p r x y)) z ≤ δ * G.logp' x r z + Λ + A / r := h4
        nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg (G.p r x z))]

/-- The uniform Cauchy estimate (paper, proof of Lemma `first-variation`(a)): for a 1-Lipschitz
`h` with compact support and `0 < s ≤ T`,
`|P_T h(x) - P_s h(x)| ≤ (√Λ T + 2√A √T) - (√Λ s + 2√A √s)`. -/
theorem cauchy_bound {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ)
    {h : X → ℝ} (hL : LipschitzWith 1 h) (hcs : HasCompactSupport h) (x : X)
    {s T : ℝ} (hs : 0 < s) (hsT : s ≤ T) :
    |∫ z, G.p T x z * h z ∂G.μ - ∫ z, G.p s x z * h z ∂G.μ| ≤
      (Real.sqrt Λ * T + 2 * Real.sqrt A * Real.sqrt T) -
        (Real.sqrt Λ * s + 2 * Real.sqrt A * Real.sqrt s) := by
  set F : ℝ → ℝ := fun s => ∫ z, G.p s x z * h z ∂G.μ with hF
  set F' : ℝ → ℝ := fun s => -∫ z, G.Γb (G.p s x) h z ∂G.μ with hF'
  have hFd : ∀ s > 0, HasDerivAt F (F' s) s := fun s hs => G.ibp h ⟨1, hL⟩ hcs x s hs
  set B : ℝ → ℝ := fun s => Real.sqrt Λ * s + 2 * Real.sqrt A * Real.sqrt s with hB
  set B' : ℝ → ℝ := fun s => Real.sqrt Λ + Real.sqrt A / Real.sqrt s with hB'
  have hBd : ∀ s > 0, HasDerivAt B (B' s) s := by
    intro s hs
    have hs' : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs)
    have := ((hasDerivAt_id' s).const_mul (Real.sqrt Λ)).add
      ((Real.hasDerivAt_sqrt (ne_of_gt hs)).const_mul (2 * Real.sqrt A))
    exact this.congr_deriv (by simp only [hB']; field_simp)
  have hF'le : ∀ s > 0, |F' s| ≤ B' s := by
    intro s hs
    obtain ⟨hHi, hHle⟩ := G.Hk_integral hA hΛ hδ hLY hs x
    calc |F' s| = |∫ z, G.Γb (G.p s x) h z ∂G.μ| := by simp only [hF', abs_neg]
      _ ≤ ∫ z, |G.Γb (G.p s x) h z| ∂G.μ := abs_integral_le_integral_abs
      _ ≤ ∫ z, G.Hk A Λ δ s x z ∂G.μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _) hHi
            (G.Γb_le_Hk hLY hL hs x)
      _ ≤ Real.sqrt (Λ + A / s) := hHle
      _ ≤ Real.sqrt Λ + Real.sqrt (A / s) := sqrt_add_le' hΛ (by positivity)
      _ = B' s := by simp only [hB']; rw [Real.sqrt_div' A hs.le]
  have hanti : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → AntitoneOn (fun s => σ * F s - B s) (Ioi 0) := by
    intro σ hσ
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0) ?_ ?_ ?_
      (f' := fun s => σ * F' s - B' s)
    · exact fun s hs => (((hFd s hs).const_mul σ).sub (hBd s hs)).continuousAt.continuousWithinAt
    · intro s hs; rw [interior_Ioi] at hs
      exact (((hFd s hs).const_mul σ).sub (hBd s hs)).hasDerivWithinAt
    · intro s hs; rw [interior_Ioi] at hs
      have := hF'le s hs
      rcases hσ with rfl | rfl
      · have := (abs_le.mp this).2; linarith
      · have := (abs_le.mp this).1; linarith
  have h1 := hanti 1 (Or.inl rfl) hs (lt_of_lt_of_le hs hsT) hsT
  have h2 := hanti (-1) (Or.inr rfl) hs (lt_of_lt_of_le hs hsT) hsT
  simp only at h1 h2
  rw [abs_le]; constructor <;> linarith

/-- Paper, Lemma `first-variation`(a), for 1-Lipschitz `h` with compact support:
`P_s h(x) → h(x)` as `s ↓ 0`, for every `x`. Derived from the uniform Cauchy estimate,
continuity of `P_s h`, strong `L²` continuity, and full support of `μ`. -/
theorem tendsto_zero {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ)
    {h : X → ℝ} (hL : LipschitzWith 1 h) (hcs : HasCompactSupport h) (x : X) :
    Tendsto (fun s => ∫ z, G.p s x z * h z ∂G.μ) (𝓝[>] 0) (𝓝 (h x)) := by
  have := G.isOpenPosMeasure
  set u : ℝ → X → ℝ := fun s y => ∫ z, G.p s y z * h z ∂G.μ - h y with hu
  obtain ⟨hint, hl2⟩ := G.l2_strong h ⟨1, hL⟩ hcs
  set M := Real.sqrt Λ + 2 * Real.sqrt A + 1 with hM
  have hM0 : 0 < M := by positivity
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set s0 := min 1 ((ε / (3 * M)) ^ 2) with hs0
  have hs00 : 0 < s0 := lt_min one_pos (by positivity)
  have hs01 : s0 ≤ 1 := min_le_left _ _
  -- B(s) ≤ B(s0) < ε/3 for s ≤ s0
  have hBs0 : ∀ s, 0 ≤ s → s ≤ s0 →
      Real.sqrt Λ * s + 2 * Real.sqrt A * Real.sqrt s < ε / 3 := by
    intro s hs hss0
    have hsq : Real.sqrt s ≤ ε / (3 * M) := by
      calc Real.sqrt s ≤ Real.sqrt ((ε / (3 * M)) ^ 2) :=
            Real.sqrt_le_sqrt (le_trans hss0 (min_le_right _ _))
        _ = ε / (3 * M) := Real.sqrt_sq (by positivity)
    have hs1 : s ≤ Real.sqrt s := by
      have : s ≤ 1 := le_trans hss0 hs01
      rw [show s = Real.sqrt s ^ 2 from (Real.sq_sqrt hs).symm]
      have h0 := Real.sqrt_nonneg s
      have : Real.sqrt s ≤ 1 := by rw [Real.sqrt_le_one]; linarith
      rw [Real.sqrt_sq h0]; nlinarith
    have hΛ0 := Real.sqrt_nonneg Λ; have hA0 := Real.sqrt_nonneg A
    calc Real.sqrt Λ * s + 2 * Real.sqrt A * Real.sqrt s
        ≤ (Real.sqrt Λ + 2 * Real.sqrt A) * Real.sqrt s := by nlinarith
      _ < M * (ε / (3 * M)) := by
          calc (Real.sqrt Λ + 2 * Real.sqrt A) * Real.sqrt s ≤
                (Real.sqrt Λ + 2 * Real.sqrt A) * (ε / (3 * M)) :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ < M * (ε / (3 * M)) := by
                apply mul_lt_mul_of_pos_right (by simp only [hM]; linarith) (by positivity)
      _ = ε / 3 := by field_simp
  -- uniform closeness of u_s and u_{s'}
  have hclose : ∀ s s' y, 0 < s → s ≤ s0 → 0 < s' → s' ≤ s0 → |u s y - u s' y| < ε / 3 := by
    intro s s' y hs hss0 hs' hs's0
    simp only [hu]
    rw [show (∫ z, G.p s y z * h z ∂G.μ - h y) - (∫ z, G.p s' y z * h z ∂G.μ - h y) =
      (∫ z, G.p s y z * h z ∂G.μ) - ∫ z, G.p s' y z * h z ∂G.μ by ring]
    rcases le_total s' s with hle | hle
    · have := G.cauchy_bound hA hΛ hδ hLY hL hcs y hs' hle
      have hB1 := hBs0 s hs.le hss0
      have : 0 ≤ Real.sqrt Λ * s' + 2 * Real.sqrt A * Real.sqrt s' := by positivity
      linarith
    · have := G.cauchy_bound hA hΛ hδ hLY hL hcs y hs hle
      rw [abs_sub_comm]
      have hB1 := hBs0 s' hs'.le hs's0
      have : 0 ≤ Real.sqrt Λ * s + 2 * Real.sqrt A * Real.sqrt s := by positivity
      linarith
  refine ⟨s0, hs00, fun s hs hsd => ?_⟩
  have hs' : 0 < s := hs
  have hss0 : s ≤ s0 := by rw [Real.dist_eq, sub_zero, abs_of_pos hs'] at hsd; exact hsd.le
  rw [Real.dist_eq]
  by_contra hbad
  push Not at hbad
  -- continuity of u_s at x gives a ball where |u_s| ≥ 2ε/3
  have hcont : Continuous (u s) :=
    (G.Ph_continuous h ⟨1, hL⟩ hcs s hs').sub hL.continuous
  obtain ⟨ρ, hρ, hρc⟩ := Metric.continuous_iff.mp hcont x (ε / 3) (by positivity)
  have hball : ∀ s', 0 < s' → s' ≤ s0 → ∀ y ∈ ball x ρ, ε / 3 ≤ |u s' y| := by
    intro s' hs'0 hs's0 y hy
    have h1 := hρc y (mem_ball.mp hy)
    rw [Real.dist_eq] at h1
    have h2 := hclose s s' y hs' hss0 hs'0 hs's0
    have h3 : |u s x| ≥ ε := hbad
    have := abs_sub_abs_le_abs_sub (u s x) (u s y)
    have := abs_sub_abs_le_abs_sub (u s y) (u s' y)
    linarith [abs_sub_comm (u s y) (u s x)]
  -- hence ∫ u_{s'}² ≥ (ε/3)² μ(B) for all small s', contradicting L² convergence
  set c := (ε / 3) ^ 2 * G.V x ρ with hc
  have hc0 : 0 < c := mul_pos (by positivity) (G.V_pos x hρ)
  have hlow : ∀ s', 0 < s' → s' ≤ s0 → c ≤ ∫ y, u s' y ^ 2 ∂G.μ := by
    intro s' hs'0 hs's0
    have hI := hint s' hs'0
    calc c = ∫ y in ball x ρ, (ε / 3) ^ 2 ∂G.μ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
      _ ≤ ∫ y in ball x ρ, u s' y ^ 2 ∂G.μ := by
          refine setIntegral_mono_on (integrableOn_const (G.measure_ball_lt_top x ρ).ne)
            hI.integrableOn measurableSet_ball fun y hy => ?_
          have := hball s' hs'0 hs's0 y hy
          rw [← sq_abs (u s' y)]
          exact pow_le_pow_left₀ (by positivity) this 2
      _ ≤ ∫ y, u s' y ^ 2 ∂G.μ :=
        setIntegral_le_integral hI (Eventually.of_forall fun y => sq_nonneg _)
  have hev : ∀ᶠ s' in 𝓝[>] (0:ℝ), ∫ y, u s' y ^ 2 ∂G.μ < c :=
    (tendsto_order.mp hl2).2 c hc0
  have hev2 : ∀ᶠ s' in 𝓝[>] (0:ℝ), s' ∈ Ioo 0 s0 := Ioo_mem_nhdsGT hs00
  obtain ⟨s', h1, h2⟩ := (hev.and hev2).exists
  exact absurd (hlow s' h2.1 h2.2.le) (not_le.mpr h1)

/-- Paper, Lemma `first-variation`(b), for a 1-Lipschitz `h` with compact support:
`|P_T h(x) - h(x)| ≤ √Λ T + 2√(AT)`. -/
theorem first_variation {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ)
    {h : X → ℝ} (hL : LipschitzWith 1 h) (hcs : HasCompactSupport h) (x : X)
    {T : ℝ} (hT : 0 < T) :
    |∫ z, G.p T x z * h z ∂G.μ - h x| ≤ Real.sqrt Λ * T + 2 * Real.sqrt (A * T) := by
  set F : ℝ → ℝ := fun s => ∫ z, G.p s x z * h z ∂G.μ with hF
  have hBT : Real.sqrt Λ * T + 2 * Real.sqrt (A * T) =
      Real.sqrt Λ * T + 2 * Real.sqrt A * Real.sqrt T := by
    rw [Real.sqrt_mul hA.le]; ring
  have hev : ∀ᶠ s in 𝓝[>] (0:ℝ), |F T - F s| ≤ Real.sqrt Λ * T + 2 * Real.sqrt (A * T) := by
    filter_upwards [Ioo_mem_nhdsGT hT] with s hs
    have := G.cauchy_bound hA hΛ hδ hLY hL hcs x hs.1 hs.2.le
    have : 0 ≤ Real.sqrt Λ * s + 2 * Real.sqrt A * Real.sqrt s := by
      have := hs.1; positivity
    rw [hBT]; linarith
  have hlim := G.tendsto_zero hA hΛ hδ hLY hL hcs x
  exact le_of_tendsto ((continuous_abs.tendsto _).comp (tendsto_const_nhds.sub hlim)) hev

variable [ProperSpace X]

/-- Paper, Proposition `ana-moment`: conservativity and the first-moment bound. -/
theorem moment {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ)
    {T : ℝ} (hT : 0 < T) (x : X) :
    ∫ z, G.p T x z ∂G.μ = 1 ∧ Integrable (fun z => dist x z * G.p T x z) G.μ ∧
      ∫ z, dist x z * G.p T x z ∂G.μ ≤ Real.sqrt Λ * T + 2 * Real.sqrt (A * T) := by
  set M := Real.sqrt Λ * T + 2 * Real.sqrt (A * T) with hM
  set m := ∫ z, G.p T x z ∂G.μ with hm
  have hpI := G.integrable T hT x
  have hpc := G.p_cont hT x
  -- the key inequality for each R > 0
  have key : ∀ R : ℝ, 0 < R → R * (1 - m) + ∫ z, min R (dist x z) * G.p T x z ∂G.μ ≤ M := by
    intro R hR
    set h : X → ℝ := fun z => max (R - dist x z) 0 with hh
    have hL : LipschitzWith 1 h := by
      refine LipschitzWith.of_dist_le_mul fun y z => ?_
      simp only [hh, Real.dist_eq, NNReal.coe_one, one_mul]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      have := abs_dist_sub_le x y z
      rw [show R - dist x y - (R - dist x z) = -(dist x y - dist x z) by ring, abs_neg]
      rw [abs_sub_comm] at this
      calc |dist x y - dist x z| = |dist y x - dist z x| := by rw [dist_comm x y, dist_comm x z]
        _ ≤ dist y z := abs_dist_sub_le y z x
    have hcs : HasCompactSupport h := by
      refine HasCompactSupport.intro (isCompact_closedBall x R) fun z hz => ?_
      simp only [hh, mem_closedBall, not_le] at hz ⊢
      rw [dist_comm] at hz
      exact max_eq_right (by linarith)
    have hfv := G.first_variation hA hΛ hδ hLY hL hcs x hT
    have hhx : h x = R := by simp [hh, hR.le]
    rw [hhx] at hfv
    have hminI : Integrable (fun z => min R (dist x z) * G.p T x z) G.μ := by
      refine (hpI.const_mul R).mono' ?_ (Eventually.of_forall fun z => ?_)
      · exact ((continuous_const.min (continuous_const.dist continuous_id)).mul
          hpc).aestronglyMeasurable
      · have hp := (G.pos T hT x z).le
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_min hR.le dist_nonneg) hp)]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) hp
    have hsplit : ∫ z, G.p T x z * h z ∂G.μ = R * m - ∫ z, min R (dist x z) * G.p T x z ∂G.μ := by
      rw [hm, ← integral_const_mul, ← integral_sub (hpI.const_mul R) hminI]
      congr 1; ext z
      simp only [hh]
      rcases le_total (dist x z) R with hd | hd
      · rw [max_eq_left (by linarith), min_eq_right hd]; ring
      · rw [max_eq_right (by linarith), min_eq_left hd]; ring
    rw [hsplit] at hfv
    have := (abs_le.mp hfv).1
    linarith
  have hm1 : m ≤ 1 := G.mass_le_one T hT x
  have hint0 : ∀ R : ℝ, 0 < R → 0 ≤ ∫ z, min R (dist x z) * G.p T x z ∂G.μ := fun R hR =>
    integral_nonneg fun z => mul_nonneg (le_min hR.le dist_nonneg) (G.pos T hT x z).le
  have hM0 : 0 ≤ M := by positivity
  -- conservativity
  have hcons : m = 1 := by
    by_contra hne
    have hlt : 0 < 1 - m := by
      rcases lt_or_gt_of_ne hne with h | h
      · linarith
      · linarith
    have := key ((M + 1) / (1 - m)) (by positivity)
    have h0 := hint0 ((M + 1) / (1 - m)) (by positivity)
    rw [div_mul_cancel₀ _ (ne_of_gt hlt)] at this
    linarith
  -- the moment bound, by monotone convergence
  have hmono_bound : ∀ n : ℕ, ∫ z, min ((n : ℝ) + 1) (dist x z) * G.p T x z ∂G.μ ≤ M := by
    intro n
    have := key ((n : ℝ) + 1) (by positivity)
    rw [hcons, sub_self, mul_zero, zero_add] at this
    exact this
  set f : ℕ → X → ENNReal := fun n z =>
    ENNReal.ofReal (min ((n : ℝ) + 1) (dist x z) * G.p T x z) with hf
  have hfm : ∀ n, AEMeasurable (f n) G.μ := fun n =>
    (ENNReal.measurable_ofReal.comp ((continuous_const.min
      (continuous_const.dist continuous_id)).mul hpc).measurable).aemeasurable
  have hfmono : ∀ᵐ z ∂G.μ, Monotone fun n => f n z := Eventually.of_forall fun z n k hnk => by
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (G.pos T hT x z).le
    exact min_le_min_right _ (by exact_mod_cast Nat.add_le_add_right hnk 1)
  have hflim : ∀ᵐ z ∂G.μ, Tendsto (fun n => f n z) atTop
      (𝓝 (ENNReal.ofReal (dist x z * G.p T x z))) := Eventually.of_forall fun z => by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil (dist x z))] with n hn
    rw [min_eq_right]
    have := Nat.le_ceil (dist x z)
    have : (Nat.ceil (dist x z) : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlintlim := lintegral_tendsto_of_tendsto_of_monotone hfm hfmono hflim
  have hfle : ∀ n, ∫⁻ z, f n z ∂G.μ ≤ ENNReal.ofReal M := by
    intro n
    have hI : Integrable (fun z => min ((n : ℝ) + 1) (dist x z) * G.p T x z) G.μ := by
      refine (hpI.const_mul ((n : ℝ) + 1)).mono' ?_ (Eventually.of_forall fun z => ?_)
      · exact ((continuous_const.min (continuous_const.dist continuous_id)).mul
          hpc).aestronglyMeasurable
      · have hp := (G.pos T hT x z).le
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_min (by positivity) dist_nonneg) hp)]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) hp
    rw [hf, ← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun z =>
      mul_nonneg (le_min (by positivity) dist_nonneg) (G.pos T hT x z).le)]
    exact ENNReal.ofReal_le_ofReal (hmono_bound n)
  have hlint : ∫⁻ z, ENNReal.ofReal (dist x z * G.p T x z) ∂G.μ ≤ ENNReal.ofReal M :=
    le_of_tendsto' hlintlim hfle
  have hdmeas : Measurable fun z => dist x z * G.p T x z :=
    ((continuous_const.dist continuous_id).mul hpc).measurable
  have hdnn : ∀ z, 0 ≤ dist x z * G.p T x z := fun z => mul_nonneg dist_nonneg (G.pos T hT x z).le
  have hdI : Integrable (fun z => dist x z * G.p T x z) G.μ := by
    have := integrable_toReal_of_lintegral_ne_top
      (ENNReal.measurable_ofReal.comp hdmeas).aemeasurable
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint)
    refine this.congr (Eventually.of_forall fun z => ?_)
    change (ENNReal.ofReal _).toReal = _
    exact ENNReal.toReal_ofReal (hdnn z)
  refine ⟨hcons, hdI, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hdnn) hdmeas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hM0 hlint

variable [SecondCountableTopology X] [GeodesicSpace X]

omit [SecondCountableTopology X] [GeodesicSpace X] in
/-- Paper, Theorem A(a): conservativity. -/
theorem conservative {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ)
    {t : ℝ} (ht : 0 < t) (x : X) : ∫ z, G.p t x z ∂G.μ = 1 :=
  (G.moment hA hΛ hδ hLY ht x).1

/-- Paper, Theorem A(b), unconditional: for `0 < r ≤ R`,
`V(x,R) ≤ 4 (1 + δ/(4θ) (R/r)²)^{A/δ} e^{√Λ R + 1/2} V(x,r)`, `θ + 2√(Aθ) ≤ 1/2`. -/
theorem volume_growth' {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    (x : X) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    G.V x R ≤ 4 * (1 + δ / (4 * θ) * (R / r) ^ 2) ^ (A / δ) *
      Real.exp (Real.sqrt Λ * R + 1 / 2) * G.V x r :=
  G.toHeatKernelSpace.volume_growth hA.le hΛ hδ hθ hθA hLY
    (fun _t ht x => (G.moment hA hΛ hδ hLY ht x).1)
    (fun _t ht x => (G.moment hA hΛ hδ hLY ht x).2.1)
    (fun _t ht x => (G.moment hA hΛ hδ hLY ht x).2.2) x hr hrR

end GradientKernel

end LiYau
