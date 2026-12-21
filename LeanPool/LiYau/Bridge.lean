/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Function.L2Space
public import LeanPool.LiYau.Moment

/-!
# Bridge measures and the lower bound for `∂ₜ log pₜ`
(paper, Sections 4.2–4.3: Lemma `bridge`, Lemma `bridge-estimates`(a),
Lemma `log-time-kernel`, lower bound (log-time-lower))

For `0 < s < t` the measure `p_s(x,z) p_{t-s}(y,z) dμ(z) / p_t(x,y)` is the bridge measure.
`BridgeKernel` adds the two identities of Lemma `bridge`, whose proofs in the paper are the
differentiability of `s ↦ p_s(x,·)` in `L²` with derivative `L p_s(x,·)` (Lemma `kernel-L2`),
combined with (IBP) and the Leibniz rule for `Γ`:
* (kernel-time-derivatives): `∂ₜ p_t(x,y) = ∫ ∂ₛp_s(x,z) p_{t-s}(z,y) dμ(z)`;
* (bridge-derivative): the derivative of `s ↦ ∫ φ p_s(x,·) p_{t-s}(y,·) dμ`.
Everything else is proved: the limits at `s = 0` and `s = t` (from conservativity and the
first-moment bound), Lemma `bridge-estimates`(a) in the integrated form used in the proof of
Lemma `log-time-kernel`, and the lower bound
`t ∂ₜ log p_t(x,y) ≥ d(x,y)²/(8δt) - (5A + Λt)/δ`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric

namespace LiYau



/-- The inputs of Lemma `bridge` (paper, Section 4.2). -/
structure BridgeKernel (X : Type*) [MetricSpace X] [MeasurableSpace X]
    extends GradientKernel X where
  /-- Lemma `kernel-L2`: the kernel sections lie in `𝓕 ⊆ 𝓕_loc(X)`. -/
  kernel_Floc : ∀ t > 0, ∀ x : X, Floc univ (p t x)
  /-- Lemma `kernel-L2`: `s ↦ p_s(x,·)` is differentiable in `L²` with derivative `∂ₛp_s(x,·)`;
  weak form: `∂ᵣ⟨p_r(x,·), g⟩ = ⟨∂ₛp_s(x,·), g⟩` for `g ∈ L²`. -/
  weak_deriv : ∀ s > 0, ∀ x : X, ∀ g : X → ℝ, MemLp g 2 μ →
    Integrable (fun z => p' s x z * g z) μ ∧
    HasDerivAt (fun r => ∫ z, p r x z * g z ∂μ) (∫ z, p' s x z * g z ∂μ) s
  /-- Γ-calculus: symmetry of `Γ(·,·)` on `𝓕_loc(X)`. -/
  Γb_symm : ∀ a b : X → ℝ, Floc univ a → Floc univ b → ∀ᵐ z ∂μ, Γb a b z = Γb b a z
  /-- Γ-calculus, Leibniz rule [FOT, §3.2]: `Γ(a, φb) = φΓ(a,b) + bΓ(a,φ)` for continuous
  `a, b, φ ∈ 𝓕_loc(X)`. -/
  Γb_leibniz : ∀ a b φ : X → ℝ, Floc univ a → Floc univ b → Floc univ φ → Continuous a →
    Continuous b → Continuous φ →
    ∀ᵐ z ∂μ, Γb a (fun z => φ z * b z) z = φ z * Γb a b z + b z * Γb a φ z
  /-- Semigroup calculus in `L²` with integration by parts (proof of Lemma `bridge`(b)): for
  `a_s = p_s(x,·)`, `b_s = p_{t-s}(y,·)` and Lipschitz `φ` with compact support,
  `∂ₛ⟨φ, a_sb_s⟩ = ⟨φb_s, La_s⟩ - ⟨φa_s, Lb_s⟩ = ∫(Γ(b_s, φa_s) - Γ(a_s, φb_s)) dμ`. -/
  bridge_pair_deriv : ∀ φ : X → ℝ, (∃ k, LipschitzWith k φ) → HasCompactSupport φ →
    ∀ t > 0, ∀ x y : X, ∀ s ∈ Ioo 0 t,
    HasDerivAt (fun s => ∫ z, φ z * (p s x z * p (t - s) y z) ∂μ)
      (∫ z, (Γb (p (t - s) y) (fun z => φ z * p s x z) z -
        Γb (p s x) (fun z => φ z * p (t - s) y z) z) ∂μ) s

namespace BridgeKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (G : BridgeKernel X)

/-- **Lemma `bridge`(a)**, (kernel-time-derivatives): `p'_{s+b}(x,y) = ∫ p'_s(x,·) p_b(·,y)`
(field `weak_deriv`, the semigroup identity, uniqueness of the derivative). -/
theorem deriv_semigroup (s : ℝ) (hs : s > 0) (b : ℝ) (hb : b > 0) (x y : X) :
    Integrable (fun z => G.p' s x z * G.p b z y) G.μ ∧
      G.p' (s + b) x y = ∫ z, G.p' s x z * G.p b z y ∂G.μ := by
  have hg : MemLp (fun z => G.p b z y) 2 G.μ := by
    have e : (fun z => G.p b z y) = G.p b y := funext fun z => G.symm b z y
    rw [e]
    exact (memLp_two_iff_integrable_sq (G.p_cont hb y).aestronglyMeasurable).2
      (G.sq_integrable b hb y)
  obtain ⟨hI, hD⟩ := G.weak_deriv s hs x _ hg
  have hev : (fun r => ∫ z, G.p r x z * G.p b z y ∂G.μ) =ᶠ[𝓝 s] fun r => G.p (r + b) x y := by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    exact (G.semigroup r hr b hb x y).symm
  have h2 : HasDerivAt (fun r => G.p (r + b) x y) (G.p' (s + b) x y) s :=
    (G.hasDerivAt (s + b) (by linarith) x y).comp_add_const s b
  exact ⟨hI, (h2.congr_of_eventuallyEq hev).unique hD⟩

omit [OpensMeasurableSpace X] in
/-- **Lemma `bridge`(b)**, (bridge-derivative): for Lipschitz `φ` with compact support and
`0 < s < t`, `d/ds ∫ φ p_s(x,·) p_{t-s}(y,·) = ∫ (p_s(x,·) Γ(p_{t-s}(y,·), φ) -
p_{t-s}(y,·) Γ(p_s(x,·), φ))` (fields `bridge_pair_deriv`, `Γb_leibniz`, `Γb_symm`). -/
theorem bridge_deriv (φ : X → ℝ) (hk : ∃ k, LipschitzWith k φ) (hφc : HasCompactSupport φ)
    (t : ℝ) (ht : t > 0) (x y : X) (s : ℝ) (hs : s ∈ Ioo 0 t) :
    HasDerivAt (fun s => ∫ z, φ z * (G.p s x z * G.p (t - s) y z) ∂G.μ)
      (∫ z, (G.p s x z * G.Γb (G.p (t - s) y) φ z - G.p (t - s) y z * G.Γb (G.p s x) φ z) ∂G.μ)
      s := by
  have hts : 0 < t - s := sub_pos.2 hs.2
  obtain ⟨k, hkφ⟩ := hk
  have hφF : G.Floc univ φ := (G.lipschitz isOpen_univ hkφ.lipschitzOnWith).1
  have haF := G.kernel_Floc s hs.1 x
  have hbF := G.kernel_Floc (t - s) hts y
  have hac := G.p_cont hs.1 x
  have hbc := G.p_cont hts y
  refine (G.bridge_pair_deriv φ ⟨k, hkφ⟩ hφc t ht x y s hs).congr_deriv ?_
  refine integral_congr_ae ?_
  filter_upwards [G.Γb_leibniz _ _ φ hbF haF hφF hbc hac hkφ.continuous,
    G.Γb_leibniz _ _ φ haF hbF hφF hac hbc hkφ.continuous, G.Γb_symm _ _ haF hbF] with z h1 h2 h3
  rw [h1, h2, h3]
  ring

/-- `2c√(ab) ≤ c²a + b`. -/
lemma amgm {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (_hc : 0 < c) :
    2 * c * Real.sqrt (a * b) ≤ c ^ 2 * a + b := by
  rw [Real.sqrt_mul ha b]
  have hsa := Real.sq_sqrt ha
  have hsb := Real.sq_sqrt hb
  have e : (c * Real.sqrt a - Real.sqrt b) ^ 2 =
      c ^ 2 * a - 2 * c * (Real.sqrt a * Real.sqrt b) + b := by
    rw [sub_sq, mul_pow, hsa, hsb]; ring
  nlinarith [sq_nonneg (c * Real.sqrt a - Real.sqrt b), e]

omit [OpensMeasurableSpace X] in
lemma p'_symm {t : ℝ} (ht : 0 < t) (x y : X) : G.p' t x y = G.p' t y x := by
  have h1 := G.hasDerivAt t ht x y
  have e : (fun s => G.p s x y) = fun s => G.p s y x := funext fun s => G.symm s x y
  rw [e] at h1
  exact h1.unique (G.hasDerivAt t ht y x)

omit [OpensMeasurableSpace X] in
lemma q_symm (A Λ δ : ℝ) {t : ℝ} (ht : 0 < t) (x y : X) :
    G.q A Λ δ t x y = G.q A Λ δ t y x := by
  change δ * (G.p' t x y / G.p t x y) + Λ + A / t = δ * (G.p' t y x / G.p t y x) + Λ + A / t
  rw [G.p'_symm ht x y, G.symm t x y]

omit [OpensMeasurableSpace X] in
lemma Hk_cont {A Λ δ t : ℝ} (ht : 0 < t) (x : X) : Continuous (G.Hk A Λ δ t x) := by
  change Continuous fun y => Real.sqrt (G.p t x y * (G.p t x y * G.q A Λ δ t x y))
  exact ((G.p_cont ht x).mul ((G.p_cont ht x).mul
    (G.q_cont (A := A) (Λ := Λ) (δ := δ) ht x))).sqrt

omit [OpensMeasurableSpace X] in
/-- The bridge measure has total mass one: `∫ p_s(x,·) p_{t-s}(y,·) dμ = p_t(x,y)`. -/
lemma bridge_mass {s t : ℝ} (hs : 0 < s) (hst : s < t) (x y : X) :
    Integrable (fun z => G.p s x z * G.p (t - s) y z) G.μ ∧
    ∫ z, G.p s x z * G.p (t - s) y z ∂G.μ = G.p t x y := by
  have hts : 0 < t - s := sub_pos.mpr hst
  have h := G.semigroup s hs (t - s) hts x y
  rw [show s + (t - s) = t by ring] at h
  have e : (fun z => G.p s x z * G.p (t - s) y z) = fun z => G.p s x z * G.p (t - s) z y :=
    funext fun z => by rw [G.symm (t - s) y z]
  have hI : Integrable (fun z => G.p s x z * G.p (t - s) z y) G.μ :=
    Integrable.of_integral_ne_zero (by rw [← h]; exact ne_of_gt (G.pos t (hs.trans hst) x y))
  rw [e]
  exact ⟨hI, h.symm⟩

/-- Paper (kernel-time-derivatives): `∫ ∂ₛp_s(x,·) p_{t-s}(y,·) dμ = ∂ₜ p_t(x,y)`. -/
lemma bridge_deriv_mass {s t : ℝ} (hs : 0 < s) (hst : s < t) (x y : X) :
    Integrable (fun z => G.p' s x z * G.p (t - s) y z) G.μ ∧
    ∫ z, G.p' s x z * G.p (t - s) y z ∂G.μ = G.p' t x y := by
  have hts : 0 < t - s := sub_pos.mpr hst
  obtain ⟨hI, h⟩ := G.deriv_semigroup s hs (t - s) hts x y
  rw [show s + (t - s) = t by ring] at h
  have e : (fun z => G.p' s x z * G.p (t - s) y z) = fun z => G.p' s x z * G.p (t - s) z y :=
    funext fun z => by rw [G.symm (t - s) y z]
  rw [e]
  exact ⟨hI, h.symm⟩

/-- Paper, Lemma `bridge-estimates`(a), combined with the Cauchy–Schwarz inequality as in the
proof of Lemma `log-time-kernel`: with `H_s(x,·) = √(p_s · p_s q_s) ≥ √Γ(p_s(x,·))`,
`∫ p_{t-s}(y,·) H_s(x,·) dμ ≤ p_t(x,y) √(q_t(x,y) + A/s)`. -/
lemma bridge_fisher {A Λ δ : ℝ} (hA : 0 < A) (hLY : G.LY A Λ δ) {s t : ℝ} (hs : 0 < s)
    (hst : s < t) (x y : X) :
    Integrable (fun z => G.p (t - s) y z * G.Hk A Λ δ s x z) G.μ ∧
    ∫ z, G.p (t - s) y z * G.Hk A Λ δ s x z ∂G.μ ≤
      G.p t x y * Real.sqrt (G.q A Λ δ t x y + A / s) := by
  have ht : 0 < t := hs.trans hst
  have hts : 0 < t - s := sub_pos.mpr hst
  have hq0 := G.q_nonneg hLY ht x y
  have hc0 : 0 < Real.sqrt (G.q A Λ δ t x y + A / s) :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos hq0 (div_pos hA hs))
  have hc2 : Real.sqrt (G.q A Λ δ t x y + A / s) ^ 2 = G.q A Λ δ t x y + A / s :=
    Real.sq_sqrt (add_nonneg hq0 (div_pos hA hs).le)
  have h2c : (0:ℝ) < 2 * Real.sqrt (G.q A Λ δ t x y + A / s) := mul_pos two_pos hc0
  obtain ⟨hI1, hJ1⟩ := G.bridge_mass hs hst x y
  obtain ⟨hI2, hJ2⟩ := G.bridge_deriv_mass hs hst x y
  have hpt : ∀ z, 2 * Real.sqrt (G.q A Λ δ t x y + A / s) * (G.p (t - s) y z * G.Hk A Λ δ s x z) ≤
      Real.sqrt (G.q A Λ δ t x y + A / s) ^ 2 * (G.p s x z * G.p (t - s) y z) +
        (δ * (G.p' s x z * G.p (t - s) y z) + (Λ + A / s) * (G.p s x z * G.p (t - s) y z)) := by
    intro z
    have ha := (G.pos s hs x z).le
    have hb := mul_nonneg ha (G.q_nonneg hLY hs x z)
    have hw := (G.pos (t - s) hts y z).le
    have k := mul_le_mul_of_nonneg_left (amgm ha hb hc0) hw
    have hpq' : G.p (t - s) y z * (G.p s x z * G.q A Λ δ s x z) =
        G.p (t - s) y z * (δ * G.p' s x z + (Λ + A / s) * G.p s x z) := by
      rw [G.p_mul_q A Λ δ hs x z]
    have e : G.Hk A Λ δ s x z = Real.sqrt (G.p s x z * (G.p s x z * G.q A Λ δ s x z)) := rfl
    rw [e]
    nlinarith [k, hpq']
  have hg : Integrable (fun z => Real.sqrt (G.q A Λ δ t x y + A / s) ^ 2 *
      (G.p s x z * G.p (t - s) y z) + (δ * (G.p' s x z * G.p (t - s) y z) +
        (Λ + A / s) * (G.p s x z * G.p (t - s) y z))) G.μ :=
    (hI1.const_mul _).add ((hI2.const_mul _).add (hI1.const_mul _))
  have hfnn : ∀ z, 0 ≤ G.p (t - s) y z * G.Hk A Λ δ s x z := fun z =>
    mul_nonneg (G.pos _ hts y z).le (Real.sqrt_nonneg _)
  have hf : Integrable (fun z => G.p (t - s) y z * G.Hk A Λ δ s x z) G.μ := by
    refine (hg.div_const (2 * Real.sqrt (G.q A Λ δ t x y + A / s))).mono'
      ((G.p_cont hts y).mul (G.Hk_cont hs x)).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    have k := hpt z
    have k0 := hfnn z
    rw [Real.norm_eq_abs, abs_of_nonneg k0, le_div_iff₀ h2c]
    linarith
  have hint : 2 * Real.sqrt (G.q A Λ δ t x y + A / s) *
      ∫ z, G.p (t - s) y z * G.Hk A Λ δ s x z ∂G.μ ≤
      Real.sqrt (G.q A Λ δ t x y + A / s) ^ 2 * G.p t x y +
        (δ * G.p' t x y + (Λ + A / s) * G.p t x y) := by
    rw [← integral_const_mul]
    calc ∫ z, 2 * Real.sqrt (G.q A Λ δ t x y + A / s) *
          (G.p (t - s) y z * G.Hk A Λ δ s x z) ∂G.μ
        ≤ ∫ z, (Real.sqrt (G.q A Λ δ t x y + A / s) ^ 2 * (G.p s x z * G.p (t - s) y z) +
          (δ * (G.p' s x z * G.p (t - s) y z) +
            (Λ + A / s) * (G.p s x z * G.p (t - s) y z))) ∂G.μ :=
          integral_mono (hf.const_mul _) hg hpt
      _ = _ := by
          have hA1 : Integrable (fun z => Real.sqrt (G.q A Λ δ t x y + A / s) ^ 2 *
              (G.p s x z * G.p (t - s) y z)) G.μ := hI1.const_mul _
          have hA2 : Integrable (fun z => δ * (G.p' s x z * G.p (t - s) y z)) G.μ :=
            hI2.const_mul _
          have hA3 : Integrable (fun z => (Λ + A / s) * (G.p s x z * G.p (t - s) y z)) G.μ :=
            hI1.const_mul _
          have hA23 : Integrable (fun z => δ * (G.p' s x z * G.p (t - s) y z) +
              (Λ + A / s) * (G.p s x z * G.p (t - s) y z)) G.μ := hA2.add hA3
          rw [integral_add hA1 hA23, integral_add hA2 hA3, integral_const_mul,
            integral_const_mul, integral_const_mul, hJ1, hJ2]
  have hpq := G.p_mul_q A Λ δ ht x y
  have hpt0 := (G.pos t ht x y).le
  have hAt : 0 ≤ A / t * G.p t x y := mul_nonneg (div_pos hA ht).le hpt0
  have hK : δ * G.p' t x y + (Λ + A / s) * G.p t x y ≤
      Real.sqrt (G.q A Λ δ t x y + A / s) ^ 2 * G.p t x y := by
    rw [hc2]; nlinarith
  refine ⟨hf, le_of_mul_le_mul_left ?_ h2c⟩
  nlinarith

/-- The derivative bound in the proof of Lemma `log-time-kernel` (lower bound): for 1-Lipschitz
`φ`, `|d/ds ∫ φ p_s(x,·) p_{t-s}(y,·)| ≤ p_t(x,y) (√(q_t + A/(t-s)) + √(q_t + A/s))`. -/
lemma bridge_deriv_bound {A Λ δ : ℝ} (hA : 0 < A) (hLY : G.LY A Λ δ) {φ : X → ℝ}
    (hφ : LipschitzWith 1 φ) {s t : ℝ} (hs : 0 < s) (hst : s < t) (x y : X) :
    |∫ z, (G.p s x z * G.Γb (G.p (t - s) y) φ z - G.p (t - s) y z * G.Γb (G.p s x) φ z) ∂G.μ| ≤
      G.p t x y * (Real.sqrt (G.q A Λ δ t x y + A / (t - s)) +
        Real.sqrt (G.q A Λ δ t x y + A / s)) := by
  have ht : 0 < t := hs.trans hst
  have hts : 0 < t - s := sub_pos.mpr hst
  obtain ⟨hI1, hJ1⟩ := G.bridge_fisher hA hLY hs hst x y
  obtain ⟨hI2, hJ2⟩ := G.bridge_fisher hA hLY hts (sub_lt_self t hs) y x
  rw [show t - (t - s) = s by ring, G.symm t y x, ← G.q_symm A Λ δ ht x y] at hJ2
  rw [show t - (t - s) = s by ring] at hI2
  have hg : Integrable (fun z => G.p s x z * G.Hk A Λ δ (t - s) y z +
      G.p (t - s) y z * G.Hk A Λ δ s x z) G.μ := hI2.add hI1
  have hbd : ∀ᵐ z ∂G.μ, ‖G.p s x z * G.Γb (G.p (t - s) y) φ z -
      G.p (t - s) y z * G.Γb (G.p s x) φ z‖ ≤
      G.p s x z * G.Hk A Λ δ (t - s) y z + G.p (t - s) y z * G.Hk A Λ δ s x z := by
    filter_upwards [G.Γb_le_Hk hLY hφ hs x, G.Γb_le_Hk hLY hφ hts y] with z h1 h2
    have hp1 := (G.pos s hs x z).le
    have hp2 := (G.pos (t - s) hts y z).le
    have a1 := abs_le.mp h1
    have a2 := abs_le.mp h2
    have k1 := mul_le_mul_of_nonneg_left a1.1 hp2
    have k2 := mul_le_mul_of_nonneg_left a1.2 hp2
    have k3 := mul_le_mul_of_nonneg_left a2.1 hp1
    have k4 := mul_le_mul_of_nonneg_left a2.2 hp1
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  calc _ ≤ ∫ z, (G.p s x z * G.Hk A Λ δ (t - s) y z + G.p (t - s) y z * G.Hk A Λ δ s x z)
          ∂G.μ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_of_norm_le hg hbd
    _ = ∫ z, G.p s x z * G.Hk A Λ δ (t - s) y z ∂G.μ +
          ∫ z, G.p (t - s) y z * G.Hk A Λ δ s x z ∂G.μ := integral_add hI2 hI1
    _ ≤ G.p t x y * Real.sqrt (G.q A Λ δ t x y + A / (t - s)) +
          G.p t x y * Real.sqrt (G.q A Λ δ t x y + A / s) := add_le_add hJ2 hJ1
    _ = _ := by ring

variable [ProperSpace X]

/-- Approximate identity (used for the limits in Lemma `bridge`(b)): if `h_s → c` uniformly
near `x` as `s ↓ 0` and `h_s` is uniformly bounded, then `∫ p_s(x,z) h_s(z) dμ(z) → c`.
Uses conservativity and the first-moment bound (Proposition `ana-moment`). -/
theorem tendsto_approx {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ)
    (x : X) (h : ℝ → X → ℝ) (c M : ℝ)
    (hM : ∀ᶠ s in 𝓝[>] (0 : ℝ), Measurable (h s) ∧ ∀ z, |h s z| ≤ M)
    (hloc : ∀ ε > 0, ∃ r > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z ∈ ball x r, |h s z - c| ≤ ε) :
    Tendsto (fun s => ∫ z, G.p s x z * h s z ∂G.μ) (𝓝[>] 0) (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, hloc'⟩ := hloc (ε / 3) (by positivity)
  have hK0 : 0 < |M| + |c| + 1 := by positivity
  have hmom : Tendsto (fun s : ℝ => (|M| + |c| + 1) / r *
      (Real.sqrt Λ * s + 2 * Real.sqrt (A * s))) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun s : ℝ => (|M| + |c| + 1) / r *
        (Real.sqrt Λ * s + 2 * Real.sqrt (A * s))) :=
      continuous_const.mul ((continuous_const.mul continuous_id').add
        (continuous_const.mul (continuous_const.mul continuous_id').sqrt))
    exact (hcont.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [hmom.eventually (Iio_mem_nhds (by positivity : (0:ℝ) < ε / 3)), hloc', hM,
    self_mem_nhdsWithin] with s hs1 hs2 hs3 hs4
  have hs0 : (0:ℝ) < s := hs4
  have hs1' : (|M| + |c| + 1) / r * (Real.sqrt Λ * s + 2 * Real.sqrt (A * s)) < ε / 3 := hs1
  obtain ⟨hmeas, hbd⟩ := hs3
  obtain ⟨hcons, hmI, hmle⟩ := G.moment hA hΛ hδ hLY hs0 x
  have hpI := G.integrable s hs0 x
  have hph : Integrable (fun z => G.p s x z * h s z) G.μ := by
    refine (hpI.const_mul |M|).mono'
      ((G.p_cont hs0 x).measurable.mul hmeas).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    have hp := G.pos s hs0 x z
    have k := mul_le_mul_of_nonneg_left ((hbd z).trans (le_abs_self M)) hp.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
    linarith
  have hpt : ∀ z, |G.p s x z * h s z - G.p s x z * c| ≤
      G.p s x z * (ε / 3) + (|M| + |c| + 1) / r * (dist x z * G.p s x z) := by
    intro z
    have hp := G.pos s hs0 x z
    rw [← mul_sub, abs_mul, abs_of_pos hp]
    have hK : 0 ≤ (|M| + |c| + 1) / r * (dist x z * G.p s x z) :=
      mul_nonneg (div_pos hK0 hr).le (mul_nonneg dist_nonneg hp.le)
    have hε3 : 0 ≤ G.p s x z * (ε / 3) := mul_nonneg hp.le (by positivity)
    by_cases hz : z ∈ ball x r
    · have k := mul_le_mul_of_nonneg_left (hs2 z hz) hp.le
      linarith
    · have hd : r ≤ dist x z := by
        rw [mem_ball, not_lt, dist_comm] at hz; exact hz
      have h1 : |h s z - c| ≤ |M| + |c| + 1 := by
        have a := abs_le.mp (hbd z)
        have b1 := le_abs_self M
        have b2 := le_abs_self c
        have b3 := neg_abs_le c
        rw [abs_le]; constructor <;> linarith [a.1, a.2]
      have h2 : |M| + |c| + 1 ≤ (|M| + |c| + 1) / r * dist x z := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hr]
        nlinarith [mul_le_mul_of_nonneg_left hd hK0.le]
      have k := mul_le_mul_of_nonneg_left (h1.trans h2) hp.le
      nlinarith
  have hbound : Integrable (fun z => G.p s x z * (ε / 3) +
      (|M| + |c| + 1) / r * (dist x z * G.p s x z)) G.μ :=
    (hpI.mul_const _).add (hmI.const_mul _)
  have hdiff : ∫ z, G.p s x z * h s z ∂G.μ - c =
      ∫ z, (G.p s x z * h s z - G.p s x z * c) ∂G.μ := by
    rw [integral_sub hph (hpI.mul_const c), integral_mul_const, hcons, one_mul]
  have hle : |∫ z, (G.p s x z * h s z - G.p s x z * c) ∂G.μ| ≤
      ∫ z, (G.p s x z * (ε / 3) + (|M| + |c| + 1) / r * (dist x z * G.p s x z)) ∂G.μ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hbound (Eventually.of_forall hpt)
  have heq : ∫ z, (G.p s x z * (ε / 3) + (|M| + |c| + 1) / r * (dist x z * G.p s x z)) ∂G.μ =
      ε / 3 + (|M| + |c| + 1) / r * ∫ z, dist x z * G.p s x z ∂G.μ := by
    rw [integral_add (hpI.mul_const _) (hmI.const_mul _), integral_mul_const,
      integral_const_mul, hcons, one_mul]
  have hm2 := mul_le_mul_of_nonneg_left hmle (div_pos hK0 hr).le
  rw [Real.dist_eq, hdiff]
  linarith

/-- Paper, Lemma `bridge`(b), limit as `s ↓ 0`:
`∫ φ p_s(x,·) p_{t-s}(y,·) dμ → φ(x) p_t(x,y)` for continuous `φ` with compact support. -/
theorem bridge_tendsto_zero {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (hLY : G.LY A Λ δ) {φ : X → ℝ} (hφc : Continuous φ) (hφs : HasCompactSupport φ)
    {t : ℝ} (ht : 0 < t) (x y : X) :
    Tendsto (fun s => ∫ z, φ z * (G.p s x z * G.p (t - s) y z) ∂G.μ) (𝓝[>] 0)
      (𝓝 (φ x * G.p t x y)) := by
  obtain ⟨Cφ, hCφ⟩ := hφc.bounded_above_of_compact_support hφs
  have hpc : ContinuousOn (fun q : ℝ × X => G.p q.1 y q.2) (Icc (t / 2) t ×ˢ tsupport φ) := by
    refine G.cont.comp (f := fun q : ℝ × X => ((q.1, y, q.2) : ℝ × X × X))
      (by fun_prop : Continuous fun q : ℝ × X => ((q.1, y, q.2) : ℝ × X × X)).continuousOn ?_
    intro q hq
    exact ⟨show (0:ℝ) < q.1 by linarith [hq.1.1], mem_univ _⟩
  obtain ⟨Cp, hCp⟩ := (isCompact_Icc.prod hφs).exists_bound_of_continuousOn hpc
  have hM : ∀ᶠ s in 𝓝[>] (0:ℝ), Measurable (fun z => φ z * G.p (t - s) y z) ∧
      ∀ z, |φ z * G.p (t - s) y z| ≤ Cφ * |Cp| := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0:ℝ) < t / 2)] with s hs
    have hts : 0 < t - s := by linarith [hs.2]
    refine ⟨(hφc.mul (G.p_cont hts y)).measurable, fun z => ?_⟩
    have hC0 : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ z)
    by_cases hz : z ∈ tsupport φ
    · have k := hCp (t - s, z) ⟨⟨show t / 2 ≤ t - s by linarith [hs.2],
        show t - s ≤ t by linarith [hs.1]⟩, hz⟩
      rw [abs_mul]
      exact mul_le_mul (hCφ z) (k.trans (le_abs_self Cp)) (abs_nonneg _) hC0
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, abs_zero]
      exact mul_nonneg hC0 (abs_nonneg _)
  have hcont : ContinuousAt (fun q : ℝ × X => φ q.2 * G.p (t - q.1) y q.2) (0, x) := by
    have hm : ((t - (0, x).1, y, (0, x).2) : ℝ × X × X) ∈ Ioi (0:ℝ) ×ˢ (univ : Set (X × X)) :=
      ⟨show (0:ℝ) < t - (0, x).1 by simp [ht], mem_univ _⟩
    have hc : ContinuousAt (fun q : ℝ × X × X => G.p q.1 q.2.1 q.2.2)
        ((t - (0, x).1, y, (0, x).2)) :=
      G.cont.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hm)
    have e : ContinuousAt (fun q : ℝ × X => ((t - q.1, y, q.2) : ℝ × X × X)) (0, x) := by
      fun_prop
    exact (hφc.comp continuous_snd).continuousAt.mul
      (hc.comp (f := fun q : ℝ × X => ((t - q.1, y, q.2) : ℝ × X × X)) e)
  have hloc : ∀ ε > 0, ∃ r > 0, ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ z ∈ ball x r,
      |φ z * G.p (t - s) y z - φ x * G.p t y x| ≤ ε := by
    intro ε hε
    obtain ⟨r, hr, H⟩ := Metric.continuousAt_iff.mp hcont ε hε
    refine ⟨r, hr, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0:ℝ) hr)] with s hs z hz
    have hd : dist ((s, z) : ℝ × X) (0, x) < r := by
      rw [Prod.dist_eq]; exact max_lt hs hz
    have := H hd
    rw [Real.dist_eq] at this
    simp only [sub_zero] at this
    exact this.le
  have key := G.tendsto_approx hA hΛ hδ hLY x (fun s z => φ z * G.p (t - s) y z)
    (φ x * G.p t y x) (Cφ * |Cp|) hM hloc
  rw [G.symm t x y]
  refine key.congr fun s => integral_congr_ae (Eventually.of_forall fun z => ?_)
  change G.p s x z * (φ z * G.p (t - s) y z) = φ z * (G.p s x z * G.p (t - s) y z)
  ring

/-- Paper, Lemma `bridge`(b), limit as `s ↑ t`:
`∫ φ p_s(x,·) p_{t-s}(y,·) dμ → φ(y) p_t(x,y)`. -/
theorem bridge_tendsto_t {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (hLY : G.LY A Λ δ) {φ : X → ℝ} (hφc : Continuous φ) (hφs : HasCompactSupport φ)
    {t : ℝ} (ht : 0 < t) (x y : X) :
    Tendsto (fun s => ∫ z, φ z * (G.p s x z * G.p (t - s) y z) ∂G.μ) (𝓝[<] t)
      (𝓝 (φ y * G.p t x y)) := by
  have h := G.bridge_tendsto_zero hA hΛ hδ hLY hφc hφs ht y x
  have hsub : Tendsto (fun s => t - s) (𝓝[<] t) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun s => t - s) (𝓝 t) (𝓝 (t - t)) := tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.mpr (show s < t from hs)
  rw [G.symm t x y]
  refine (h.comp hsub).congr fun s => integral_congr_ae (Eventually.of_forall fun z => ?_)
  change φ z * (G.p (t - s) y z * G.p (t - (t - s)) x z) = φ z * (G.p s x z * G.p (t - s) y z)
  rw [show t - (t - s) = s by ring]; ring

/-- The main estimate of the proof of Lemma `log-time-kernel` (lower bound): for 1-Lipschitz `φ`
with compact support, `|φ(x) - φ(y)| ≤ 2t√(q_t(x,y)) + 4√A √t`. -/
theorem bridge_lipschitz {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (hLY : G.LY A Λ δ) {φ : X → ℝ} (hφ : LipschitzWith 1 φ) (hφs : HasCompactSupport φ)
    {t : ℝ} (ht : 0 < t) (x y : X) :
    |φ x - φ y| ≤ 2 * t * Real.sqrt (G.q A Λ δ t x y) + 4 * Real.sqrt A * Real.sqrt t := by
  have hP0 : 0 < G.p t x y := G.pos t ht x y
  set F : ℝ → ℝ := fun s => ∫ z, φ z * (G.p s x z * G.p (t - s) y z) ∂G.μ with hF
  set F' : ℝ → ℝ := fun s => ∫ z, (G.p s x z * G.Γb (G.p (t - s) y) φ z -
    G.p (t - s) y z * G.Γb (G.p s x) φ z) ∂G.μ with hF'
  have hFd : ∀ s ∈ Ioo 0 t, HasDerivAt F (F' s) s := fun s hs =>
    G.bridge_deriv φ ⟨1, hφ⟩ hφs t ht x y s hs
  set B : ℝ → ℝ := fun s => G.p t x y * (2 * Real.sqrt (G.q A Λ δ t x y) * s +
    2 * Real.sqrt A * Real.sqrt s - 2 * Real.sqrt A * Real.sqrt (t - s)) with hB
  set B' : ℝ → ℝ := fun s => G.p t x y * (2 * Real.sqrt (G.q A Λ δ t x y) * 1 +
    2 * Real.sqrt A * (1 / (2 * Real.sqrt s)) -
      2 * Real.sqrt A * (-1 / (2 * Real.sqrt (t - s)))) with hB'
  have hBd : ∀ s ∈ Ioo 0 t, HasDerivAt B (B' s) s := by
    intro s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have h1 := ((hasDerivAt_id' s).const_sub t).sqrt (ne_of_gt hts)
    have h2 := Real.hasDerivAt_sqrt (ne_of_gt hs.1)
    exact ((((hasDerivAt_id' s).const_mul (2 * Real.sqrt (G.q A Λ δ t x y))).add
      (h2.const_mul (2 * Real.sqrt A))).sub (h1.const_mul (2 * Real.sqrt A))).const_mul
      (G.p t x y)
  have hF'le : ∀ s ∈ Ioo 0 t, |F' s| ≤ B' s := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have h := G.bridge_deriv_bound hA hLY hφ hs0 hs.2 x y
    have hq := G.q_nonneg hLY ht x y
    have k1 : Real.sqrt (G.q A Λ δ t x y + A / (t - s)) ≤
        Real.sqrt (G.q A Λ δ t x y) + Real.sqrt A / Real.sqrt (t - s) := by
      have := GradientKernel.sqrt_add_le' hq (div_pos hA hts).le
      rwa [Real.sqrt_div' A hts.le] at this
    have k2 : Real.sqrt (G.q A Λ δ t x y + A / s) ≤
        Real.sqrt (G.q A Λ δ t x y) + Real.sqrt A / Real.sqrt s := by
      have := GradientKernel.sqrt_add_le' hq (div_pos hA hs0).le
      rwa [Real.sqrt_div' A hs0.le] at this
    have e1 : 2 * Real.sqrt A * (1 / (2 * Real.sqrt s)) = Real.sqrt A / Real.sqrt s := by
      rw [mul_one_div, mul_div_mul_left _ _ two_ne_zero]
    have e2 : 2 * Real.sqrt A * (-1 / (2 * Real.sqrt (t - s))) =
        -(Real.sqrt A / Real.sqrt (t - s)) := by
      rw [neg_div, mul_neg, mul_one_div, mul_div_mul_left _ _ two_ne_zero]
    have hB's : B' s = G.p t x y * (2 * Real.sqrt (G.q A Λ δ t x y) +
        Real.sqrt A / Real.sqrt s + Real.sqrt A / Real.sqrt (t - s)) := by
      simp only [hB']; rw [e1, e2]; ring
    rw [hB's]
    calc |F' s| ≤ G.p t x y * (Real.sqrt (G.q A Λ δ t x y + A / (t - s)) +
          Real.sqrt (G.q A Λ δ t x y + A / s)) := h
      _ ≤ G.p t x y * ((Real.sqrt (G.q A Λ δ t x y) + Real.sqrt A / Real.sqrt (t - s)) +
          (Real.sqrt (G.q A Λ δ t x y) + Real.sqrt A / Real.sqrt s)) :=
          mul_le_mul_of_nonneg_left (add_le_add k1 k2) hP0.le
      _ = _ := by ring
  have hanti : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → AntitoneOn (fun s => σ * F s - B s) (Ioo 0 t) := by
    intro σ hσ
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo 0 t) ?_ ?_ ?_
      (f' := fun s => σ * F' s - B' s)
    · exact fun s hs => (((hFd s hs).const_mul σ).sub (hBd s hs)).continuousAt.continuousWithinAt
    · intro s hs; rw [interior_Ioo] at hs
      exact (((hFd s hs).const_mul σ).sub (hBd s hs)).hasDerivWithinAt
    · intro s hs; rw [interior_Ioo] at hs
      have := hF'le s hs
      rcases hσ with rfl | rfl
      · have := (abs_le.mp this).2; linarith
      · have := (abs_le.mp this).1; linarith
  have hcmp : ∀ a ∈ Ioo 0 t, ∀ b ∈ Ioo 0 t, a ≤ b → |F b - F a| ≤ B b - B a := by
    intro a ha b hb hab
    have h1 := hanti 1 (Or.inl rfl) ha hb hab
    have h2 := hanti (-1) (Or.inr rfl) ha hb hab
    simp only at h1 h2
    rw [abs_le]; constructor <;> linarith
  have hF0 : Tendsto F (𝓝[>] 0) (𝓝 (φ x * G.p t x y)) :=
    G.bridge_tendsto_zero hA hΛ hδ hLY hφ.continuous hφs ht x y
  have hFt : Tendsto F (𝓝[<] t) (𝓝 (φ y * G.p t x y)) :=
    G.bridge_tendsto_t hA hΛ hδ hLY hφ.continuous hφs ht x y
  have hBc : Continuous B := by
    rw [hB]
    exact continuous_const.mul (((continuous_const.mul continuous_id').add
      (continuous_const.mul Real.continuous_sqrt)).sub
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id'))))
  have hstep : ∀ b ∈ Ioo 0 t, |F b - φ x * G.p t x y| ≤ B b - B 0 := by
    intro b hb
    have hl1 : Tendsto (fun a => |F b - F a|) (𝓝[>] 0) (𝓝 |F b - φ x * G.p t x y|) :=
      (continuous_abs.tendsto _).comp (tendsto_const_nhds.sub hF0)
    have hl2 : Tendsto (fun a => B b - B a) (𝓝[>] 0) (𝓝 (B b - B 0)) :=
      tendsto_const_nhds.sub ((hBc.tendsto 0).mono_left nhdsWithin_le_nhds)
    refine le_of_tendsto_of_tendsto hl1 hl2 ?_
    filter_upwards [Ioo_mem_nhdsGT hb.1] with a ha
    exact hcmp a ⟨ha.1, ha.2.trans hb.2⟩ b hb ha.2.le
  have hfinal : |φ y * G.p t x y - φ x * G.p t x y| ≤ B t - B 0 := by
    have hl1 : Tendsto (fun b => |F b - φ x * G.p t x y|) (𝓝[<] t)
        (𝓝 |φ y * G.p t x y - φ x * G.p t x y|) :=
      (continuous_abs.tendsto _).comp (hFt.sub tendsto_const_nhds)
    have hl2 : Tendsto (fun b => B b - B 0) (𝓝[<] t) (𝓝 (B t - B 0)) :=
      ((hBc.tendsto t).mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
    refine le_of_tendsto_of_tendsto hl1 hl2 ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with b hb
    exact hstep b hb
  have hBt : B t = G.p t x y * (2 * Real.sqrt (G.q A Λ δ t x y) * t +
      2 * Real.sqrt A * Real.sqrt t) := by
    simp only [hB, sub_self, Real.sqrt_zero]; ring
  have hB0 : B 0 = -(G.p t x y * (2 * Real.sqrt A * Real.sqrt t)) := by
    simp only [hB, sub_zero, Real.sqrt_zero]; ring
  rw [hBt, hB0] at hfinal
  have e : |φ y * G.p t x y - φ x * G.p t x y| = |φ x - φ y| * G.p t x y := by
    rw [← sub_mul, abs_mul, abs_of_pos hP0, abs_sub_comm]
  rw [e] at hfinal
  refine le_of_mul_le_mul_right ?_ hP0
  linarith

/-- The distance bound in the proof of Lemma `log-time-kernel`:
`d(x,y) ≤ 2t√(q_t(x,y)) + 4√(At)`, obtained with `φ = (d(x,y) - d(x,·))₊`. -/
theorem dist_le_bridge {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ)
    {t : ℝ} (ht : 0 < t) (x y : X) :
    dist x y ≤ 2 * t * Real.sqrt (G.q A Λ δ t x y) + 4 * Real.sqrt A * Real.sqrt t := by
  have hφL : LipschitzWith 1 (fun z => max (dist x y - dist x z) 0) := by
    refine LipschitzWith.of_dist_le_mul fun z w => ?_
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    calc |max (dist x y - dist x z) 0 - max (dist x y - dist x w) 0|
        ≤ |(dist x y - dist x z) - (dist x y - dist x w)| := abs_max_sub_max_le_abs _ _ _
      _ = |dist w x - dist z x| := by
          rw [dist_comm x z, dist_comm x w]; congr 1; ring
      _ ≤ dist w z := abs_dist_sub_le _ _ _
      _ = dist z w := dist_comm _ _
  have hφs : HasCompactSupport (fun z => max (dist x y - dist x z) 0) := by
    refine HasCompactSupport.intro (isCompact_closedBall x (dist x y)) fun z hz => ?_
    rw [mem_closedBall, not_le, dist_comm z x] at hz
    exact max_eq_right (by linarith)
  have h := G.bridge_lipschitz hA hΛ hδ hLY hφL hφs ht x y
  simp only [dist_self, sub_zero, sub_self, max_self] at h
  rwa [max_eq_left dist_nonneg, abs_of_nonneg dist_nonneg] at h

/-- Paper, Lemma `log-time-kernel`, lower bound (log-time-lower): under `LY(A, Λ, δ)`,
`t ∂ₜ log p_t(x,y) ≥ d(x,y)²/(8δt) - (5A + Λt)/δ`. -/
theorem log_time_lower {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ)
    {t : ℝ} (ht : 0 < t) (x y : X) :
    dist x y ^ 2 / (8 * δ * t) - (5 * A + Λ * t) / δ ≤ t * G.logp' x t y := by
  have hd := G.dist_le_bridge hA hΛ hδ hLY ht x y
  have hq0 := G.q_nonneg hLY ht x y
  have hQ := Real.sq_sqrt hq0
  have hsA := Real.sq_sqrt hA.le
  have hst := Real.sq_sqrt ht.le
  have hq : G.q A Λ δ t x y = δ * G.logp' x t y + Λ + A / t := rfl
  have hAt : t * (A / t) = A := by rw [mul_div_assoc', mul_div_cancel_left₀ A (ne_of_gt ht)]
  have htq : t * G.q A Λ δ t x y = δ * t * G.logp' x t y + Λ * t + A := by
    rw [hq, mul_add, mul_add, hAt]; ring
  have h1 : dist x y ^ 2 ≤ (2 * t * Real.sqrt (G.q A Λ δ t x y) +
      4 * Real.sqrt A * Real.sqrt t) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
  have h2 : (2 * t * Real.sqrt (G.q A Λ δ t x y) + 4 * Real.sqrt A * Real.sqrt t) ^ 2 ≤
      2 * (2 * t * Real.sqrt (G.q A Λ δ t x y)) ^ 2 + 2 * (4 * Real.sqrt A * Real.sqrt t) ^ 2 := by
    nlinarith [sq_nonneg (2 * t * Real.sqrt (G.q A Λ δ t x y) - 4 * Real.sqrt A * Real.sqrt t)]
  have e1 : (2 * t * Real.sqrt (G.q A Λ δ t x y)) ^ 2 =
      4 * t ^ 2 * Real.sqrt (G.q A Λ δ t x y) ^ 2 := by ring
  have e2 : (4 * Real.sqrt A * Real.sqrt t) ^ 2 = 16 * Real.sqrt A ^ 2 * Real.sqrt t ^ 2 := by
    ring
  rw [e1, e2, hQ, hsA, hst] at h2
  have h4 : 8 * t * (t * G.q A Λ δ t x y) = 8 * t * (δ * t * G.logp' x t y + Λ * t + A) := by
    rw [htq]
  have hmain : dist x y ^ 2 ≤ 8 * δ * t * (t * G.logp' x t y) + 8 * t * (5 * A + Λ * t) := by
    nlinarith [h1, h2, h4]
  have h8 : 0 < 8 * δ * t := by positivity
  rw [div_sub_div _ _ (ne_of_gt h8) (ne_of_gt hδ), div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hmain hδ.le]

end BridgeKernel

end LiYau
