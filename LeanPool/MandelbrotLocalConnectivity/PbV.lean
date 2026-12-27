/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Linearize
public import LeanPool.MandelbrotLocalConnectivity.MrA
public import LeanPool.MandelbrotLocalConnectivity.PbR

/-! # Tools for the pull-back argument (`Tun.PullBack`), X: sizes at the points `y` and `y'`

Proof: `notes-review/PullBack-proof.md`, 4.1 (d) and 4.3. `μ` is the multiplier at `y`.
* `pow_law`: a function with `h (D x) = m h x`, where `D` multiplies the size `ρ` by `q`, is
  comparable with `ρ ^ (log m / log q)`;
* `cone_size`: `|Φ s - y|` is comparable with `(Re s) ^ (log |μ| / log 2)` in a cone;
* `ray_size`: for a ray at `y` the distance from `y` is comparable with `u ^ (log |μ| / log 2^n)`,
  `u` the potential;
* `size_cmp`: a weakly quasisymmetric map that maps the points of the ray `t + ℓ/2^n` to the
  points with the same potential keeps the size `Re s` at the point `y'`, whatever the multipliers
  are.
-/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

noncomputable section
namespace MLC.Pb
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.MilS
open MLC.StarRot hiding St
open MLC.Str (St)
open MLC.Prim (fill)
open MLC.Btt (Phi Yb Rb)

/-- **Power law.** -/
theorem pow_law {E : Type*} {P : E → Prop} {ρ h : E → ℝ} {D : E → E} {q m δ a b : ℝ}
    (hq : 1 < q) (hm : 1 < m) (hδ : 0 < δ) (ha : 0 < a) (hb : 0 < b)
    (hρ : ∀ x, P x → 0 < ρ x)
    (hD : ∀ x, P x → q * ρ x < δ → P (D x) ∧ ρ (D x) = q * ρ x ∧ h (D x) = m * h x)
    (h0 : ∀ x, P x → δ / q ≤ ρ x → ρ x < δ → a ≤ h x ∧ h x ≤ b) :
    ∃ a' > 0,
      ∃ b' > 0,
        ∀ x,
          P x →
            ρ x < δ →
              a' * ρ x ^ (Real.log m / Real.log q) ≤ h x ∧
                h x ≤ b' * ρ x ^ (Real.log m / Real.log q) :=
  by
  set α := Real.log m / Real.log q with hα
  have hlq := Real.log_pos hq
  have hα0 : 0 < α := div_pos (Real.log_pos hm) hlq
  have hq0 : 0 < q := one_pos.trans hq
  have hm0 : 0 < m := one_pos.trans hm
  have hqα : q ^ α = m := by
    rw [Real.rpow_def_of_pos hq0, hα, mul_div_cancel₀ _ hlq.ne', Real.exp_log hm0]
  have d1 : 0 < δ ^ α := Real.rpow_pos_of_pos hδ _
  have d2 : 0 < (δ / q) ^ α := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨a / δ ^ α, by positivity, b / (δ / q) ^ α, by positivity, ?_⟩
  have key :
    ∀ N : ℕ,
      ∀ x,
        P x →
          δ / q ^ (N + 1) ≤ ρ x →
            ρ x < δ → a / δ ^ α * ρ x ^ α ≤ h x ∧ h x ≤ b / (δ / q) ^ α * ρ x ^ α :=
    fun N => by
    induction N with
    | zero =>
      intro x hx h1 h2
      rw [zero_add, pow_one] at h1
      obtain ⟨h3, h4⟩ := h0 x hx h1 h2
      have e1 : ρ x ^ α ≤ δ ^ α := Real.rpow_le_rpow (hρ x hx).le h2.le hα0.le
      have e2 : (δ / q) ^ α ≤ ρ x ^ α := Real.rpow_le_rpow (by positivity) h1 hα0.le
      constructor
      · rw [div_mul_eq_mul_div, div_le_iff₀ d1];
        exact mul_le_mul h3 e1 (Real.rpow_nonneg (hρ x hx).le _) (ha.le.trans h3)
      · rw [div_mul_eq_mul_div, le_div_iff₀ d2]; exact mul_le_mul h4 e2 d2.le hb.le
    | succ N ih =>
      intro x hx h1 h2
      by_cases h3 : q * ρ x < δ
      · obtain ⟨g1, g2, g3⟩ := hD x hx h3
        obtain ⟨g4, g5⟩ := ih (D x) g1 (by
          rw [g2]; rw [div_le_iff₀ (by positivity)] at h1 ⊢;
              rw [pow_succ q (N + 1)] at h1; linarith)
            (by rw [g2]; exact h3)
        rw [g2, g3, Real.mul_rpow hq0.le (hρ x hx).le, hqα] at g4 g5
        constructor
        · refine le_of_mul_le_mul_left ?_ hm0; linarith
        · refine le_of_mul_le_mul_left ?_ hm0; linarith
      · push Not at h3
        exact
          (by
            have h4 : δ / q ≤ ρ x := by rw [div_le_iff₀ hq0]; linarith
            obtain ⟨h5, h6⟩ := h0 x hx h4 h2
            have e1 : ρ x ^ α ≤ δ ^ α := Real.rpow_le_rpow (hρ x hx).le h2.le hα0.le
            have e2 : (δ / q) ^ α ≤ ρ x ^ α := Real.rpow_le_rpow (by positivity) h4 hα0.le
            constructor
            · rw [div_mul_eq_mul_div, div_le_iff₀ d1];
              exact mul_le_mul h5 e1 (Real.rpow_nonneg (hρ x hx).le _) (ha.le.trans h5)
            · rw [div_mul_eq_mul_div, le_div_iff₀ d2]; exact mul_le_mul h6 e2 d2.le hb.le)
  intro x hx h2
  obtain ⟨N, hN⟩ :=
    exists_pow_lt_of_lt_one (div_pos (hρ x hx) hδ) (inv_lt_one_of_one_lt₀ hq)
  refine key N x hx ?_ h2
  rw [inv_pow, lt_div_iff₀ hδ, ← div_eq_inv_mul] at hN
  refine le_trans ?_ hN.le
  gcongr
  · exact hq.le
  · omega

/-- a map with derivative `d ≠ 0` changes distances from the point by bounded factors -/
lemma near_lin {g : ℂ → ℂ} {x d : ℂ} (hg : HasDerivAt g d x) (hd : d ≠ 0) :
    ∀ᶠ z in 𝓝 x, ‖d‖ / 2 * ‖z - x‖ ≤ ‖g z - g x‖ ∧ ‖g z - g x‖ ≤ 2 * ‖d‖ * ‖z - x‖ :=
  by
  have hd0 := norm_pos_iff.2 hd
  filter_upwards [hg.isLittleO.def (half_pos hd0)] with z hz
  rw [smul_eq_mul] at hz
  have h1 : ‖(z - x) * d‖ = ‖d‖ * ‖z - x‖ := by rw [norm_mul, mul_comm]
  have h2 := norm_sub_norm_le ((z - x) * d) (g z - g x)
  have h3 := norm_sub_norm_le (g z - g x) ((z - x) * d)
  rw [norm_sub_rev ((z - x) * d)] at h2
  have h4 : 0 ≤ ‖d‖ * ‖z - x‖ := by positivity
  constructor <;> linarith

/-- the linearizing coordinate at a repelling fixed point -/
lemma exists_lin {g : ℂ → ℂ} {x : ℂ} (hg : Differentiable ℂ g) (hx : g x = x)
    (hr : 1 < ‖deriv g x‖) :
    ∃ (ψ : ℂ → ℂ) (ρ : ℝ),
      0 < ρ ∧
        ContinuousOn ψ (ball x ρ) ∧
          (∀ z ∈ ball x ρ, ψ (g z) = deriv g x * ψ z) ∧
            ∀ z ∈ ball x ρ, 1 / 2 * ‖z - x‖ ≤ ‖ψ z‖ ∧ ‖ψ z‖ ≤ 2 * ‖z - x‖ :=
  by
  obtain ⟨ψ, h1, h2, h3, h4⟩ := Lin.koenigs (hg.analyticAt x) hx (hg x).hasDerivAt hr
  have h5 := near_lin h3 one_ne_zero
  obtain ⟨ρ, hρ, h6⟩ :=
    Metric.eventually_nhds_iff_ball.1 ((h1.eventually_analyticAt.and h4).and h5)
  refine
    ⟨ψ, ρ, hρ, fun z hz => (h6 z hz).1.1.continuousAt.continuousWithinAt, fun z hz =>
      (h6 z hz).1.2, fun z hz => ?_⟩
  have := (h6 z hz).2
  rw [h2, sub_zero, norm_one] at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

variable {n : ℕ} {t t' ε : ℝ} {c y y' : ℂ} {K N : Set ℂ} {Φ b : ℂ → ℂ}

namespace Ctx
variable (X : Ctx c n y t t' y' K Φ b ε N)
include X

/-- **The size in a cone.** -/
theorem cone_size (hfy : (f c)^[n] y = y) (hr : 1 < ‖deriv (f c)^[n] y‖) (C : ℝ) :
    ∃ δ > 0,
      δ ≤ ε ∧
        ∃ a > 0,
          ∃ b' > 0,
            ∀ s ∈ Co0 C δ,
              a * s.re ^ (Real.log ‖deriv (f c)^[n] y‖ / Real.log 2) ≤ ‖Φ s - y‖ ∧
                ‖Φ s - y‖ ≤ b' * s.re ^ (Real.log ‖deriv (f c)^[n] y‖ / Real.log 2) :=
  by
  obtain ⟨ψ, ρ, hρ, p1, p2, p3⟩ := exists_lin (Pseudo.f_iter_diff c n) hfy hr
  set C' := max C 1 with hC'
  obtain ⟨δ₀, hδ₀, h1⟩ := X.Z.cone C' _ (ball_mem_nhds y hρ)
  have hε := X.Z.pos
  set δ := min δ₀ ε / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hm : 0 < min δ₀ ε := by positivity
  have hδ1 : δ < min δ₀ ε := by rw [hδ]; linarith
  have hδa : δ < δ₀ := hδ1.trans_le (min_le_left _ _)
  have hδb : δ < ε := hδ1.trans_le (min_le_right _ _)
  have hb : ∀ s : ℂ, 0 < s.re → s.re ≤ δ → ‖s‖ ≤ C' * s.re → s ∈ St ε ∧ Φ s ∈ ball y ρ :=
    fun s h2 h3 h4 =>
    ⟨⟨h2, by linarith⟩, h1 s ⟨h2, by linarith⟩ h4⟩
      -- the fundamental domain
  set F : Set ℂ := {s | ‖s‖ ≤ C' * s.re} ∩ {s | δ / 2 ≤ s.re ∧ s.re ≤ δ} with hF
  have hFm : ∀ s ∈ F, s ∈ St ε ∧ Φ s ∈ ball y ρ := fun s hs =>
    hb s (by linarith [hs.2.1]) hs.2.2 hs.1
  have hFc : IsCompact F :=
    by
    refine
      (isCompact_closedBall (0 : ℂ) (C' * δ)).of_isClosed_subset
        ((isClosed_le continuous_norm (continuous_const.mul continuous_re)).inter
          ((isClosed_le continuous_const continuous_re).inter
            (isClosed_le continuous_re continuous_const)))
        fun s hs => ?_
    rw [mem_closedBall_zero_iff];
    exact hs.1.trans (mul_le_mul_of_nonneg_left hs.2.2 (by positivity))
  have hFn : F.Nonempty :=
    ⟨((δ : ℝ) : ℂ),
      by
      refine ⟨?_, ?_, ?_⟩ <;>
        simp only [mem_ofPred_eq, norm_real, ofReal_re, Real.norm_of_nonneg hδ0.le]
      · have := le_max_right C 1; nlinarith
      · linarith
      · exact le_rfl⟩
  have hhc : ContinuousOn (fun s => ‖ψ (Φ s)‖) F :=
    (p1.comp (X.Z.cont.mono fun s hs => (hFm s hs).1) fun s hs => (hFm s hs).2).norm
  have hpos : ∀ s, s ∈ St ε → Φ s ∈ ball y ρ → 0 < ‖ψ (Φ s)‖ := fun s h2 h3 =>
    by
    have h4 : 0 < ‖Φ s - y‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 fun e => (X.Z.mem s h2).2 (e ▸ X.hy))
    linarith [(p3 _ h3).1]
  obtain ⟨s₁, hs₁, m1⟩ := hFc.exists_isMinOn hFn hhc
  obtain ⟨s₂, hs₂, m2⟩ := hFc.exists_isMaxOn hFn hhc
  obtain ⟨a, ha, b', hb', h2⟩ :=
    pow_law (P := fun s : ℂ => 0 < s.re ∧ ‖s‖ ≤ C' * s.re) (ρ := Complex.re) (h := fun s =>
      ‖ψ (Φ s)‖) (D := fun s => 2 * s) (q := 2) (δ := δ) one_lt_two hr hδ0
      (hpos s₁ (hFm s₁ hs₁).1 (hFm s₁ hs₁).2) (hpos s₂ (hFm s₂ hs₂).1 (hFm s₂ hs₂).2)
      (fun s hs => hs.1)
      (fun s hs h3 => by
        have e : (2 * s).re = 2 * s.re := by simp
        refine
          ⟨⟨by rw [e]; linarith [hs.1], by rw [e, norm_mul]; simp; linarith [hs.2]⟩, e, ?_⟩
        have h4 := hb s hs.1 (by linarith [hs.1]) hs.2
        rw [← X.Z.dyn s ⟨hs.1, by linarith⟩, p2 _ h4.2, norm_mul])
      (fun s hs h3 h4 => ⟨m1 ⟨hs.2, h3, h4.le⟩, m2 ⟨hs.2, h3, h4.le⟩⟩)
  refine ⟨δ, hδ0, hδb.le, a / 2, by positivity, 2 * b', by positivity, fun s hs => ?_⟩
  have h3 : ‖s‖ ≤ C' * s.re :=
    hs.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.1.1.le)
  obtain ⟨h4, h5⟩ := h2 s ⟨hs.1.1, h3⟩ hs.1.2
  obtain ⟨h6, h7⟩ := p3 _ (hb s hs.1.1 hs.1.2.le h3).2
  constructor <;> linarith

/-- **The size on a ray.** -/
theorem ray_size (hfy : (f c)^[n] y = y) (hr : 1 < ‖deriv (f c)^[n] y‖) {θ : ℝ} {m : ℤ}
    (hθ : 2 ^ n * θ = θ + m) (hl : Ld (Rb c) θ y) :
    ∃ δ > 0,
      ∃ a > 0,
        ∃ b' > 0,
          ∀ u,
            0 < u →
              u < δ →
                a * u ^ (Real.log ‖deriv (f c)^[n] y‖ / Real.log (2 ^ n)) ≤ ‖Rb c θ u - y‖ ∧
                  ‖Rb c θ u - y‖ ≤
                    b' * u ^ (Real.log ‖deriv (f c)^[n] y‖ / Real.log (2 ^ n)) :=
  by
  obtain ⟨ψ, ρ, hρ, p1, p2, p3⟩ := exists_lin (Pseudo.f_iter_diff c n) hfy hr
  have h2n : (1 : ℝ) < 2 ^ n :=
    one_lt_two.trans_le (by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) X.A.C.hn)
  have p0 : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨δ₀, hδ₀, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hl (ball_mem_nhds y hρ))
  have hδ₀ : 0 < δ₀ := hδ₀
  set δ := δ₀ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hb : ∀ u, 0 < u → u ≤ δ → Rb c θ u ∈ ball y ρ := fun u h2 h3 => h1 ⟨h2, by linarith⟩
  have hsub : Icc (δ / 2 ^ n) δ ⊆ Ioi 0 := fun u hu =>
    (show 0 < δ / 2 ^ n by positivity).trans_le hu.1
  have hhc : ContinuousOn (fun u => ‖ψ (Rb c θ u)‖) (Icc (δ / 2 ^ n) δ) :=
    (p1.comp ((X.A.X.cray θ).mono hsub) fun u hu => hb u (hsub hu) hu.2).norm
  have hpos : ∀ u, 0 < u → u ≤ δ → 0 < ‖ψ (Rb c θ u)‖ := fun u h2 h3 =>
    by
    have h4 : 0 < ‖Rb c θ u - y‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 (X.A.X.ray_ne X.A.C.mem θ u h2))
    linarith [(p3 _ (hb u h2 h3)).1]
  have hn : (Icc (δ / 2 ^ n) δ).Nonempty := ⟨δ, (div_le_self hδ0.le h2n.le), le_rfl⟩
  obtain ⟨s₁, hs₁, m1⟩ := isCompact_Icc.exists_isMinOn hn hhc
  obtain ⟨s₂, hs₂, m2⟩ := isCompact_Icc.exists_isMaxOn hn hhc
  obtain ⟨a, ha, b', hb', h2⟩ :=
    pow_law (P := fun u : ℝ => 0 < u) (ρ := id) (h := fun u => ‖ψ (Rb c θ u)‖) (D :=
      fun u => 2 ^ n * u) (q := 2 ^ n) (δ := δ) h2n hr hδ0 (hpos s₁ (hsub hs₁) hs₁.2)
      (hpos s₂ (hsub hs₂) hs₂.2) (fun u hu => hu)
      (fun u hu h3 => by
        have h3 : 2 ^ n * u < δ := h3
        refine ⟨mul_pos p0 hu, rfl, ?_⟩
        have h4 := p2 _ (hb u hu (by nlinarith))
        rw [X.A.X.step_iter _ _ _ hu, hθ, X.A.X.add _ _ (mul_pos p0 hu)] at h4
        rw [h4, norm_mul])
      (fun u hu h3 h4 => ⟨m1 ⟨h3, le_of_lt h4⟩, m2 ⟨h3, le_of_lt h4⟩⟩)
  refine ⟨δ, hδ0, a / 2, by positivity, 2 * b', by positivity, fun u hu hu' => ?_⟩
  obtain ⟨h4, h5⟩ := h2 u hu hu'
  obtain ⟨h6, h7⟩ := p3 _ (hb u hu hu'.le)
  simp only [id] at h4 h5
  constructor <;> linarith

end Ctx

/-- the constants of the next proof -/
lemma size_alg {A B C D E g S : ℝ} (hS : 0 ≤ S) (hg : 0 ≤ g) (h1 : A ≤ 2 * g * B)
    (h2 : B ≤ S * C) (h3 : g / 2 * C ≤ D * E) : A ≤ 4 * S * D * E :=
  by
  have i1 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * g by positivity)
  have i3 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * S by positivity)
  linarith

/-- **Sizes at `y'`**: they are kept by a weakly quasisymmetric map that is the identity in
Böttcher coordinates on the ray `t + ℓ/2^n`. -/
theorem size_cmp {ε₁ ε₂ : ℝ} {c₁ c₂ y₁ y₂ y₁' y₂' : ℂ} {K₁ K₂ N₁ N₂ : Set ℂ} {Φ₁ Φ₂ b₁ b₂ : ℂ → ℂ}
    (X₁ : Ctx c₁ n y₁ t t' y₁' K₁ Φ₁ b₁ ε₁ N₁) (X₂ : Ctx c₂ n y₂ t t' y₂' K₂ Φ₂ b₂ ε₂ N₂)
    (r₁ : 1 < ‖deriv (f c₁)^[n] y₁‖) (r₂ : 1 < ‖deriv (f c₂)^[n] y₂‖) (d₁ : deriv (f c₁)^[n]
        y₁' ≠ 0) (d₂ : deriv (f c₂)^[n] y₂' ≠ 0) {M : ℂ → ℂ} {S : ℝ} (hS : 0 < S)
        (hM : BersR.WQ M S) (hMc : Continuous M)
    (hMr : ∀ u, 0 < u → M (Rb c₁ (t + (t' - t) / 2 ^ n) u) = Rb c₂ (t + (t' - t) / 2 ^ n) u)
        (C : ℝ) :
    ∃ A > 0, ∃ δ > 0, ∃ V ∈ 𝓝 y₁', ∀ s ∈ St δ, ∀ s₂ ∈ St δ, ∀ m m₂ : ℤ, Φ₁ s ∈ V → Φ₂ s₂ =
        M (Φ₁ s) → ‖2 * s - 2 * π * I * m‖ ≤ C * (2 * s).re → ‖2 * s₂ - 2 * π * I * m₂‖ ≤ C * (2 *
        s₂).re → s₂.re ≤ A * s.re := by
  obtain ⟨k, hk⟩ := X₁.A.C.per
  obtain ⟨k', hk'⟩ := X₁.A.C.per'
  have hn := X₁.A.C.hn
  have p0 : (0 : ℝ) < 2 ^ n := by positivity
  have fix₁ : (f c₁)^[n] y₁ = y₁ := X₁.A.C.fix
  have fix₂ : (f c₂)^[n] y₂ = y₂ := X₂.A.C.fix
  obtain ⟨δ₁, hδ₁, hδ₁', a₁, ha₁, e₁, he₁, S1⟩ := X₁.cone_size fix₁ r₁ C
  obtain ⟨δ₂, hδ₂, hδ₂', a₂, ha₂, e₂, he₂, S2⟩ := X₂.cone_size fix₂ r₂ C
  obtain ⟨η₁, hη₁, p₁, hp₁, q₁, hq₁, R1⟩ := X₁.ray_size fix₁ r₁ hk' X₁.A.C.land'
  obtain ⟨η₂, hη₂, p₂, hp₂, q₂, hq₂, R2⟩ := X₂.ray_size fix₂ r₂ hk' X₂.A.C.land'
  set α₁ := Real.log ‖deriv (f c₁)^[n] y₁‖ / Real.log 2 with hα₁
  set α₂ := Real.log ‖deriv (f c₂)^[n] y₂‖ / Real.log 2 with hα₂
  have hl2 := Real.log_pos one_lt_two
  have hα₁0 : 0 < α₁ := div_pos (Real.log_pos r₁) hl2
  have hα₂0 : 0 < α₂ := div_pos (Real.log_pos r₂) hl2
  have hpw : ∀ {x l : ℝ}, 0 ≤ x → (x ^ n) ^ (l / Real.log (2 ^ n)) = x ^ (l / Real.log 2) :=
      fun {x l} hx => by
    rw [← Real.rpow_natCast x n, ← Real.rpow_mul hx, Real.log_pow]
    congr 1
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  -- near `y'`
  have L1 := near_lin (Pseudo.f_iter_diff c₁ n y₁').hasDerivAt d₁
  have L2 := near_lin (Pseudo.f_iter_diff c₂ n y₂').hasDerivAt d₂
  rw [X₁.A.map₃] at L1; rw [X₂.A.map₃] at L2
  set g₁ := ‖deriv (f c₁)^[n] y₁'‖ with hg₁
  set g₂ := ‖deriv (f c₂)^[n] y₂'‖ with hg₂
  have hg₁0 : 0 < g₁ := norm_pos_iff.2 d₁
  have hg₂0 : 0 < g₂ := norm_pos_iff.2 d₂
  have hMy : M y₁' = y₂' := tendsto_nhds_unique (((hMc.tendsto y₁').comp X₁.A.l₃).congr' (by
      filter_upwards [self_mem_nhdsWithin] with u hu using hMr u hu)) X₂.A.l₃
  obtain ⟨η₃, hη₃, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (X₁.A.l₃ L1)
  obtain ⟨η₄, hη₄, h4⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (X₂.A.l₃ L2)
  have hη₃ : 0 < η₃ := hη₃
  have hη₄ : 0 < η₄ := hη₄
  have hMV : ∀ᶠ z in 𝓝 y₁', M z ∈ {z | g₂ / 2 * ‖z - y₂'‖ ≤ ‖(f c₂)^[n] z - y₂‖ ∧ ‖(f c₂)^[n]
      z - y₂‖ ≤ 2 * g₂ * ‖z - y₂'‖} := (hMc.tendsto y₁').eventually (by rw [hMy]; exact L2)
  -- the constants
  set A₀ := (4 * e₁ / p₁) ^ (1 / α₁) with hA₀
  have hA₀0 : 0 < A₀ := by positivity
  have hA₀e : A₀ ^ α₁ = 4 * e₁ / p₁ := by rw [hA₀, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hα₁0.ne', Real.rpow_one]
  set Q := 4 * S * q₂ / a₂ with hQ
  have hQ0 : 0 < Q := by positivity
  have hQe : (Q ^ (1 / α₂)) ^ α₂ = Q := by rw [← Real.rpow_mul hQ0.le, one_div_mul_cancel
      hα₂0.ne', Real.rpow_one]
  set η := min (min η₁ η₂) (min η₃ η₄) with hη
  have hη0 : 0 < η := by positivity
  set d := min (min η 1 / A₀) (min δ₁ δ₂) / 2 with hd
  have hd0 : 0 < d := by positivity
  refine ⟨Q ^ (1 / α₂) * A₀, by positivity, d, hd0, _, L1.and hMV, fun s hs s₂ hs₂ m m₂ hV he hm
      hm₂ => ?_⟩
  obtain ⟨⟨V1, V2⟩, V3, V4⟩ := hV
  have p2 : ∀ s : ℂ, (2 * s).re = 2 * s.re := fun s => by simp
  have pm : ∀ (s : ℂ) (m : ℤ), (2 * s - 2 * π * I * m).re = 2 * s.re := fun s m => by simp
  have hd1 : 2 * d ≤ min η 1 / A₀ := by rw [hd]; linarith [min_le_left (min η 1 / A₀) (min δ₁ δ₂)]
  have hd2 : 2 * d ≤ min δ₁ δ₂ := by rw [hd]; linarith [min_le_right (min η 1 / A₀) (min δ₁ δ₂)]
  have hs2 : 2 * s.re < 2 * d := by linarith [hs.2]
  have hs2' : 2 * s₂.re < 2 * d := by linarith [hs₂.2]
  have hs0 := hs.1; have hs₂0 := hs₂.1
  have b1 : 2 * s.re < δ₁ := (hs2.trans_le hd2).trans_le (min_le_left _ _)
  have b2 : 2 * s₂.re < δ₂ := (hs2'.trans_le hd2).trans_le (min_le_right _ _)
  -- the points over the cones
  have c1 : Φ₁ (2 * s - 2 * π * I * m) = (f c₁)^[n] (Φ₁ s) := by
    rw [X₁.Z.dyn s ⟨hs0, by linarith⟩, ← X₁.per (s := 2 * s) ⟨by rw [p2]; linarith,
        by rw [p2]; linarith⟩ (-m)]; congr 1; push_cast; ring
  have c2 : Φ₂ (2 * s₂ - 2 * π * I * m₂) = (f c₂)^[n] (Φ₂ s₂) := by
    rw [X₂.Z.dyn s₂ ⟨hs₂0, by linarith⟩, ← X₂.per (s := 2 * s₂) ⟨by rw [p2]; linarith,
        by rw [p2]; linarith⟩ (-m₂)]; congr 1; push_cast; ring
  have D1 := (S1 (2 * s - 2 * π * I * m) ⟨⟨by rw [pm]; linarith, by rw [pm]; exact b1⟩,
      by rw [mem_ofPred_eq, pm, ← p2]; exact hm⟩).2
  have D2 := (S2 (2 * s₂ - 2 * π * I * m₂) ⟨⟨by rw [pm]; linarith, by rw [pm]; exact b2⟩,
      by rw [mem_ofPred_eq, pm, ← p2]; exact hm₂⟩).1
  rw [pm, c1] at D1; rw [pm, c2, he] at D2
  -- the point of the ray
  set x := A₀ * (2 * s.re) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x < min η 1 := by
    have := hs2.trans_le hd1
    rw [lt_div_iff₀ hA₀0] at this; rw [hx]; linarith
  have hxn : x ^ n ≤ x := pow_le_of_le_one hx0.le (hx1.le.trans (min_le_right _ _)) hn.ne'
  have hxη : x ^ n < η := hxn.trans_lt (hx1.trans_le (min_le_left _ _))
  set u := x ^ n / 2 ^ n with hu
  have hu0 : 0 < u := by positivity
  have hun : 2 ^ n * u = x ^ n := by rw [hu, mul_div_cancel₀ _ p0.ne']
  have huη : u < η := (div_le_self (by positivity) (one_le_pow₀ one_le_two)).trans_lt hxη
  have gη₁ : x ^ n < η₁ := hxη.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have gη₂ : x ^ n < η₂ := hxη.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have gη₃ : u < η₃ := huη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have gη₄ : u < η₄ := huη.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hang : 2 ^ n * (t + (t' - t) / 2 ^ n) = t' + k :=
    by rw [mul_add, hk, mul_div_cancel₀ _ p0.ne']; ring
  have w1 : (f c₁)^[n] (Rb c₁ (t + (t' - t) / 2 ^ n) u) = Rb c₁ t' (x ^ n) := by rw
      [X₁.A.X.step_iter _ _ _ hu0, hang, hun, X₁.A.X.add _ _ (by positivity)]
  have w2 : (f c₂)^[n] (Rb c₂ (t + (t' - t) / 2 ^ n) u) = Rb c₂ t' (x ^ n) := by rw
      [X₂.A.X.step_iter _ _ _ hu0, hang, hun, X₂.A.X.add _ _ (by positivity)]
  have E1 := (h3 ⟨hu0, gη₃⟩).2
  have E2 := (h4 ⟨hu0, gη₄⟩).1
  rw [w1] at E1; rw [w2] at E2
  have F1 := (R1 (x ^ n) (by positivity) gη₁).1
  have F2 := (R2 (x ^ n) (by positivity) gη₂).2
  rw [hpw hx0.le] at F1 F2
  rw [← hα₁] at F1; rw [← hα₂] at F2
  have hxα : x ^ α₁ = 4 * e₁ / p₁ * (2 * s.re) ^ α₁ := by rw [hx, Real.mul_rpow hA₀0.le (by
      positivity), hA₀e]
  -- comparison before `M`
  have G1 : ‖Φ₁ s - y₁'‖ ≤ 2 * ‖Rb c₁ (t + (t' - t) / 2 ^ n) u - y₁'‖ := by
    have i1 : p₁ * x ^ α₁ = 4 * (e₁ * (2 * s.re) ^ α₁) := by rw [hxα]; field_simp
    have i2 : g₁ * ‖Φ₁ s - y₁'‖ ≤ g₁ * (2 * ‖Rb c₁ (t + (t' - t) / 2 ^ n) u - y₁'‖) := by linarith
    exact le_of_mul_le_mul_left i2 hg₁0
  have G2 := hM _ _ _ (X₁.A.X.ray_ne (X₁.A.land_K X₁.A.l₃) (t + (t' - t) / 2 ^ n) u hu0) G1
  rw [hMy, hMr u hu0] at G2
  have G3 : a₂ * (2 * s₂.re) ^ α₂ ≤ 4 * S * q₂ * x ^ α₂ := by
    exact size_alg hS.le hg₂0.le (D2.trans V4) G2 (E2.trans F2)
  have G4 : (2 * s₂.re) ^ α₂ ≤ (Q ^ (1 / α₂) * x) ^ α₂ := by
    rw [Real.mul_rpow (by positivity) hx0.le, hQe, hQ, div_mul_eq_mul_div, le_div_iff₀ ha₂];
        linarith
  have G5 := (Real.rpow_le_rpow_iff (by positivity) (by positivity) hα₂0).1 G4
  rw [hx] at G5
  linarith

end MLC.Pb
