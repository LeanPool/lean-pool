/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnFB

/-!
# An invariant arc outside the filled Julia set determines a ray

`δ` is an arc outside `K(f_c)`, defined for `s ≤ s₀`, with `f_c^q (δ s) = δ (s + τ)`.
* `arc_ray`: there is an angle `θ` with `2^q θ ≡ θ` such that `δ` stays in a sector of the ray
  `θ`: `δ s = psi Φ θ (w s)` with `|Im (w s)| ≤ α < π/2`, and `w` moves by `q log 2` in one
  period.
* `arc_land`: if `δ` lands at `x`, so does the ray `θ`.
* `arc_turn`: then `δ` and the ray `θ` have the same change of `log (z - x)` in one period.
No order of components and no Jordan curve is used: the lift of `δ` to the right half-plane
satisfies `ζ (s + τ) = 2^q ζ s + 2πi k`.
-/

public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.TnF
open MLC.RayL MLC.ArcOrder MLC.FinOrb MLC.StarRot MLC.CoverFacts MLC.HypJ

variable {c x μ : ℂ} {Φ : ℂ → ℂ}

lemma boe_pow (hΦ : Boettcher c Φ) (q : ℕ) {w : ℂ} (hw : 1 < ‖w‖) :
    (f c)^[q] (Φ w) = Φ (w ^ 2 ^ q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Function.iterate_succ_apply', ih,
      hΦ.step _ (by rw [norm_pow]; exact one_lt_pow₀ hw (by positivity)), ← pow_mul,
      pow_succ]

/-- the inverse of the Böttcher map -/
lemma boe_inv (hΦ : Boettcher c Φ) :
    ∃ B : ℂ → ℂ,
      ContinuousOn B {z | 0 < Gr c z} ∧ ∀ z, 0 < Gr c z → 1 < ‖B z‖ ∧ Φ (B z) = z :=
  by
  have hs :
    ∀ z,
      0 < Gr c z →
        1 < ‖Function.invFunOn Φ {w | 1 < ‖w‖} z‖ ∧
          Φ (Function.invFunOn Φ {w | 1 < ‖w‖} z) = z :=
    fun z hz => by
    obtain ⟨w, h1, h2⟩ := HypJ.boettcher_onto hΦ hz
    have h3 : z ∈ Φ '' {w | 1 < ‖w‖} := ⟨w, h1, h2⟩
    exact ⟨Function.invFunOn_mem h3, Function.invFunOn_eq h3⟩
  exact
    ⟨_,
      ((Two.inv_holo HypJ.isOpen_out hΦ.diff hΦ.inj).2.continuousOn).mono fun z hz =>
        ⟨_, (hs z hz).1, (hs z hz).2⟩,
      hs⟩

/-- **An invariant arc outside `K` stays in a sector of a periodic ray.** -/
theorem arc_ray (hΦ : Boettcher c Φ) {q : ℕ} (hq : 0 < q) {τ s₀ : ℝ} (hτ : 0 < τ) {δ : ℝ → ℂ}
    (hδ : ContinuousOn δ (Iic s₀)) (hG : ∀ s ≤ s₀, 0 < Gr c (δ s))
    (hdyn : ∀ s, s + τ ≤ s₀ → (f c)^[q] (δ s) = δ (s + τ)) : ∃ (θ : ℝ) (w : ℝ → ℂ) (α : ℝ),
        (∃ k : ℤ, 2 ^ q * θ = θ + k) ∧ 0 < α ∧ α < π / 2 ∧ Continuous w ∧
      (∀ s ≤ s₀, |(w s).im| ≤ α ∧ psi Φ θ (w s) = δ s) ∧ ∀ s, s + τ ≤ s₀ → w (s + τ) =
          w s + ((q * Real.log 2 : ℝ) : ℂ) := by
  obtain ⟨B, hB, hBs⟩ := boe_inv hΦ
  -- the lift to the right half-plane
  have hm : Continuous fun s : ℝ => B (δ (min s s₀)) :=
    (hB.comp hδ fun s hs => hG s hs).comp_continuous (f := fun s : ℝ => min s s₀) (by fun_prop)
        fun s => mem_Iic.2 (min_le_right _ _)
  have hn1 : ∀ s : ℝ, 1 < ‖B (δ (min s s₀))‖ := fun s => (hBs _ (hG _ (min_le_right _ _))).1
  obtain ⟨ζ, hζ, hζe⟩ := exists_log1 hm fun s => norm_pos_iff.1 (one_pos.trans (hn1 s))
  have hre : ∀ s, 0 < (ζ s).re := fun s => by have := hn1 s; rwa [← hζe, norm_exp,
      Real.one_lt_exp_iff] at this
  have hΦζ : ∀ s ≤ s₀, Φ (exp (ζ s)) = δ s := fun s hs => by rw [hζe, min_eq_left hs]; exact (hBs
      _ (hG s hs)).2
  have hstep : ∀ s ∈ Iic (s₀ - τ), exp (ζ (s + τ)) = exp (2 ^ q * ζ s) := fun s hs => by
    have h1 : s + τ ≤ s₀ := by have := mem_Iic.1 hs; linarith
    have h2 : 1 < ‖exp (ζ s)‖ := by rw [norm_exp]; exact Real.one_lt_exp_iff.2 (hre s)
    have h3 := hdyn s h1
    rw [← hΦζ s (by linarith), ← hΦζ _ h1, boe_pow hΦ q h2] at h3
    have h4 := hΦ.inj (by change 1 < ‖exp (ζ s) ^ 2 ^ q‖; rw [norm_pow]; exact one_lt_pow₀ h2 (by
      positivity)) (by change 1 < ‖exp (ζ (s + τ))‖; rw [norm_exp]; exact Real.one_lt_exp_iff.2 (hre
      _)) h3
    rw [← h4, ← exp_natCast_mul]; push_cast; rfl
  obtain ⟨k, hk⟩ := log_unique isPreconnected_Iic ⟨s₀ - τ, self_mem_Iic⟩ (L := fun s => ζ (s + τ))
      (M := fun s => 2 ^ q * ζ s) (by fun_prop) (by fun_prop) hstep
  have hQ : (1 : ℝ) < 2 ^ q := one_lt_pow₀ one_lt_two hq.ne'
  set θ : ℝ := -k / (2 ^ q - 1) with hθ
  have hθ1 : 2 ^ q * θ = θ + ((-k : ℤ) : ℝ) :=
    by rw [hθ]; push_cast; field_simp [(sub_pos.2 hQ).ne']; ring
  let u : ℝ → ℂ := fun s => ζ s - 2 * π * I * θ
  have hure : ∀ s, 0 < (u s).re := fun s => by
    have : (u s).re = (ζ s).re := by simp [u]
    rw [this]; exact hre s
  have hus : ∀ s, u s ∈ slitPlane := fun s => .inl (hure s)
  have hud : ∀ s, s + τ ≤ s₀ → u (s + τ) = ((2 ^ q : ℝ) : ℂ) * u s := fun s hs => by
    have h1 := hk s (by change s ≤ s₀ - τ; linarith)
    have h2 : (2 : ℂ) ^ q * θ = θ - k := by
      have hcast := congrArg (fun a : ℝ => (a : ℂ)) hθ1
      push_cast at hcast
      linear_combination hcast
    simp only [u] at h1 ⊢
    rw [h1]; push_cast; linear_combination (2 * π * I) * h2
  let w : ℝ → ℂ := fun s => log (u s)
  have hw : Continuous w := (by fun_prop : Continuous u).clog hus
  have hwi : ∀ s, |(w s).im| < π / 2 := fun s => by
    simp only [w, log_im]
    exact abs_arg_lt_pi_div_two_iff.2 (.inl (hure s))
  have hwd : ∀ s, s + τ ≤ s₀ → w (s + τ) = w s + ((q * Real.log 2 : ℝ) : ℂ) := fun s hs => by
    have h0 : u s ≠ 0 := slitPlane_ne_zero (hus s)
    simp only [w]
    rw [hud s hs, log_ofReal_mul (by positivity) h0, Real.log_pow, add_comm]
  obtain ⟨s₁, -, hs₁⟩ := (isCompact_Icc (a := s₀ - τ) (b := s₀)).exists_isMaxOn ⟨s₀,
      by constructor <;> linarith⟩ (f := fun s => |(w s).im|) (by fun_prop)
  have hbd : ∀ n : ℕ, ∀ s, s₀ - τ - n * τ ≤ s → s ≤ s₀ → |(w s).im| ≤ |(w s₁).im| := fun n => by
    induction n with
    | zero => intro s h1 h2; exact hs₁ ⟨by simpa using h1, h2⟩
    | succ n ih =>
      intro s h1 h2
      rcases le_or_gt (s₀ - τ) s with h | h
      · exact hs₁ ⟨h, h2⟩
      · have h3 := ih (s + τ) (by push_cast at h1; linarith) (by linarith)
        rwa [hwd s (by linarith), add_im, ofReal_im, add_zero] at h3
  refine ⟨θ, w, max |(w s₁).im| 1, ⟨-k, hθ1⟩, by positivity, max_lt (hwi _)
      (by have := Real.pi_gt_three; linarith), hw, fun s hs => ⟨?_, ?_⟩, hwd⟩
  · obtain ⟨n, hn⟩ := exists_nat_ge ((s₀ - τ - s) / τ)
    rw [div_le_iff₀ hτ] at hn
    exact (hbd n s (by linarith) hs).trans (le_max_left _ _)
  · rw [psi, show exp (w s) = u s from exp_log (slitPlane_ne_zero (hus s)), ← hΦζ s hs]; simp only
      [u]; rw [sub_add_cancel]

/-- the lift goes to the left end of the strip -/
lemma arc_re {q : ℕ} (hq : 0 < q) {τ s₀ : ℝ} (hτ : 0 < τ) {w : ℝ → ℂ} (hw : Continuous w)
    (hwd : ∀ s, s + τ ≤ s₀ → w (s + τ) = w s + ((q * Real.log 2 : ℝ) : ℂ)) :
    Tendsto (fun s => (w s).re) atBot atBot :=
  by
  have hl : 0 < q * Real.log 2 := mul_pos (by exact_mod_cast hq) (Real.log_pos one_lt_two)
  obtain ⟨s₁, -, hs₁⟩ :=
    (isCompact_Icc (a := s₀ - τ) (b := s₀)).exists_isMaxOn ⟨s₀, by constructor <;> linarith⟩
      (f := fun s => (w s).re) (by fun_prop)
  have hbd : ∀ n : ℕ, ∀ s ≤ s₀ - n * τ, (w s).re ≤ (w s₁).re - n * (q * Real.log 2) :=
    fun n =>
    by
    have key :
      ∀ m n : ℕ,
        ∀ s,
          s₀ - τ - m * τ ≤ s →
            s ≤ s₀ - n * τ → (w s).re ≤ (w s₁).re - n * (q * Real.log 2) :=
      fun m => by
      induction m with
      | zero =>
        intro n s h1 h2
        rcases n with _ | n
        · simpa using
            hs₁ (show s ∈ Icc (s₀ - τ) s₀ from ⟨by simpa using h1, by simpa using h2⟩)
        · push_cast at h1 h2 ⊢
          have hn0 : (n : ℝ) * τ ≤ 0 := by linarith
          have hn : (n : ℝ) = 0 :=
            le_antisymm (nonpos_of_mul_nonpos_left hn0 hτ) (Nat.cast_nonneg n)
          rw [hn] at h2 ⊢
          have h3 := hs₁ (show s + τ ∈ Icc (s₀ - τ) s₀ from ⟨by linarith, by linarith⟩)
          have h4 : (w (s + τ)).re ≤ (w s₁).re := h3
          rw [hwd s (by linarith), add_re, ofReal_re] at h4; linarith
      | succ m ih =>
        intro n s h1 h2
        rcases n with _ | n
        · rcases le_or_gt (s₀ - τ) s with h | h
          · simpa using hs₁ (show s ∈ Icc (s₀ - τ) s₀ from ⟨h, by simpa using h2⟩)
          · have h3 := ih 0 (s + τ) (by push_cast at h1; linarith) (by push_cast; linarith)
            rw [hwd s (by linarith), add_re, ofReal_re] at h3; push_cast at h3 ⊢; linarith
        · push_cast at h1 h2 ⊢
          have hn0 : 0 ≤ (n : ℝ) * τ := by positivity
          have h3 := ih n (s + τ) (by linarith) (by linarith)
          rw [hwd s (by linarith), add_re, ofReal_re] at h3; linarith
    intro s hs
    obtain ⟨m, hm⟩ := exists_nat_ge ((s₀ - τ - s) / τ)
    rw [div_le_iff₀ hτ] at hm
    exact key m n s (by linarith) hs
  refine tendsto_atBot.2 fun b => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge (((w s₁).re - b) / (q * Real.log 2))
  rw [div_le_iff₀ hl] at hn
  filter_upwards [eventually_le_atBot (s₀ - n * τ)] with s hs
  linarith [hbd n s hs]

/-- **If the arc lands at `x`, the ray lands at `x`.** -/
theorem arc_land (hΦ : Boettcher c Φ) {q : ℕ} (hq : 0 < q) {θ α s₀ : ℝ}
    (hθ : ∃ k : ℤ, 2 ^ q * θ = θ + k) (hα : α < π / 2) {w δ : ℝ → ℂ}
    (hwα : ∀ s ≤ s₀, |(w s).im| ≤ α ∧ psi Φ θ (w s) = δ s)
    (hre : Tendsto (fun s => (w s).re) atBot atBot) (hδ : Tendsto δ atBot (𝓝 x)) :
    Ld (Crossing.rayG Φ) θ x :=
  by
  obtain ⟨z, -, hz⟩ := ray_lands hΦ hq hθ
  have h1 : Tendsto δ atBot (𝓝 z) :=
    Metric.tendsto_nhds.2 fun ε hε =>
      by
      obtain ⟨S, -, hS⟩ := ld_sector hΦ hz hα hε
      filter_upwards [eventually_le_atBot s₀, hre.eventually_le_atBot S] with s h2 h3
      rw [← (hwα s h2).2, dist_eq_norm]; exact hS _ (hwα s h2).1 h3
  rwa [tendsto_nhds_unique hδ h1]

/--
a periodic ray has a turn: `log (z - x)` changes by nearly a logarithm of the multiplier in one
period
-/
lemma ray_turn (hΦ : Boettcher c Φ) {P : ℕ} (hx : (f c)^[P] x = x)
    (hd : HasDerivAt (f c)^[P] μ x) (hμ : μ ≠ 0) {θ : ℝ} (hθ : ∃ m : ℤ, 2 ^ P * θ = θ + m)
    (hl : Ld (Crossing.rayG Φ) θ x) :
    ∃ (A : ℝ → ℂ) (Λ : ℂ),
      Continuous A ∧
        (∀ s : ℝ, exp (A s) = psi Φ θ s - x) ∧
          exp Λ = μ ∧ Tendsto (fun s => A (s + P * Real.log 2) - A s) atBot (𝓝 Λ) :=
  by
  have hxK := ld_mem hΦ hl
  have hne : ∀ s : ℝ, psi Φ θ s - x ≠ 0 := fun s h =>
    by
    have h1 := psi_Gr hΦ θ (real_str s)
    rw [sub_eq_zero.1 h, hxK] at h1
    exact (re_exp_pos (real_str s)).ne h1
  obtain ⟨A, hA, hAe⟩ :=
    exists_log1 (H := fun s : ℝ => psi Φ θ s - x) ((psi_cont hΦ θ).sub continuous_const) hne
  have h2 : Tendsto (fun s : ℝ => exp (A (s + P * Real.log 2) - A s)) atBot (𝓝 μ) :=
    by
    have h3 : Tendsto (fun z => (z - x)⁻¹ • ((f c)^[P] z - (f c)^[P] x)) (𝓝[≠] x) (𝓝 μ) :=
      by simpa [slope_fun_def] using hasDerivAt_iff_tendsto_slope.1 hd
    have h4 : Tendsto (fun s : ℝ => psi Φ θ s) atBot (𝓝[≠] x) :=
      tendsto_nhdsWithin_iff.2
        ⟨ld_iff.1 hl, Eventually.of_forall fun s => sub_ne_zero.1 (hne s)⟩
    refine (h3.comp h4).congr fun s => ?_
    rw [Function.comp_apply, psi_per hΦ hθ, hx, exp_sub, hAe, hAe, smul_eq_mul,
      inv_mul_eq_div]
  obtain ⟨Λ, h3, h4⟩ :=
    log_tendsto (M := fun s => A (-s + P * Real.log 2) - A (-s)) (by fun_prop) hμ
      (h2.comp tendsto_neg_atTop_atBot)
  exact
    ⟨A, Λ, hA, hAe, h3, by simpa [Function.comp_def] using h4.comp tendsto_neg_atBot_atTop⟩

/-- **The arc and the ray turn in the same way.** -/
theorem arc_turn (hΦ : Boettcher c Φ) {q : ℕ} (hx : (f c)^[q] x = x)
    (hd : HasDerivAt (f c)^[q] μ x) (hμ : μ ≠ 0) {θ α s₀ τ : ℝ}
    (hθ : ∃ k : ℤ, 2 ^ q * θ = θ + k) (hl : Ld (Crossing.rayG Φ) θ x) (hα0 : 0 < α)
    (hα : α < π / 2) {w δ : ℝ → ℂ} (hw : Continuous w)
    (hwα : ∀ s ≤ s₀, |(w s).im| ≤ α ∧ psi Φ θ (w s) = δ s)
    (hwd : ∀ s, s + τ ≤ s₀ → w (s + τ) = w s + ((q * Real.log 2 : ℝ) : ℂ))
    (hre : Tendsto (fun s => (w s).re) atBot atBot) {A : ℝ → ℂ} (hA : Continuous A)
    (hAe : ∀ s : ℝ, exp (A s) = psi Φ θ s - x) {Λ : ℂ}
    (hΛ : Tendsto (fun s => A (s + q * Real.log 2) - A s) atBot (𝓝 Λ)) {D : ℝ → ℂ}
    (hD : ContinuousOn D (Iic s₀)) (hDe : ∀ s ≤ s₀, exp (D s) = δ s - x) :
    Tendsto (fun s => D (s + τ) - D s) atBot (𝓝 Λ) :=
  by
  obtain ⟨G, hG, hGe, -⟩ := exists_logpsi hΦ θ (ld_mem hΦ hl)
  have hSt : ∀ s ≤ s₀, w s ∈ Str := fun s hs => lt_of_le_of_lt (hwα s hs).1 hα
  obtain ⟨n, hn⟩ :=
    log_unique (S := Iic s₀) isPreconnected_Iic ⟨s₀, self_mem_Iic⟩ (L := fun s => G (w s))
      (M := D) (hG.continuousOn.comp hw.continuousOn hSt) hD fun s hs => by
      rw [hGe _ (hSt s hs), hDe s hs, (hwα s hs).2]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨t, ht⟩ := sector_step hΦ hx hd hμ hθ hl hA hAe hΛ hG hGe hα0 hα (half_pos hε)
  filter_upwards [eventually_le_atBot s₀, eventually_le_atBot (s₀ - τ),
    hre.eventually_le_atBot t] with s h1 h2 h3
  have h4 : s + τ ≤ s₀ := by linarith
  have h5 := hn s h1; have h6 := hn _ h4
  have h7 := ht (w s) (hwα s h1).1 h3
  rw [← hwd s h4, h5, h6, add_sub_add_right_eq_sub] at h7
  rw [dist_eq_norm]; linarith

end MLC.TnF
