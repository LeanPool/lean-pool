/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnFA
public import LeanPool.MandelbrotLocalConnectivity.RayLE
public import LeanPool.MandelbrotLocalConnectivity.Tun

/-!
# The Pommerenke-Levin-Yoccoz inequality

* `spiral`: periodic rays land at the repelling fixed point `x` of `f_c^P`; the logarithmic lift
  of the ray `i` moves by `Λ i` in one period. Then `∑ ‖Λ i‖² ≤ 2 P log 2 log |μ|`, by the
  length-area inequality `RayL.strips`.
* `yoc`: **Yoccoz's inequality**. `N` rays land at a repelling fixed point of `f_c^l` with
  multiplier `μ`; `f_c^l` moves them by `ν` places. Then there is a logarithm `L` of `μ` with `‖L
  - 2πi ν/N‖² ≤ (2 l log 2 / N) Re L`. For `m` cycles of rays with
  rotation number `a/q`: `N = m q`, `ν = m a`, so `L` is in the disk of radius `l log 2 / (m q)`
  tangent to the imaginary axis at `2πi a/q`.
* `yocIneq`: the target `Tun.YocIneq`.
-/

public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.TnF
open MLC.RayL MLC.ArcOrder MLC.FinOrb MLC.StarRot MLC.CoverFacts MLC.HypJ

variable {c x μ : ℂ} {Φ : ℂ → ℂ}

lemma round_gap (y : ℝ) : ∃ δ > 0, ∀ m : ℤ, y - m ≠ 0 → δ ≤ |y - m| := by
  by_cases h : y = round y
  · refine ⟨1, one_pos, fun m hm => ?_⟩
    rw [h] at hm ⊢
    have h1 : (round y - m : ℤ) ≠ 0 := fun e => hm (by exact_mod_cast e)
    exact_mod_cast Int.one_le_abs h1
  · exact ⟨|y - round y|, abs_pos.2 (sub_ne_zero.2 h), fun m _ => round_le y m⟩

lemma lin_lim {a b d : ℝ} (h : ∀ m : ℕ, 0 < m → a * m ≤ b + d * m) : a ≤ d := by
  by_contra! hlt
  obtain ⟨m, hm⟩ := exists_nat_gt (b / (a - d))
  rw [div_lt_iff₀ (sub_pos.2 hlt)] at hm
  have h1 := h (m + 1) (Nat.succ_pos m)
  push_cast at h1
  nlinarith

/-- in one period the logarithm of `psi - x` changes by nearly `Λ`, in a sector -/
lemma sector_step (hΦ : Boettcher c Φ) {P : ℕ} (hx : (f c)^[P] x = x) (hd : HasDerivAt (f c)^[P]
    μ x) (hμ : μ ≠ 0) {θ : ℝ} (hθ : ∃ m : ℤ, 2 ^ P * θ = θ + m) (hl : Ld (Crossing.rayG Φ) θ x)
    {A : ℝ → ℂ} (hA : Continuous A)
    (hAe : ∀ s : ℝ, exp (A s) = psi Φ θ s - x) {Λ : ℂ} (hΛ : Tendsto (fun s => A (s + P * Real.log
        2) - A s) atBot (𝓝 Λ)) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G Str) (hGe : ∀ w ∈ Str,
        exp (G w) = psi Φ θ w - x)
    {α ε : ℝ} (hα0 : 0 < α) (hα : α < π / 2) (hε : 0 < ε) : ∃ t : ℝ, ∀ w : ℂ, |w.im| ≤ α → w.re ≤
        t → ‖G (w + ((P * Real.log 2 : ℝ) : ℂ)) - G w - Λ‖ ≤ ε := by
  set τ : ℝ := P * Real.log 2 with hτ
  have hxK := ld_mem hΦ hl
  have hSt : ∀ w : ℂ, |w.im| ≤ α → w ∈ Str := fun w hw => lt_of_le_of_lt hw hα
  have him : ∀ w : ℂ, (w + (τ : ℂ)).im = w.im := fun w => by simp
  have hSt' : ∀ w : ℂ, |w.im| ≤ α → w + (τ : ℂ) ∈ Str := fun w hw => hSt _ (by rw [him]; exact hw)
  have hne : ∀ w ∈ Str, psi Φ θ w - x ≠ 0 := fun w hw => by rw [← hGe w hw]; exact exp_ne_zero _
  -- the quotient
  let q : ℂ → ℂ := fun w => (psi Φ θ (w + τ) - x) / (psi Φ θ w - x) / μ
  have hq1 : ∀ η > 0, ∃ t : ℝ, ∀ w : ℂ, |w.im| ≤ α → w.re ≤ t → ‖q w - 1‖ < η := fun η hη => by
    have h1 : Tendsto (fun z => (z - x)⁻¹ • ((f c)^[P] z - (f c)^[P] x)) (𝓝[≠] x) (𝓝 μ) :=
        by simpa [slope_fun_def] using hasDerivAt_iff_tendsto_slope.1 hd
    have h2 := h1.div_const μ
    rw [div_self hμ] at h2
    obtain ⟨ρ, hρ, h3⟩ := Metric.mem_nhdsWithin_iff.1 (h2 (ball_mem_nhds 1 hη))
    obtain ⟨t, -, ht⟩ := ld_sector hΦ hl hα hρ
    refine ⟨t, fun w hw hwt => ?_⟩
    have h4 := h3 ⟨mem_ball_iff_norm.2 (ht w hw hwt), sub_ne_zero.1 (hne w (hSt w hw))⟩
    rw [mem_preimage, mem_ball_iff_norm, hx, psi_step hΦ P θ (hSt w hw)] at h4
    obtain ⟨m, hm⟩ := hθ
    rw [hm, psi_add, smul_eq_mul, inv_mul_eq_div] at h4
    exact h4
  -- small logarithm
  obtain ⟨η, hη, h5⟩ := Metric.mem_nhds_iff.1 (inter_mem (isOpen_slitPlane.mem_nhds
      one_mem_slitPlane) ((continuousAt_clog one_mem_slitPlane).preimage_mem_nhds
      (by rw [log_one]; exact ball_mem_nhds 0 hε)))
  obtain ⟨t, ht⟩ := hq1 η hη
  have hq2 : ∀ w : ℂ, |w.im| ≤ α → w.re ≤ t → q w ∈ slitPlane ∧ ‖log (q w)‖ < ε :=
      fun w hw hwt => by
    have h6 := h5 (mem_ball_iff_norm.2 (ht w hw hwt)); exact ⟨h6.1, mem_ball_zero_iff.1 h6.2⟩
  let V : Set ℂ := {w | |w.im| ≤ α} ∩ {w | w.re ≤ t}
  have hVp : IsPreconnected V := (str_convex.inter ((convex_Iic t).linear_preimage
      reLm)).isPreconnected
  have hVs : ∀ w ∈ V, w ∈ Str := fun w hw => hSt w hw.1
  have hc1 : ContinuousOn (fun w => G (w + (τ : ℂ))) V := hG.continuousOn.comp (by fun_prop)
      fun w hw => hSt' w hw.1
  have hGc : ContinuousOn (fun w => G (w + (τ : ℂ)) - G w) V := hc1.sub (hG.continuousOn.mono hVs)
  have hpc : ContinuousOn (fun w => psi Φ θ (w + (τ : ℂ))) V := (psi_diff hΦ θ).continuousOn.comp
      (by fun_prop) fun w hw => hSt' w hw.1
  have hqc : ContinuousOn q V := ((hpc.sub continuousOn_const).div (((psi_diff hΦ
      θ).continuousOn.mono hVs).sub continuousOn_const) fun w hw => hne w (hVs w hw)).div_const μ
  have he : ∀ w ∈ V, exp (G (w + (τ : ℂ)) - G w) = μ * q w := fun w hw => by
    rw [exp_sub, hGe _ (hSt' w hw.1), hGe _ (hVs w hw)]; simp only [q]; field_simp
  have hcst : ∀ w ∈ V, ∀ w' ∈ V, _ := fun w hw w' hw' => Lin.lift_sub_log hVp hGc hqc (fun w hw =>
      (hq2 w hw.1 hw.2).1) he hw hw'
  have hrV : ∀ s : ℝ, s ≤ t → (s : ℂ) ∈ V := fun s hs => ⟨by
    change |(s : ℂ).im| ≤ α; rw [ofReal_im, abs_zero]; exact
    hα0.le, by change (s : ℂ).re ≤ t; rwa [ofReal_re]⟩
  -- the constant is `Λ`
  obtain ⟨n, hn⟩ := log_unique isPreconnected_univ univ_nonempty (L := fun s : ℝ => G s) (M := A)
      (hG.continuousOn.comp_continuous continuous_ofReal real_str).continuousOn hA.continuousOn
      fun s _ => by rw [hGe _ (real_str s), hAe]
  have hΛ' : Tendsto (fun s : ℝ => G ((s : ℂ) + τ) - G s) atBot (𝓝 Λ) := hΛ.congr fun s => by
    have h7 := hn (s + τ) (mem_univ _); have h8 := hn s (mem_univ _)
    push_cast at h7 h8 ⊢
    rw [show ((s : ℂ) + τ) = (s : ℂ) + (P : ℂ) * (Real.log 2 : ℝ) by rw [hτ]; push_cast; ring]
    rw [show (τ : ℂ) = (P : ℂ) * (Real.log 2 : ℝ) by rw [hτ]; push_cast; ring] at h7
    rw [h7, h8]; ring
  have hlq : Tendsto (fun s : ℝ => log (q s)) atBot (𝓝 0) := by
    have : Tendsto (fun s : ℝ => q s) atBot (𝓝 1) := Metric.tendsto_nhds.2 fun η hη => by
      obtain ⟨t', ht'⟩ := hq1 η hη
      filter_upwards [eventually_le_atBot t'] with s hs
      rw [dist_eq_norm]; exact ht' s (by rw [ofReal_im, abs_zero]; exact hα0.le) (by rwa
          [ofReal_re])
    have := this.clog one_mem_slitPlane
    rwa [log_one] at this
  refine ⟨t, fun w hw hwt => ?_⟩
  have h9 := hΛ'.sub hlq
  rw [sub_zero] at h9
  have h10 : (G (w + (τ : ℂ)) - G w) - log (q w) = Λ := by
    refine tendsto_nhds_unique tendsto_const_nhds (h9.congr' ?_)
    filter_upwards [eventually_le_atBot t] with s hs using hcst s (hrV s hs) w ⟨hw, hwt⟩
  rw [show G (w + (τ : ℂ)) - G w - Λ = log (q w) by rw [← h10]; ring]
  exact (hq2 w hw hwt).2.le

/-- the bound for strips of half-width `α < π/2`, with an error `ε` -/
lemma spiral_aux (hΦ : Boettcher c Φ) {P : ℕ} (hP : 0 < P) (hx : (f c)^[P] x = x)
    (hd : HasDerivAt (f c)^[P] μ x) (hμ : 1 < ‖μ‖) {ι : Type*} [Fintype ι] {θ : ι → ℝ} (hθ : ∀ i,
    ∃ m : ℤ, 2 ^ P * θ i = θ i + m) (hl : ∀ i, Ld (Crossing.rayG Φ) (θ i) x)
    (hne : ∀ i j, (∃ m : ℤ, θ i = θ j + m) → i = j) {A : ι → ℝ → ℂ} (hA : ∀ i, Continuous (A i))
        (hAe : ∀ i, ∀ s : ℝ, exp (A i s) = psi Φ (θ i) s - x) {Λ : ι → ℂ}
    (hΛ : ∀ i, Tendsto (fun s => A i (s + P * Real.log 2) - A i s) atBot (𝓝 (Λ i))) (hΛe : ∀ i,
        (Λ i).re = Real.log ‖μ‖) {α ε : ℝ} (hα0 : 0 < α) (hα : α < π / 2) (hε : 0 < ε)
        (hεμ : ε < Real.log ‖μ‖) :
    (∑ i, 2 * α * ((‖Λ i‖ - ε) ^ 2 / (P * Real.log 2))) ≤ 2 * π * (Real.log ‖μ‖ + ε) := by
  classical
  set τ : ℝ := P * Real.log 2 with hτ
  have hτ0 : 0 < τ := mul_pos (by exact_mod_cast hP) (Real.log_pos one_lt_two)
  have hμ0 : μ ≠ 0 := norm_pos_iff.1 (by linarith)
  have hΛn : ∀ i, 0 ≤ ‖Λ i‖ - ε := fun i => by
    have hnorm := (le_abs_self _).trans (abs_re_le_norm (Λ i))
    rw [hΛe] at hnorm
    linarith
  choose G hG hGe _ using fun i => exists_logpsi hΦ (θ i) (ld_mem hΦ (hl i))
  choose t₁ ht₁ using fun i => sector_step hΦ hx hd hμ0 (hθ i) (hl i) (hA i) (hAe i) (hΛ i) (hG i)
      (hGe i) hα0 hα hε
  -- the gap between the angles
  obtain ⟨δ, hδ, hgap⟩ : ∃ δ > 0, ∀ i j, ∀ m : ℤ, θ i - θ j - m ≠ 0 → δ ≤ |θ i - θ j - m| := by
    choose δ hδ hδ' using fun p : ι × ι => round_gap (θ p.1 - θ p.2)
    have : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ p : ι × ι, d ≤ δ p := eventually_all.2 fun p =>
        nhdsWithin_le_nhds ((gt_mem_nhds (hδ p)).mono fun _ h => h.le)
    obtain ⟨d, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨d, h2, fun i j m h => (h1 (i, j)).trans (hδ' (i, j) m h)⟩
  -- the top of the strips
  obtain ⟨t, htt, hte⟩ : ∃ t : ℝ, (∀ i, t ≤ t₁ i) ∧ Real.exp t < δ := by
    have h1 : ∀ᶠ t in atBot, ∀ i, t ≤ t₁ i := eventually_all.2 fun i => eventually_le_atBot _
    exact (h1.and (Real.tendsto_exp_atBot.eventually_lt_const hδ)).exists
  have hstep : ∀ i, ∀ w : ℂ, |w.im| ≤ α → ∀ j : ℕ, w.re + j * τ ≤ t + τ → ‖G i (w + ((j * τ : ℝ)
      : ℂ)) - G i w - j * Λ i‖ ≤ j * ε := fun i w hw j => by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      push_cast at hj
      have h1 := ih (by linarith)
      have h2 := ht₁ i (w + ((j * τ : ℝ) : ℂ)) (by rw [add_im, ofReal_im, add_zero]; exact hw)
          (by rw [add_re, ofReal_re]; linarith [htt i])
      have h3 := norm_add_le (G i (w + ((j * τ : ℝ) : ℂ) + ((P * Real.log 2 : ℝ) : ℂ))
          - G i (w + ((j * τ : ℝ) : ℂ)) - Λ i) (G i (w + ((j * τ : ℝ) : ℂ)) - G i w - j * Λ i)
      rw [show w + ((((j + 1 : ℕ) : ℝ) * τ : ℝ) : ℂ) = w + ((j * τ : ℝ) : ℂ) + ((P * Real.log 2 :
          ℝ) : ℂ) by rw [← hτ]; push_cast; ring]
      refine le_trans (le_of_eq ?_) (h3.trans (le_trans (add_le_add h2 h1) (le_of_eq (by
          push_cast; ring))))
      congr 1; push_cast; ring
  -- a bound on the first period
  have hStr : ∀ w : ℂ, |w.im| ≤ α → w ∈ Str := fun w hw => lt_of_le_of_lt hw hα
  obtain ⟨C, hC⟩ : ∃ C, ∀ i, ∀ w ∈ Icc (t - τ) t ×ℂ Icc (-α) α, |(G i w).re| ≤ C := by
    have h1 : ∀ i, ∃ C, ∀ w ∈ Icc (t - τ) t ×ℂ Icc (-α) α, |(G i w).re| ≤ C := fun i => by
      have hK : IsCompact (Icc (t - τ) t ×ℂ Icc (-α) α) := isCompact_Icc.reProdIm isCompact_Icc
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun w => (G i w).re)
          (continuous_re.comp_continuousOn ((hG i).continuousOn.mono fun w hw => hStr w (abs_le.2
          hw.2)))
      exact ⟨C, hC⟩
    choose C hC using h1
    exact ⟨∑ i, |C i|, fun i w hw => (hC i w hw).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun i => |C i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)))⟩
  have hC' : ∀ i : ι, 0 ≤ C := fun i => (abs_nonneg _).trans (hC i ((t : ℂ))
      ⟨⟨by rw [ofReal_re]; linarith, by rw [ofReal_re]⟩, ⟨by rw [ofReal_im]; linarith,
      by rw [ofReal_im]; exact hα0.le⟩⟩)
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [Finset.univ_eq_empty, Finset.sum_empty]; exact mul_nonneg Real.two_pi_pos.le (by linarith)
  have hC0 := hC' i₀
  -- disjointness
  have hdis : ∀ i j, ∀ z w : ℂ, |z.im| ≤ α → |w.im| ≤ α → z.re < t → w.re < t → exp (G i z) =
      exp (G j w) → i = j ∧ z = w := fun i j z w hz hw hzt hwt h => by
    rw [hGe i z (hStr z hz), hGe j w (hStr w hw), sub_left_inj] at h
    obtain ⟨m, hm⟩ := psi_eq hΦ (hStr z hz) (hStr w hw) h
    have h1 : ∀ z : ℂ, z.re < t → |(exp z).im| < δ := fun z hz => by
      refine ((abs_im_le_norm _).trans_lt ?_).trans hte
      rw [norm_exp]; exact Real.exp_lt_exp.2 hz
    have h2 : 2 * π * (θ i - θ j - m) = (exp w).im - (exp z).im := by
      have := congrArg Complex.im hm
      simp only [add_im, mul_im, intCast_re, intCast_im, mul_re, re_ofNat, im_ofNat, ofReal_re,
          ofReal_im, I_re, I_im] at this
      linarith
    have h3 : θ i - θ j - m = 0 := by
      by_contra h0
      have h4 := hgap i j m h0
      have h5 := abs_sub (exp w).im (exp z).im
      rw [← h2, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at h5
      have := h1 z hzt; have := h1 w hwt; have := Real.pi_gt_three
      nlinarith [abs_nonneg (θ i - θ j - m)]
    have hij := hne i j ⟨m, by linarith⟩
    refine ⟨hij, exp_inj_str (hStr z hz) (hStr w hw) ?_⟩
    have h6 : (θ i : ℂ) - θ j - m = 0 := by exact_mod_cast h3
    linear_combination hm - 2 * π * I * h6
  refine lin_lim (b := 2 * π * (2 * C + 2)) fun m hm => ?_
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hpt : ∀ a : ℝ, |a| ≤ α → |((t - m * τ : ℝ) + a * I : ℂ).im| ≤ α := fun a ha => by rwa
      [line_im]
  have h7 := strips (ι := ι) (G := G) (s := fun _ => t - m * τ) (t := fun _ => t) (D :=
      fun i => m * (‖Λ i‖ - ε)) (α := α) (A := -C - m * (Real.log ‖μ‖ + ε) - 1) (B := C + 1)
      (fun _ => by have := mul_pos hm0 hτ0; linarith) hα0.le
    (fun i => mul_nonneg hm0.le (hΛn i)) (U := fun _ => Str) (fun _ => str_open) hG (fun i z hz =>
        lt_trans (abs_lt.2 hz.2) hα)
    (fun i a ha => by
      have ha' : |a| ≤ α := (abs_lt.2 ha).le
      have h1 := hstep i ((t - m * τ : ℝ) + a * I) (hpt a ha') m (by rw [line_re]; linarith)
      rw [show ((t - m * τ : ℝ) : ℂ) + a * I + ((m * τ : ℝ) : ℂ) = t + a * I by push_cast; ring]
          at h1
      have h2 := norm_sub_norm_le (m * Λ i) (G i (t + a * I) - G i ((t - m * τ : ℝ) + a * I))
      rw [norm_sub_rev (m * Λ i : ℂ), norm_mul, Complex.norm_natCast] at h2
      linarith)
    (fun i z hz w hw h => (hdis i i z w (abs_lt.2 hz.2).le (abs_lt.2 hw.2).le hz.1.2 hw.1.2 h).2)
    (fun i j hij z hz w hw h => hij (hdis i j z w (abs_lt.2 hz.2).le (abs_lt.2 hw.2).le hz.1.2
        hw.1.2 h).1)
    (fun i z hz => by
      have hzα : |z.im| ≤ α := (abs_lt.2 hz.2).le
      have hz1 : t - m * τ < z.re := hz.1.1
      have hz2 : z.re < t := hz.1.2
      set j := ⌊(t - z.re) / τ⌋₊ with hj
      have hj1 : j * τ ≤ t - z.re := (le_div_iff₀ hτ0).1 (Nat.floor_le (div_nonneg (by linarith)
          hτ0.le))
      have hj2 : t - z.re < (j + 1) * τ := (div_lt_iff₀ hτ0).1 (Nat.lt_floor_add_one _)
      have hjm : (j : ℝ) ≤ m := by
        have : (j : ℝ) * τ < m * τ := by linarith
        exact (lt_of_mul_lt_mul_right this hτ0.le).le
      have h1 := hstep i z hzα j (by linarith)
      have h2 := hC i (z + ((j * τ : ℝ) : ℂ))
        ⟨⟨by rw [add_re, ofReal_re]; linarith, by rw [add_re, ofReal_re]; linarith⟩, by
          rw [mem_preimage, add_im, ofReal_im, add_zero]
          exact abs_le.1 hzα⟩
      have h3 := (abs_re_le_norm _).trans h1
      rw [sub_re, sub_re, show ((j : ℂ) * Λ i).re = j * Real.log ‖μ‖ by rw [← ofReal_natCast,
          re_ofReal_mul, hΛe]] at h3
      obtain ⟨h4, h5⟩ := abs_le.1 h3; obtain ⟨h6, h7⟩ := abs_le.1 h2
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have h8 : (j : ℝ) * (Real.log ‖μ‖ + ε) ≤ m * (Real.log ‖μ‖ + ε) :=
          mul_le_mul_of_nonneg_right hjm (by linarith)
      have h9 : 0 ≤ (j : ℝ) * (Real.log ‖μ‖ - ε) := mul_nonneg hj0 (by linarith)
      constructor <;> nlinarith)
    (by have : 0 ≤ (m : ℝ) * (Real.log ‖μ‖ + ε) := mul_nonneg hm0.le (by linarith)
        linarith)
  rw [Finset.sum_mul]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (h7.trans (le_of_eq (by ring)))
  rw [show t - (t - m * τ) = m * τ by ring]; field_simp

/-- **The length-area inequality for spiralling rays** -/
theorem spiral (hΦ : Boettcher c Φ) {P : ℕ} (hP : 0 < P) (hx : (f c)^[P] x = x)
    (hd : HasDerivAt (f c)^[P] μ x) (hμ : 1 < ‖μ‖) {ι : Type*} [Fintype ι] {θ : ι → ℝ}
    (hθ : ∀ i, ∃ m : ℤ, 2 ^ P * θ i = θ i + m) (hl : ∀ i, Ld (Crossing.rayG Φ) (θ i) x)
    (hne : ∀ i j, (∃ m : ℤ, θ i = θ j + m) → i = j) {A : ι → ℝ → ℂ}
    (hA : ∀ i, Continuous (A i)) (hAe : ∀ i, ∀ s : ℝ, exp (A i s) = psi Φ (θ i) s - x)
    {Λ : ι → ℂ}
    (hΛ : ∀ i, Tendsto (fun s => A i (s + P * Real.log 2) - A i s) atBot (𝓝 (Λ i)))
    (hΛe : ∀ i, exp (Λ i) = μ) : ∑ i, ‖Λ i‖ ^ 2 ≤ 2 * (P * Real.log 2) * Real.log ‖μ‖ :=
  by
  have hτ0 : 0 < P * Real.log 2 := mul_pos (by exact_mod_cast hP) (Real.log_pos one_lt_two)
  have hL : 0 < Real.log ‖μ‖ := Real.log_pos hμ
  have hre : ∀ i, (Λ i).re = Real.log ‖μ‖ := fun i => by
    rw [← hΛe i, norm_exp, Real.log_exp]
  have h1 :
    ∀ᶠ e in 𝓝[>] (0 : ℝ),
      (∑ i, 2 * (π / 2 - e) * ((‖Λ i‖ - e) ^ 2 / (P * Real.log 2))) ≤
        2 * π * (Real.log ‖μ‖ + e) :=
    by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hL),
      nhdsWithin_le_nhds (gt_mem_nhds (half_pos Real.pi_pos))] with e h2 h3 h4
    have h2' : 0 < e := h2
    exact
      spiral_aux hΦ hP hx hd hμ hθ hl hne hA hAe hΛ hre (by linarith) (by linarith) h2' h3
  have c1 :
    Tendsto (fun e : ℝ => ∑ i, 2 * (π / 2 - e) * ((‖Λ i‖ - e) ^ 2 / (P * Real.log 2)))
      (𝓝[>] 0) (𝓝 (∑ i, 2 * (π / 2 - 0) * ((‖Λ i‖ - 0) ^ 2 / (P * Real.log 2)))) :=
    ((by fun_prop :
              Continuous fun e : ℝ =>
                ∑ i, 2 * (π / 2 - e) * ((‖Λ i‖ - e) ^ 2 / (P * Real.log 2))).tendsto
          0).mono_left
      nhdsWithin_le_nhds
  have c2 :
    Tendsto (fun e : ℝ => 2 * π * (Real.log ‖μ‖ + e)) (𝓝[>] 0)
      (𝓝 (2 * π * (Real.log ‖μ‖ + 0))) :=
    ((by fun_prop : Continuous fun e : ℝ => 2 * π * (Real.log ‖μ‖ + e)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have h2 := le_of_tendsto_of_tendsto c1 c2 h1
  simp only [sub_zero, add_zero] at h2
  have e1 :
    ∑ i, 2 * (π / 2) * (‖Λ i‖ ^ 2 / (P * Real.log 2)) =
      π / (P * Real.log 2) * ∑ i, ‖Λ i‖ ^ 2 :=
    by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, div_mul_eq_mul_div, div_le_iff₀ hτ0] at h2
  have := Real.pi_pos
  nlinarith

/-- **Yoccoz's inequality** ([Hub93, Theorem I], Pommerenke, Levin, Yoccoz; for `f_c^l`). `N`
rays, numbered in their order, land at the repelling fixed point `x` of `f_c^l`, and `f_c^l` moves
them by `ν` places. -/
theorem yoc (hΦ : Boettcher c Φ) {l N : ℕ} {ν : ℤ} (hl : 0 < l) (hN : 0 < N) (hx : (f c)^[l] x =
    x) (hrep : 1 < ‖deriv (f c)^[l] x‖) {th : ℤ → ℝ} (hR : VertexRays N l ν x Φ th) :
    ∃ L : ℂ, exp L = deriv (f c)^[l] x ∧ ‖L - 2 * π * I * (ν / N)‖ ^ 2 ≤ 2 * (l * Real.log 2)
        / N * L.re := by
  have hd := (iter_diff c l x).hasDerivAt
  set μ := deriv (f c)^[l] x with hμ
  have hμ0 : μ ≠ 0 := norm_pos_iff.1 (by linarith)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨R, P, hRe⟩ := exists_lifts hΦ hN hR
  obtain ⟨L, hL, h1⟩ := P.mult ((iter_diff c l).analyticAt x) hx hd hμ0
  refine ⟨L, hL, ?_⟩
  have h2 := P.turn h1
  -- the period of the rays
  have hrN : ∀ (m : ℕ) (r : ℤ), ∃ k : ℤ, 2 ^ (l * m) * th r = th (r + m * ν) + k := fun m => by
    induction m with
    | zero => intro r; exact ⟨0, by simp⟩
    | succ m ih =>
      intro r
      obtain ⟨k, hk⟩ := ih r; obtain ⟨k', hk'⟩ := hR.rot (r + m * ν)
      refine ⟨k' + 2 ^ l * k, ?_⟩
      rw [Nat.mul_succ, Nat.add_comm, pow_add, mul_assoc, hk, mul_add, hk', show r + (m : ℤ)
          * ν + ν = r + ((m + 1 : ℕ) : ℤ) * ν by push_cast; ring]; push_cast; ring
  have hth : ∀ r n : ℤ, th (r + N * n) = th r + n := fun r n => by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [show r + (N : ℤ) * (n + 1) = r + N * n + N by ring,
        hR.per, ih]; push_cast; ring
    | pred n ih =>
      have := hR.per (r + N * (-n - 1))
      rw [show r + (N : ℤ) * (-n - 1) + N = r + N * (-n) by ring, ih] at this
      push_cast at this ⊢; linarith
  have hdN : HasDerivAt (f c)^[l * N] (μ ^ N) x :=
    by rw [Function.iterate_mul]; exact HasDerivAt.iterate x hd hx N
  have h3 := spiral hΦ (Nat.mul_pos hl hN)
    (by rw [Function.iterate_mul]; exact Function.iterate_fixed hx N) hdN
    (by rw [norm_pow]; exact one_lt_pow₀ hrep hN.ne') (ι := Fin N) (θ := fun i => th (i : ℤ))
    (fun i => by obtain ⟨k, hk⟩ := hrN N i; exact ⟨ν + k, by rw [hk, hth]; push_cast; ring⟩)
        (fun i => hR.land _)
    (fun i j ⟨m, hm⟩ => by
      rw [← hth] at hm
      have h4 := hR.mono.injective hm
      have h5 := i.isLt; have h6 := j.isLt
      have h7 : m = 0 := by
        rcases lt_trichotomy m 0 with h | h | h
        · have : (N : ℤ) * m ≤ N * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
        · exact h
        · have : (N : ℤ) * 1 ≤ N * m := mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
      rw [h7] at h4; exact Fin.ext (by omega))
    (A := fun i => R i) (fun i => (P.arc _).cont) (fun i s => hRe _ s) (Λ := fun _ => N * L - 2 *
        π * I * ν) (fun i => by
      refine (h2 i).congr fun s => ?_
      push_cast; rw [show (N : ℝ) * (l * Real.log 2) = l * N * Real.log 2 by ring])
    (fun i => by rw [exp_sub, exp_natCast_mul, hL,
        show 2 * π * I * (ν : ℂ) = ν * (2 * π * I) by ring,
        exp_int_mul_two_pi_mul_I, div_one])
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, norm_pow, Real.log_pow]
      at h3
  have hLre : L.re = Real.log ‖μ‖ := by rw [← hL, norm_exp, Real.log_exp]
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have e1 : ‖(N * L - 2 * π * I * ν : ℂ)‖ = N * ‖L - 2 * π * I * (ν / N)‖ := by
    rw [← Complex.norm_natCast N, ← norm_mul]; congr 1; field_simp
  rw [e1] at h3
  push_cast at h3
  rw [hLre, div_mul_eq_mul_div, le_div_iff₀ hN']
  have h4 : (N : ℝ) * (N : ℝ) * (‖L - 2 * π * I * (ν / N)‖ ^ 2 * N) ≤ N * N * (2 * (l * Real.log
      2) * Real.log ‖μ‖) := by nlinarith
  exact le_of_mul_le_mul_left h4 (by positivity)

/-- the angles of `q` rays in `[0, 1)`, continued to all integers -/
lemma vertexRays_of {l q : ℕ} {a : ℕ} {s : ℕ → ℝ} (hq : 0 < q)
    (h1 : ∀ j < q, 0 ≤ s j ∧ s j < 1 ∧ Ld (Crossing.rayG Φ) (s j) x)
    (h2 : ∀ i j, i < j → j < q → s i < s j)
    (h3 : ∀ j < q, ∃ m : ℤ, 2 ^ l * s j = s ((j + a) % q) + m) (hc : Boettcher c Φ) :
    VertexRays q l a x Φ fun r : ℤ => s (r % q).toNat + ((r / q : ℤ) : ℝ) :=
  by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hb : ∀ r : ℤ, (r % q).toNat < q := fun r => by
    have := Int.emod_nonneg r hq'.ne'; have := Int.emod_lt_of_pos r hq'; omega
  refine
    ⟨strictMono_int_of_lt_succ fun r => ?_, fun r => ?_, fun r => ?_, fun r => ?_⟩
  · have e := Int.emod_add_mul_ediv r q
    have e' := Int.emod_add_mul_ediv (r + 1) q
    have b1 := Int.emod_nonneg r hq'.ne'; have b2 := Int.emod_lt_of_pos r hq'
    rcases eq_or_lt_of_le (show r % q + 1 ≤ q by omega) with h | h
    · have h5 : (r + 1) / q = r / q + 1 := by
        rw [show r + 1 = q * (r / q + 1) by linear_combination h - e];
        exact Int.mul_ediv_cancel_left _ hq'.ne'
      have h6 := (h1 _ (hb r)).2.1; have h7 := (h1 _ (hb (r + 1))).1
      rw [h5]; push_cast; linarith
    · have h5 : (r + 1) / q = r / q := by
        rw [show r + 1 = (r % q + 1) + q * (r / q) by linear_combination -e,
          Int.add_mul_ediv_left _ _ hq'.ne', Int.ediv_eq_zero_of_lt (by omega) h,
          zero_add]
      have h6 : (r + 1) % q = r % q + 1 := by rw [h5] at e'; linear_combination e' - e
      rw [h5, h6]
      have := h2 (r % q).toNat (r % q + 1).toNat (by omega) (by omega)
      linarith
  · rw [Int.add_emod_right, Int.add_ediv_of_dvd_right (dvd_refl _),
      Int.ediv_self hq'.ne'];
    push_cast; ring
  · obtain ⟨m, hm⟩ := h3 _ (hb r)
    have h5 : ((r + a) % q).toNat = ((r % q).toNat + a) % q :=
      by
      have b1 := Int.emod_nonneg r hq'.ne'
      have h6 : ((((r % q).toNat + a) % q : ℕ) : ℤ) = (r + a) % q := by
        push_cast
        rw [Int.toNat_of_nonneg b1, Int.emod_add_emod]
      rw [← h6, Int.toNat_natCast]
    refine ⟨m + 2 ^ l * (r / q) - (r + a) / q, ?_⟩
    rw [mul_add, hm, h5]; push_cast; ring
  · exact (boe_dyn hc).ld_add _ (h1 _ (hb r)).2.2

/-- **The target `Tun.YocIneq`** -/
theorem yocIneq : Tun.YocIneq := by
  rintro c z l q a hc hl hq - hz hrep ⟨s, h1, h2, h3⟩
  have := yoc (Btt.boett hc) hl hq hz hrep (vertexRays_of hq h1 h2 h3 (Btt.boett hc))
  simpa using this

end MLC.TnF
