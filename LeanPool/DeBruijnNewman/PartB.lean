/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import LeanPool.DeBruijnNewman.Bohr
public import LeanPool.DeBruijnNewman.FtZero
public import LeanPool.DeBruijnNewman.Dobner
import Mathlib.Analysis.Complex.AbsMax

/-!
# Part B: `Λ ≥ 0`, following Dobner's proof of the Rodgers–Tao theorem

For `κ > 0` (that is, `t = −κ < 0`), in Dobner's normalization `Ξ_κ((1+iz)/2) = 8 H_{−κ}(z)`:
* `γξ(s) = s(s−1)/2 · Γℝ(s)` (the gamma factor of ξ), `L = γξ'/γξ`, `J(s) = s + (κ/2) L(s)`,
  `γt(s) = γξ(s) e^{(s−J(s))²/κ}`, and `F_κ(s) = Σ e^{−(κ/4) log² n} n^{−s}`;
* main theorem (B5): in a vertical strip, `Ξ_κ(J(s)) = γt(s) (F_κ(s) + o(1))` as `Im s → ∞`;
* `F_κ` has a zero (B7) and is almost periodic (B6); near each translate of that zero, `Ξ_κ` has
  a zero in `J(V)`, which lies to the right of the critical line (B3: `Re J → ∞`);
* since these zeros lie arbitrarily far to the right, `H_t` has infinitely many nonreal zeros.

Reference: A. Dobner, *A proof of Newman's conjecture for the extended Selberg class*,
Acta Arith. 201 (2021), 29–62 (arXiv:2005.05142).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric

noncomputable section

namespace DBN

/-! ## The steps of Part B -/

/-- **B5** (Dobner's main theorem, qualitative form). -/
theorem dobner_main {κ : ℝ} (hκ : 0 < κ) (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → Y ≤ s.im →
      γt κ s ≠ 0 ∧ ‖Ξ κ (Jξ κ s) / γt κ s - Ft κ s‖ ≤ ε :=
  dobner_main' hκ a b hε

/-- **B3** (part): `Re J(s) → ∞` in a vertical strip. -/
theorem re_Jξ_large {κ : ℝ} (hκ : 0 < κ) (a b M : ℝ) :
    ∃ Y : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → Y ≤ s.im → M ≤ (Jξ κ s).re :=
  re_Jξ_large' hκ a b M

/-- **B3** (part): `s ↦ Ξ_κ(J(s))/γt(s)` is holomorphic on the upper half-plane. -/
theorem differentiableOn_Ξ_J_div {κ : ℝ} (_hκ : 0 < κ) :
    DifferentiableOn ℂ (fun s ↦ Ξ κ (Jξ κ s) / γt κ s) {s : ℂ | 0 < s.im} :=
  differentiableOn_Ξ_J_div' κ

/-- **B6** (Bohr): arbitrarily high vertical shifts that almost fix `F_κ`. -/
theorem bohr_shift {κ : ℝ} (hκ : 0 < κ) (a b : ℝ) {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ∃ τ : ℝ, T ≤ τ ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖Ft κ (s + I * τ) - Ft κ s‖ ≤ ε := by
  obtain ⟨τ, hτ, h⟩ := bohr_shift' hκ a hε T
  exact ⟨τ, hτ, fun s ha _ ↦ h s ha⟩

/-- **B7**: `F_κ` is entire. -/
theorem differentiable_Ft {κ : ℝ} (hκ : 0 < κ) : Differentiable ℂ (Ft κ) :=
  differentiable_Ft' hκ

/-- **B7**: `F_κ` is not identically zero. -/
theorem exists_Ft_ne_zero {κ : ℝ} (hκ : 0 < κ) : ∃ s : ℂ, Ft κ s ≠ 0 :=
  ⟨0, Ft_zero_ne_zero hκ⟩

/-- **B7**: `F_κ` has a zero. -/
theorem exists_Ft_eq_zero {κ : ℝ} (hκ : 0 < κ) : ∃ s : ℂ, Ft κ s = 0 :=
  exists_Ft_eq_zero' hκ

/-! ## B8: the conclusion -/

/-- An isolated zero `s₀` of a nonzero entire function is surrounded by a zero-free circle, on
which the modulus has a positive minimum. -/
lemma exists_circle_min {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : ∃ z, f z ≠ 0) (s₀ : ℂ) :
    ∃ r > 0, ∃ δ > 0, ∀ s ∈ sphere s₀ r, δ ≤ ‖f s‖ := by
  have hiso : ∀ᶠ z in 𝓝[≠] s₀, f z ≠ 0 := by
    rcases (hf.analyticAt s₀).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      obtain ⟨z, hz⟩ := hne
      have hA : AnalyticOnNhd ℂ f univ := fun z _ ↦ hf.analyticAt z
      exact hz (hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (mem_univ s₀) h (mem_univ z))
    · exact h
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hiso
  set ρ := r / 2 with hρ
  have hρ0 : 0 < ρ := half_pos hr
  have hsph : ∀ z ∈ sphere s₀ ρ, f z ≠ 0 := by
    intro z hz
    refine hsub ⟨?_, ?_⟩
    · rw [mem_ball, mem_sphere.mp hz]
      linarith
    · intro h
      have : z = s₀ := h
      rw [this, mem_sphere, dist_self] at hz
      linarith
  obtain ⟨zm, hzm, hmin⟩ := (isCompact_sphere s₀ ρ).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hρ0.le) hf.continuous.norm.continuousOn
  exact ⟨ρ, hρ0, ‖f zm‖, norm_pos_iff.mpr (hsph zm hzm), fun s hs ↦ isMinOn_iff.mp hmin s hs⟩

/-- The minimum modulus principle on a disk: if `h` is holomorphic and zero-free on a
neighborhood of the closed disk, then `|h(center)| ≥ min_{∂D} |h|`. -/
lemma norm_center_ge_of_no_zero {h : ℂ → ℂ} {c : ℂ} {r m : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ h (closedBall c r)) (hne : ∀ z ∈ closedBall c r, h z ≠ 0)
    (hm : 0 < m) (hb : ∀ z ∈ sphere c r, m ≤ ‖h z‖) : m ≤ ‖h c‖ := by
  have hdiff : DiffContOnCl ℂ h⁻¹ (ball c r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball c hr.ne']
    intro z hz
    exact (hd z hz).inv (hne z hz)
  have hbound : ∀ z ∈ frontier (ball c r), ‖h⁻¹ z‖ ≤ 1 / m := by
    rw [frontier_ball c hr.ne']
    intro z hz
    rw [Pi.inv_apply, norm_inv]
    have := inv_anti₀ hm (hb z hz)
    rwa [one_div]
  have hcenter := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff hbound
    (subset_closure (mem_ball_self hr))
  rw [Pi.inv_apply, norm_inv] at hcenter
  have hpos : 0 < ‖h c‖ := norm_pos_iff.mpr (hne c (mem_closedBall_self hr.le))
  rw [inv_le_comm₀ hpos (one_div_pos.mpr hm), one_div, inv_inv] at hcenter
  exact hcenter

/-- **B8**: for every `κ > 0` and every `M`, `Ξ_κ` has a zero `ρ` with `Re ρ > M`. -/
theorem exists_zero_Ξ_re_gt {κ : ℝ} (hκ : 0 < κ) (M : ℝ) : ∃ ρ : ℂ, Ξ κ ρ = 0 ∧ M < ρ.re := by
  obtain ⟨s₀, hs₀⟩ := exists_Ft_eq_zero hκ
  obtain ⟨r, hr, δ, hδ, hmin⟩ := exists_circle_min (differentiable_Ft hκ) (exists_Ft_ne_zero hκ) s₀
  set ε := δ / 5 with hε_def
  have hε : 0 < ε := by positivity
  set a := s₀.re - r
  set b := s₀.re + r
  obtain ⟨Y₁, hY₁⟩ := dobner_main hκ a b hε
  obtain ⟨Y₂, hY₂⟩ := re_Jξ_large hκ a b (M + 1)
  obtain ⟨τ, hτ, hshift⟩ := bohr_shift hκ a b hε (max (max Y₁ Y₂) 0 + |s₀.im| + r + 1)
  -- On the translated disk, `h(s + iτ)` is within `2ε` of `F_κ(s)`.
  set h : ℂ → ℂ := fun s ↦ Ξ κ (Jξ κ s) / γt κ s with hh
  have hmem : ∀ s ∈ closedBall s₀ r,
      a ≤ (s + I * τ).re ∧ (s + I * τ).re ≤ b ∧ max (max Y₁ Y₂) 0 + 1 ≤ (s + I * τ).im := by
    intro s hs
    have hd : ‖s - s₀‖ ≤ r := by rw [← dist_eq_norm]; exact hs
    have hre : |s.re - s₀.re| ≤ r := (abs_re_le_norm (s - s₀)).trans hd |>.trans_eq' (by simp)
    have him : |s.im - s₀.im| ≤ r := (abs_im_le_norm (s - s₀)).trans hd |>.trans_eq' (by simp)
    simp only [add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, sub_zero,
      add_zero, add_im, mul_im, zero_add]
    have h1 := abs_le.mp hre
    have h2 := abs_le.mp him
    have h3 := neg_abs_le s₀.im
    refine ⟨by linarith, by linarith, by linarith⟩
  have happrox : ∀ s ∈ closedBall s₀ r, ‖h (s + I * τ) - Ft κ s‖ ≤ 2 * ε := by
    intro s hs
    obtain ⟨ha, hb, hy⟩ := hmem s hs
    have hY : Y₁ ≤ (s + I * τ).im := by
      have := le_max_left Y₁ Y₂
      have := le_max_left (max Y₁ Y₂) 0
      linarith
    have e1 := (hY₁ (s + I * τ) ha hb hY).2
    have e2 := hshift s (by simpa using ha) (by simpa using hb)
    calc ‖h (s + I * τ) - Ft κ s‖
        = ‖(h (s + I * τ) - Ft κ (s + I * τ)) + (Ft κ (s + I * τ) - Ft κ s)‖ := by ring_nf
      _ ≤ ‖h (s + I * τ) - Ft κ (s + I * τ)‖ + ‖Ft κ (s + I * τ) - Ft κ s‖ := norm_add_le _ _
      _ ≤ ε + ε := add_le_add e1 e2
      _ = 2 * ε := by ring
  -- If `h(· + iτ)` had no zero in the disk, the minimum modulus principle would fail.
  have hzero : ∃ s ∈ closedBall s₀ r, h (s + I * τ) = 0 := by
    by_contra hcon
    push Not at hcon
    set g : ℂ → ℂ := fun s ↦ h (s + I * τ) with hg
    have hgd : DifferentiableOn ℂ g (closedBall s₀ r) := by
      intro s hs
      have hup : 0 < (s + I * τ).im := by
        have := (hmem s hs).2.2
        have := le_max_right (max Y₁ Y₂) 0
        linarith
      have hopen : IsOpen {s : ℂ | 0 < s.im} := isOpen_lt continuous_const Complex.continuous_im
      have hdh : DifferentiableAt ℂ h (s + I * τ) :=
        (differentiableOn_Ξ_J_div hκ _ hup).differentiableAt (hopen.mem_nhds hup)
      exact (hdh.comp s ((differentiableAt_id).add_const (I * τ))).differentiableWithinAt
    have hb : ∀ z ∈ sphere s₀ r, 3 * ε ≤ ‖g z‖ := by
      intro z hz
      have h1 := hmin z hz
      have h2 := happrox z (sphere_subset_closedBall hz)
      have h3 := norm_sub_norm_le (Ft κ z) (Ft κ z - g z)
      have : ‖Ft κ z - g z‖ = ‖g z - Ft κ z‖ := norm_sub_rev _ _
      simp only [sub_sub_cancel] at h3
      rw [hε_def] at h2 ⊢
      linarith
    have hc := norm_center_ge_of_no_zero hr hgd hcon (by positivity) hb
    have hc2 := happrox s₀ (mem_closedBall_self hr.le)
    rw [hs₀, sub_zero] at hc2
    have : ‖g s₀‖ = ‖h (s₀ + I * τ)‖ := rfl
    linarith
  obtain ⟨s, hs, hzs⟩ := hzero
  obtain ⟨ha, hb, hy⟩ := hmem s hs
  have hY₁' : Y₁ ≤ (s + I * τ).im := by
    have := le_max_left Y₁ Y₂
    have := le_max_left (max Y₁ Y₂) 0
    linarith
  have hY₂' : Y₂ ≤ (s + I * τ).im := by
    have := le_max_right Y₁ Y₂
    have := le_max_left (max Y₁ Y₂) 0
    linarith
  have hγ := (hY₁ (s + I * τ) ha hb hY₁').1
  refine ⟨Jξ κ (s + I * τ), ?_, ?_⟩
  · have := hzs
    simp only [hh] at this
    exact (div_eq_zero_iff.mp this).resolve_right hγ
  · have := hY₂ (s + I * τ) ha hb hY₂'
    linarith

/-- **B8**: for every `κ > 0`, `Ξ_κ` has a zero off the critical line. -/
theorem exists_zero_Ξ_off_line {κ : ℝ} (hκ : 0 < κ) : ∃ ρ : ℂ, Ξ κ ρ = 0 ∧ ρ.re ≠ 1 / 2 := by
  obtain ⟨ρ, hρ, hre⟩ := exists_zero_Ξ_re_gt hκ (1 / 2)
  exact ⟨ρ, hρ, hre.ne'⟩

/-- For `t < 0`, `H_t` has zeros arbitrarily far below the real axis: the zero `ρ` of
`Ξ_{-t}` gives the zero `-i(2ρ - 1)` of `H_t`, whose imaginary part is `1 - 2 Re ρ`. -/
theorem exists_zero_H_im_lt {t : ℝ} (ht : t < 0) (M : ℝ) : ∃ z : ℂ, H t z = 0 ∧ z.im < M := by
  obtain ⟨ρ, hρ, hre⟩ := exists_zero_Ξ_re_gt (κ := -t) (by linarith) ((1 - M) / 2)
  rw [Ξ_eq_zero_iff, neg_neg] at hρ
  exact ⟨_, hρ, by rw [im_neg_I_mul]; linarith⟩

/-- **Newman's conjecture (Λ ≥ 0)**, in a stronger form: for `t < 0`, `H_t` has infinitely many
nonreal zeros. -/
theorem newman_conjecture_infinite {t : ℝ} (ht : t < 0) :
    {z : ℂ | H t z = 0 ∧ z.im ≠ 0}.Infinite := by
  -- The imaginary parts of these zeros are not bounded below.
  refine Set.Infinite.of_image Complex.im (Set.infinite_of_not_bddBelow fun ⟨m, hm⟩ ↦ ?_)
  obtain ⟨z, hz, him⟩ := exists_zero_H_im_lt ht (min m 0)
  have hmz := hm ⟨z, ⟨hz, (him.trans_le (min_le_right m 0)).ne⟩, rfl⟩
  linarith [min_le_left m 0]

/-- **Newman's conjecture (Λ ≥ 0)**: for `t < 0`, `H_t` has a nonreal zero. -/
theorem newman_conjecture {t : ℝ} (ht : t < 0) : ¬ OnlyRealZeros (H t) := fun h ↦ by
  obtain ⟨z, hz, him⟩ := (newman_conjecture_infinite ht).nonempty
  exact him (h z hz)

end DBN
