/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.LinkKernel
public import LeanPool.LiYau.Characterization

/-!
# Proposition `smoothing-poisson` and Theorem C: (iii) ⇒ (i) (paper, Section 6.4, `sec:rev-iii`)

* `poisson_est`: Proposition `smoothing-poisson` (Step 3, regularization by `P_ε`, with the
  claim (F-vanishes), Steps 1–2 for `P_ε(χf)`, and the limit `ε ↓ 0`):
  `‖√Γ(f)‖_{L^∞(B(o,ρ/8))} ≤ (24/ρ) A(S, M, ρ/4)` for `Lf = g` on `B(o,ρ)`, `ρ ≤ R₀`;
* `PE_iii`: the interior Poisson estimate (PE) up to `R₀`;
* `poincR0_iii`: `(P_{R₀})` in the form `PoincR0` from Proposition `semigroup-PI`;
* `iii_to_i`: **Theorem C, (iii) ⇒ (i)**: doubling and (wBE) up to `R₀` give the kernel
  Li–Yau inequality `LY(A, Λ, δ)` (with (PHI) from `local_PHI`, then Proposition `hub-LY`(b)).
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau


namespace LinkKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : LinkKernel X)

/-- **Proposition `smoothing-poisson`**: under (iii) and (PHI) up to `r₁`, for `Lf = g` weakly
on `B(o,ρ)`, `ρ ≤ R₀`, `|f| ≤ S` and `|g| ≤ M` on `B(o,ρ)`:
`√Γ(f) ≤ (24/ρ) A(S, M, ρ/4)` a.e. on `B(o,ρ/8)`. -/
theorem poisson_est
    (hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {R0 c Cw r1 CPH : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r))
    (hCw : 0 ≤ Cw)
    (hwBE : ∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ g : X → ℝ, Measurable g → ∀ M : ℝ,
      (∀ y, |g y| ≤ M) → HasCompactSupport g →
      ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
        Cw / Real.sqrt t * M)
    (hR0 : 0 < R0) (hr1 : 0 < r1) (hCPH : 1 ≤ CPH) (hPHI : G.S.PHI r1 CPH)
    {o : X} {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R0) {f gf : X → ℝ}
    (hP : G.S.Poisson (ball o ρ) f gf) {S M' : ℝ} (hS : ∀ y ∈ ball o ρ, |f y| ≤ S)
    (hM' : ∀ y ∈ ball o ρ, |gf y| ≤ M') :
    ∀ᵐ x ∂G.μ, x ∈ ball o (ρ / 8) →
      Real.sqrt (G.Γ f x) ≤ 24 / ρ * G.toPEKernel.A2 c Cw S M' (ρ / 4) := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have := G.isOpenPosMeasure
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS o (mem_ball_self hρ))
  have hM0 : 0 ≤ M' := (abs_nonneg _).trans (hM' o (mem_ball_self hρ))
  obtain ⟨hfm, hgfm⟩ := G.Poisson_meas _ _ _ hP
  obtain ⟨χ, hχc, hχ01, hχ1, hχcs, hχsupp, hχLb, -, hΓχ⟩ :=
    G.toCutKernel.rev_cut hgeo hc hD hCw hwBE hR0 o ρ hρ hρR
  obtain ⟨hχ, hLχ, hχm, hχb⟩ := G.Lb_LDom χ _ hχLb
  have hLg := G.Poisson_product _ _ _ hP isOpen_ball χ hχ hLχ hχc hχcs hχsupp
  set Cc := G.cutC c Cw with hCc
  set CΓ := G.cutΓ c Cw with hCΓ
  have hCc0 : 0 ≤ Cc := G.cutC_nonneg c Cw
  have hCΓ0 : 0 ≤ CΓ := by
    rw [hCΓ, CutKernel.cutΓ, epsCut]; have := G.aΘ_nonneg; positivity
  set g : X → ℝ := fun x => χ x * f x with hg
  set F : X → ℝ := fun x => f x * hχ x + 2 * G.Γb χ f x with hF
  have hgm : Measurable g := hχc.measurable.mul hfm
  have hχ0 : ∀ x, x ∉ tsupport χ → χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hgb : ∀ x, |g x| ≤ S := fun x => by
    by_cases hx : x ∈ tsupport χ
    · rw [hg]; simp only; rw [abs_mul, abs_of_nonneg (hχ01 x).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχ01 x).2).trans (hS x (hχsupp hx))
    · rw [hg]; simp only; rw [hχ0 x hx, zero_mul, abs_zero]; exact hS0
  have hgc : HasCompactSupport g := hχcs.mul_right
  have hχgf : ∀ x, |χ x * gf x| ≤ M' := fun x => by
    by_cases hx : x ∈ tsupport χ
    · rw [abs_mul, abs_of_nonneg (hχ01 x).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχ01 x).2).trans (hM' x (hχsupp hx))
    · rw [hχ0 x hx, zero_mul, abs_zero]; exact hM0
  have hFm : Measurable F := (hfm.mul hχm).add (measurable_const.mul (G.Γb_meas χ f))
  have hLgm : Measurable fun x => χ x * gf x + f x * hχ x + 2 * G.Γb χ f x :=
    ((hχc.measurable.mul hgfm).add (hfm.mul hχm)).add (measurable_const.mul (G.Γb_meas χ f))
  -- locality facts for `χ`
  have hU : IsOpen (tsupport χ)ᶜ := (isClosed_tsupport χ).isOpen_compl
  have hhχ0 : ∀ᵐ x ∂G.μ, x ∉ tsupport χ → hχ x = 0 := by
    have := G.L_local χ hχ hLχ _ hU 0 hχ0
    rwa [ae_restrict_iff' hU.measurableSet] at this
  have hΓχ0 : ∀ᵐ x ∂G.μ, x ∉ tsupport χ → G.Γ χ x = 0 := by
    have h1 := G.Γ_local χ (fun _ => 0) _ hU hχ0
    rw [ae_restrict_iff' hU.measurableSet] at h1
    filter_upwards [h1, G.toPEKernel.Γ_const 0] with x hx h0 hxU
    rw [hx hxU, h0]
  have hhχh : ∀ᵐ x ∂G.μ, x ∈ ball o (ρ / 2) → hχ x = 0 := by
    have := G.L_local χ hχ hLχ _ isOpen_ball 1 hχ1
    rwa [ae_restrict_iff' measurableSet_ball] at this
  have hΓχh : ∀ᵐ x ∂G.μ, x ∈ ball o (ρ / 2) → G.Γ χ x = 0 := by
    have h1 := G.Γ_local χ (fun _ => 1) _ isOpen_ball hχ1
    rw [ae_restrict_iff' measurableSet_ball] at h1
    filter_upwards [h1, G.toPEKernel.Γ_const 1] with x hx h0 hxU
    rw [hx hxU, h0]
  have hΓb0 : ∀ x, G.Γ χ x = 0 → |G.Γb χ f x| ≤ Real.sqrt (G.Γ χ x) * Real.sqrt (G.Γ f x) →
      G.Γb χ f x = 0 := fun x h1 h2 => by
    rw [h1, Real.sqrt_zero, zero_mul] at h2; exact abs_nonpos_iff.1 h2
  have hF0 : ∀ᵐ z ∂G.μ, z ∈ ball o (ρ / 2) → F z = 0 := by
    filter_upwards [hhχh, hΓχh, G.cs χ f] with z h1 h2 h3 hz
    rw [hF]; simp only [h1 hz, hΓb0 z (h2 hz) h3, mul_zero, add_zero]
  -- `F ∈ L²`
  have hK : IsCompact (tsupport χ) := hχcs
  have hE := G.Poisson_energy _ _ _ hP isOpen_ball _ hK hχsupp
  set a1 := 2 * (S * (Cc / ρ ^ 2)) ^ 2 with ha1
  set b1 := 8 * (CΓ / ρ ^ 2) with hb1
  have hF2 : ∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂G.μ < ⊤ := by
    have hpt : ∀ᵐ x ∂G.μ, ENNReal.ofReal (F x ^ 2) ≤ (tsupport χ).indicator
        (fun x => ENNReal.ofReal a1 + ENNReal.ofReal b1 * ENNReal.ofReal (G.Γ f x)) x := by
      filter_upwards [hhχ0, hΓχ0, G.cs χ f, hχb, hΓχ] with x h1 h2 h3 h4 h5
      by_cases hx : x ∈ tsupport χ
      · have hb1n : 0 ≤ b1 := by
          rw [hb1]; exact mul_nonneg (by norm_num) (div_nonneg hCΓ0 (by positivity))
        rw [indicator_of_mem hx, ← ENNReal.ofReal_mul hb1n,
          ← ENNReal.ofReal_add (by positivity) (mul_nonneg hb1n (G.Γ_nonneg _ _))]
        refine ENNReal.ofReal_le_ofReal ?_
        have t1 : |f x * hχ x| ≤ S * (Cc / ρ ^ 2) := by
          rw [abs_mul]; exact mul_le_mul (hS x (hχsupp hx)) h4 (abs_nonneg _) hS0
        have t2 : G.Γb χ f x ^ 2 ≤ CΓ / ρ ^ 2 * G.Γ f x := by
          have := pow_le_pow_left₀ (abs_nonneg _) h3 2
          rw [sq_abs, mul_pow, Real.sq_sqrt (G.Γ_nonneg _ _), Real.sq_sqrt (G.Γ_nonneg _ _)]
            at this
          exact this.trans (mul_le_mul_of_nonneg_right h5 (G.Γ_nonneg _ _))
        have t1' : (f x * hχ x) ^ 2 ≤ (S * (Cc / ρ ^ 2)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) t1 2
        rw [hF, ha1, hb1]; simp only
        nlinarith [sq_nonneg (f x * hχ x - 2 * G.Γb χ f x)]
      · rw [indicator_of_notMem hx]
        rw [hF]; simp only [h1 hx, hΓb0 x (h2 hx) h3, mul_zero, add_zero]
        simp
    refine (lintegral_mono_ae hpt).trans_lt ?_
    rw [lintegral_indicator hK.isClosed.measurableSet,
      lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul' _ _
        ENNReal.ofReal_ne_top]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE⟩
  have hFv := fun δ (hδ : 0 < δ) =>
    G.F_vanish hc hD hr1 hCPH hPHI hρ hρR hFm hF2 hF0 hδ
  -- the approximating sequence
  obtain ⟨ε, hεpos, hεlim, hconv⟩ := G.approx g _ hLg
  choose ε0 hε0pos hε0 using fun k : ℕ => hFv (1 / ((k : ℝ) + 1)) (by positivity)
  have hN : ∀ k : ℕ, ∃ N, ∀ n ≥ N, ε n < min (ε0 k) (R0 ^ 2) := fun k =>
    (hεlim.eventually (gt_mem_nhds (lt_min (hε0pos k) (by positivity)))).exists_forall_of_atTop
  choose N hNk using hN
  set B : ℕ → ℝ := fun k => 24 / ρ * G.toPEKernel.A2 c Cw S (M' + 1 / ((k : ℝ) + 1)) (ρ / 4)
    with hB
  have hstep : ∀ k n, N k ≤ n → ∀ᵐ z ∂G.μ, z ∈ ball o (ρ / 8) →
      Real.sqrt (G.Γ (fun x => ∫ y, G.p (ε n) x y * g y ∂G.μ) z) ≤ B k := by
    intro k n hkn
    have hεn := hNk k n hkn
    have hεn0 := hεpos n
    have hεR : ε n ≤ R0 ^ 2 := (hεn.trans_le (min_le_right _ _)).le
    have hεk : ε n < ε0 k := hεn.trans_le (min_le_left _ _)
    have hLn := G.LDom_P g _ hLg (ε n) hεn0
    set kn : X → ℝ := fun x => ∫ y, G.p (ε n) x y *
      (χ y * gf y + f y * hχ y + 2 * G.Γb χ f y) ∂G.μ with hkn
    have hknm : Measurable kn := G.toTKernel.P_meas hεn0 hLgm
    have hkb : ∀ x ∈ ball o (ρ / 4), |kn x| ≤ M' + 1 / ((k : ℝ) + 1) := by
      intro x hx
      have i1 : Integrable (fun y => G.p (ε n) x y * (χ y * gf y)) G.μ :=
        G.toVKernel.int_pf hεn0 (hχc.measurable.mul hgfm) hχgf x
      have i2 := G.int_pF hεn0 x hFm hF2
      have e : kn x = (∫ y, G.p (ε n) x y * (χ y * gf y) ∂G.μ) +
          ∫ y, G.p (ε n) x y * F y ∂G.μ := by
        rw [hkn, ← integral_add i1 i2]
        simp only [hF]
        congr 1; funext y; ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add (G.toTKernel.P_bound hεn0 hχgf x) ?_)
      exact hε0 k (ε n) ⟨hεn0, hεk⟩ x hx
    have hloc := G.toPEKernel.local_grad hgeo hc hD hCw hwBE hR0 (o := o) (ρ := ρ / 4)
      (by positivity) (by linarith) hLn (G.toTKernel.P_meas hεn0 hgm) hknm hS0
      (fun x => G.toTKernel.P_bound hεn0 hgb x) (by positivity)
      (ae_of_all _ fun x hx => hkb x hx)
      (N0 := Cw / Real.sqrt (ε n) * S)
      (by filter_upwards [hwBE (ε n) hεn0 hεR g hgm S hgb hgc] with x hx _; exact hx)
    filter_upwards [hloc] with z hz hzB
    have hzB' : z ∈ ball o (ρ / 4) := ball_subset_ball (by linarith) hzB
    have h1 := hz hzB'
    have hd : ρ / 8 ≤ ρ / 4 - dist o z := by rw [mem_ball, dist_comm] at hzB; linarith
    rw [hB]; simp only
    rw [show 24 / ρ * G.toPEKernel.A2 c Cw S (M' + 1 / ((k : ℝ) + 1)) (ρ / 4) =
      3 * G.toPEKernel.A2 c Cw S (M' + 1 / ((k : ℝ) + 1)) (ρ / 4) / (ρ / 8) by field_simp; ring]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg (G.Γ (fun x => ∫ y, G.p (ε n) x y * g y ∂G.μ) z)]
  have hall : ∀ᵐ z ∂G.μ, ∀ k n, N k ≤ n → z ∈ ball o (ρ / 8) →
      Real.sqrt (G.Γ (fun x => ∫ y, G.p (ε n) x y * g y ∂G.μ) z) ≤ B k := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro n
    by_cases hkn : N k ≤ n
    · filter_upwards [hstep k n hkn] with z hz _ hz'; exact hz hz'
    · exact ae_of_all _ fun z h => absurd h hkn
  have hgf : ∀ᵐ z ∂G.μ, z ∈ ball o (ρ / 2) → G.Γ g z = G.Γ f z := by
    have h1 := G.Γ_local g f (ball o (ρ / 2)) isOpen_ball
      (fun x (hx : x ∈ ball o (ρ / 2)) => by rw [hg]; simp only [hχ1 x hx, one_mul])
    rwa [ae_restrict_iff' measurableSet_ball] at h1
  filter_upwards [hall, hconv, hgf] with z hz hcz hgz hzB
  rw [← hgz (ball_subset_ball (by linarith) hzB)]
  have hsq : Tendsto (fun n => Real.sqrt (G.Γ (fun x => ∫ y, G.p (ε n) x y * g y ∂G.μ) z))
      atTop (𝓝 (Real.sqrt (G.Γ g z))) := hcz.sqrt
  have hk : ∀ k, Real.sqrt (G.Γ g z) ≤ B k := fun k =>
    le_of_tendsto hsq (eventually_atTop.2 ⟨N k, fun n hn => hz k n hn hzB⟩)
  have hBlim : Tendsto B atTop (𝓝 (24 / ρ * G.toPEKernel.A2 c Cw S M' (ρ / 4))) := by
    have e : ∀ k : ℕ, B k = 24 / ρ * G.toPEKernel.A2 c Cw S M' (ρ / 4) +
        24 / ρ * (2 * Cw * G.toPEKernel.eta2 c Cw * (ρ / 4) ^ 2) * (1 / ((k : ℝ) + 1)) := by
      intro k; rw [hB]; simp only [PEKernel.A2]; ring
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul
      (24 / ρ * (2 * Cw * G.toPEKernel.eta2 c Cw * (ρ / 4) ^ 2))).const_add
      (24 / ρ * G.toPEKernel.A2 c Cw S M' (ρ / 4))
    rw [mul_zero, add_zero] at h
    exact h.congr fun k => (e k).symm
  exact ge_of_tendsto' hBlim hk

end LinkKernel

end LiYau
