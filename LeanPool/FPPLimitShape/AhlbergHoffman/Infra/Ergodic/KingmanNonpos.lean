/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Ergodic.KingmanUpper
public import Mathlib.Analysis.Subadditive
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Kingman's subadditive ergodic theorem for nonpositive processes

Let `T` preserve the finite measure `μ` and let `h n` be measurable, integrable, with `h 0 = 0`,
subadditive along orbits and nonpositive, with `(∫ h n) / n` bounded below. Then `h n / n`
converges almost everywhere and in `L¹(μ)` to an integrable, almost invariant function `gL`, and
`(∫ h n) / n → ∫ gL`.

## Proof

* Steele's estimate (`ae_eventually_le_of_frequently_lt`) shows `limsup h n / n ≤ liminf h n / n`
  almost everywhere. Fatou's lemma, applied to `-h n / n ≥ 0`, shows that `liminf h n / n > -∞`
  almost everywhere and that `∫ gL ≥ lim (∫ h n) / n`. Together with the real criterion
  `exists_tendsto_div_of_eventually_le` this gives almost everywhere convergence.
* For `k ≥ 1`, `h (n k) ≤ ∑_{i < n} h k ∘ T^[i k]`, so Birkhoff's theorem for `T^[k]` gives
  `gL ≤ μ[h k | invariants T^[k]] / k` and hence `∫ gL ≤ (∫ h k) / k`.
* `L¹` convergence follows from almost everywhere convergence, nonpositivity and the convergence
  of the integrals (a Scheffé-type argument, `tendsto_eLpNorm_sub_of_nonpos`).
-/

public section

namespace AhlbergHoffman

open MeasureTheory Filter Topology Set

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}

/-- A Scheffé-type lemma: nonpositive integrable functions converging almost everywhere, with
converging integrals, converge in `L¹`. -/
theorem tendsto_eLpNorm_sub_of_nonpos {f : ℕ → α → ℝ} {F : α → ℝ}
    (hfi : ∀ n, Integrable (f n) μ) (hFi : Integrable F μ) (hnp : ∀ n, ∀ᵐ x ∂μ, f n x ≤ 0)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (F x)))
    (hint : Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, F x ∂μ))) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ f n x - F x) 1 μ) atTop (𝓝 0) := by
  have hdi : ∀ n, Integrable (fun x ↦ f n x - F x) μ := fun n ↦ (hfi n).sub hFi
  have hpos : Tendsto (fun n ↦ ∫ x, max (f n x - F x) 0 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n x ↦ max (f n x - F x) 0) (f := fun _ ↦ 0) (fun x ↦ |F x|)
      (fun n ↦ (hdi n).pos_part.aestronglyMeasurable) hFi.abs
      (fun n ↦ by
        filter_upwards [hnp n] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [neg_abs_le (F x)]) (abs_nonneg _))
      (by
        filter_upwards [hlim] with x hx
        have h1 := (hx.sub_const (F x)).max (tendsto_const_nhds (x := (0 : ℝ)))
        rwa [sub_self, max_self] at h1)
    rwa [integral_zero] at h
  have hsub : Tendsto (fun n ↦ ∫ x, (f n x - F x) ∂μ) atTop (𝓝 0) := by
    have h := hint.sub_const (∫ x, F x ∂μ)
    rw [sub_self] at h
    exact h.congr fun n ↦ (integral_sub (hfi n) hFi).symm
  have habs : Tendsto (fun n ↦ ∫ x, |f n x - F x| ∂μ) atTop (𝓝 0) := by
    have h := (hpos.const_mul 2).sub hsub
    rw [mul_zero, sub_zero] at h
    refine h.congr fun n ↦ ?_
    rw [← integral_const_mul, ← integral_sub ((hdi n).pos_part.const_mul 2) (hdi n)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    rcases le_total 0 (f n x - F x) with h' | h'
    · simp only [max_eq_left h', abs_of_nonneg h']
      ring
    · simp only [max_eq_right h', abs_of_nonpos h']
      ring
  have h := ENNReal.tendsto_ofReal habs
  rw [ENNReal.ofReal_zero] at h
  refine h.congr fun n ↦ ?_
  rw [eLpNorm_one_eq_lintegral_eNorm (hdi n).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (hdi n)]
  simp only [Real.norm_eq_abs]

/-- The integrals of an almost everywhere subadditive process form a subadditive sequence. -/
theorem subadditive_integral (hT : MeasurePreserving T μ μ) {h : ℕ → α → ℝ}
    (hi : ∀ n, Integrable (h n) μ) (hsub : ∀ n m, ∀ᵐ x ∂μ, h (n + m) x ≤ h n x + h m (T^[n] x)) :
    Subadditive fun n ↦ ∫ x, h n x ∂μ := by
  intro m n
  have hc : Integrable (fun x ↦ h n (T^[m] x)) μ :=
    (hT.iterate m).integrable_comp_of_integrable (hi n)
  calc ∫ x, h (m + n) x ∂μ ≤ ∫ x, (h m x + h n (T^[m] x)) ∂μ :=
        integral_mono_ae (hi _) ((hi m).add hc) (hsub m n)
    _ = ∫ x, h m x ∂μ + ∫ x, h n x ∂μ := by
        rw [integral_add (hi m) hc, integral_comp_eq (hT.iterate m) (hi n).aestronglyMeasurable]

/-- **Kingman's theorem for nonpositive processes.** -/
theorem exists_tendsto_div_of_subadditive_of_nonpos [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {h : ℕ → α → ℝ} (hm : ∀ n, Measurable (h n))
    (hi : ∀ n, Integrable (h n) μ) (h0 : ∀ x, h 0 x = 0)
    (hsub : ∀ᵐ x ∂μ, ∀ n m, h (n + m) x ≤ h n x + h m (T^[n] x))
    (hnp : ∀ᵐ x ∂μ, ∀ n, h n x ≤ 0)
    (hbdd : BddBelow (Set.range fun n : ℕ ↦ (∫ x, h n x ∂μ) / n)) :
    ∃ gL : α → ℝ, Integrable gL μ ∧ gL ∘ T =ᵐ[μ] gL ∧
      (∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ h n x / n) atTop (𝓝 (gL x))) ∧
      Tendsto (fun n : ℕ ↦ (∫ x, h n x ∂μ) / n) atTop (𝓝 (∫ x, gL x ∂μ)) ∧
      Tendsto (fun n : ℕ ↦ eLpNorm (fun x ↦ h n x / n - gL x) 1 μ) atTop (𝓝 0) := by
  /- Fekete's lemma for the integrals. -/
  have hsubI : Subadditive fun n ↦ ∫ x, h n x ∂μ :=
    subadditive_integral hT hi fun n m ↦ hsub.mono fun x hx ↦ hx n m
  obtain ⟨γ, hγdef⟩ : ∃ γ, γ = hsubI.lim := ⟨_, rfl⟩
  have hγ : Tendsto (fun n : ℕ ↦ (∫ x, h n x ∂μ) / n) atTop (𝓝 γ) :=
    hγdef ▸ hsubI.tendsto_lim hbdd
  have hγ0 : γ ≤ 0 := le_of_tendsto' hγ fun n ↦ div_nonpos_of_nonpos_of_nonneg
    (integral_nonpos_of_ae (hnp.mono fun x hx ↦ hx n)) n.cast_nonneg
  have hdivnp : ∀ᵐ x ∂μ, ∀ n : ℕ, h n x / n ≤ 0 :=
    hnp.mono fun x hx n ↦ div_nonpos_of_nonpos_of_nonneg (hx n) n.cast_nonneg
  /- Steele's estimate for all rational parameters. -/
  have hkey : ∀ᵐ x ∂μ, ∀ c ε : ℚ, (c : ℝ) < 0 → (0 : ℝ) < ε →
      (∃ q : ℚ, (q : ℝ) < c ∧ ∃ᶠ n in atTop, h n x < q * n) →
        ∀ᶠ n in atTop, h n x ≤ (c + ε) * n := by
    refine ae_all_iff.2 fun c ↦ ae_all_iff.2 fun ε ↦ ?_
    by_cases hc : (c : ℝ) < 0
    · by_cases hε : (0 : ℝ) < ε
      · filter_upwards [ae_eventually_le_of_frequently_lt hT hm hsub hnp hc hε] with x hx _ _ hq
        exact hx hq
      · exact ae_of_all _ fun x _ hε' ↦ absurd hε' hε
    · exact ae_of_all _ fun x hc' ↦ absurd hc' hc
  /- Fatou's lemma for `-h n / n`. -/
  have hv : ∀ n : ℕ, Measurable fun x ↦ ENNReal.ofReal (-(h n x / n)) := fun n ↦
    ENNReal.measurable_ofReal.comp ((hm n).div_const _).neg
  have hlint : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal (-(h n x / n)) ∂μ =
      ENNReal.ofReal (-((∫ x, h n x ∂μ) / n)) := by
    intro n
    have hI' : Integrable (fun x ↦ -(h n x / n)) μ := ((hi n).div_const _).neg
    rw [← ofReal_integral_eq_lintegral_ofReal hI' (hdivnp.mono fun x hx ↦ neg_nonneg.2 (hx n)),
      integral_neg, integral_div]
  have hliminf : liminf (fun n : ℕ ↦ ∫⁻ x, ENNReal.ofReal (-(h n x / n)) ∂μ) atTop =
      ENNReal.ofReal (-γ) := by
    simp_rw [hlint]
    exact ((ENNReal.continuous_ofReal.tendsto _).comp hγ.neg).liminf_eq
  have hfatou : ∫⁻ x, liminf (fun n : ℕ ↦ ENNReal.ofReal (-(h n x / n))) atTop ∂μ ≤
      ENNReal.ofReal (-γ) :=
    (lintegral_liminf_le' fun n ↦ (hv n).aemeasurable).trans_eq hliminf
  have hfin : ∀ᵐ x ∂μ, liminf (fun n : ℕ ↦ ENNReal.ofReal (-(h n x / n))) atTop < ⊤ :=
    ae_lt_top' (Measurable.liminf hv).aemeasurable
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfatou)
  have hfreqR : ∀ᵐ x ∂μ, ∃ R : ℝ, ∃ᶠ n in atTop, -R ≤ h n x / n := by
    filter_upwards [hfin] with x hx
    obtain ⟨b, hlb, hbtop⟩ := exists_between hx
    refine ⟨b.toReal, (frequently_lt_of_liminf_lt (by isBoundedDefault) hlb).mono fun n hn ↦ ?_⟩
    have := (ENNReal.ofReal_le_iff_le_toReal hbtop.ne).1 hn.le
    linarith
  /- The limit. -/
  obtain ⟨gL, hgL⟩ : ∃ gL : α → ℝ, ∀ x, gL x = liminf (fun n : ℕ ↦ h n x / n) atTop :=
    ⟨_, fun _ ↦ rfl⟩
  have hgLm : Measurable gL := by
    rw [show gL = fun x ↦ liminf (fun n : ℕ ↦ h n x / n) atTop from funext hgL]
    exact Measurable.liminf fun n ↦ (hm n).div_const _
  have hconv : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ h n x / n) atTop (𝓝 (gL x)) := by
    filter_upwards [hkey, hfreqR, hnp] with x hk hR hn
    obtain ⟨ℓ, hℓ⟩ := exists_tendsto_div_of_eventually_le hn hR hk
    rwa [hgL, hℓ.liminf_eq]
  have hgL_np : ∀ᵐ x ∂μ, gL x ≤ 0 := by
    filter_upwards [hconv, hdivnp] with x hx hn
    exact le_of_tendsto' hx hn
  have hgL_lint : ∫⁻ x, ENNReal.ofReal (-gL x) ∂μ ≤ ENNReal.ofReal (-γ) := by
    refine (lintegral_congr_ae ?_).trans_le hfatou
    filter_upwards [hconv] with x hx
    exact (((ENNReal.continuous_ofReal.tendsto _).comp hx.neg).liminf_eq).symm
  have hgLi : Integrable gL μ := by
    refine ⟨hgLm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ?_))
      (hgL_lint.trans_lt ENNReal.ofReal_lt_top)
    filter_upwards [hgL_np] with x hx
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonpos hx]
  /- `∫ gL ≥ γ` by Fatou. -/
  have hge : γ ≤ ∫ x, gL x ∂μ := by
    have h1 : ∫ x, -gL x ∂μ = (∫⁻ x, ENNReal.ofReal (-gL x) ∂μ).toReal :=
      integral_eq_lintegral_of_nonneg_ae (hgL_np.mono fun x hx ↦ neg_nonneg.2 hx)
        hgLi.neg.aestronglyMeasurable
    have h2 : (∫⁻ x, ENNReal.ofReal (-gL x) ∂μ).toReal ≤ -γ := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hgL_lint
      rwa [ENNReal.toReal_ofReal (neg_nonneg.2 hγ0)] at this
    rw [integral_neg] at h1
    linarith
  /- `∫ gL ≤ (∫ h k) / k` by Birkhoff's theorem for `T^[k]`. -/
  have hle_k : ∀ k : ℕ, 1 ≤ k → ∫ x, gL x ∂μ ≤ (∫ x, h k x ∂μ) / k := by
    intro k hk
    have hae : ∀ᵐ x ∂μ, gL x ≤ μ[h k | MeasurableSpace.invariants T^[k]] x / k := by
      filter_upwards [hsub, hconv, ae_tendsto_birkhoffAverage_condExp (hT.iterate k) (hi k)]
        with x hs hc hb
      have hblock := le_birkhoffSum_iterate hs (h0 x).le k
      have hmul : Tendsto (fun n : ℕ ↦ n * k) atTop atTop :=
        tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun n hn ↦ hn.trans (Nat.le_mul_of_pos_right n hk)⟩
      have hlhs : Tendsto (fun n : ℕ ↦ h (n * k) x / ((n * k : ℕ) : ℝ)) atTop (𝓝 (gL x)) :=
        hc.comp hmul
      refine le_of_tendsto_of_tendsto hlhs (hb.div_const _)
        (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      change h (n * k) x / ((n * k : ℕ) : ℝ) ≤ birkhoffAverage ℝ T^[k] (h k) n x / k
      rw [birkhoffAverage, smul_eq_mul, Nat.cast_mul]
      calc h (n * k) x / (n * k) ≤ birkhoffSum T^[k] (h k) n x / (n * k) :=
            div_le_div_of_nonneg_right (hblock n) (by positivity)
        _ = (n : ℝ)⁻¹ * birkhoffSum T^[k] (h k) n x / k := by field_simp
    calc ∫ x, gL x ∂μ ≤ ∫ x, μ[h k | MeasurableSpace.invariants T^[k]] x / k ∂μ :=
          integral_mono_ae hgLi (integrable_condExp.div_const _) hae
      _ = (∫ x, h k x ∂μ) / k := by
          rw [integral_div, integral_condExp (MeasurableSpace.invariants_le _)]
  have hle : ∫ x, gL x ∂μ ≤ γ :=
    ge_of_tendsto hγ (eventually_atTop.2 ⟨1, fun k hk ↦ hle_k k hk⟩)
  have heq : ∫ x, gL x ∂μ = γ := le_antisymm hle hge
  /- Almost invariance of the limit. -/
  have hcomp : gL ∘ T =ᵐ[μ] gL := by
    have hle1 : ∀ᵐ x ∂μ, gL x ≤ gL (T x) := by
      filter_upwards [hsub, hnp, hconv, hT.quasiMeasurePreserving.ae hconv] with x hs hn hc hcT
      have ha : Tendsto (fun n : ℕ ↦ h (n + 1) x / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (gL x)) :=
        (tendsto_add_atTop_iff_nat 1).2 hc
      have hb : Tendsto (fun n : ℕ ↦ h n (T x) / ((n : ℝ) + 1)) atTop (𝓝 (gL (T x))) := by
        have := hcT.mul (tendsto_natCast_div_add_atTop (1 : ℝ))
        rw [mul_one] at this
        refine this.congr' (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        change h n (T x) / n * (n / (n + 1)) = h n (T x) / (n + 1)
        field_simp
      refine le_of_tendsto_of_tendsto' ha hb fun n ↦ ?_
      have h1 := hs 1 n
      rw [add_comm 1 n, Function.iterate_one] at h1
      change h (n + 1) x / ((n + 1 : ℕ) : ℝ) ≤ h n (T x) / ((n : ℝ) + 1)
      push_cast
      exact div_le_div_of_nonneg_right (by linarith [hn 1]) (by positivity)
    have hTi : Integrable (gL ∘ T) μ := hT.integrable_comp_of_integrable hgLi
    have hnn : 0 ≤ᵐ[μ] gL ∘ T - gL := hle1.mono fun x hx ↦ by
      simpa only [Pi.zero_apply, Pi.sub_apply, Function.comp_apply, sub_nonneg] using hx
    have hTint : ∫ x, (gL ∘ T) x ∂μ = ∫ x, gL x ∂μ :=
      integral_comp_eq hT hgLi.aestronglyMeasurable
    have hzero : ∫ x, (gL ∘ T - gL) x ∂μ = 0 := by
      simp only [Pi.sub_apply]
      rw [integral_sub hTi hgLi, hTint, sub_self]
    have := (integral_eq_zero_iff_of_nonneg_ae hnn (hTi.sub hgLi)).1 hzero
    filter_upwards [this] with x hx
    simpa [sub_eq_zero] using hx
  /- Convergence in `L¹`. -/
  have hL1 := tendsto_eLpNorm_sub_of_nonpos (f := fun n x ↦ h n x / n) (F := gL)
    (fun n ↦ (hi n).div_const _) hgLi (fun n ↦ hdivnp.mono fun x hx ↦ hx n) hconv
    (by simpa only [integral_div, heq] using hγ)
  refine ⟨gL, hgLi, hcomp, hconv, ?_, hL1⟩
  rw [heq]
  exact hγ

end AhlbergHoffman
