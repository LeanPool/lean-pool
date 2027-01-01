/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Compact.Abstract
public import LeanPool.LiYau.TheoremB

/-!
# Proposition `compact-abstract`, Step 2: decay of the kernel from the spectral gap

Step 1 of the paper (`P_s` compact on `L²`, simple eigenvalue `0`, spectral theorem) enters as
`SpectralGap λ`: `‖P_v g‖₂ ≤ e^{-λv}‖g‖₂` for `∫ g = 0` (this is `‖P_v - Π‖_{2→2} = e^{-λ₁v}`,
eq. `spectral-gap`). From it and the kernel inequality at the single time `s` we prove
eq. `abstract-compact-decay` for `t ≥ 3s` (`kernel_decay`):
* `‖√Γ(p_t(x,·))‖_∞ ≤ C e^{-λt}`: with `g = p_{t-s}(·,x) - 1/μ(X) = P_{t-2s}(p_s(x,·) - 1/μ(X))`,
  `p_t(x,·) - 1/μ(X) = P_s g`, Lemma `kernel-gradient` (`grad_rep`) and the bound
  `G_s ≤ B` from the kernel inequality at time `s` give `√Γ(p_t(x,·)) ≤ B ∫|g|`; the spectral gap
  bounds `∫ g²`;
* `|∂ₜp_t(x,y)| ≤ C e^{-λt}`: differentiating the semigroup identity
  `p_{r+t-s}(x,y) - 1/μ(X) = ∫ p_r(x,z) g(z) dμ(z)` at `r = s` (dominated convergence) gives
  `∂ₜp_t(x,y) = ∫ ∂ₛp_s(x,z) g(z) dμ(z)`. (The paper uses `L P_{s/2}` instead.)

`compact_abstract_a_spectral`: Proposition `compact-abstract`(a) from the spectral gap.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric

namespace LiYau



namespace GradientKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (G : GradientKernel X)

/-- Step 1 of Proposition `compact-abstract` (spectral gap), in the form used in Step 2. -/
def SpectralGap (lam : ℝ) : Prop :=
  ∀ v > 0, ∀ g : X → ℝ, Measurable g → Integrable (fun w => g w ^ 2) G.μ →
    ∫ w, g w ∂G.μ = 0 →
    ∫ z, (∫ w, G.p v z w * g w ∂G.μ) ^ 2 ∂G.μ ≤ Real.exp (-(2 * lam * v)) * ∫ w, g w ^ 2 ∂G.μ

/-- Upper bound `p_t ≤ M` for `t > s` from `p_s ≤ M` and conservativeness. -/
lemma p_upper {s t M : ℝ} (hs : 0 < s) (hst : s < t) (hM : ∀ x y, G.p s x y ≤ M)
    (hmass : ∀ t > 0, ∀ x, ∫ y, G.p t x y ∂G.μ = 1) (x y : X) : G.p t x y ≤ M := by
  have hts : 0 < t - s := by linarith
  have e : G.p t x y = ∫ z, G.p s x z * G.p (t - s) z y ∂G.μ := by
    have := G.semigroup s hs (t - s) hts x y
    rwa [show s + (t - s) = t by ring] at this
  have hint : Integrable (fun z => G.p (t - s) z y) G.μ :=
    (G.integrable (t - s) hts y).congr (Eventually.of_forall fun z => G.symm _ y z)
  have hprod : Integrable (fun z => G.p s x z * G.p (t - s) z y) G.μ := by
    refine (hint.const_mul M).mono' ?_ (Eventually.of_forall fun z => ?_)
    · have hc2 : Continuous (fun z => G.p (t - s) z y) :=
        (G.p_cont hts y).congr fun z => G.symm _ y z
      exact ((G.p_cont hs x).mul hc2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (G.pos s hs x z).le
        (G.pos _ hts z y).le)]
      exact mul_le_mul_of_nonneg_right (hM x z) (G.pos _ hts z y).le
  have hone : ∫ z, G.p (t - s) z y ∂G.μ = 1 := by
    rw [← hmass (t - s) hts y]
    exact integral_congr_ae (Eventually.of_forall fun z => G.symm _ z y)
  rw [e]
  calc ∫ z, G.p s x z * G.p (t - s) z y ∂G.μ ≤ ∫ z, M * G.p (t - s) z y ∂G.μ :=
        integral_mono hprod (hint.const_mul M) fun z =>
          mul_le_mul_of_nonneg_right (hM x z) (G.pos _ hts z y).le
    _ = M := by rw [integral_const_mul, hone, mul_one]

variable [CompactSpace X]

omit [OpensMeasurableSpace X] in
lemma p_bound {r : ℝ} (hr : 0 < r) : ∃ B, ∀ x y, |G.p r x y| ≤ B := by
  have hc : Continuous (fun q : X × X => G.p r q.1 q.2) :=
    G.cont.comp_continuous (by fun_prop : Continuous fun q : X × X => ((r, q.1, q.2) : ℝ × X × X))
      (fun _ => ⟨hr, mem_univ _⟩)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨B, fun x y => by simpa [Real.norm_eq_abs] using hB (x, y) (mem_univ _)⟩

/-- `∫ p_{r₁}(z,w) (p_{r₂}(w,x) - c) dμ(w) = p_{r₁+r₂}(z,x) - c`. -/
lemma P_shift {r1 r2 : ℝ} (h1 : 0 < r1) (h2 : 0 < r2)
    (hmass : ∀ t > 0, ∀ x, ∫ y, G.p t x y ∂G.μ = 1) (c : ℝ) (z x : X) :
    ∫ w, G.p r1 z w * (G.p r2 w x - c) ∂G.μ = G.p (r1 + r2) z x - c := by
  obtain ⟨B, hB⟩ := G.p_bound h2
  have hc2 : Continuous (fun w => G.p r2 w x) := (G.p_cont h2 x).congr fun w => G.symm _ x w
  have hi : Integrable (fun w => G.p r1 z w * G.p r2 w x) G.μ :=
    (G.integrable r1 h1 z).mul_bdd hc2.aestronglyMeasurable
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hB w x)
  have e : (fun w => G.p r1 z w * (G.p r2 w x - c)) =
      fun w => G.p r1 z w * G.p r2 w x - c * G.p r1 z w := by funext w; ring
  rw [e, integral_sub hi ((G.integrable r1 h1 z).const_mul c), integral_const_mul,
    hmass r1 h1 z, G.semigroup r1 h1 r2 h2 z x]
  ring

end GradientKernel

namespace TKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : TKernel X) [CompactSpace X]

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X]
  [CompactSpace X] in
private theorem gradient_bound_at_time [SFinite G.μ] {A Λ δ s m M M1 : ℝ} (hs : 0 < s)
    (hδ : 0 ≤ δ) (hm : 0 < m) (hM0 : 0 ≤ M) (hM10 : 0 ≤ M1)
    (hmin : ∀ x y, m ≤ G.p s x y) (hmax : ∀ x y, G.p s x y ≤ M)
    (hM1 : ∀ x y, |G.p' s x y| ≤ M1)
    (hLYs : ∀ x, ∀ᵐ y ∂G.μ, G.Γ (G.logp x s) y ≤ δ * G.logp' x s y + Λ + A / s) :
    ∀ᵐ y ∂G.μ, ∀ᵐ z ∂G.μ,
      G.Gk s y z ≤ M * Real.sqrt (max (δ * (M1 / m) + Λ + A / s) 0) := by
  let L := max (δ * (M1 / m) + Λ + A / s) 0
  let B := M * Real.sqrt L
  change ∀ᵐ y ∂G.μ, ∀ᵐ z ∂G.μ, G.Gk s y z ≤ B
  have h1 : ∀ᵐ z ∂G.μ, ∀ᵐ y ∂G.μ, G.Gk s y z ≤ B := by
    filter_upwards [G.Gk_version s hs] with z hz
    filter_upwards [hz, G.chain_log s hs z, hLYs z] with y e1 e2 e3
    have hfun : (fun w => G.p s w z) = G.p s z := funext fun w => G.symm s w z
    rw [e1, hfun, e2]
    have hp := G.pos s hs z y
    have e3' : G.Γ (fun y => Real.log (G.p s z y)) y ≤
        δ * (G.p' s z y / G.p s z y) + Λ + A / s := e3
    have hq : G.p' s z y / G.p s z y ≤ M1 / m := by
      calc G.p' s z y / G.p s z y ≤ |G.p' s z y| / G.p s z y :=
            (div_le_div_iff_of_pos_right hp).2 (le_abs_self _)
        _ ≤ M1 / G.p s z y := (div_le_div_iff_of_pos_right hp).2 (hM1 z y)
        _ ≤ M1 / m := by
            rw [div_le_div_iff₀ hp hm]
            exact mul_le_mul_of_nonneg_left (hmin z y) hM10
    have hlog : G.Γ (fun y => Real.log (G.p s z y)) y ≤ L := by
      have := mul_le_mul_of_nonneg_left hq hδ
      exact le_max_of_le_left (by linarith)
    have hΓ0 := G.Γ_nonneg (fun y => Real.log (G.p s z y)) y
    calc Real.sqrt (G.p s z y ^ 2 * G.Γ (fun y => Real.log (G.p s z y)) y)
        ≤ Real.sqrt (M ^ 2 * L) := Real.sqrt_le_sqrt
          (mul_le_mul (pow_le_pow_left₀ hp.le (hmax z y) 2) hlog hΓ0 (sq_nonneg _))
      _ = B := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM0]
  have hmeas : MeasurableSet {q : X × X | G.Gk s q.2 q.1 ≤ B} :=
    measurableSet_le ((G.Gk_meas s hs).comp measurable_swap) measurable_const
  exact (Measure.ae_ae_comm hmeas).mp h1

omit [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
private theorem kernel_time_derivative_shift [IsFiniteMeasure G.μ] {s t c M Md : ℝ}
    (hs : 0 < s) (hts : 0 < t - s)
    (hmass : ∀ t > 0, ∀ x, ∫ y, G.p t x y ∂G.μ = 1) (x y : X)
    (hgc : Continuous (fun z => G.p (t - s) z y - c))
    (hg1 : ∀ z, |G.p (t - s) z y - c| ≤ M + c)
    (hMd' : ∀ q ∈ Icc (s / 2) (3 * s / 2) ×ˢ (univ : Set (X × X)),
      ‖G.p' q.1 q.2.1 q.2.2‖ ≤ Md) :
    (∫ z, G.p' s x z * (G.p (t - s) z y - c) ∂G.μ) = G.p' t x y := by
  have hbound : ∀ z, ∀ r ∈ Ioo (s / 2) (3 * s / 2),
      ‖G.p' r x z * (G.p (t - s) z y - c)‖ ≤ Md * (M + c) := by
    intro z r hr
    have h1 : ‖G.p' r x z‖ ≤ Md := hMd' (r, x, z) ⟨⟨hr.1.le, hr.2.le⟩, mem_univ _⟩
    rw [norm_mul]
    exact mul_le_mul h1 (by rw [Real.norm_eq_abs]; exact hg1 z) (norm_nonneg _)
      ((norm_nonneg _).trans h1)
  have hΦ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := G.μ)
    (F := fun r z => G.p r x z * (G.p (t - s) z y - c))
    (F' := fun r z => G.p' r x z * (G.p (t - s) z y - c)) (x₀ := s)
    (bound := fun _ => Md * (M + c))
    (Ioo_mem_nhds (by linarith : s / 2 < s) (by linarith : s < 3 * s / 2))
    ((eventually_gt_nhds hs).mono fun r hr => ((G.p_cont hr x).mul hgc).aestronglyMeasurable)
    ((G.integrable s hs x).mul_bdd hgc.aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hg1 z))
    ((G.p'_cont hs x).mul hgc).aestronglyMeasurable
    (Eventually.of_forall fun z r hr => hbound z r hr) (integrable_const _)
    (Eventually.of_forall fun z r hr =>
      (G.hasDerivAt r (by linarith [hr.1]) x z).mul_const (G.p (t - s) z y - c))
  have hEq : (fun r => G.p (r + (t - s)) x y - c) =ᶠ[𝓝 s]
      fun r => ∫ z, G.p r x z * (G.p (t - s) z y - c) ∂G.μ := by
    filter_upwards [eventually_gt_nhds hs] with r hr
    exact (G.toGradientKernel.P_shift hr hts hmass c x y).symm
  have h0 : HasDerivAt (fun r => G.p (r + (t - s)) x y - c) (G.p' t x y) s := by
    have h1 := G.hasDerivAt (s + (t - s)) (by linarith) x y
    have h3 : HasDerivAt (fun r : ℝ => r + (t - s)) 1 s := (hasDerivAt_id' s).add_const (t - s)
    have h4 := (h1.comp s h3).sub_const c
    rw [show s + (t - s) = t by ring, mul_one] at h4
    exact h4
  exact (hΦ.2.congr_of_eventuallyEq hEq).unique h0

omit [GeodesicSpace X] in
/-- **Step 2 of Proposition `compact-abstract`** (eq. `abstract-compact-decay`), from the
spectral gap and the kernel inequality at the time `s`. -/
theorem kernel_decay {A Λ δ s lam : ℝ} (hs : 0 < s) (hδ : 0 ≤ δ) (_hlam : 0 ≤ lam)
    (hmass : ∀ t > 0, ∀ x, ∫ y, G.p t x y ∂G.μ = 1)
    (hLYs : ∀ x, ∀ᵐ y ∂G.μ, G.Γ (G.logp x s) y ≤ δ * G.logp' x s y + Λ + A / s)
    (hgap : G.toGradientKernel.SpectralGap lam) :
    ∃ C, 0 ≤ C ∧ G.toGradientKernel.KernelDecay (3 * s) lam C := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have : IsFiniteMeasure G.μ := ⟨isCompact_univ.measure_lt_top⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨0, le_rfl, fun t _ x => isEmptyElim x⟩
  -- extrema of `p_s`, bound of `∂ₛp_s`
  have hcs : Continuous (fun q : X × X => G.p s q.1 q.2) :=
    G.cont.comp_continuous (by fun_prop : Continuous fun q : X × X => ((s, q.1, q.2) : ℝ × X × X))
      (fun _ => ⟨hs, mem_univ _⟩)
  obtain ⟨q1, -, hq1⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcs.continuousOn
  obtain ⟨q2, -, hq2⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcs.continuousOn
  set m := G.p s q1.1 q1.2 with hmdef
  set M := G.p s q2.1 q2.2 with hMdef
  have hm : 0 < m := G.pos s hs _ _
  have hmin : ∀ x y, m ≤ G.p s x y := fun x y => hq1 (mem_univ (x, y))
  have hmax : ∀ x y, G.p s x y ≤ M := fun x y => hq2 (mem_univ (x, y))
  have hM0 : 0 ≤ M := hm.le.trans (hmin q2.1 q2.2 |>.trans (le_of_eq rfl))
  have hcs' : Continuous (fun q : X × X => G.p' s q.1 q.2) :=
    G.cont'.comp_continuous (by fun_prop : Continuous fun q : X × X => ((s, q.1, q.2) : ℝ × X × X))
      (fun _ => ⟨hs, mem_univ _⟩)
  obtain ⟨M1, hM1'⟩ := isCompact_univ.exists_bound_of_continuousOn hcs'.continuousOn
  have hM1 : ∀ x y, |G.p' s x y| ≤ M1 := fun x y => by
    simpa [Real.norm_eq_abs] using hM1' (x, y) (mem_univ _)
  have hM10 : 0 ≤ M1 := (abs_nonneg _).trans (hM1 q1.1 q1.2)
  -- `∂ₛp_r` bounded for `r ∈ [s/2, 3s/2]`
  have hKc : IsCompact (Icc (s / 2) (3 * s / 2) ×ˢ (univ : Set (X × X))) :=
    isCompact_Icc.prod isCompact_univ
  have hcd : ContinuousOn (fun q : ℝ × X × X => G.p' q.1 q.2.1 q.2.2)
      (Icc (s / 2) (3 * s / 2) ×ˢ (univ : Set (X × X))) :=
    G.cont'.mono fun q hq => ⟨lt_of_lt_of_le (by linarith : (0:ℝ) < s / 2) hq.1.1, mem_univ _⟩
  obtain ⟨Md, hMd'⟩ := hKc.exists_bound_of_continuousOn hcd
  -- the measure of `X`
  set μX := (G.μ univ).toReal with hμXdef
  have hμX : 0 < μX := by
    have hne : G.μ univ ≠ 0 := by
      intro h0
      have h00 : G.μ = 0 := Measure.measure_univ_eq_zero.mp h0
      have h1 := hmass s hs (Classical.arbitrary X)
      rw [h00, integral_zero_measure] at h1
      norm_num at h1
    exact ENNReal.toReal_pos hne (measure_ne_top _ _)
  set c := 1 / μX with hcdef
  have hc0 : 0 < c := by positivity
  set Q := (M + c) ^ 2 * μX with hQdef
  have hQ0 : 0 ≤ Q := by positivity
  -- the bound `G_s ≤ B`
  set L := max (δ * (M1 / m) + Λ + A / s) 0 with hLdef
  set B := M * Real.sqrt L with hBdef
  have hB0 : 0 ≤ B := mul_nonneg hM0 (Real.sqrt_nonneg _)
  have hGk : ∀ᵐ y ∂G.μ, ∀ᵐ z ∂G.μ, G.Gk s y z ≤ B :=
    G.gradient_bound_at_time hs hδ hm hM0 hM10 hmin hmax hM1 hLYs
  -- the constant
  set C := (B + M1) * ((Q + μX) / 2) * Real.exp (2 * lam * s) with hCdef
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun t ht x => ?_⟩
  have htpos : 0 < t := by linarith
  have hts : 0 < t - s := by linarith
  have hv : 0 < t - 2 * s := by linarith
  set η := Real.exp (-(lam * (t - 2 * s))) with hηdef
  have hη : 0 < η := Real.exp_pos _
  have hη2 : Real.exp (-(2 * lam * (t - 2 * s))) = η ^ 2 := by
    rw [hηdef, sq, ← Real.exp_add]; ring_nf
  have hηt : η = Real.exp (2 * lam * s) * Real.exp (-(lam * t)) := by
    rw [hηdef, ← Real.exp_add]; ring_nf
  -- the functions `g_b = p_{t-s}(·,b) - c`
  have key : ∀ b : X, Continuous (fun z => G.p (t - s) z b - c) ∧
      (∀ z, |G.p (t - s) z b - c| ≤ M + c) ∧
      ∫ z, |G.p (t - s) z b - c| ∂G.μ ≤ η * ((Q + μX) / 2) := by
    intro b
    have hgc : Continuous (fun z => G.p (t - s) z b - c) :=
      ((G.p_cont hts b).congr fun z => G.symm _ b z).sub continuous_const
    have hg1 : ∀ z, |G.p (t - s) z b - c| ≤ M + c := fun z => by
      have h1 := G.toGradientKernel.p_upper hs (by linarith : s < t - s) hmax hmass z b
      have h2 := G.pos _ hts z b
      rw [abs_le]; constructor <;> linarith
    refine ⟨hgc, hg1, ?_⟩
    -- the spectral gap
    set g0 : X → ℝ := fun w => G.p s b w - c with hg0
    have hg0c : Continuous g0 := (G.p_cont hs b).sub continuous_const
    have hg0b : ∀ w, |g0 w| ≤ M + c := fun w => by
      have := hmax b w; have := G.pos s hs b w
      simp only [hg0]; rw [abs_le]; constructor <;> linarith
    have hsq : ∀ (f : X → ℝ), Continuous f → (∀ w, |f w| ≤ M + c) →
        Integrable (fun w => f w ^ 2) G.μ ∧ ∫ w, f w ^ 2 ∂G.μ ≤ Q := by
      intro f hf hfb
      have hb2 : ∀ w, f w ^ 2 ≤ (M + c) ^ 2 := fun w => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hfb w) 2
      have hi : Integrable (fun w => f w ^ 2) G.μ :=
        (integrable_const ((M + c) ^ 2)).mono' (hf.pow 2).aestronglyMeasurable
          (Eventually.of_forall fun w => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hb2 w)
      refine ⟨hi, ?_⟩
      calc ∫ w, f w ^ 2 ∂G.μ ≤ ∫ _w, (M + c) ^ 2 ∂G.μ :=
            integral_mono hi (integrable_const _) hb2
        _ = Q := by rw [integral_const, smul_eq_mul, measureReal_def, hQdef]; ring
    obtain ⟨hg0i, hg0Q⟩ := hsq g0 hg0c hg0b
    have hmean : ∫ w, g0 w ∂G.μ = 0 := by
      simp only [hg0]
      rw [integral_sub (G.integrable s hs b) (integrable_const c), hmass s hs b, integral_const,
        smul_eq_mul, measureReal_def, ← hμXdef, hcdef]
      field_simp; ring
    have hgap' := hgap (t - 2 * s) hv g0 hg0c.measurable hg0i hmean
    have hPg : ∀ z, ∫ w, G.p (t - 2 * s) z w * g0 w ∂G.μ = G.p (t - s) z b - c := by
      intro z
      have e : (fun w => G.p (t - 2 * s) z w * g0 w) =
          fun w => G.p (t - 2 * s) z w * (G.p s w b - c) := by
        funext w; simp only [hg0]; rw [G.symm s b w]
      rw [e, G.toGradientKernel.P_shift hv hs hmass c z b, show t - 2 * s + s = t - s by ring]
    simp only [hPg] at hgap'
    obtain ⟨hgi, -⟩ := hsq _ hgc hg1
    have hgsq : ∫ z, (G.p (t - s) z b - c) ^ 2 ∂G.μ ≤ η ^ 2 * Q := by
      rw [← hη2]
      exact hgap'.trans (mul_le_mul_of_nonneg_left hg0Q (Real.exp_pos _).le)
    -- `|a| ≤ a²/(2η) + η/2`
    have hpt : ∀ z, |G.p (t - s) z b - c| ≤
        1 / (2 * η) * (G.p (t - s) z b - c) ^ 2 + η / 2 := fun z => by
      set a := G.p (t - s) z b - c
      have h1 : 0 ≤ (|a| - η) ^ 2 := sq_nonneg _
      have h2 : |a| ^ 2 = a ^ 2 := sq_abs a
      rw [div_mul_eq_mul_div, one_mul, div_add_div _ _ (by positivity) two_ne_zero,
        le_div_iff₀ (by positivity)]
      nlinarith
    calc ∫ z, |G.p (t - s) z b - c| ∂G.μ
        ≤ ∫ z, (1 / (2 * η) * (G.p (t - s) z b - c) ^ 2 + η / 2) ∂G.μ :=
          integral_mono ((integrable_const (M + c)).mono' hgc.abs.aestronglyMeasurable
            (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_abs]; exact hg1 z))
            ((hgi.const_mul _).add (integrable_const _)) hpt
      _ = 1 / (2 * η) * ∫ z, (G.p (t - s) z b - c) ^ 2 ∂G.μ + η / 2 * μX := by
          rw [integral_add (hgi.const_mul _) (integrable_const _), integral_const_mul,
            integral_const, smul_eq_mul, measureReal_def, ← hμXdef]; ring
      _ ≤ 1 / (2 * η) * (η ^ 2 * Q) + η / 2 * μX := by gcongr
      _ = η * ((Q + μX) / 2) := by field_simp
  have hK : 0 ≤ (Q + μX) / 2 * Real.exp (2 * lam * s) * Real.exp (-(lam * t)) := by positivity
  obtain ⟨hgcx, hg1x, hgIx⟩ := key x
  refine ⟨fun y => ?_, ?_⟩
  · -- the time derivative
    obtain ⟨hgc, hg1, hgI⟩ := key y
    have hgabs : Integrable (fun z => |G.p (t - s) z y - c|) G.μ :=
      (integrable_const (M + c)).mono' hgc.abs.aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_abs]; exact hg1 z)
    have hD := G.kernel_time_derivative_shift hs hts hmass x y hgc hg1 hMd'
    rw [← hD]
    calc |∫ z, G.p' s x z * (G.p (t - s) z y - c) ∂G.μ|
        ≤ ∫ z, |G.p' s x z * (G.p (t - s) z y - c)| ∂G.μ := abs_integral_le_integral_abs
      _ ≤ ∫ z, M1 * |G.p (t - s) z y - c| ∂G.μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _)
            (hgabs.const_mul M1) (Eventually.of_forall fun z => by
              beta_reduce; rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM1 x z) (abs_nonneg _))
      _ = M1 * ∫ z, |G.p (t - s) z y - c| ∂G.μ := integral_const_mul _ _
      _ ≤ M1 * (η * ((Q + μX) / 2)) := mul_le_mul_of_nonneg_left hgI hM10
      _ ≤ C * Real.exp (-(lam * t)) := by
          rw [hηt, hCdef]
          calc M1 * (Real.exp (2 * lam * s) * Real.exp (-(lam * t)) * ((Q + μX) / 2))
              = M1 * (((Q + μX) / 2) * Real.exp (2 * lam * s) * Real.exp (-(lam * t))) := by ring
            _ ≤ (B + M1) * (((Q + μX) / 2) * Real.exp (2 * lam * s) * Real.exp (-(lam * t))) :=
              mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB0) hK
            _ = _ := by ring
  · -- the gradient
    have hgabs : Integrable (fun z => |G.p (t - s) z x - c|) G.μ :=
      (integrable_const (M + c)).mono' hgcx.abs.aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_abs]; exact hg1x z)
    have hdom : ∀ᵐ y ∂G.μ.restrict univ, ∀ᵐ z ∂G.μ,
        |G.p (t - s) z x - c| * G.Gk s y z ≤ (M + c) * B := by
      filter_upwards [ae_restrict_of_ae hGk] with y hy
      filter_upwards [hy] with z hz
      calc |G.p (t - s) z x - c| * G.Gk s y z ≤ |G.p (t - s) z x - c| * B :=
            mul_le_mul_of_nonneg_left hz (abs_nonneg _)
        _ ≤ (M + c) * B := mul_le_mul_of_nonneg_right (hg1x z) hB0
    have hrep := G.grad_rep s hs (fun z => G.p (t - s) z x - c) hgcx.measurable ⟨M + c, hg1x⟩
      univ isOpen_univ isCompact_univ.isBounded (fun _ => (M + c) * B) (integrable_const _) hdom
    have hfun : (fun z => ∫ w, G.p s z w * (G.p (t - s) w x - c) ∂G.μ) =
        fun z => G.p t x z + -c := by
      funext z
      rw [G.toGradientKernel.P_shift hs hts hmass c z x, show s + (t - s) = t by ring,
        G.symm t z x]
      ring
    have hΓe : G.Γ (fun z => ∫ w, G.p s z w * (G.p (t - s) w x - c) ∂G.μ) = G.Γ (G.p t x) := by
      rw [hfun, G.Γ_add_const]
    have h2 := hrep.2
    rw [Measure.restrict_univ] at h2
    filter_upwards [h2, hGk] with y hy hyG
    rw [hΓe] at hy
    have hstep : ∫ w, |G.p (t - s) w x - c| * G.Gk s y w ∂G.μ ≤
        ∫ w, |G.p (t - s) w x - c| * B ∂G.μ := by
      by_cases hi : Integrable (fun w => |G.p (t - s) w x - c| * G.Gk s y w) G.μ
      · exact integral_mono_ae hi (hgabs.mul_const _)
          (hyG.mono fun w hw => mul_le_mul_of_nonneg_left hw (abs_nonneg _))
      · rw [integral_undef hi]
        exact integral_nonneg fun w => mul_nonneg (abs_nonneg _) hB0
    calc Real.sqrt (G.Γ (G.p t x) y) ≤ ∫ w, |G.p (t - s) w x - c| * G.Gk s y w ∂G.μ := hy
      _ ≤ ∫ w, |G.p (t - s) w x - c| * B ∂G.μ := hstep
      _ = B * ∫ w, |G.p (t - s) w x - c| ∂G.μ := by rw [integral_mul_const]; ring
      _ ≤ B * (η * ((Q + μX) / 2)) := mul_le_mul_of_nonneg_left hgIx hB0
      _ ≤ C * Real.exp (-(lam * t)) := by
          rw [hηt, hCdef]
          calc B * (Real.exp (2 * lam * s) * Real.exp (-(lam * t)) * ((Q + μX) / 2))
              = B * (((Q + μX) / 2) * Real.exp (2 * lam * s) * Real.exp (-(lam * t))) := by ring
            _ ≤ (B + M1) * (((Q + μX) / 2) * Real.exp (2 * lam * s) * Real.exp (-(lam * t))) :=
              mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM10) hK
            _ = _ := by ring

omit [GeodesicSpace X] in
/-- **Proposition `compact-abstract`(a)** from the spectral gap (Steps 1–3): on a compact space
with `P_t1 = 1`, the kernel inequality for `0 < t ≤ t₀` and `SpectralGap λ`, `λ > 0`, give
`LY(A', 0, δ)`. -/
theorem compact_abstract_a_spectral {A Λ δ t0 lam : ℝ} (hA : 0 ≤ A) (hΛ : 0 ≤ Λ) (hδ : 0 ≤ δ)
    (ht0 : 0 < t0)
    (hsmall : ∀ t, 0 < t → t ≤ t0 → ∀ x : X, G.Floc univ (G.logp x t) ∧
      ∀ᵐ y ∂G.μ, G.Γ (G.logp x t) y ≤ δ * G.logp' x t y + Λ + A / t)
    (hFloc : ∀ t > 0, ∀ x : X, G.Floc univ (G.logp x t))
    (hmass : ∀ t > 0, ∀ x, ∫ y, G.p t x y ∂G.μ = 1)
    (hlam : 0 < lam) (hgap : G.toGradientKernel.SpectralGap lam) :
    ∃ A', 0 ≤ A' ∧ G.LY A' 0 δ := by
  have hs : 0 < t0 / 4 := by positivity
  obtain ⟨C, hC, hdec⟩ := G.kernel_decay hs hδ hlam.le hmass
    (fun x => (hsmall (t0 / 4) hs (by linarith) x).2) hgap
  rw [show 3 * (t0 / 4) = 3 * t0 / 4 by ring] at hdec
  exact G.toGradientKernel.compact_abstract_a hA hΛ hδ ht0 hsmall hFloc hmass hlam hC hdec

end TKernel

end LiYau
