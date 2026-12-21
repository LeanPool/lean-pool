/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.FirstVariation

/-!
# Pointwise oscillation (paper, proof of Lemma `ana-local-PI`, Steps 1–2)

For `B = B(o,r)` with `Λ r² ≤ 1`, `T = r²`, `m₀ = (2^{A/δ} e^{(δ+1/δ)/2})⁻¹`,
`λ = 1 + 4(1+2√A)/m₀`, and `f ∈ 𝓕_loc(U)` with `U ⊇ \bar B(o, λr)`, we prove that for
almost every `x, y ∈ B`,
`(m₀/2) |f(x) - f(y)| ≤ ∫ (K_T(x,z) + K_T(y,z)) 1_{λB}(z) √Γ(f)(z) dμ(z)`,
which is (pointwise-oscillation).
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric

namespace LiYau



/-- `m₀ = 2^{-A/δ} e^{-(δ+1/δ)/2}` (paper (common-lower-bound)). -/
noncomputable def m0 (A δ : ℝ) : ℝ := (2 ^ (A / δ) * Real.exp ((δ + 1 / δ) / 2))⁻¹

/-- `λ = 1 + 4(1+2√A)/m₀`. -/
noncomputable def lam (A δ : ℝ) : ℝ := 1 + 4 * (1 + 2 * Real.sqrt A) / m0 A δ

lemma m0_pos (A δ : ℝ) : 0 < m0 A δ :=
  inv_pos.mpr (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.exp_pos _))

lemma lam_sub_one (A δ : ℝ) : 0 < lam A δ - 1 := by
  unfold lam
  have h2 : 0 < 4 * (1 + 2 * Real.sqrt A) / m0 A δ := div_pos (by positivity) (m0_pos A δ)
  linarith

/-- The cutoff `χ = (1 - d(·, B(o,r))/ℓ)₊`. -/
noncomputable def cutoff {X : Type*} [MetricSpace X] (o : X) (r ℓ : ℝ) (z : X) : ℝ :=
  max (1 - infDist z (ball o r) / ℓ) 0

section cutoff

variable {X : Type*} [MetricSpace X] {o : X} {r ℓ : ℝ}

lemma cutoff_lip (hℓ : 0 < ℓ) : LipschitzWith (Real.toNNReal (1 / ℓ)) (cutoff o r ℓ) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  have hl := (lipschitz_infDist_pt (s := ball o r)).dist_le_mul w z
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_comm] at hl
  change |max (1 - infDist z (ball o r) / ℓ) 0 - max (1 - infDist w (ball o r) / ℓ) 0| ≤ _
  calc |max (1 - infDist z (ball o r) / ℓ) 0 - max (1 - infDist w (ball o r) / ℓ) 0|
      ≤ |(1 - infDist z (ball o r) / ℓ) - (1 - infDist w (ball o r) / ℓ)| :=
        abs_max_sub_max_le_abs _ _ _
    _ = |infDist w (ball o r) - infDist z (ball o r)| / ℓ := by
        rw [show (1 - infDist z (ball o r) / ℓ) - (1 - infDist w (ball o r) / ℓ) =
          (infDist w (ball o r) - infDist z (ball o r)) / ℓ by ring, abs_div, abs_of_pos hℓ]
    _ ≤ dist z w / ℓ := div_le_div_of_nonneg_right hl hℓ.le
    _ = 1 / ℓ * dist z w := by ring

lemma cutoff_mem (hℓ : 0 < ℓ) (z : X) : 0 ≤ cutoff o r ℓ z ∧ cutoff o r ℓ z ≤ 1 := by
  refine ⟨le_max_right _ _, max_le ?_ zero_le_one⟩
  have : 0 ≤ infDist z (ball o r) / ℓ := div_nonneg infDist_nonneg hℓ.le
  linarith

lemma cutoff_one {z : X} (hz : z ∈ ball o r) : cutoff o r ℓ z = 1 := by
  simp [cutoff, infDist_zero_of_mem hz]

lemma support_cutoff (hr : 0 < r) (hℓ : 0 < ℓ) :
    Function.support (cutoff o r ℓ) ⊆ ball o (r + ℓ) := by
  intro z hz
  have h1 : 0 < 1 - infDist z (ball o r) / ℓ := by
    by_contra hc
    exact hz (max_eq_right (not_lt.mp hc))
  have h2 : infDist z (ball o r) < ℓ := by
    rw [lt_sub_iff_add_lt, zero_add, div_lt_one hℓ] at h1; exact h1
  obtain ⟨w, hw, hzw⟩ := (infDist_lt_iff ⟨o, mem_ball_self hr⟩).mp h2
  rw [mem_ball] at hw ⊢
  linarith [dist_triangle z w o]

lemma tsupport_cutoff (hr : 0 < r) (hℓ : 0 < ℓ) :
    tsupport (cutoff o r ℓ) ⊆ closedBall o (r + ℓ) :=
  (closure_mono (support_cutoff hr hℓ)).trans closure_ball_subset_closedBall

lemma hasCompactSupport_cutoff [ProperSpace X] (hr : 0 < r) (hℓ : 0 < ℓ) :
    HasCompactSupport (cutoff o r ℓ) :=
  (isCompact_closedBall o (r + ℓ)).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_cutoff hr hℓ)

lemma cutoff_continuous (hℓ : 0 < ℓ) : Continuous (cutoff o r ℓ) :=
  (cutoff_lip hℓ).continuous

/-- The test functions `h_{a,b} = χ min(b-a, (f-a)₊)`. -/
noncomputable def hab (o : X) (r ℓ : ℝ) (f : X → ℝ) (a b : ℝ) (z : X) : ℝ :=
  cutoff o r ℓ z * min (b - a) (max (f z - a) 0)


end cutoff

namespace PoincareKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : PoincareKernel X)

omit [ProperSpace X] in
/-- Paper (common-lower-bound): for `x ∈ B(o,r)` and `Λ r² ≤ 1`,
`m₀ p_{r²/2}(o,z) ≤ p_{r²}(x,z)`. -/
lemma common_lower {A Λ δ : ℝ} (hδ : 0 < δ) (hLY : G.LY A Λ δ) {o x : X} {r : ℝ} (hr : 0 < r)
    (hΛr : Λ * r ^ 2 ≤ 1) (hx : x ∈ ball o r) (z : X) :
    m0 A δ * G.p (r ^ 2 / 2) o z ≤ G.p (r ^ 2) x z := by
  have hT : 0 < r ^ 2 := by positivity
  have h := G.kernel_harnack_of_LY hδ hLY (by positivity : 0 < r ^ 2 / 2)
    (by linarith : r ^ 2 / 2 < r ^ 2) o x z
  have hd : dist o x ^ 2 < r ^ 2 := by
    have h0 := dist_nonneg (x := o) (y := x)
    have h1 : dist o x < r := by rw [dist_comm]; exact hx
    nlinarith
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hT.ne',
    show r ^ 2 - r ^ 2 / 2 = r ^ 2 / 2 by ring] at h
  have k1 : Λ * (r ^ 2 / 2) / δ ≤ 1 / δ / 2 := by
    calc Λ * (r ^ 2 / 2) / δ = (Λ * r ^ 2) / (2 * δ) := by ring
      _ ≤ 1 / (2 * δ) := div_le_div_of_nonneg_right hΛr (by positivity)
      _ = 1 / δ / 2 := by ring
  have k2 : δ * dist o x ^ 2 / (4 * (r ^ 2 / 2)) ≤ δ / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hd.le hδ.le]
  have hE : Λ * (r ^ 2 / 2) / δ + δ * dist o x ^ 2 / (4 * (r ^ 2 / 2)) ≤ (δ + 1 / δ) / 2 := by
    linarith
  have hM : 0 < 2 ^ (A / δ) * Real.exp ((δ + 1 / δ) / 2) :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.exp_pos _)
  have hle : G.p (r ^ 2 / 2) o z ≤
      G.p (r ^ 2) x z * (2 ^ (A / δ) * Real.exp ((δ + 1 / δ) / 2)) := by
    refine h.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE)
      (Real.rpow_nonneg (by norm_num) _)) (G.pos _ hT x z).le
  change (2 ^ (A / δ) * Real.exp ((δ + 1 / δ) / 2))⁻¹ * G.p (r ^ 2 / 2) o z ≤ G.p (r ^ 2) x z
  calc (2 ^ (A / δ) * Real.exp ((δ + 1 / δ) / 2))⁻¹ * G.p (r ^ 2 / 2) o z
      ≤ (2 ^ (A / δ) * Real.exp ((δ + 1 / δ) / 2))⁻¹ *
          (G.p (r ^ 2) x z * (2 ^ (A / δ) * Real.exp ((δ + 1 / δ) / 2))) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hM.le)
    _ = G.p (r ^ 2) x z := by
        rw [mul_comm (G.p (r ^ 2) x z), ← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]

omit [ProperSpace X] [GeodesicSpace X] in
lemma KT_aemeas (A Λ δ T : ℝ) (x : X) : AEMeasurable (G.KT A Λ δ T x) G.μ := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  exact (ENNReal.measurable_ofReal.comp_aemeasurable (G.Hk_aemeas A Λ δ T x)).lintegral_prod_left'

/-- The single-pair estimate of Step 2: if `x, y ∈ B`, `f(x) ≤ a < b ≤ f(y)`, and the first
variation bound holds at `x` and `y` for `h_{a,b}`, then
`(m₀/2)(b-a) ≤ ∫ (K_T(x,·) + K_T(y,·)) 1_{λB} √Γ(f)`. -/
theorem osc_pair {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ)
    {o : X} {r : ℝ} (hr : 0 < r) (hΛr : Λ * r ^ 2 ≤ 1)
    {f : X → ℝ} (hfm : Measurable f) {U : Set X} (hU : IsOpen U) (hf : G.Floc U f)
    (hUB : closedBall o (lam A δ * r) ⊆ U) {x y : X} (hx : x ∈ ball o r) (hy : y ∈ ball o r)
    {a b : ℝ} (hab' : a < b) (hfx : f x ≤ a) (hfy : b ≤ f y)
    (hFVx : ENNReal.ofReal |∫ z, G.p (r ^ 2) x z * hab o r ((lam A δ - 1) * r) f a b z ∂G.μ -
        hab o r ((lam A δ - 1) * r) f a b x| ≤
      ∫⁻ z, G.KT A Λ δ (r ^ 2) x z *
        ENNReal.ofReal (Real.sqrt (G.Γ (hab o r ((lam A δ - 1) * r) f a b) z)) ∂G.μ)
    (hFVy : ENNReal.ofReal |∫ z, G.p (r ^ 2) y z * hab o r ((lam A δ - 1) * r) f a b z ∂G.μ -
        hab o r ((lam A δ - 1) * r) f a b y| ≤
      ∫⁻ z, G.KT A Λ δ (r ^ 2) y z *
        ENNReal.ofReal (Real.sqrt (G.Γ (hab o r ((lam A δ - 1) * r) f a b) z)) ∂G.μ) :
    ENNReal.ofReal (m0 A δ / 2 * (b - a)) ≤
      ∫⁻ z, (G.KT A Λ δ (r ^ 2) x z + G.KT A Λ δ (r ^ 2) y z) *
        ENNReal.ofReal ((ball o (lam A δ * r)).indicator (fun z => Real.sqrt (G.Γ f z)) z)
        ∂G.μ := by
  set ℓ := (lam A δ - 1) * r with hℓdef
  have hℓ : 0 < ℓ := mul_pos (lam_sub_one A δ) hr
  have hm0 := m0_pos A δ
  have hT : 0 < r ^ 2 := by positivity
  set Δ := b - a with hΔ
  have hΔ0 : 0 < Δ := sub_pos.mpr hab'
  set h := hab o r ℓ f a b with hh
  have hrℓ : r + ℓ = lam A δ * r := by rw [hℓdef]; ring
  obtain ⟨-, hgrad⟩ := G.test_fn f U hU hf (cutoff o r ℓ) (Real.toNNReal (1 / ℓ))
    (cutoff_lip hℓ) (cutoff_mem hℓ) (hasCompactSupport_cutoff hr hℓ)
    ((tsupport_cutoff hr hℓ).trans (by rw [hrℓ]; exact hUB)) a Δ hΔ0.le
  -- values and bounds of `h`
  have hcont : Continuous (cutoff o r ℓ) := cutoff_continuous hℓ
  have hhm : Measurable h := by
    change Measurable fun z => cutoff o r ℓ z * min (b - a) (max (f z - a) 0)
    exact hcont.measurable.mul (measurable_const.min ((hfm.sub measurable_const).max
      measurable_const))
  have hh0 : ∀ z, 0 ≤ h z ∧ h z ≤ Δ := by
    intro z
    obtain ⟨c0, c1⟩ := cutoff_mem (o := o) (r := r) hℓ z
    have m1 : 0 ≤ min Δ (max (f z - a) 0) := le_min hΔ0.le (le_max_right _ _)
    have m2 : min Δ (max (f z - a) 0) ≤ Δ := min_le_left _ _
    change 0 ≤ cutoff o r ℓ z * min Δ (max (f z - a) 0) ∧
      cutoff o r ℓ z * min Δ (max (f z - a) 0) ≤ Δ
    exact ⟨mul_nonneg c0 m1, by nlinarith⟩
  have hhx : h x = 0 := by
    change cutoff o r ℓ x * min Δ (max (f x - a) 0) = 0
    rw [max_eq_right (by linarith), min_eq_right hΔ0.le, mul_zero]
  have hhy : h y = Δ := by
    change cutoff o r ℓ y * min Δ (max (f y - a) 0) = Δ
    rw [cutoff_one hy, one_mul, max_eq_left (by linarith), min_eq_left (by linarith)]
  -- integrability
  have hpI : ∀ w : X, ∀ t > 0, Integrable (fun z => G.p t w z * h z) G.μ := by
    intro w t ht
    refine ((G.integrable t ht w).mul_const Δ).mono'
      ((G.p_cont ht w).measurable.mul hhm).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (G.pos t ht w z).le (hh0 z).1)]
    exact mul_le_mul_of_nonneg_left (hh0 z).2 (G.pos t ht w z).le
  have hT2 : 0 < r ^ 2 / 2 := by positivity
  have hcons_y := (G.moment hA hΛ hδ hLY hT y).1
  have hcons_o := (G.moment hA hΛ hδ hLY hT2 o).1
  -- Step 2: the lower bound `m₀ Δ ≤ (P_T h(x) - h(x)) + (h(y) - P_T h(y))`
  have hlx : m0 A δ * ∫ z, G.p (r ^ 2 / 2) o z * h z ∂G.μ ≤ ∫ z, G.p (r ^ 2) x z * h z ∂G.μ := by
    rw [← integral_const_mul]
    refine integral_mono ((hpI o _ hT2).const_mul _) (hpI x _ hT) fun z => ?_
    change m0 A δ * (G.p (r ^ 2 / 2) o z * h z) ≤ G.p (r ^ 2) x z * h z
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (G.common_lower hδ hLY hr hΛr hx z) (hh0 z).1
  have hly : m0 A δ * (Δ - ∫ z, G.p (r ^ 2 / 2) o z * h z ∂G.μ) ≤
      Δ - ∫ z, G.p (r ^ 2) y z * h z ∂G.μ := by
    have e1 : Δ - ∫ z, G.p (r ^ 2) y z * h z ∂G.μ =
        ∫ z, G.p (r ^ 2) y z * (Δ - h z) ∂G.μ := by
      rw [show (fun z => G.p (r ^ 2) y z * (Δ - h z)) =
          fun z => G.p (r ^ 2) y z * Δ - G.p (r ^ 2) y z * h z from
          funext fun z => by ring, integral_sub ((G.integrable _ hT y).mul_const Δ) (hpI y _ hT),
        integral_mul_const, hcons_y, one_mul]
    have e2 : Δ - ∫ z, G.p (r ^ 2 / 2) o z * h z ∂G.μ =
        ∫ z, G.p (r ^ 2 / 2) o z * (Δ - h z) ∂G.μ := by
      rw [show (fun z => G.p (r ^ 2 / 2) o z * (Δ - h z)) =
          fun z => G.p (r ^ 2 / 2) o z * Δ - G.p (r ^ 2 / 2) o z * h z from
          funext fun z => by ring, integral_sub ((G.integrable _ hT2 o).mul_const Δ) (hpI o _ hT2),
        integral_mul_const, hcons_o, one_mul]
    rw [e1, e2, ← integral_const_mul]
    have hI1 : Integrable (fun z => G.p (r ^ 2 / 2) o z * (Δ - h z)) G.μ := by
      have := ((G.integrable _ hT2 o).mul_const Δ).sub (hpI o _ hT2)
      refine this.congr (Eventually.of_forall fun z => ?_)
      simp only [Pi.sub_apply]; ring
    have hI2 : Integrable (fun z => G.p (r ^ 2) y z * (Δ - h z)) G.μ := by
      have := ((G.integrable _ hT y).mul_const Δ).sub (hpI y _ hT)
      refine this.congr (Eventually.of_forall fun z => ?_)
      simp only [Pi.sub_apply]; ring
    refine integral_mono (hI1.const_mul _) hI2 fun z => ?_
    change m0 A δ * (G.p (r ^ 2 / 2) o z * (Δ - h z)) ≤ G.p (r ^ 2) y z * (Δ - h z)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (G.common_lower hδ hLY hr hΛr hy z)
      (by linarith [(hh0 z).2])
  have hreal : m0 A δ * Δ ≤ |∫ z, G.p (r ^ 2) x z * h z ∂G.μ - h x| +
      |∫ z, G.p (r ^ 2) y z * h z ∂G.μ - h y| := by
    rw [hhx, hhy, sub_zero]
    have := le_abs_self (∫ z, G.p (r ^ 2) x z * h z ∂G.μ)
    have := neg_abs_le (∫ z, G.p (r ^ 2) y z * h z ∂G.μ - Δ)
    nlinarith
  -- the gradient bound inside the first variation
  set g : X → ℝ := (ball o (lam A δ * r)).indicator (fun z => Real.sqrt (G.Γ f z)) with hg
  have hgrad' : ∀ᵐ z ∂G.μ, ENNReal.ofReal (Real.sqrt (G.Γ h z)) ≤
      ENNReal.ofReal (g z) + ENNReal.ofReal (Δ * (1 / ℓ)) := by
    filter_upwards [hgrad] with z hz0
    have hz : Real.sqrt (G.Γ h z) ≤ (Function.support (cutoff o r ℓ)).indicator
        (fun z => Real.sqrt (G.Γ f z)) z + Δ * (Real.toNNReal (1 / ℓ) : ℝ) := hz0
    rw [← ENNReal.ofReal_add (Set.indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) _)
      (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hind : (Function.support (cutoff o r ℓ)).indicator (fun z => Real.sqrt (G.Γ f z)) z ≤
        g z := by
      rw [hg]
      exact Set.indicator_le_indicator_of_subset ((support_cutoff hr hℓ).trans
        (subset_of_eq (by rw [hrℓ]))) (fun _ => Real.sqrt_nonneg _) z
    rw [Real.coe_toNNReal _ (by positivity)] at hz
    linarith
  have hKbound : ∀ w : X, ∫⁻ z, G.KT A Λ δ (r ^ 2) w z ∂G.μ ≤
      ENNReal.ofReal ((1 + 2 * Real.sqrt A) * r) := by
    intro w
    refine (G.KT_lintegral hA hΛ hδ hLY hT w).trans (ENNReal.ofReal_le_ofReal ?_)
    have hsΛ : Real.sqrt Λ * r ≤ 1 := by
      have : Real.sqrt (Λ * r ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; exact hΛr
      rwa [Real.sqrt_mul hΛ, Real.sqrt_sq hr.le] at this
    rw [Real.sqrt_mul hA.le, Real.sqrt_sq hr.le]
    nlinarith
  have hside : ∀ w : X, ENNReal.ofReal |∫ z, G.p (r ^ 2) w z * h z ∂G.μ - h w| ≤
      ∫⁻ z, G.KT A Λ δ (r ^ 2) w z * ENNReal.ofReal (Real.sqrt (G.Γ h z)) ∂G.μ →
      ENNReal.ofReal |∫ z, G.p (r ^ 2) w z * h z ∂G.μ - h w| ≤
      ∫⁻ z, G.KT A Λ δ (r ^ 2) w z * ENNReal.ofReal (g z) ∂G.μ +
        ENNReal.ofReal (m0 A δ * Δ / 4) := by
    intro w hw
    refine hw.trans ?_
    calc ∫⁻ z, G.KT A Λ δ (r ^ 2) w z * ENNReal.ofReal (Real.sqrt (G.Γ h z)) ∂G.μ
        ≤ ∫⁻ z, (G.KT A Λ δ (r ^ 2) w z * ENNReal.ofReal (g z) +
            G.KT A Λ δ (r ^ 2) w z * ENNReal.ofReal (Δ * (1 / ℓ))) ∂G.μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hgrad'] with z hz
          rw [← mul_add]
          exact mul_le_mul' le_rfl hz
      _ = ∫⁻ z, G.KT A Λ δ (r ^ 2) w z * ENNReal.ofReal (g z) ∂G.μ +
            (∫⁻ z, G.KT A Λ δ (r ^ 2) w z ∂G.μ) * ENNReal.ofReal (Δ * (1 / ℓ)) := by
          rw [lintegral_add_right' _ ((G.KT_aemeas A Λ δ _ w).mul_const _),
            lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∫⁻ z, G.KT A Λ δ (r ^ 2) w z * ENNReal.ofReal (g z) ∂G.μ +
            ENNReal.ofReal ((1 + 2 * Real.sqrt A) * r) * ENNReal.ofReal (Δ * (1 / ℓ)) :=
          add_le_add le_rfl (mul_le_mul' (hKbound w) le_rfl)
      _ = ∫⁻ z, G.KT A Λ δ (r ^ 2) w z * ENNReal.ofReal (g z) ∂G.μ +
            ENNReal.ofReal (m0 A δ * Δ / 4) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [hℓdef]
          have hl : lam A δ - 1 = 4 * (1 + 2 * Real.sqrt A) / m0 A δ := by unfold lam; ring
          have h1 := hr.ne'
          have h2 := hm0.ne'
          have h3 : (1 + 2 * Real.sqrt A) ≠ 0 := by positivity
          rw [hl]
          field_simp
  have hx' := hside x hFVx
  have hy' := hside y hFVy
  have hsum : ENNReal.ofReal (m0 A δ * Δ) ≤
      (∫⁻ z, G.KT A Λ δ (r ^ 2) x z * ENNReal.ofReal (g z) ∂G.μ +
        ∫⁻ z, G.KT A Λ δ (r ^ 2) y z * ENNReal.ofReal (g z) ∂G.μ) +
        ENNReal.ofReal (m0 A δ * Δ / 2) := by
    calc ENNReal.ofReal (m0 A δ * Δ)
        ≤ ENNReal.ofReal (|∫ z, G.p (r ^ 2) x z * h z ∂G.μ - h x| +
            |∫ z, G.p (r ^ 2) y z * h z ∂G.μ - h y|) := ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal |∫ z, G.p (r ^ 2) x z * h z ∂G.μ - h x| +
            ENNReal.ofReal |∫ z, G.p (r ^ 2) y z * h z ∂G.μ - h y| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ (∫⁻ z, G.KT A Λ δ (r ^ 2) x z * ENNReal.ofReal (g z) ∂G.μ +
            ENNReal.ofReal (m0 A δ * Δ / 4)) +
          (∫⁻ z, G.KT A Λ δ (r ^ 2) y z * ENNReal.ofReal (g z) ∂G.μ +
            ENNReal.ofReal (m0 A δ * Δ / 4)) := add_le_add hx' hy'
      _ = _ := by
          rw [show m0 A δ * Δ / 2 = m0 A δ * Δ / 4 + m0 A δ * Δ / 4 by ring,
            ENNReal.ofReal_add (by positivity) (by positivity)]
          ring
  have hsplit : ENNReal.ofReal (m0 A δ * Δ) =
      ENNReal.ofReal (m0 A δ / 2 * Δ) + ENNReal.ofReal (m0 A δ * Δ / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  rw [hsplit] at hsum
  have hfin := ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hsum
  refine hfin.trans (le_of_eq ?_)
  have hgm : Measurable g := (G.Γ_measurable f).sqrt.indicator measurableSet_ball
  have hAE : AEMeasurable (fun z => G.KT A Λ δ (r ^ 2) x z * ENNReal.ofReal (g z)) G.μ :=
    (G.KT_aemeas A Λ δ (r ^ 2) x).mul (ENNReal.measurable_ofReal.comp hgm).aemeasurable
  rw [← lintegral_add_left' hAE]
  refine lintegral_congr fun z => ?_
  ring

/-- The first-variation bounds at `x` for all rational truncation levels. -/
def FVall (A Λ δ : ℝ) (o : X) (r : ℝ) (f : X → ℝ) (x : X) : Prop :=
  ∀ q : ℚ × ℚ, (q.1 : ℝ) < q.2 →
    ENNReal.ofReal |∫ z, G.p (r ^ 2) x z * hab o r ((lam A δ - 1) * r) f q.1 q.2 z ∂G.μ -
        hab o r ((lam A δ - 1) * r) f q.1 q.2 x| ≤
      ∫⁻ z, G.KT A Λ δ (r ^ 2) x z *
        ENNReal.ofReal (Real.sqrt (G.Γ (hab o r ((lam A δ - 1) * r) f q.1 q.2) z)) ∂G.μ

/-- Ordered case of (pointwise-oscillation). -/
theorem osc_ordered {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ)
    {o : X} {r : ℝ} (hr : 0 < r) (hΛr : Λ * r ^ 2 ≤ 1)
    {f : X → ℝ} (hfm : Measurable f) {U : Set X} (hU : IsOpen U) (hf : G.Floc U f)
    (hUB : closedBall o (lam A δ * r) ⊆ U) {x y : X} (hx : x ∈ ball o r) (hy : y ∈ ball o r)
    (hQx : G.FVall A Λ δ o r f x) (hQy : G.FVall A Λ δ o r f y) (hlt : f x < f y) :
    ENNReal.ofReal (m0 A δ / 2 * (f y - f x)) ≤
      ∫⁻ z, (G.KT A Λ δ (r ^ 2) x z + G.KT A Λ δ (r ^ 2) y z) *
        ENNReal.ofReal ((ball o (lam A δ * r)).indicator (fun z => Real.sqrt (G.Γ f z)) z)
        ∂G.μ := by
  set D := f y - f x with hD
  have hD0 : 0 < D := sub_pos.mpr hlt
  have hm0 := m0_pos A δ
  have ht : ∀ t : ℝ, 0 < t → t < D → ENNReal.ofReal (m0 A δ / 2 * t) ≤
      ∫⁻ z, (G.KT A Λ δ (r ^ 2) x z + G.KT A Λ δ (r ^ 2) y z) *
        ENNReal.ofReal ((ball o (lam A δ * r)).indicator (fun z => Real.sqrt (G.Γ f z)) z)
        ∂G.μ := by
    intro t ht0 htD
    set η := (D - t) / 2 with hη
    have hη0 : 0 < η := by rw [hη]; linarith
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show f x < f x + η by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show f y - η < f y by linarith)
    have hab' : (a : ℝ) < b := by linarith
    have hP := G.osc_pair hA hΛ hδ hLY hr hΛr hfm hU hf hUB hx hy hab' ha1.le hb2.le
      (hQx (a, b) hab') (hQy (a, b) hab')
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hP
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  set t : ℕ → ℝ := fun n => D - D / 2 * (1 / ((n : ℝ) + 1)) with htdef
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
  have hle1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
  have hlim : Tendsto (fun n => ENNReal.ofReal (m0 A δ / 2 * t n)) atTop
      (𝓝 (ENNReal.ofReal (m0 A δ / 2 * D))) := by
    have h1 : Tendsto t atTop (𝓝 (D - D / 2 * 0)) :=
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _)
    rw [mul_zero, sub_zero] at h1
    exact (ENNReal.continuous_ofReal.tendsto _).comp (h1.const_mul _)
  refine le_of_tendsto hlim (Eventually.of_forall fun n => ht (t n) ?_ ?_)
  · have := hle1 n; have := hpos n; simp only [htdef]; nlinarith
  · have := hpos n; simp only [htdef]; nlinarith

/-- Paper (pointwise-oscillation): for almost every `x, y ∈ B(o,r)`,
`(m₀/2)|f(x) - f(y)| ≤ ∫ (K_T(x,z) + K_T(y,z)) 1_{λB}(z) √Γ(f)(z) dμ(z)`, `T = r²`. -/
theorem pointwise_oscillation {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (hLY : G.LY A Λ δ) {o : X} {r : ℝ} (hr : 0 < r) (hΛr : Λ * r ^ 2 ≤ 1)
    {f : X → ℝ} (hfm : Measurable f) {U : Set X} (hU : IsOpen U) (hf : G.Floc U f)
    (hUB : closedBall o (lam A δ * r) ⊆ U) :
    ∀ᵐ x ∂G.μ, ∀ᵐ y ∂G.μ, x ∈ ball o r → y ∈ ball o r →
      ENNReal.ofReal (m0 A δ / 2 * |f x - f y|) ≤
        ∫⁻ z, (G.KT A Λ δ (r ^ 2) x z + G.KT A Λ δ (r ^ 2) y z) *
          ENNReal.ofReal ((ball o (lam A δ * r)).indicator (fun z => Real.sqrt (G.Γ f z)) z)
          ∂G.μ := by
  have hℓ : 0 < (lam A δ - 1) * r := mul_pos (lam_sub_one A δ) hr
  have hT : 0 < r ^ 2 := by positivity
  have hrℓ : r + (lam A δ - 1) * r = lam A δ * r := by ring
  have hQ : ∀ᵐ x ∂G.μ, G.FVall A Λ δ o r f x := by
    unfold FVall
    rw [ae_all_iff]
    intro q
    by_cases hq : (q.1 : ℝ) < q.2
    · have hFd := (G.test_fn f U hU hf (cutoff o r ((lam A δ - 1) * r)) _ (cutoff_lip hℓ)
        (cutoff_mem hℓ) (hasCompactSupport_cutoff hr hℓ)
        ((tsupport_cutoff hr hℓ).trans (by rw [hrℓ]; exact hUB)) q.1 ((q.2 : ℝ) - q.1)
        (sub_pos.mpr hq).le).1
      filter_upwards [G.first_variation_F hA hΛ hδ hLY hFd hT] with x hx _
      exact hx
    · exact Eventually.of_forall fun x h => absurd h hq
  filter_upwards [hQ] with x hx
  filter_upwards [hQ] with y hy
  intro hxB hyB
  rcases lt_trichotomy (f x) (f y) with hlt | heq | hgt
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
    exact G.osc_ordered hA hΛ hδ hLY hr hΛr hfm hU hf hUB hxB hyB hx hy hlt
  · rw [heq, sub_self, abs_zero, mul_zero, ENNReal.ofReal_zero]
    exact bot_le
  · rw [abs_of_pos (sub_pos.mpr hgt)]
    have := G.osc_ordered hA hΛ hδ hLY hr hΛr hfm hU hf hUB hyB hxB hy hx hgt
    refine this.trans (le_of_eq ?_)
    refine lintegral_congr fun z => ?_
    rw [add_comm (G.KT A Λ δ (r ^ 2) y z)]

end PoincareKernel

end LiYau
