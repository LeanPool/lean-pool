/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.TheoremB

/-!
# Theorem B(b) for all times (paper, Section 4.6, `sec:proof-B`, Step 4: from small to large times)

Iteration of `quasiBE_short` along `t = n s`, `Λ s ≤ 1`, for bounded Borel `f ∈ 𝓕_loc(X)`.
* `P_meas`, `P_bound`, `P_semigroup`: `P_t f` is Borel, `|P_t f| ≤ sup|f|`, `P_s P_r f = P_{s+r} f`;
* `lintegral_semigroup`: `∫ p_s(x,y) ∫ p_r(y,z) h(z) = ∫ p_{s+r}(x,z) h(z)` for `h ≥ 0`;
* `quasiBE_iter`: `√Γ(P_{ns} f) ≤ K₀ⁿ P_{ns}√Γ(f)` for `Λ s ≤ 1`;
* `quasiBE`: Theorem B(b), `√Γ(P_t f) ≤ K₀^{max(1,⌈Λt⌉)} P_t √Γ(f)`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau



namespace GradientKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : GradientKernel X)

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
lemma p_joint {t : ℝ} (ht : 0 < t) : Continuous fun q : X × X => G.p t q.1 q.2 :=
  G.cont.comp_continuous (by fun_prop : Continuous fun q : X × X => ((t, q.1, q.2) : ℝ × X × X))
    (fun _ => ⟨ht, mem_univ _⟩)

omit [ProperSpace X] [GeodesicSpace X] in
theorem P_meas {t : ℝ} (ht : 0 < t) {f : X → ℝ} (hfm : Measurable f) :
    Measurable fun x => ∫ y, G.p t x y * f y ∂G.μ := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have h : StronglyMeasurable (Function.uncurry fun x y => G.p t x y * f y) :=
    ((G.p_joint ht).measurable.mul (hfm.comp measurable_snd)).stronglyMeasurable
  exact (h.integral_prod_right (ν := G.μ)).measurable

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
theorem P_bound {t : ℝ} (ht : 0 < t) {f : X → ℝ} {Mf : ℝ} (hMf : ∀ z, |f z| ≤ Mf) (x : X) :
    |∫ y, G.p t x y * f y ∂G.μ| ≤ Mf := by
  have hM : 0 ≤ Mf := (abs_nonneg _).trans (hMf x)
  have hpi := G.integrable t ht x
  calc |∫ y, G.p t x y * f y ∂G.μ| ≤ ∫ y, |G.p t x y * f y| ∂G.μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, Mf * G.p t x y ∂G.μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _)
          (hpi.const_mul Mf) (Eventually.of_forall fun y => ?_)
        change |G.p t x y * f y| ≤ Mf * G.p t x y
        rw [abs_mul, abs_of_pos (G.pos t ht x y), mul_comm]
        exact mul_le_mul_of_nonneg_right (hMf y) (G.pos t ht x y).le
    _ = Mf * ∫ y, G.p t x y ∂G.μ := integral_const_mul _ _
    _ ≤ Mf * 1 := mul_le_mul_of_nonneg_left (G.mass_le_one t ht x) hM
    _ = Mf := mul_one _

omit [ProperSpace X] [GeodesicSpace X] in
/-- `p_s(x,·) p_r(·,z)` is integrable (product of two `L²` functions). -/
lemma integrable_pp {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (x z : X) :
    Integrable (fun y => G.p s x y * G.p r y z) G.μ := by
  have h1 := G.sq_integrable s hs x
  have h2 := G.sq_integrable r hr z
  refine ((h1.add h2).div_const 2).mono' ?_ (Eventually.of_forall fun y => ?_)
  · exact ((G.p_cont hs x).measurable.mul
      ((G.p_joint hr).measurable.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, G.symm r y z, abs_mul, abs_of_pos (G.pos s hs x y),
      abs_of_pos (G.pos r hr z y)]
    change G.p s x y * G.p r z y ≤ (G.p s x y ^ 2 + G.p r z y ^ 2) / 2
    nlinarith [sq_nonneg (G.p s x y - G.p r z y)]

omit [ProperSpace X] [GeodesicSpace X] in
/-- Semigroup property of `P` on bounded Borel functions. -/
theorem P_semigroup {s r : ℝ} (hs : 0 < s) (hr : 0 < r) {f : X → ℝ} (hfm : Measurable f)
    {Mf : ℝ} (hMf : ∀ z, |f z| ≤ Mf) (x : X) :
    ∫ y, G.p s x y * (∫ z, G.p r y z * f z ∂G.μ) ∂G.μ = ∫ z, G.p (s + r) x z * f z ∂G.μ := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have hM : 0 ≤ Mf := (abs_nonneg _).trans (hMf x)
  set F : X → X → ℝ := fun y z => G.p s x y * (G.p r y z * f z) with hF
  have hFm : Measurable (Function.uncurry F) :=
    ((G.p_cont hs x).measurable.comp measurable_fst).mul
      ((G.p_joint hr).measurable.mul (hfm.comp measurable_snd))
  have hFi : Integrable (Function.uncurry F) (G.μ.prod G.μ) := by
    refine (integrable_prod_iff hFm.aestronglyMeasurable).mpr ⟨Eventually.of_forall fun y => ?_, ?_⟩
    · exact (show Integrable (fun z => G.p s x y * (G.p r y z * f z)) G.μ from
        ((G.integrable r hr y).mul_bdd hfm.aestronglyMeasurable
          (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hMf z)).const_mul _)
    · refine ((G.integrable s hs x).const_mul Mf).mono' ?_ (Eventually.of_forall fun y => ?_)
      · exact (hFm.norm.stronglyMeasurable.integral_prod_right' (ν := G.μ)).aestronglyMeasurable
      · have hp := G.pos s hs x y
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        calc ∫ z, ‖F y z‖ ∂G.μ ≤ ∫ z, G.p s x y * Mf * G.p r y z ∂G.μ := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                ((G.integrable r hr y).const_mul _) (Eventually.of_forall fun z => ?_)
              simp only [hF, Real.norm_eq_abs, abs_mul, abs_of_pos hp, abs_of_pos (G.pos r hr y z)]
              have := hMf z
              have h0 := (G.pos r hr y z).le
              nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hp.le h0)]
          _ = G.p s x y * Mf * ∫ z, G.p r y z ∂G.μ := integral_const_mul _ _
          _ ≤ G.p s x y * Mf * 1 :=
              mul_le_mul_of_nonneg_left (G.mass_le_one r hr y) (mul_nonneg hp.le hM)
          _ = Mf * G.p s x y := by ring
  calc ∫ y, G.p s x y * (∫ z, G.p r y z * f z ∂G.μ) ∂G.μ = ∫ y, ∫ z, F y z ∂G.μ ∂G.μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [hF]; rw [integral_const_mul]
    _ = ∫ z, ∫ y, F y z ∂G.μ ∂G.μ := integral_integral_swap hFi
    _ = ∫ z, G.p (s + r) x z * f z ∂G.μ := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [hF]
        rw [G.semigroup s hs r hr x z, ← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only; ring

end GradientKernel

namespace TKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : TKernel X)

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
lemma p_joint {t : ℝ} (ht : 0 < t) : Continuous fun q : X × X => G.p t q.1 q.2 :=
  G.toGradientKernel.p_joint ht

omit [ProperSpace X] [GeodesicSpace X] in
theorem P_meas {t : ℝ} (ht : 0 < t) {f : X → ℝ} (hfm : Measurable f) :
    Measurable fun x => ∫ y, G.p t x y * f y ∂G.μ :=
  G.toGradientKernel.P_meas ht hfm

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
theorem P_bound {t : ℝ} (ht : 0 < t) {f : X → ℝ} {Mf : ℝ} (hMf : ∀ z, |f z| ≤ Mf) (x : X) :
    |∫ y, G.p t x y * f y ∂G.μ| ≤ Mf :=
  G.toGradientKernel.P_bound ht hMf x

omit [ProperSpace X] [GeodesicSpace X] in
lemma integrable_pp {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (x z : X) :
    Integrable (fun y => G.p s x y * G.p r y z) G.μ :=
  G.toGradientKernel.integrable_pp hs hr x z

omit [ProperSpace X] [GeodesicSpace X] in
theorem P_semigroup {s r : ℝ} (hs : 0 < s) (hr : 0 < r) {f : X → ℝ} (hfm : Measurable f)
    {Mf : ℝ} (hMf : ∀ z, |f z| ≤ Mf) (x : X) :
    ∫ y, G.p s x y * (∫ z, G.p r y z * f z ∂G.μ) ∂G.μ = ∫ z, G.p (s + r) x z * f z ∂G.μ :=
  G.toGradientKernel.P_semigroup hs hr hfm hMf x

omit [ProperSpace X] [GeodesicSpace X] in
/-- Semigroup property for nonnegative functions, in `ℝ≥0∞`. -/
theorem lintegral_semigroup {s r : ℝ} (hs : 0 < s) (hr : 0 < r) {h : X → ℝ≥0∞}
    (hh : Measurable h) (x : X) :
    ∫⁻ y, ENNReal.ofReal (G.p s x y) * ∫⁻ z, ENNReal.ofReal (G.p r y z) * h z ∂G.μ ∂G.μ =
      ∫⁻ z, ENNReal.ofReal (G.p (s + r) x z) * h z ∂G.μ := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have hm : Measurable (Function.uncurry fun y z =>
      ENNReal.ofReal (G.p s x y) * (ENNReal.ofReal (G.p r y z) * h z)) :=
    (ENNReal.measurable_ofReal.comp ((G.p_cont hs x).measurable.comp measurable_fst)).mul
      ((ENNReal.measurable_ofReal.comp (G.p_joint hr).measurable).mul (hh.comp measurable_snd))
  calc ∫⁻ y, ENNReal.ofReal (G.p s x y) * ∫⁻ z, ENNReal.ofReal (G.p r y z) * h z ∂G.μ ∂G.μ
      = ∫⁻ y, ∫⁻ z, ENNReal.ofReal (G.p s x y) * (ENNReal.ofReal (G.p r y z) * h z) ∂G.μ ∂G.μ := by
        refine lintegral_congr fun y => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ z, ∫⁻ y, ENNReal.ofReal (G.p s x y) * (ENNReal.ofReal (G.p r y z) * h z) ∂G.μ ∂G.μ :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ z, ENNReal.ofReal (G.p (s + r) x z) * h z ∂G.μ := by
        refine lintegral_congr fun z => ?_
        have e : ∀ y, ENNReal.ofReal (G.p s x y) * (ENNReal.ofReal (G.p r y z) * h z) =
            ENNReal.ofReal (G.p s x y * G.p r y z) * h z := fun y => by
          rw [ENNReal.ofReal_mul (G.pos s hs x y).le, mul_assoc]
        simp_rw [e]
        have hmy : Measurable fun y => ENNReal.ofReal (G.p s x y * G.p r y z) :=
          ENNReal.measurable_ofReal.comp ((G.p_cont hs x).measurable.mul
            ((G.p_joint hr).measurable.comp (measurable_id.prodMk measurable_const)))
        rw [lintegral_mul_const _ hmy,
          ← ofReal_integral_eq_lintegral_ofReal (G.integrable_pp hs hr x z)
            (Eventually.of_forall fun y => mul_nonneg (G.pos s hs x y).le (G.pos r hr y z).le),
          ← G.semigroup s hs r hr x z]

theorem KB0_ne_top (A δ θ : ℝ) : KB0 A δ θ ≠ ⊤ := by
  unfold KB0
  finiteness

variable [BorelSpace X]

/-- Iteration of the short-time estimate: for `Λs ≤ 1` and `n ≥ 0`,
`√Γ(P_{(n+1)s} f) ≤ K₀^{n+1} P_{(n+1)s} √Γ(f)` a.e. -/
theorem quasiBE_iter {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    {s : ℝ} (hs : 0 < s) (hΛs : Λ * s ≤ 1) {f : X → ℝ} (hfm : Measurable f)
    (hfF : G.Floc univ f) {Mf : ℝ} (hMf : ∀ z, |f z| ≤ Mf) (n : ℕ) :
    ∀ᵐ x ∂G.μ, ENNReal.ofReal (Real.sqrt
        (G.Γ (fun z => ∫ y, G.p (((n : ℝ) + 1) * s) z y * f y ∂G.μ) x)) ≤
      KB0 A δ θ ^ (n + 1) * ∫⁻ y, ENNReal.ofReal (G.p (((n : ℝ) + 1) * s) x y) *
        ENNReal.ofReal (Real.sqrt (G.Γ f y)) ∂G.μ := by
  have hT : ∀ m : ℕ, 0 < ((m : ℝ) + 1) * s := fun m => mul_pos (by positivity) hs
  have hTs : ∀ m : ℕ, (((m + 1 : ℕ) : ℝ) + 1) * s = s + ((m : ℝ) + 1) * s := fun m => by
    push_cast; ring
  -- `P_{T(m+1)} f = P_s (P_{T m} f)`
  have hPP : ∀ m : ℕ, (fun z => ∫ y, G.p s z y * (∫ w, G.p (((m : ℝ) + 1) * s) y w * f w ∂G.μ) ∂G.μ)
      = fun z => ∫ w, G.p ((((m + 1 : ℕ) : ℝ) + 1) * s) z w * f w ∂G.μ := by
    intro m; funext z; rw [hTs m]; exact G.P_semigroup hs (hT m) hfm hMf z
  have hgm : ∀ m : ℕ, Measurable fun y => ∫ w, G.p (((m : ℝ) + 1) * s) y w * f w ∂G.μ :=
    fun m => G.P_meas (hT m) hfm
  have hgb : ∀ m : ℕ, ∀ y, |∫ w, G.p (((m : ℝ) + 1) * s) y w * f w ∂G.μ| ≤ Mf :=
    fun m y => G.P_bound (hT m) hMf y
  have hgF : ∀ m : ℕ, G.Floc univ fun y => ∫ w, G.p (((m : ℝ) + 1) * s) y w * f w ∂G.μ := by
    intro m
    cases m with
    | zero =>
      have e : ((((0 : ℕ) : ℝ) + 1) * s) = s := by push_cast; ring
      rw [e]; exact G.floc_P hA hΛ hδ hθ hθ4 hθA hLY hs hΛs hfm hMf
    | succ k =>
      rw [← hPP k]
      exact G.floc_P hA hΛ hδ hθ hθ4 hθA hLY hs hΛs (hgm k) (hgb k)
  have hK := KB_eq A δ θ hs
  have hΓm : Measurable fun y => ENNReal.ofReal (Real.sqrt (G.Γ f y)) :=
    ENNReal.measurable_ofReal.comp (G.Γ_measurable f).sqrt
  induction n with
  | zero =>
    have e : ((((0 : ℕ) : ℝ) + 1) * s) = s := by push_cast; ring
    rw [e, pow_one, ← hK]
    exact G.quasiBE_short hA hΛ hδ hθ hθ4 hθA hLY hs hΛs hfm hfF hMf
  | succ m ih =>
    have h1 := G.quasiBE_short hA hΛ hδ hθ hθ4 hθA hLY hs hΛs (hgm m) (hgF m) (hgb m)
    rw [hPP m, hK] at h1
    filter_upwards [h1] with x hx
    refine hx.trans ?_
    calc KB0 A δ θ * ∫⁻ y, ENNReal.ofReal (G.p s x y) * ENNReal.ofReal (Real.sqrt
          (G.Γ (fun y => ∫ w, G.p (((m : ℝ) + 1) * s) y w * f w ∂G.μ) y)) ∂G.μ
        ≤ KB0 A δ θ * ∫⁻ y, ENNReal.ofReal (G.p s x y) * (KB0 A δ θ ^ (m + 1) *
          ∫⁻ z, ENNReal.ofReal (G.p (((m : ℝ) + 1) * s) y z) *
            ENNReal.ofReal (Real.sqrt (G.Γ f z)) ∂G.μ) ∂G.μ := by
          refine mul_le_mul' le_rfl (lintegral_mono_ae ?_)
          filter_upwards [ih] with y hy
          exact mul_le_mul' le_rfl hy
      _ = KB0 A δ θ * (KB0 A δ θ ^ (m + 1) * ∫⁻ y, ENNReal.ofReal (G.p s x y) *
          ∫⁻ z, ENNReal.ofReal (G.p (((m : ℝ) + 1) * s) y z) *
            ENNReal.ofReal (Real.sqrt (G.Γ f z)) ∂G.μ ∂G.μ) := by
          congr 1
          rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (KB0_ne_top A δ θ))]
          refine lintegral_congr fun y => ?_
          ring
      _ = KB0 A δ θ ^ (m + 1 + 1) * ∫⁻ z, ENNReal.ofReal
          (G.p ((((m + 1 : ℕ) : ℝ) + 1) * s) x z) * ENNReal.ofReal (Real.sqrt (G.Γ f z)) ∂G.μ := by
          rw [G.lintegral_semigroup hs (hT m) hΓm x, hTs m, pow_succ]; ring

/-- **Theorem B(b)** (quasi Bakry–Émery estimate) for bounded Borel `f ∈ 𝓕_loc(X)`:
for every `t > 0`, `√Γ(P_t f) ≤ K₀^{N+1} P_t √Γ(f)` a.e., with `N = ⌈Λt⌉`
(so `K₀^{N+1} ≤ max(1,K₀)^{2 + Λt}`, the form `C e^{CΛt}` of the paper). -/
theorem quasiBE {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    {t : ℝ} (ht : 0 < t) {f : X → ℝ} (hfm : Measurable f)
    (hfF : G.Floc univ f) {Mf : ℝ} (hMf : ∀ z, |f z| ≤ Mf) :
    ∀ᵐ x ∂G.μ, ENNReal.ofReal (Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * f y ∂G.μ) x)) ≤
      KB0 A δ θ ^ (⌈Λ * t⌉₊ + 1) * ∫⁻ y, ENNReal.ofReal (G.p t x y) *
        ENNReal.ofReal (Real.sqrt (G.Γ f y)) ∂G.μ := by
  set N := ⌈Λ * t⌉₊ with hN
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set s := t / ((N : ℝ) + 1) with hsdef
  have hs : 0 < s := div_pos ht hN1
  have hΛs : Λ * s ≤ 1 := by
    rw [hsdef, mul_div_assoc', div_le_one hN1]
    have := Nat.le_ceil (Λ * t); linarith
  have hts : ((N : ℝ) + 1) * s = t := by rw [hsdef]; field_simp
  have := G.quasiBE_iter hA hΛ hδ hθ hθ4 hθA hLY hs hΛs hfm hfF hMf N
  rwa [hts] at this

/-- The constant `C = max(c², log c)`, `c = max(1, K₀)`, of Theorem B(b) in the form `C e^{CΛt}`. -/
noncomputable def CB (A δ θ : ℝ) : ℝ :=
  max (max 1 (KB0 A δ θ).toReal ^ 2) (Real.log (max 1 (KB0 A δ θ).toReal))

lemma pow_le_exp (A δ θ : ℝ) {Λ t : ℝ} (hΛt : 0 ≤ Λ * t) :
    KB0 A δ θ ^ (⌈Λ * t⌉₊ + 1) ≤ ENNReal.ofReal (CB A δ θ * Real.exp (CB A δ θ * (Λ * t))) := by
  set c := max 1 (KB0 A δ θ).toReal with hc
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc0 : 0 < c := by linarith
  have hlog : 0 ≤ Real.log c := Real.log_nonneg hc1
  have hK : KB0 A δ θ ≤ ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_toReal (KB0_ne_top A δ θ)]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hN : (⌈Λ * t⌉₊ : ℝ) < Λ * t + 1 := Nat.ceil_lt_add_one hΛt
  have h1 : c ^ (⌈Λ * t⌉₊ + 1) ≤ c ^ 2 * Real.exp (Real.log c * (Λ * t)) := by
    have e1 : c ^ (⌈Λ * t⌉₊ + 1) = Real.exp (((⌈Λ * t⌉₊ + 1 : ℕ) : ℝ) * Real.log c) := by
      rw [Real.exp_natCast_mul, Real.exp_log hc0]
    have e2 : c ^ 2 * Real.exp (Real.log c * (Λ * t)) = Real.exp ((Λ * t + 2) * Real.log c) := by
      rw [show (Λ * t + 2) * Real.log c = 2 * Real.log c + Real.log c * (Λ * t) by ring,
        Real.exp_add, show (2 : ℝ) * Real.log c = ((2 : ℕ) : ℝ) * Real.log c by norm_num,
        Real.exp_natCast_mul, Real.exp_log hc0]
    rw [e1, e2]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hlog)
    push_cast; linarith
  have hC1 : c ^ 2 ≤ CB A δ θ := le_max_left _ _
  have hC2 : Real.log c ≤ CB A δ θ := le_max_right _ _
  have h2 : c ^ 2 * Real.exp (Real.log c * (Λ * t)) ≤ CB A δ θ * Real.exp (CB A δ θ * (Λ * t)) :=
    mul_le_mul hC1 (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC2 hΛt))
      (Real.exp_pos _).le (by nlinarith)
  calc KB0 A δ θ ^ (⌈Λ * t⌉₊ + 1) ≤ ENNReal.ofReal c ^ (⌈Λ * t⌉₊ + 1) := pow_le_pow_left hK _
    _ = ENNReal.ofReal (c ^ (⌈Λ * t⌉₊ + 1)) := (ENNReal.ofReal_pow hc0.le _).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (h1.trans h2)

/-- **Theorem B(b)** in the form of the paper: `√Γ(P_t f) ≤ C e^{CΛt} P_t √Γ(f)` a.e. for every
`t > 0`, with `C = CB(A,δ,θ)`, for bounded Borel `f ∈ 𝓕_loc(X)`. -/
theorem theoremB {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    {t : ℝ} (ht : 0 < t) {f : X → ℝ} (hfm : Measurable f)
    (hfF : G.Floc univ f) {Mf : ℝ} (hMf : ∀ z, |f z| ≤ Mf) :
    ∀ᵐ x ∂G.μ, ENNReal.ofReal (Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * f y ∂G.μ) x)) ≤
      ENNReal.ofReal (CB A δ θ * Real.exp (CB A δ θ * (Λ * t))) *
        ∫⁻ y, ENNReal.ofReal (G.p t x y) * ENNReal.ofReal (Real.sqrt (G.Γ f y)) ∂G.μ := by
  filter_upwards [G.quasiBE hA hΛ hδ hθ hθ4 hθA hLY ht hfm hfF hMf] with x hx
  exact hx.trans (mul_le_mul' (pow_le_exp A δ θ (mul_nonneg hΛ ht.le)) le_rfl)

end TKernel

end LiYau
