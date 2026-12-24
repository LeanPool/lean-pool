/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.TheoremBLarge
public import LeanPool.LiYau.Characterization

/-!
# Theorem C: the implications from (i)

Condition (i) at the scale `R₀` is `LY(A, A/R₀², δ)`.
* `smoothing`: Corollary `SD-LY`, `‖√Γ(P_t g)‖_∞ ≤ √(Λ + A/t) ‖g‖_∞` for bounded Borel `g`
  with compact support (via Lemma `kernel-gradient`(c) and `G_t ≤ H_t`).
* `i_to_VD`, `i_to_wBE`: (i) ⇒ (iii).
* `i_to_qBE`: (i) ⇒ (v) (for bounded Borel `f ∈ 𝓕_loc(X)`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau



namespace GradientKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] (G : GradientKernel X)

/-- `√Γ(p_t(y,·)) ≤ H_t(y,·)` a.e. (chain rule and (ana-LY)). -/
lemma sqrtΓ_le_H {A Λ δ : ℝ} (hLY : G.LY A Λ δ) {t : ℝ} (ht : 0 < t) (y : X) :
    ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (G.p t y) z) ≤
      Real.sqrt (G.p t y z * (G.p t y z * (δ * (G.p' t y z / G.p t y z) + Λ + A / t))) := by
  filter_upwards [G.chain_log t ht y, (hLY t ht y).2] with z e2 e3
  have e3' : G.Γ (fun w => Real.log (G.p t y w)) z ≤
      δ * (G.p' t y z / G.p t y z) + Λ + A / t := e3
  rw [e2]
  apply Real.sqrt_le_sqrt
  calc G.p t y z ^ 2 * G.Γ (fun w => Real.log (G.p t y w)) z
      ≤ G.p t y z ^ 2 * (δ * (G.p' t y z / G.p t y z) + Λ + A / t) :=
        mul_le_mul_of_nonneg_left e3' (sq_nonneg _)
    _ = G.p t y z * (G.p t y z * (δ * (G.p' t y z / G.p t y z) + Λ + A / t)) := by ring

end GradientKernel

namespace TKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : TKernel X)

/-- The explicit form of `H_t(z,y) = √(p (p q))`. -/
noncomputable def Hx (G : TKernel X) (A Λ δ t : ℝ) (z y : X) : ℝ :=
  Real.sqrt (G.p t z y * (G.p t z y * (δ * (G.p' t z y / G.p t z y) + Λ + A / t)))

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
lemma Hx_joint (A Λ δ : ℝ) {t : ℝ} (ht : 0 < t) :
    Continuous fun q : X × X => G.Hx A Λ δ t q.2 q.1 := by
  have hp : Continuous fun q : X × X => G.p t q.2 q.1 := (G.p_joint ht).comp continuous_swap
  have hp' : Continuous fun q : X × X => G.p' t q.2 q.1 :=
    G.cont'.comp_continuous
      (by fun_prop : Continuous fun q : X × X => ((t, q.2, q.1) : ℝ × X × X))
      (fun _ => ⟨ht, mem_univ _⟩)
  have hne : ∀ q : X × X, G.p t q.2 q.1 ≠ 0 := fun q => (G.pos t ht q.2 q.1).ne'
  unfold Hx
  exact (hp.mul (hp.mul (((continuous_const.mul (hp'.div hp hne)).add continuous_const).add
    continuous_const))).sqrt

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
lemma Hx_cont (A Λ δ : ℝ) {t : ℝ} (ht : 0 < t) (z : X) :
    Continuous fun y : X => G.Hx A Λ δ t z y := by
  have hp : Continuous fun y : X => G.p t z y := G.toGradientKernel.p_cont ht z
  have hp' : Continuous fun y : X => G.p' t z y := G.toGradientKernel.p'_cont ht z
  have hne : ∀ y : X, G.p t z y ≠ 0 := fun y => (G.pos t ht z y).ne'
  unfold Hx
  exact (hp.mul (hp.mul (((continuous_const.mul (hp'.div hp hne)).add continuous_const).add
    continuous_const))).sqrt

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
lemma Hx_eq {A Λ δ t : ℝ} (ht : 0 < t) (z y : X) :
    Real.sqrt (G.p t y z * (G.p t y z * (δ * (G.p' t y z / G.p t y z) + Λ + A / t))) =
      G.Hx A Λ δ t z y := by
  unfold Hx
  rw [G.symm t z y, G.toGradientKernel.p'_symm' ht z y]

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
lemma Hx_nonneg {A Λ δ t : ℝ} (z y : X) : 0 ≤ G.Hx A Λ δ t z y := by
  unfold Hx; exact Real.sqrt_nonneg _

attribute [irreducible] Hx

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
lemma Gk_le_Hk_aux {A Λ δ : ℝ} (hLY : G.LY A Λ δ) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ y ∂G.μ, ∀ᵐ z ∂G.μ, G.Gk t z y ≤ G.Hx A Λ δ t z y := by
  filter_upwards [G.Gk_version t ht] with y hy
  filter_upwards [hy, G.toGradientKernel.sqrtΓ_le_H hLY ht y] with z e1 e2
  have hfun : (fun w => G.p t w y) = G.p t y := funext fun w => G.symm t w y
  calc G.Gk t z y = Real.sqrt (G.Γ (G.p t y) z) := by rw [e1, hfun]
    _ ≤ _ := e2
    _ = G.Hx A Λ δ t z y := G.Hx_eq ht z y

omit [ProperSpace X] [GeodesicSpace X] in
/-- `G_t(z,y) ≤ H_t(z,y)` for a.e. `z`, a.e. `y` (paper (gradient-H) and Fubini). -/
theorem Gk_le_Hk {A Λ δ : ℝ} (hLY : G.LY A Λ δ) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ z ∂G.μ, ∀ᵐ y ∂G.μ, G.Gk t z y ≤ G.Hx A Λ δ t z y := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have hmeas : MeasurableSet {q : X × X | G.Gk t q.2 q.1 ≤ G.Hx A Λ δ t q.2 q.1} :=
    measurableSet_le ((G.Gk_meas t ht).comp measurable_swap)
      (G.Hx_joint A Λ δ ht).measurable
  exact (Measure.ae_ae_comm hmeas).mp (G.Gk_le_Hk_aux hLY ht)

omit [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
/-- `∫ H_t(z,y) dμ(y) ≤ √(Λ + A/t)` in the explicit form. -/
lemma Hx_integral {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ)
    {t : ℝ} (ht : 0 < t) (z : X) :
    Integrable (G.Hx A Λ δ t z) G.μ ∧ ∫ y, G.Hx A Λ δ t z y ∂G.μ ≤ Real.sqrt (Λ + A / t) := by
  have h := G.toGradientKernel.Hk_integral hA hΛ hδ hLY ht z
  have e : G.toGradientKernel.Hk A Λ δ t z = G.Hx A Λ δ t z := by
    funext y
    unfold Hx GradientKernel.Hk GradientKernel.q HeatKernelSpace.logp'
    rfl
  rw [e] at h
  exact h

omit [GeodesicSpace X] in
/-- **Corollary `SD-LY`**: for bounded Borel `g` with compact support and `t > 0`,
`√Γ(P_t g) ≤ √(Λ + A/t) sup|g|` a.e. -/
theorem smoothing {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ)
    {t : ℝ} (ht : 0 < t) {g : X → ℝ} (hgm : Measurable g) {M : ℝ} (hM : ∀ y, |g y| ≤ M)
    (hgc : HasCompactSupport g) :
    ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
      Real.sqrt (Λ + A / t) * M := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have hHGk := G.Gk_le_Hk hLY ht
  have hnn := G.Gk_nonneg ht
  refine SolClass.ae_of_balls G.μ one_pos fun o => ?_
  -- integrable domination on `B(o,1)`
  have hK : IsCompact (tsupport g ×ˢ closedBall o 1) := hgc.prod (isCompact_closedBall o 1)
  obtain ⟨Cb, hCb⟩ := hK.exists_bound_of_continuousOn (G.Hx_joint A Λ δ ht).continuousOn
  set F : X → ℝ := fun y => M * max Cb 0 * (tsupport g).indicator (fun _ => (1 : ℝ)) y with hF
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM o)
  have hFi : Integrable F G.μ :=
    ((integrable_indicator_iff (isClosed_tsupport g).measurableSet).mpr
      (integrableOn_const hgc.measure_lt_top.ne)).const_mul _
  have hdom : ∀ᵐ z ∂G.μ.restrict (ball o 1), ∀ᵐ y ∂G.μ, |g y| * G.Gk t z y ≤ F y := by
    filter_upwards [ae_restrict_of_ae hHGk, ae_restrict_mem measurableSet_ball] with z hz hzB
    filter_upwards [hz] with y hy
    by_cases hyK : y ∈ tsupport g
    · have hH0 : 0 ≤ G.Hx A Λ δ t z y := G.Hx_nonneg z y
      have hb := hCb (y, z) ⟨hyK, ball_subset_closedBall hzB⟩
      rw [Real.norm_eq_abs, abs_of_nonneg hH0] at hb
      change |g y| * G.Gk t z y ≤ M * max Cb 0 * (tsupport g).indicator (fun _ => (1 : ℝ)) y
      rw [Set.indicator_of_mem hyK, mul_one]
      calc |g y| * G.Gk t z y ≤ |g y| * G.Hx A Λ δ t z y :=
            mul_le_mul_of_nonneg_left hy (abs_nonneg _)
        _ ≤ M * max Cb 0 := mul_le_mul (hM y) (hb.trans (le_max_left _ _)) hH0 hM0
    · change |g y| * G.Gk t z y ≤ M * max Cb 0 * (tsupport g).indicator (fun _ => (1 : ℝ)) y
      rw [image_eq_zero_of_notMem_tsupport hyK, abs_zero, zero_mul]
      exact mul_nonneg (mul_nonneg hM0 (le_max_right _ _))
        (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hrep := (G.grad_rep t ht g hgm ⟨M, hM⟩ (ball o 1) isOpen_ball isBounded_ball F hFi
    hdom).2
  filter_upwards [hrep, ae_restrict_of_ae hHGk, ae_restrict_of_ae hnn] with z hz hzH hzn
  obtain ⟨hHi, hHle⟩ := G.Hx_integral hA hΛ hδ hLY ht z
  have hGm : Measurable fun y => G.Gk t z y :=
    (G.Gk_meas t ht).comp (measurable_const.prodMk measurable_id)
  have hI : Integrable (fun y => |g y| * G.Gk t z y) G.μ := by
    refine (hHi.const_mul M).mono' (hgm.abs.mul hGm).aestronglyMeasurable ?_
    filter_upwards [hzH, hzn] with y h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) h2)]
    exact mul_le_mul (hM y) h1 h2 hM0
  calc Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z)
      ≤ ∫ y, |g y| * G.Gk t z y ∂G.μ := hz
    _ ≤ ∫ y, M * G.Hx A Λ δ t z y ∂G.μ := by
        refine integral_mono_ae hI (hHi.const_mul M) ?_
        filter_upwards [hzH, hzn] with y h1 h2
        exact mul_le_mul (hM y) h1 h2 hM0
    _ = M * ∫ y, G.Hx A Λ δ t z y ∂G.μ := integral_const_mul _ _
    _ ≤ M * Real.sqrt (Λ + A / t) := mul_le_mul_of_nonneg_left hHle hM0
    _ = Real.sqrt (Λ + A / t) * M := mul_comm _ _

/-- **(i) ⇒ (iii), doubling**: `LY(A, A/R₀², δ)` gives `V(x,2r) ≤ C V(x,r)` for `0 < r ≤ R₀`,
with `C = vg(A,δ,θ; 2, 2√A)`. -/
theorem i_to_VD {A δ θ R0 : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hR0 : 0 < R0) (hLY : G.LY A (A / R0 ^ 2) δ)
    (x : X) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R0) :
    G.μ (ball x (2 * r)) ≤ ENNReal.ofReal (vg A δ θ 2 (2 * Real.sqrt A)) * G.μ (ball x r) := by
  have hΛ : 0 ≤ A / R0 ^ 2 := by positivity
  refine G.toBKernel.toPoincareKernel.vol_le hA hΛ hδ hθ hθA hLY x hr (by linarith) ?_ ?_
  · rw [mul_div_assoc, div_self hr.ne', mul_one]
  · rw [Real.sqrt_div' _ (sq_nonneg R0), Real.sqrt_sq hR0.le]
    rw [div_mul_eq_mul_div, div_le_iff₀ hR0]
    nlinarith [Real.sqrt_nonneg A]

omit [GeodesicSpace X] in
/-- **(i) ⇒ (iii), weak Bakry–Émery**: for `0 < t ≤ R₀²` and bounded Borel `g` with compact
support, `‖√Γ(P_t g)‖_∞ ≤ √(2A)/√t ‖g‖_∞`. -/
theorem i_to_wBE {A δ R0 : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hR0 : 0 < R0)
    (hLY : G.LY A (A / R0 ^ 2) δ) {t : ℝ} (ht : 0 < t) (htR : t ≤ R0 ^ 2) {g : X → ℝ}
    (hgm : Measurable g) {M : ℝ} (hM : ∀ y, |g y| ≤ M) (hgc : HasCompactSupport g) :
    ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
      Real.sqrt (2 * A) / Real.sqrt t * M := by
  have hΛ : 0 ≤ A / R0 ^ 2 := by positivity
  filter_upwards [G.smoothing hA hΛ hδ hLY ht hgm hM hgc] with z hz
  refine hz.trans (mul_le_mul_of_nonneg_right ?_ ((abs_nonneg _).trans (hM z)))
  rw [← Real.sqrt_div' _ ht.le]
  refine Real.sqrt_le_sqrt ?_
  have : A / R0 ^ 2 ≤ A / t := div_le_div_of_nonneg_left hA.le ht htR
  have e : 2 * A / t = A / t + A / t := by ring
  linarith

variable [BorelSpace X]

/-- **(i) ⇒ (v)**: for `0 < t ≤ R₀²`, `√Γ(P_t f) ≤ C P_t √Γ(f)` a.e., `C = max(1,K₀)^{⌈A⌉+1}`,
for bounded Borel `f ∈ 𝓕_loc(X)`. -/
theorem i_to_qBE {A δ θ R0 : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4)
    (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hR0 : 0 < R0) (hLY : G.LY A (A / R0 ^ 2) δ)
    {t : ℝ} (ht : 0 < t) (htR : t ≤ R0 ^ 2) {f : X → ℝ} (hfm : Measurable f)
    (hfF : G.Floc univ f) {Mf : ℝ} (hMf : ∀ z, |f z| ≤ Mf) :
    ∀ᵐ x ∂G.μ, ENNReal.ofReal (Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * f y ∂G.μ) x)) ≤
      max 1 (KB0 A δ θ) ^ (⌈A⌉₊ + 1) * ∫⁻ y, ENNReal.ofReal (G.p t x y) *
        ENNReal.ofReal (Real.sqrt (G.Γ f y)) ∂G.μ := by
  have hΛ : 0 ≤ A / R0 ^ 2 := by positivity
  have hΛt : A / R0 ^ 2 * t ≤ A := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  filter_upwards [G.quasiBE hA hΛ hδ hθ hθ4 hθA hLY ht hfm hfF hMf] with x hx
  refine hx.trans (mul_le_mul' ?_ le_rfl)
  calc KB0 A δ θ ^ (⌈A / R0 ^ 2 * t⌉₊ + 1) ≤ max 1 (KB0 A δ θ) ^ (⌈A / R0 ^ 2 * t⌉₊ + 1) :=
        pow_le_pow_left' (le_max_right _ _) _
    _ ≤ max 1 (KB0 A δ θ) ^ (⌈A⌉₊ + 1) :=
        pow_le_pow_right₀ (le_max_left _ _) (by have := Nat.ceil_mono hΛt; omega)

end TKernel

end LiYau
