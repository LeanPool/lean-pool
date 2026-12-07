/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.Tactic.Lemma
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Cosine transforms of admissible kernels

`cosT K z = ∫₀^∞ K(u) cos(zu) du`.

Results:
* `differentiable_cosT`: for admissible `K`, `cosT K` is entire;
* `deriv_deriv_cosT`: `(cosT K)'' = −cosT (u² K)`;
* `cosT_add_mul_sq`: `cosT ((1 + a u²) K) = cosT K − a (cosT K)''` (Pólya's step);
* `tendstoLocallyUniformly_cosT`: dominated convergence of the kernels gives locally uniform
  convergence of the transforms.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric

noncomputable section

namespace DBN

/-! ### Bounds for `cos` and `sin` -/

lemma norm_exp_mul_I_le (w : ℂ) : ‖Complex.exp (w * I)‖ ≤ Real.exp |w.im| := by
  rw [Complex.norm_exp, mul_I_re]
  exact Real.exp_le_exp.mpr (neg_le_abs _)

lemma norm_exp_neg_mul_I_le (w : ℂ) : ‖Complex.exp (-w * I)‖ ≤ Real.exp |w.im| := by
  rw [Complex.norm_exp, neg_mul, neg_re, mul_I_re, neg_neg]
  exact Real.exp_le_exp.mpr (le_abs_self _)

lemma norm_cos_le_exp (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  have h := norm_add_le (Complex.exp (w * I)) (Complex.exp (-w * I))
  have e1 := norm_exp_mul_I_le w
  have e2 := norm_exp_neg_mul_I_le w
  rw [Complex.cos, norm_div, Complex.norm_two]
  linarith

lemma norm_sin_le_exp (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  have h := norm_sub_le (Complex.exp (-w * I)) (Complex.exp (w * I))
  have e1 := norm_exp_mul_I_le w
  have e2 := norm_exp_neg_mul_I_le w
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  linarith

lemma im_mul_ofReal (z : ℂ) (u : ℝ) : (z * (u : ℂ)).im = z.im * u := by
  simp [Complex.mul_im]

/-! ### Admissible kernels -/

/-- `K` is measurable and `|K u| e^{Ru}` is integrable on `(0, ∞)` for every `R`. -/
def Admissible (K : ℝ → ℝ) : Prop :=
  Measurable K ∧ ∀ R : ℝ, IntegrableOn (fun u ↦ |K u| * Real.exp (R * u)) (Ioi 0)

/-- The cosine transform on `(0, ∞)`. -/
def cosT (K : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), (K u : ℂ) * Complex.cos (z * u)

/-- The sine transform on `(0, ∞)`. -/
def sinT (K : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), (K u : ℂ) * Complex.sin (z * u)

lemma aestronglyMeasurable_kernel {K : ℝ → ℝ} (hK : Measurable K) {g : ℂ → ℂ}
    (hg : Continuous g) (z : ℂ) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun u : ℝ ↦ (K u : ℂ) * g (z * u)) μ := by
  have h1 : Measurable (fun u : ℝ ↦ (K u : ℂ)) := Complex.continuous_ofReal.measurable.comp hK
  have h2 : Measurable (fun u : ℝ ↦ g (z * u)) :=
    (hg.comp (continuous_const.mul Complex.continuous_ofReal)).measurable
  exact (h1.mul h2).aestronglyMeasurable

/-- Integrability of `K(u) g(zu)` when `|g(w)| ≤ e^{|Im w|}`. -/
lemma integrableOn_kernel {K : ℝ → ℝ} (hK : Admissible K) {g : ℂ → ℂ} (hg : Continuous g)
    (hgb : ∀ w, ‖g w‖ ≤ Real.exp |w.im|) (z : ℂ) :
    IntegrableOn (fun u : ℝ ↦ (K u : ℂ) * g (z * u)) (Ioi 0) := by
  refine (hK.2 |z.im|).mono' (aestronglyMeasurable_kernel hK.1 hg z _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  calc ‖g (z * u)‖ ≤ Real.exp |(z * (u : ℂ)).im| := hgb _
    _ = Real.exp (|z.im| * u) := by
        rw [im_mul_ofReal, abs_mul, abs_of_pos (mem_Ioi.mp hu)]

lemma Admissible.mul_id {K : ℝ → ℝ} (hK : Admissible K) : Admissible (fun u ↦ u * K u) := by
  refine ⟨measurable_id.mul hK.1, fun R ↦ ?_⟩
  refine (hK.2 (R + 1)).mono' ?_ ?_
  · exact ((measurable_id.mul hK.1).abs.mul
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_mul, abs_of_pos hu0]
    have hexp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    calc u * |K u| * Real.exp (R * u) ≤ Real.exp u * |K u| * Real.exp (R * u) := by gcongr
      _ = |K u| * Real.exp ((R + 1) * u) := by
          rw [mul_comm (Real.exp u), mul_assoc, ← Real.exp_add]; ring_nf

lemma Admissible.of_abs_le {K D : ℝ → ℝ} (hD : Admissible D) (hK : Measurable K)
    (hle : ∀ u, 0 < u → |K u| ≤ |D u|) : Admissible K := by
  refine ⟨hK, fun R ↦ (hD.2 R).mono' ?_ ?_⟩
  · exact (hK.abs.mul
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hle u hu) (Real.exp_pos _).le

/-! ### Differentiation under the integral sign -/

/-- The derivative of `z ↦ ∫ K(u) g(zu) du`, for entire `g` such that `g` and `g'` are bounded
by `e^{|Im w|}`. -/
lemma hasDerivAt_kernel {K : ℝ → ℝ} (hK : Admissible K) {g g' : ℂ → ℂ} (hg : Continuous g)
    (hgb : ∀ w, ‖g w‖ ≤ Real.exp |w.im|) (hg' : Continuous g')
    (hg'b : ∀ w, ‖g' w‖ ≤ Real.exp |w.im|) (hd : ∀ w, HasDerivAt g (g' w) w) (z₀ : ℂ) :
    HasDerivAt (fun z ↦ ∫ u in Ioi (0 : ℝ), (K u : ℂ) * g (z * u))
      (∫ u in Ioi (0 : ℝ), ((u * K u : ℝ) : ℂ) * g' (z₀ * u)) z₀ := by
  have hs : ball z₀ 1 ∈ 𝓝 z₀ := ball_mem_nhds z₀ one_pos
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun z u ↦ (K u : ℂ) * g (z * u))
    (F' := fun z u ↦ ((u * K u : ℝ) : ℂ) * g' (z * u))
    (bound := fun u ↦ |K u| * Real.exp ((|z₀.im| + 2) * u)) hs
    (Eventually.of_forall fun z ↦ aestronglyMeasurable_kernel hK.1 hg z _)
    (integrableOn_kernel hK hg hgb z₀)
    (aestronglyMeasurable_kernel (measurable_id.mul hK.1) hg' z₀ _)
    ?_ (hK.2 (|z₀.im| + 2)) ?_
  · exact key.2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu z hz
    have hu0 : 0 < u := hu
    have hzim : |z.im| ≤ |z₀.im| + 1 := by
      have h1 : |(z - z₀).im| ≤ ‖z - z₀‖ := abs_im_le_norm (z - z₀)
      rw [sub_im, ← dist_eq_norm] at h1
      have h2 : dist z z₀ < 1 := hz
      have h3 := abs_sub_abs_le_abs_sub z.im z₀.im
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hu0]
    have hg'u : ‖g' (z * u)‖ ≤ Real.exp ((|z₀.im| + 1) * u) := by
      calc ‖g' (z * u)‖ ≤ Real.exp |(z * (u : ℂ)).im| := hg'b _
        _ = Real.exp (|z.im| * u) := by rw [im_mul_ofReal, abs_mul, abs_of_pos hu0]
        _ ≤ Real.exp ((|z₀.im| + 1) * u) := by gcongr
    have hexp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    calc u * |K u| * ‖g' (z * u)‖ ≤ Real.exp u * |K u| * Real.exp ((|z₀.im| + 1) * u) := by
          gcongr
      _ = |K u| * Real.exp ((|z₀.im| + 2) * u) := by
          rw [mul_comm (Real.exp u), mul_assoc, ← Real.exp_add]; ring_nf
  · filter_upwards with u z _
    have h1 : HasDerivAt (fun z : ℂ ↦ z * (u : ℂ)) (1 * (u : ℂ)) z :=
      (hasDerivAt_id z).mul_const (u : ℂ)
    have h2 : HasDerivAt (fun z : ℂ ↦ (K u : ℂ) * g (z * u))
        ((K u : ℂ) * (g' (z * u) * (1 * (u : ℂ)))) z :=
      ((hd (z * u)).comp z h1).const_mul (K u : ℂ)
    refine h2.congr_deriv ?_
    push_cast
    ring

theorem hasDerivAt_cosT {K : ℝ → ℝ} (hK : Admissible K) (z : ℂ) :
    HasDerivAt (cosT K) (-sinT (fun u ↦ u * K u) z) z := by
  have h := hasDerivAt_kernel (g := Complex.cos) (g' := fun w ↦ -Complex.sin w) hK
    Complex.continuous_cos norm_cos_le_exp Complex.continuous_sin.neg
    (fun w ↦ by rw [norm_neg]; exact norm_sin_le_exp w)
    (fun w ↦ Complex.hasDerivAt_cos w) z
  have e : (∫ u in Ioi (0 : ℝ), ((u * K u : ℝ) : ℂ) * -Complex.sin (z * u)) =
      -sinT (fun u ↦ u * K u) z := by
    rw [sinT, ← integral_neg]
    congr! 1
    funext u
    ring
  rw [e] at h
  exact h

theorem hasDerivAt_sinT {K : ℝ → ℝ} (hK : Admissible K) (z : ℂ) :
    HasDerivAt (sinT K) (cosT (fun u ↦ u * K u) z) z :=
  hasDerivAt_kernel hK Complex.continuous_sin norm_sin_le_exp Complex.continuous_cos
    norm_cos_le_exp (fun w ↦ Complex.hasDerivAt_sin w) z

theorem differentiable_cosT {K : ℝ → ℝ} (hK : Admissible K) : Differentiable ℂ (cosT K) :=
  fun z ↦ (hasDerivAt_cosT hK z).differentiableAt

theorem deriv_cosT {K : ℝ → ℝ} (hK : Admissible K) :
    deriv (cosT K) = fun z ↦ -sinT (fun u ↦ u * K u) z :=
  funext fun z ↦ (hasDerivAt_cosT hK z).deriv

theorem deriv_deriv_cosT {K : ℝ → ℝ} (hK : Admissible K) :
    deriv (deriv (cosT K)) = fun z ↦ -cosT (fun u ↦ u * (u * K u)) z := by
  rw [deriv_cosT hK]
  funext z
  exact (hasDerivAt_sinT hK.mul_id z).neg.deriv

/-! ### Pólya's step: `(1 + a u²) K` corresponds to `1 − a D²` -/

lemma integrableOn_cos_kernel {K : ℝ → ℝ} (hK : Admissible K) (z : ℂ) :
    IntegrableOn (fun u : ℝ ↦ (K u : ℂ) * Complex.cos (z * u)) (Ioi 0) :=
  integrableOn_kernel hK Complex.continuous_cos norm_cos_le_exp z

theorem cosT_add_mul_sq {K : ℝ → ℝ} (hK : Admissible K) (a : ℝ) :
    cosT (fun u ↦ K u + a * (u * (u * K u))) =
      fun z ↦ cosT K z - a * deriv (deriv (cosT K)) z := by
  rw [deriv_deriv_cosT hK]
  funext z
  have h1 := integrableOn_cos_kernel hK z
  have h2 := (integrableOn_cos_kernel hK.mul_id.mul_id z).const_mul (a : ℂ)
  have : cosT (fun u ↦ K u + a * (u * (u * K u))) z =
      cosT K z + (a : ℂ) * cosT (fun u ↦ u * (u * K u)) z := by
    rw [cosT, cosT, cosT, ← integral_const_mul, ← integral_add h1 h2]
    congr! 1
    funext u
    push_cast
    ring
  rw [this]
  ring

/-! ### The value at `0` -/

lemma cosT_zero (K : ℝ → ℝ) : cosT K 0 = ((∫ u in Ioi (0 : ℝ), K u : ℝ) : ℂ) := by
  rw [cosT]
  simp only [zero_mul, Complex.cos_zero, mul_one]
  exact integral_ofReal

theorem cosT_zero_pos {K : ℝ → ℝ} (hK : Admissible K) (hpos : ∀ u, 0 < u → 0 < K u) :
    0 < (cosT K 0).re ∧ (cosT K 0).im = 0 := by
  rw [cosT_zero, ofReal_re, ofReal_im]
  refine ⟨?_, rfl⟩
  have hint : IntegrableOn K (Ioi 0) := by
    refine (hK.2 0).mono' hK.1.aestronglyMeasurable ?_
    filter_upwards with u
    simp
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
  · have hsupp : Ioi (0 : ℝ) ⊆ Function.support K := fun u hu ↦ (hpos u hu).ne'
    rw [Set.inter_eq_right.mpr hsupp, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (hpos u hu).le

/-! ### Dominated convergence for `cosT` -/

/-- A common admissible majorant upgrades pointwise kernel convergence to locally uniform
convergence of the cosine transforms. -/
theorem tendstoLocallyUniformly_cosT {K : ℕ → ℝ → ℝ} {L D : ℝ → ℝ} (hD : Admissible D)
    (hK : ∀ n, Measurable (K n)) (hL : Measurable L)
    (hKD : ∀ n u, 0 < u → |K n u| ≤ |D u|) (hLD : ∀ u, 0 < u → |L u| ≤ |D u|)
    (hlim : ∀ u, 0 < u → Tendsto (fun n ↦ K n u) atTop (𝓝 (L u))) :
    TendstoLocallyUniformly (fun n ↦ cosT (K n)) (cosT L) atTop := by
  have hKa : ∀ n, Admissible (K n) := fun n ↦ hD.of_abs_le (hK n) (hKD n)
  have hLa : Admissible L := hD.of_abs_le hL hLD
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε z₀
  refine ⟨ball z₀ 1, ball_mem_nhds z₀ one_pos, ?_⟩
  set R := |z₀.im| + 1 with hR
  have hexpm : Measurable (fun u : ℝ ↦ Real.exp (R * u)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
  have hmeas : ∀ n, AEStronglyMeasurable (fun u ↦ |L u - K n u| * Real.exp (R * u))
      (volume.restrict (Ioi (0 : ℝ))) :=
    fun n ↦ ((hL.sub (hK n)).abs.mul hexpm).aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖|L u - K n u| * Real.exp (R * u)‖ ≤ 2 * (|D u| * Real.exp (R * u)) := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 := abs_sub (L u) (K n u)
    have h2 := hLD u hu
    have h3 := hKD n u hu
    have he := Real.exp_pos (R * u)
    nlinarith
  have hint : ∀ n, IntegrableOn (fun u ↦ |L u - K n u| * Real.exp (R * u)) (Ioi 0) :=
    fun n ↦ ((hD.2 R).const_mul 2).mono' (hmeas n) (hbound n)
  have hconv : Tendsto (fun n ↦ ∫ u in Ioi (0 : ℝ), |L u - K n u| * Real.exp (R * u)) atTop
      (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun n u ↦ |L u - K n u| * Real.exp (R * u)) (f := fun _ ↦ (0 : ℝ))
      (fun u ↦ 2 * (|D u| * Real.exp (R * u))) hmeas ((hD.2 R).const_mul 2) hbound ?_
    · simpa using this
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have h := ((tendsto_const_nhds (x := L u)).sub (hlim u hu)).abs.mul_const (Real.exp (R * u))
      simpa using h
  filter_upwards [hconv.eventually (gt_mem_nhds hε)] with n hn y hy
  rw [dist_eq_norm, cosT, cosT, ← integral_sub (integrableOn_cos_kernel hLa y)
    (integrableOn_cos_kernel (hKa n) y)]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hint n) ?_) hn
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  have hyim : |y.im| ≤ R := by
    have h1 : |(y - z₀).im| ≤ ‖y - z₀‖ := abs_im_le_norm (y - z₀)
    rw [sub_im, ← dist_eq_norm] at h1
    have h2 : dist y z₀ < 1 := hy
    have h3 := abs_sub_abs_le_abs_sub y.im z₀.im
    rw [hR]
    linarith
  rw [← sub_mul, ← ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  calc ‖Complex.cos (y * u)‖ ≤ Real.exp |(y * (u : ℂ)).im| := norm_cos_le_exp _
    _ = Real.exp (|y.im| * u) := by rw [im_mul_ofReal, abs_mul, abs_of_pos hu0]
    _ ≤ Real.exp (R * u) := by gcongr

end DBN
