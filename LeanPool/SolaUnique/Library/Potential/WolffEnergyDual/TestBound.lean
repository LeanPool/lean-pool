/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Potential.Wolff.Defs
public import LeanPool.SolaUnique.Library.Potential.WolffEnergyDual.Defs
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-!
# The smooth-test bound by the Wolff energy

For `1 < p < n`, `abs_integral_le_wolffEnergy_rpow_mul_norm` gives `C = C(n, p) > 0` with
`|∫ φ dσ| ≤ C E(p, σ, 1)^{1/p'} ‖w‖` for every finite measure `σ` on an open `D`, every smooth
`φ` compactly supported in `D` and its graph class `w ∈ W^{1,p}_0(D)` (frozen graph norm).

The proof has three steps, with `μ = σ.map Subtype.val`.

1. *Representation* `F3a_rep`. For `|z| ≤ 1` the fundamental theorem of calculus for
   `s ↦ (1 - 4s) φ(x + s z)` on `[0, 1/4]` gives `|φ(x)| ≤ ∫₀^{1/4} G(x + s z) ds` with
   `G = 4|φ| + |∇φ|` (`F3a_abs_le_intervalIntegral`). Averaging over `z` in the unit ball,
   dilating and integrating against `μ` (Tonelli) gives `κ ∫ |φ| dμ ≤ ∫ G · pot μ`, where
   `pot μ (y) = ∫₀^{1/4} μ(B(y, s)) s^{-n} ds` (`F3a_pot`) and `κ` is the volume of the unit ball.
2. *Hedberg–Wolff inequality* (`F3a_hedbergWolff`): `∫ (pot μ)^{p'} ≤ A(n, p) E(p, μ, 1)`.
   Dyadically, `pot μ ≤ ∑ₖ aₖ` with `aₖ(y) = μ(B(y, 2^{-k-2})) 2^{(k+3)(n-1)}`
   (`F3a_pot_le_tsum`); `(∑ aₖ)^{p'} ≤ p' ∑ₖ aₖ (∑_{j ≤ k} aⱼ)^{p'-1}` (`F3a_tsum_rpow_le`);
   Tonelli and `B(y, 2^{-j-2}) ⊆ B(x, 2^{-j-1})` for `|x - y| < 2^{-k-2}`, `j ≤ k` (`F3a_D3`);
   a discrete Hardy inequality with geometric weights (`F3a_hardy`); and the comparison of each
   dyadic term with the Wolff integral over `(2^{-j-1}, 2^{-j})` (`F3a_D5`).
3. *Norms*. Hölder with exponents `p, p'`, then Minkowski: `‖G‖_p ≤ 4 ‖φ‖_p + ‖∇φ‖_p ≤ 5 ‖w‖`,
   since `φ` and `∇φ` vanish off `D`, agree a.e. on `D` with the components of `w`, and each
   component is dominated by the frozen `p`-product norm (`F3a_lintegral_G_rpow_le`).
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace

section F3aHelpers

open scoped ENNReal NNReal
open Set

variable {n : ℕ}

/-! ### The Euclidean length -/

theorem F3a_measurableSet_ball (a : Fin n → ℝ) (c : ℝ) :
    MeasurableSet {y : Fin n → ℝ | len (y - a) < c} :=
  (isOpen_lt (PLaplace.continuous_len.comp (continuous_id.sub continuous_const))
    continuous_const).measurableSet

theorem F3a_abs_sum_mul_le (a b : Fin n → ℝ) : |∑ i, a i * b i| ≤ len a * len b := by
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => - a i) b
  have ha : len a = √(∑ i, a i ^ 2) := by simp [len, dot, sq]
  have hb : len b = √(∑ i, b i ^ 2) := by simp [len, dot, sq]
  rw [abs_le, ha, hb]
  constructor
  · simp only [neg_sq, neg_mul, Finset.sum_neg_distrib] at h2
    linarith
  · exact h1

theorem F3a_clm_apply_eq_sum (L : (Fin n → ℝ) →L[ℝ] ℝ) (z : Fin n → ℝ) :
    L z = ∑ i, z i * L (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single z]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (Pi.single i (z i) : Fin n → ℝ) = z i • Pi.single i 1 := by
    ext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [this, map_smul, smul_eq_mul]

theorem F3a_abs_clm_le (L : (Fin n → ℝ) →L[ℝ] ℝ) (z : Fin n → ℝ) :
    |L z| ≤ len (fun i => L (Pi.single i 1)) * len z := by
  rw [F3a_clm_apply_eq_sum, mul_comm]
  exact F3a_abs_sum_mul_le z (fun i => L (Pi.single i 1))

/-! ### The pointwise representation of a test function -/

/-- The integrand `4 |φ| + |∇φ|` of the representation. -/
noncomputable def F3a_G (φ : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : ℝ :=
  4 * |φ y| + len (fun i => fderiv ℝ φ y (Pi.single i 1))

theorem F3a_G_nonneg (φ : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : 0 ≤ F3a_G φ y :=
  add_nonneg (by positivity) (PLaplace.len_nonneg _)

theorem F3a_continuous_grad {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (fun y => (fun i => fderiv ℝ φ y (Pi.single i 1) : Fin n → ℝ)) := by
  have hd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  exact continuous_pi fun i => hd.clm_apply continuous_const

theorem F3a_continuous_G {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (F3a_G φ) :=
  (continuous_const.mul hφ.continuous.abs).add (PLaplace.continuous_len.comp
      (F3a_continuous_grad hφ))

theorem F3a_abs_le_intervalIntegral {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (x z : Fin n → ℝ) (hz : len z ≤ 1) :
    |φ x| ≤ ∫ s in (0 : ℝ)..(1 / 4), F3a_G φ (x + s • z) := by
  have hd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hfd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  set g' : ℝ → ℝ := fun s => -(4 * 1) * φ (x + s • z) +
    (1 - 4 * s) * fderiv ℝ φ (x + s • z) ((1 : ℝ) • z) with hg'
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) (1 / 4),
      HasDerivAt (fun s => (1 - 4 * s) * φ (x + s • z)) (g' s) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => x + s • z) ((1 : ℝ) • z) s :=
      ((hasDerivAt_id s).smul_const z).const_add x
    have h2 : HasDerivAt (fun s => φ (x + s • z)) (fderiv ℝ φ (x + s • z) ((1 : ℝ) • z)) s :=
      (hd (x + s • z)).hasFDerivAt.comp_hasDerivAt s h1
    have h3 : HasDerivAt (fun s : ℝ => 1 - 4 * s) (-(4 * 1)) s :=
      ((hasDerivAt_id s).const_mul 4).const_sub 1
    exact h3.mul h2
  have hlin : Continuous (fun s : ℝ => x + s • z) := by fun_prop
  have hcont : Continuous g' :=
    (continuous_const.mul (hφ.continuous.comp hlin)).add
      ((continuous_const.sub (continuous_const.mul continuous_id)).mul
        ((hfd.comp hlin).clm_apply continuous_const))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
  have key : ∫ s in (0 : ℝ)..(1 / 4), g' s = - φ x := by
    rw [hftc]
    simp only [zero_smul, add_zero]
    ring
  have hab : (0 : ℝ) ≤ 1 / 4 := by norm_num
  calc |φ x| = |∫ s in (0 : ℝ)..(1 / 4), g' s| := by rw [key, abs_neg]
    _ ≤ ∫ s in (0 : ℝ)..(1 / 4), |g' s| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ s in (0 : ℝ)..(1 / 4), F3a_G φ (x + s • z) := by
      apply intervalIntegral.integral_mono_on hab (hcont.abs.intervalIntegrable _ _)
        (((F3a_continuous_G hφ).comp hlin).intervalIntegrable _ _)
      intro s hs
      obtain ⟨hs0, hs1⟩ := hs
      have hL := F3a_abs_clm_le (fderiv ℝ φ (x + s • z)) z
      have hlen := PLaplace.len_nonneg (fun i => fderiv ℝ φ (x + s • z) (Pi.single i 1))
      have h14 : |1 - 4 * s| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have hD : |fderiv ℝ φ (x + s • z) z| ≤
          len (fun i => fderiv ℝ φ (x + s • z) (Pi.single i 1)) :=
        hL.trans (mul_le_of_le_one_right hlen hz)
      have e1 : |-(4 * 1) * φ (x + s • z)| = 4 * |φ (x + s • z)| := by
        rw [abs_mul]; norm_num
      have e2 : |(1 - 4 * s) * fderiv ℝ φ (x + s • z) z| ≤
          len (fun i => fderiv ℝ φ (x + s • z) (Pi.single i 1)) := by
        rw [abs_mul]
        exact (mul_le_mul h14 hD (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have := abs_add_le (-(4 * 1) * φ (x + s • z)) ((1 - 4 * s) * fderiv ℝ φ (x + s • z) z)
      simp only [g', one_smul, Function.comp_apply, F3a_G]
      linarith

theorem F3a_ofReal_abs_le_lintegral {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (x z : Fin n → ℝ) (hz : len z ≤ 1) :
    ENNReal.ofReal |φ x| ≤ ∫⁻ s in Ioc (0 : ℝ) (1 / 4), ENNReal.ofReal (F3a_G φ (x + s • z)) := by
  have hc : Continuous (fun s : ℝ => F3a_G φ (x + s • z)) :=
    (F3a_continuous_G hφ).comp (by fun_prop)
  calc ENNReal.ofReal |φ x| ≤ ENNReal.ofReal (∫ s in (0 : ℝ)..(1 / 4), F3a_G φ (x + s • z)) :=
        ENNReal.ofReal_le_ofReal (F3a_abs_le_intervalIntegral hφ x z hz)
    _ = _ := by
        rw [intervalIntegral.integral_of_le (by norm_num)]
        exact ofReal_integral_eq_lintegral_ofReal
          (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (Eventually.of_forall fun s => F3a_G_nonneg φ _)

/-- Averaging over the unit ball, after a dilation. -/
theorem F3a_setLIntegral_ball_comp (f : (Fin n → ℝ) → ℝ≥0∞) (hf : Measurable f)
    (x : Fin n → ℝ) {s : ℝ} (hs : 0 < s) :
    ∫⁻ z in {z : Fin n → ℝ | len z < 1}, f (x + s • z) =
      (ENNReal.ofReal (s ^ n))⁻¹ * ∫⁻ y, {y | len (y - x) < s}.indicator f y := by
  have hB1 : MeasurableSet {z : Fin n → ℝ | len z < 1} := by
    simpa using F3a_measurableSet_ball (0 : Fin n → ℝ) 1
  set F := {y : Fin n → ℝ | len (y - x) < s}.indicator f with hF
  have hFm : Measurable F := hf.indicator (F3a_measurableSet_ball x s)
  have hiff : ∀ z : Fin n → ℝ, len (x + s • z - x) < s ↔ len z < 1 := by
    intro z
    rw [add_sub_cancel_left, PLaplace.len_smul, abs_of_pos hs]
    exact mul_lt_iff_lt_one_right hs
  have h1 : ∫⁻ z in {z : Fin n → ℝ | len z < 1}, f (x + s • z) = ∫⁻ z, F (x + s • z) := by
    rw [← lintegral_indicator hB1]
    refine lintegral_congr fun z => ?_
    by_cases h : len z < 1
    · rw [indicator_of_mem (show z ∈ {z : Fin n → ℝ | len z < 1} from h), hF,
        indicator_of_mem (show x + s • z ∈ {y : Fin n → ℝ | len (y - x) < s} from (hiff z).2 h)]
    · rw [indicator_of_notMem (show z ∉ {z : Fin n → ℝ | len z < 1} from h), hF,
        indicator_of_notMem (show x + s • z ∉ {y : Fin n → ℝ | len (y - x) < s} from
          fun h' => h ((hiff z).1 h'))]
  have h2 : ∫⁻ z, F (x + s • z) = ∫⁻ y, F (x + y) ∂(Measure.map (s • ·) volume) :=
    (lintegral_map (hFm.comp (measurable_const_add x)) (measurable_const_smul s)).symm
  rw [h1, h2, Measure.map_addHaar_smul volume hs.ne', lintegral_smul_measure,
    lintegral_add_left_eq_self, Module.finrank_fin_fun, abs_of_pos (by positivity),
    ENNReal.ofReal_inv_of_pos (by positivity), smul_eq_mul]

/-- The volume of the open Euclidean unit ball. -/
noncomputable def F3a_κ (n : ℕ) : ℝ≥0∞ := volume {z : Fin n → ℝ | len z < 1}

theorem F3a_ball_subset (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    {y : Fin n → ℝ | len (y - x) < r} ⊆ Metric.ball x r := by
  intro y hy
  rw [Metric.mem_ball, dist_pi_lt_iff hr]
  intro i
  rw [Real.dist_eq]
  exact (PLaplace.abs_apply_le_len (y - x) i).trans_lt hy

theorem F3a_κ_pos : 0 < F3a_κ n := by
  have : IsOpen {z : Fin n → ℝ | len z < 1} := isOpen_lt PLaplace.continuous_len continuous_const
  exact this.measure_pos volume ⟨0, by simp [len, dot]⟩

theorem F3a_κ_lt_top : F3a_κ n < ⊤ := by
  have h := F3a_ball_subset (0 : Fin n → ℝ) one_pos
  simp only [sub_zero] at h
  exact (measure_mono h).trans_lt measure_ball_lt_top

theorem F3a_volume_ball_le (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    volume {y : Fin n → ℝ | len (y - x) < r} ≤ ENNReal.ofReal ((2 * r) ^ n) := by
  refine (measure_mono (F3a_ball_subset x hr)).trans ?_
  rw [Real.volume_pi_ball x hr, Fintype.card_fin]

/-- The truncated order-one Riesz potential `∫₀^{1/4} μ(B(y, s)) s^{-n} ds` of `μ`. -/
noncomputable def F3a_pot (μ : Measure (Fin n → ℝ)) (y : Fin n → ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioc (0 : ℝ) (1 / 4), (ENNReal.ofReal (s ^ n))⁻¹ * μ {z | len (z - y) < s}

theorem F3a_measurableSet_ballProd :
    MeasurableSet {r : ((Fin n → ℝ) × ℝ) × (Fin n → ℝ) | len (r.2 - r.1.1) < r.1.2} :=
  (isOpen_lt (PLaplace.continuous_len.comp (continuous_snd.sub (continuous_fst.comp
      continuous_fst)))
    (continuous_snd.comp continuous_fst)).measurableSet

theorem F3a_measurable_measure_ball (μ : Measure (Fin n → ℝ)) [SFinite μ] :
    Measurable (fun q : (Fin n → ℝ) × ℝ => μ {z | len (z - q.1) < q.2}) :=
  measurable_measure_prodMk_left F3a_measurableSet_ballProd

theorem F3a_measurable_measure_ball_swap (μ : Measure (Fin n → ℝ)) [SFinite μ] :
    Measurable (fun q : ℝ × (Fin n → ℝ) => μ {z | len (z - q.2) < q.1}) :=
  measurable_measure_prodMk_left (s := {r : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) |
      len (r.2 - r.1.2) < r.1.1})
    (isOpen_lt (PLaplace.continuous_len.comp (continuous_snd.sub (continuous_snd.comp
        continuous_fst)))
      (continuous_fst.comp continuous_fst)).measurableSet

theorem F3a_measurable_measure_ball_center (μ : Measure (Fin n → ℝ)) [SFinite μ] (s : ℝ) :
    Measurable (fun y : Fin n → ℝ => μ {z | len (z - y) < s}) :=
  measurable_measure_prodMk_left (s := {r : (Fin n → ℝ) × (Fin n → ℝ) | len (r.2 - r.1) < s})
    (isOpen_lt (PLaplace.continuous_len.comp (continuous_snd.sub continuous_fst))
      continuous_const).measurableSet

theorem F3a_measurable_measure_ball_radius (μ : Measure (Fin n → ℝ)) [SFinite μ]
    (y : Fin n → ℝ) :
    Measurable (fun s : ℝ => μ {z | len (z - y) < s}) :=
  measurable_measure_prodMk_left (s := {r : ℝ × (Fin n → ℝ) | len (r.2 - y) < r.1})
    (isOpen_lt (PLaplace.continuous_len.comp (continuous_snd.sub continuous_const))
      continuous_fst).measurableSet

theorem F3a_measurable_inv_pow : Measurable (fun s : ℝ => (ENNReal.ofReal (s ^ n))⁻¹) :=
  (ENNReal.continuous_ofReal.comp (continuous_id.pow n)).measurable.inv

theorem F3a_measurable_pot (μ : Measure (Fin n → ℝ)) [SFinite μ] :
    Measurable (F3a_pot μ) := by
  have h : Measurable (fun q : (Fin n → ℝ) × ℝ =>
      (ENNReal.ofReal (q.2 ^ n))⁻¹ * μ {z | len (z - q.1) < q.2}) :=
    (F3a_measurable_inv_pow.comp measurable_snd).mul (F3a_measurable_measure_ball μ)
  exact h.lintegral_prod_right'

theorem F3a_ind_measurable (g : (Fin n → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    Measurable (fun r : ((Fin n → ℝ) × ℝ) × (Fin n → ℝ) =>
      {y | len (y - r.1.1) < r.1.2}.indicator g r.2) := by
  have : (fun r : ((Fin n → ℝ) × ℝ) × (Fin n → ℝ) => {y | len (y - r.1.1) < r.1.2}.indicator g r.2)
      = {r : ((Fin n → ℝ) × ℝ) × (Fin n → ℝ) | len (r.2 - r.1.1) < r.1.2}.indicator
        (g ∘ Prod.snd) := by
    funext r; simp only [Set.indicator, Set.mem_ofPred_eq, Function.comp_apply]
  rw [this]
  exact (hg.comp measurable_snd).indicator F3a_measurableSet_ballProd

theorem F3a_ind_measurable' (g : (Fin n → ℝ) → ℝ≥0∞) (hg : Measurable g) (s : ℝ) :
    Measurable (fun r : (Fin n → ℝ) × (Fin n → ℝ) => {y | len (y - r.1) < s}.indicator g r.2) := by
  have : (fun r : (Fin n → ℝ) × (Fin n → ℝ) => {y | len (y - r.1) < s}.indicator g r.2)
      = {r : (Fin n → ℝ) × (Fin n → ℝ) | len (r.2 - r.1) < s}.indicator (g ∘ Prod.snd) := by
    funext r; simp only [Set.indicator, Set.mem_ofPred_eq, Function.comp_apply]
  rw [this]
  exact (hg.comp measurable_snd).indicator
    (isOpen_lt (PLaplace.continuous_len.comp (continuous_snd.sub continuous_fst))
      continuous_const).measurableSet

theorem F3a_rep_pointwise {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (x : Fin n → ℝ) :
    F3a_κ n * ENNReal.ofReal |φ x| ≤ ∫⁻ s in Ioc (0 : ℝ) (1 / 4), (ENNReal.ofReal (s ^ n))⁻¹ *
      ∫⁻ y, {y | len (y - x) < s}.indicator (fun y => ENNReal.ofReal (F3a_G φ y)) y := by
  have hB1 : MeasurableSet {z : Fin n → ℝ | len z < 1} := by
    simpa using F3a_measurableSet_ball (0 : Fin n → ℝ) 1
  have hg : Measurable (fun y => ENNReal.ofReal (F3a_G φ y)) :=
    ENNReal.measurable_ofReal.comp (F3a_continuous_G hφ).measurable
  have hF : Measurable (Function.uncurry fun (z : Fin n → ℝ) (s : ℝ) =>
      ENNReal.ofReal (F3a_G φ (x + s • z))) := by
    have : Continuous (Function.uncurry fun (z : Fin n → ℝ) (s : ℝ) =>
        ENNReal.ofReal (F3a_G φ (x + s • z))) :=
      ENNReal.continuous_ofReal.comp ((F3a_continuous_G hφ).comp
        (show Continuous (fun p : (Fin n → ℝ) × ℝ => x + p.2 • p.1) by fun_prop))
    exact this.measurable
  calc F3a_κ n * ENNReal.ofReal |φ x|
      = ∫⁻ z in {z : Fin n → ℝ | len z < 1}, ENNReal.ofReal |φ x| := by
        rw [setLIntegral_const, mul_comm]; rfl
    _ ≤ ∫⁻ z in {z : Fin n → ℝ | len z < 1}, ∫⁻ s in Ioc (0 : ℝ) (1 / 4),
          ENNReal.ofReal (F3a_G φ (x + s • z)) :=
        setLIntegral_mono' hB1 fun z hz => F3a_ofReal_abs_le_lintegral hφ x z (le_of_lt hz)
    _ = ∫⁻ s in Ioc (0 : ℝ) (1 / 4), ∫⁻ z in {z : Fin n → ℝ | len z < 1},
          ENNReal.ofReal (F3a_G φ (x + s • z)) :=
        lintegral_lintegral_swap hF.aemeasurable
    _ = _ := setLIntegral_congr_fun measurableSet_Ioc fun s hs =>
        F3a_setLIntegral_ball_comp _ hg x hs.1

/-- The representation `κ ∫ |φ| dμ ≤ ∫ (4|φ| + |∇φ|) · pot μ`. -/
theorem F3a_rep (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ] {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) :
    F3a_κ n * ∫⁻ x, ENNReal.ofReal |φ x| ∂μ ≤
      ∫⁻ y, ENNReal.ofReal (F3a_G φ y) * F3a_pot μ y := by
  set g : (Fin n → ℝ) → ℝ≥0∞ := fun y => ENNReal.ofReal (F3a_G φ y) with hgdef
  have hg : Measurable g := ENNReal.measurable_ofReal.comp (F3a_continuous_G hφ).measurable
  have hI := F3a_ind_measurable g hg
  have hJ : Measurable (fun q : (Fin n → ℝ) × ℝ =>
      ∫⁻ y, {y | len (y - q.1) < q.2}.indicator g y) :=
    hI.lintegral_prod_right'
  have hc := (F3a_measurable_inv_pow (n := n))
  have hM := F3a_measurable_measure_ball μ
  rw [← lintegral_const_mul' _ _ F3a_κ_lt_top.ne]
  calc ∫⁻ x, F3a_κ n * ENNReal.ofReal |φ x| ∂μ
      ≤ ∫⁻ x, (∫⁻ s in Ioc (0 : ℝ) (1 / 4), (ENNReal.ofReal (s ^ n))⁻¹ *
          ∫⁻ y, {y | len (y - x) < s}.indicator g y) ∂μ :=
        lintegral_mono fun x => F3a_rep_pointwise hφ x
    _ = ∫⁻ s in Ioc (0 : ℝ) (1 / 4), ∫⁻ x, (ENNReal.ofReal (s ^ n))⁻¹ *
          (∫⁻ y, {y | len (y - x) < s}.indicator g y) ∂μ :=
        lintegral_lintegral_swap ((hc.comp measurable_snd).mul hJ).aemeasurable
    _ = ∫⁻ s in Ioc (0 : ℝ) (1 / 4), ∫⁻ y,
          g y * ((ENNReal.ofReal (s ^ n))⁻¹ * μ {z | len (z - y) < s}) := by
        refine lintegral_congr fun s => ?_
        have hIs : Measurable (fun r : (Fin n → ℝ) × (Fin n → ℝ) =>
            {y | len (y - r.1) < s}.indicator g r.2) := F3a_ind_measurable' g hg s
        have hJs : Measurable (fun x : Fin n → ℝ => ∫⁻ y, {y | len (y - x) < s}.indicator g y) :=
          hIs.lintegral_prod_right'
        have hgM : Measurable (fun y : Fin n → ℝ => g y * μ {z | len (z - y) < s}) :=
          hg.mul (F3a_measurable_measure_ball_center μ s)
        have hinner : ∀ y : Fin n → ℝ, ∫⁻ x, {y | len (y - x) < s}.indicator g y ∂μ =
            g y * μ {z | len (z - y) < s} := by
          intro y
          have hset : MeasurableSet {x : Fin n → ℝ | len (y - x) < s} :=
            (isOpen_lt (PLaplace.continuous_len.comp (continuous_const.sub continuous_id))
              continuous_const).measurableSet
          have h1 : (fun x => {y | len (y - x) < s}.indicator g y) =
              {x : Fin n → ℝ | len (y - x) < s}.indicator (fun _ => g y) := by
            funext x; simp only [Set.indicator, Set.mem_ofPred_eq]
          have h2 : {x : Fin n → ℝ | len (y - x) < s} = {z | len (z - y) < s} := by
            ext z; simp only [Set.mem_ofPred_eq, PLaplace.len_sub_comm y z]
          rw [h1, lintegral_indicator_const hset, h2]
        rw [lintegral_const_mul _ hJs, lintegral_lintegral_swap hIs.aemeasurable]
        simp_rw [hinner]
        rw [← lintegral_const_mul _ hgM]
        refine lintegral_congr fun y => ?_
        ring
    _ = ∫⁻ y, ∫⁻ s in Ioc (0 : ℝ) (1 / 4),
          g y * ((ENNReal.ofReal (s ^ n))⁻¹ * μ {z | len (z - y) < s}) := by
        have hK : Measurable (fun q : ℝ × (Fin n → ℝ) =>
            g q.2 * ((ENNReal.ofReal (q.1 ^ n))⁻¹ * μ {z | len (z - q.2) < q.1})) :=
          (hg.comp measurable_snd).mul ((hc.comp measurable_fst).mul
            (F3a_measurable_measure_ball_swap μ))
        exact lintegral_lintegral_swap hK.aemeasurable
    _ = ∫⁻ y, g y * F3a_pot μ y := by
        refine lintegral_congr fun y => ?_
        have hL : Measurable (fun s : ℝ =>
            (ENNReal.ofReal (s ^ n))⁻¹ * μ {z | len (z - y) < s}) :=
          hc.mul (F3a_measurable_measure_ball_radius μ y)
        rw [lintegral_const_mul _ hL]
        rfl

/-! ### Elementary inequalities for sums -/

theorem F3a_real_add_rpow_le {y a q : ℝ} (hy : 0 ≤ y) (ha : 0 ≤ a) (hq : 1 ≤ q) :
    (y + a) ^ q ≤ y ^ q + q * a * (y + a) ^ (q - 1) := by
  rcases eq_or_lt_of_le (add_nonneg hy ha) with h0 | hx
  · have hy0 : y = 0 := by linarith
    have ha0 : a = 0 := by linarith
    subst hy0; subst ha0
    simp
  have hP : 0 < (y + a) ^ q := Real.rpow_pos_of_pos hx q
  have hb := one_add_mul_self_le_rpow_one_add (s := -(a / (y + a)))
    (by rw [neg_le_neg_iff, div_le_one hx]; linarith) hq
  have h1 : 1 + -(a / (y + a)) = y / (y + a) := by field_simp; ring
  rw [h1, Real.div_rpow hy hx.le, le_div_iff₀ hP] at hb
  rw [Real.rpow_sub_one hx.ne']
  have : q * a * ((y + a) ^ q / (y + a)) = q * (a / (y + a)) * (y + a) ^ q := by ring
  rw [this]
  nlinarith

theorem F3a_add_rpow_le (y a : ℝ≥0∞) {q : ℝ} (hq : 1 ≤ q) :
    (y + a) ^ q ≤ y ^ q + ENNReal.ofReal q * a * (y + a) ^ (q - 1) := by
  have hq0 : 0 < q := by linarith
  rcases eq_top_or_lt_top y with rfl | hy
  · simp [ENNReal.top_rpow_of_pos hq0]
  rcases eq_top_or_lt_top a with rfl | ha
  · have h1 : (⊤ : ℝ≥0∞) ^ (q - 1) ≠ 0 := by
      rw [Ne, ENNReal.rpow_eq_zero_iff]; simp; linarith
    have : ENNReal.ofReal q * ⊤ * (y + ⊤) ^ (q - 1) = ⊤ := by
      rw [add_top, ENNReal.mul_top (by simpa using hq0), ENNReal.top_mul h1]
    rw [this]
    simp
  lift y to ℝ≥0 using hy.ne
  lift a to ℝ≥0 using ha.ne
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := a),
    ← ENNReal.ofReal_add y.coe_nonneg a.coe_nonneg,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le,
    ENNReal.ofReal_rpow_of_nonneg y.coe_nonneg hq0.le,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
    ← ENNReal.ofReal_mul hq0.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (F3a_real_add_rpow_le y.coe_nonneg a.coe_nonneg hq)

theorem F3a_tsum_rpow_le (a : ℕ → ℝ≥0∞) {q : ℝ} (hq : 1 ≤ q) :
    (∑' k, a k) ^ q ≤
      ENNReal.ofReal q * ∑' k, a k * (∑ j ∈ Finset.range (k + 1), a j) ^ (q - 1) := by
  have hq0 : 0 < q := by linarith
  set R := ENNReal.ofReal q * ∑' k, a k * (∑ j ∈ Finset.range (k + 1), a j) ^ (q - 1)
  have key : ∀ K, (∑ j ∈ Finset.range K, a j) ^ q ≤
      ENNReal.ofReal q * ∑ k ∈ Finset.range K, a k * (∑ j ∈ Finset.range (k + 1), a j) ^ (q - 1)
          := by
    intro K
    induction K with
    | zero => simp [ENNReal.zero_rpow_of_pos hq0]
    | succ K ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
      calc (∑ j ∈ Finset.range K, a j + a K) ^ q
          ≤ (∑ j ∈ Finset.range K, a j) ^ q +
            ENNReal.ofReal q * a K * (∑ j ∈ Finset.range K, a j + a K) ^ (q - 1) :=
            F3a_add_rpow_le _ _ hq
        _ ≤ _ := by
            rw [← Finset.sum_range_succ, mul_assoc]
            exact add_le_add ih le_rfl
  have hR : ∀ K, (∑ j ∈ Finset.range K, a j) ^ q ≤ R := fun K =>
    (key K).trans (mul_le_mul_right (sum_le_tsum _) _)
  have : ∑' k, a k ≤ R ^ q⁻¹ :=
    ENNReal.tsum_le_of_sum_range_le fun K => (ENNReal.le_rpow_inv_iff hq0).2 (hR K)
  calc (∑' k, a k) ^ q ≤ (R ^ q⁻¹) ^ q := ENNReal.rpow_le_rpow this hq0.le
    _ = R := by rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one]

theorem F3a_tsum_sum_range (f : ℕ → ℕ → ℝ≥0∞) :
    ∑' k, ∑ j ∈ Finset.range (k + 1), f j k = ∑' j, ∑' d, f j (d + j) := by
  have h1 : ∀ k, ∑ j ∈ Finset.range (k + 1), f j k = ∑' j, if j ≤ k then f j k else 0 := by
    intro k
    rw [tsum_eq_sum (s := Finset.range (k + 1))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      simp [this]
    · intro j hj
      have : ¬ j ≤ k := fun h => hj (Finset.mem_range.2 (Nat.lt_succ_of_le h))
      simp [this]
  simp_rw [h1]
  rw [tsum_comm]
  refine tsum_congr fun j => ?_
  have hsplit := Summable.sum_add_tsum_nat_add' (f := fun k => if j ≤ k then f j k else 0)
    (k := j) CompleteLattice.summable
  rw [← hsplit]
  have h2 : ∑ i ∈ Finset.range j, (if j ≤ i then f j i else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have : ¬ j ≤ i := by simpa using Finset.mem_range.1 hi
    simp [this]
  rw [h2, zero_add]
  refine tsum_congr fun d => ?_
  have : j ≤ d + j := Nat.le_add_left j d
  simp [this]

/-- A discrete Hardy inequality with geometric weights. -/
theorem F3a_hardy {s : ℝ} (hs : 0 < s) :
    ∃ H : ℝ≥0∞, H ≠ ⊤ ∧ ∀ b : ℕ → ℝ≥0∞,
      ∑' k, (2 : ℝ≥0∞)⁻¹ ^ k * (∑ j ∈ Finset.range (k + 1), b j) ^ s ≤
        H * ∑' j, (2 : ℝ≥0∞)⁻¹ ^ j * b j ^ s := by
  set lam : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (2 * s)⁻¹ with hlam
  have hlam1 : 1 < lam := ENNReal.one_lt_rpow (by norm_num) (by positivity)
  have hlam0 : lam ≠ 0 := (zero_lt_one.trans hlam1).ne'
  have hlamt : lam ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)
  set θ : ℝ≥0∞ := lam⁻¹ with hθ
  have hθ1 : θ < 1 := ENNReal.inv_lt_one.2 hlam1
  set L : ℝ≥0∞ := ∑' d : ℕ, θ ^ d with hL
  have hLt : L ≠ ⊤ := by
    rw [hL, ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt hθ1).ne'
  set ρ : ℝ≥0∞ := lam ^ s with hρ
  have hρ2 : (2 : ℝ≥0∞)⁻¹ * ρ < 1 := by
    have hρeq : ρ = (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
      rw [hρ, hlam, ← ENNReal.rpow_mul]
      congr 1
      field_simp
    rw [hρeq, ← ENNReal.rpow_neg_one, ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top]
    exact ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  set G : ℝ≥0∞ := ∑' d : ℕ, ((2 : ℝ≥0∞)⁻¹ * ρ) ^ d with hG
  have hGt : G ≠ ⊤ := by
    rw [hG, ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt hρ2).ne'
  clear_value lam θ L ρ G
  refine ⟨L ^ s * G, ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hs.le hLt) hGt, ?_⟩
  intro b
  -- the pointwise bound for each `k`
  have hk : ∀ k, (∑ j ∈ Finset.range (k + 1), b j) ^ s ≤
      L ^ s * ∑ j ∈ Finset.range (k + 1), b j ^ s * ρ ^ (k - j) := by
    intro k
    set M := (∑ i ∈ Finset.range (k + 1), (b i * lam ^ (k - i)) ^ s) ^ s⁻¹ with hM
    have hterm : ∀ j ∈ Finset.range (k + 1), b j ≤ M * θ ^ (k - j) := by
      intro j hj
      have h1 : b j * lam ^ (k - j) ≤ M := by
        rw [hM, ENNReal.le_rpow_inv_iff hs]
        exact Finset.single_le_sum (f := fun i => (b i * lam ^ (k - i)) ^ s)
          (fun _ _ => zero_le) hj
      calc b j = b j * lam ^ (k - j) * θ ^ (k - j) := by
            rw [mul_assoc, hθ, ← ENNReal.inv_pow, ENNReal.mul_inv_cancel
              (pow_ne_zero _ hlam0) (ENNReal.pow_ne_top hlamt), mul_one]
        _ ≤ M * θ ^ (k - j) := by gcongr
    have hsum : ∑ j ∈ Finset.range (k + 1), b j ≤ M * L := by
      calc ∑ j ∈ Finset.range (k + 1), b j ≤ ∑ j ∈ Finset.range (k + 1), M * θ ^ (k - j) :=
            Finset.sum_le_sum hterm
        _ = M * ∑ j ∈ Finset.range (k + 1), θ ^ (k - j) := by rw [Finset.mul_sum]
        _ = M * ∑ j ∈ Finset.range (k + 1), θ ^ j := by
            rw [← Finset.sum_range_reflect]
            refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
            have := Finset.mem_range.1 hj
            congr 1
            omega
        _ ≤ M * L := by rw [hL]; gcongr; exact sum_le_tsum _
    calc (∑ j ∈ Finset.range (k + 1), b j) ^ s ≤ (M * L) ^ s :=
          ENNReal.rpow_le_rpow hsum hs.le
      _ = L ^ s * ∑ i ∈ Finset.range (k + 1), (b i * lam ^ (k - i)) ^ s := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le, hM, ← ENNReal.rpow_mul,
            inv_mul_cancel₀ hs.ne', ENNReal.rpow_one, mul_comm]
      _ = L ^ s * ∑ j ∈ Finset.range (k + 1), b j ^ s * ρ ^ (k - j) := by
          refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le]
          congr 1
          rw [hρ, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul, mul_comm]
  calc ∑' k, (2 : ℝ≥0∞)⁻¹ ^ k * (∑ j ∈ Finset.range (k + 1), b j) ^ s
      ≤ ∑' k, (2 : ℝ≥0∞)⁻¹ ^ k * (L ^ s * ∑ j ∈ Finset.range (k + 1), b j ^ s * ρ ^ (k - j)) :=
        tsum_le_tsum fun k => by gcongr; exact hk k
    _ = L ^ s * ∑' k, ∑ j ∈ Finset.range (k + 1), (2 : ℝ≥0∞)⁻¹ ^ k * (b j ^ s * ρ ^ (k - j)) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun k => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = L ^ s * ∑' j, ∑' d, (2 : ℝ≥0∞)⁻¹ ^ (d + j) * (b j ^ s * ρ ^ (d + j - j)) := by
        rw [F3a_tsum_sum_range (fun j k => (2 : ℝ≥0∞)⁻¹ ^ k * (b j ^ s * ρ ^ (k - j)))]
    _ = L ^ s * ∑' j, (2 : ℝ≥0∞)⁻¹ ^ j * b j ^ s * G := by
        refine congrArg _ (tsum_congr fun j => ?_)
        rw [hG, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun d => ?_
        rw [Nat.add_sub_cancel, pow_add, mul_pow]
        ring
    _ = L ^ s * G * ∑' j, (2 : ℝ≥0∞)⁻¹ ^ j * b j ^ s := by
        rw [ENNReal.tsum_mul_right]
        ring

/-! ### Powers of two -/

theorem F3a_two_rpow_add (a b : ℝ) : (2 : ℝ≥0∞) ^ a * 2 ^ b = 2 ^ (a + b) :=
  (ENNReal.rpow_add a b two_ne_zero ENNReal.ofNat_ne_top).symm

theorem F3a_div_two_rpow (x : ℝ≥0∞) (a : ℝ) : x / (2 : ℝ≥0∞) ^ a = x * 2 ^ (-a) := by
  rw [div_eq_mul_inv, ENNReal.rpow_neg]

theorem F3a_two_rpow_ne_top (a : ℝ) : (2 : ℝ≥0∞) ^ a ≠ ⊤ := by
  rw [Ne, ENNReal.rpow_eq_top_iff]; simp

theorem F3a_two_inv_pow (k : ℕ) : (2 : ℝ≥0∞)⁻¹ ^ k = 2 ^ (-(k : ℝ)) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_natCast, ENNReal.inv_pow]

theorem F3a_ofReal_two_rpow (x : ℝ) : ENNReal.ofReal ((2 : ℝ) ^ x) = (2 : ℝ≥0∞) ^ x := by
  rw [← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- The dyadic radii `u j = 2^{-j}`. -/
noncomputable def F3a_u (j : ℕ) : ℝ := (2 : ℝ) ^ (-(j : ℝ))

theorem F3a_u_pos (j : ℕ) : 0 < F3a_u j := Real.rpow_pos_of_pos two_pos _

theorem F3a_u_succ (j : ℕ) : F3a_u j = 2 * F3a_u (j + 1) := by
  unfold F3a_u
  rw [show -(((j + 1 : ℕ) : ℝ)) = -1 + -(j : ℝ) by push_cast; ring,
    Real.rpow_add two_pos, Real.rpow_neg_one]
  ring

theorem F3a_u_eq_pow (j : ℕ) : F3a_u j = (1 / 2 : ℝ) ^ j := by
  rw [F3a_u, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]

theorem F3a_u_anti {i j : ℕ} (h : i ≤ j) : F3a_u j ≤ F3a_u i := by
  rw [F3a_u_eq_pow, F3a_u_eq_pow]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem F3a_ofReal_u (j : ℕ) : ENNReal.ofReal (F3a_u j) = (2 : ℝ≥0∞) ^ (-(j : ℝ)) :=
  F3a_ofReal_two_rpow _

theorem F3a_ofReal_u_pow (j : ℕ) :
    ENNReal.ofReal (F3a_u j ^ n) = (2 : ℝ≥0∞) ^ (-(j : ℝ) * n) := by
  rw [ENNReal.ofReal_pow (F3a_u_pos j).le, F3a_ofReal_u, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]

theorem F3a_exists_dyadic {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 4) :
    ∃ k : ℕ, F3a_u (k + 3) < s ∧ s ≤ F3a_u (k + 2) := by
  classical
  simp only [F3a_u_eq_pow]
  have hex : ∃ m : ℕ, (1 / 2 : ℝ) ^ m < s := exists_pow_lt_of_lt_one hs0 (by norm_num)
  have hspec : (1 / 2 : ℝ) ^ (Nat.find hex) < s := Nat.find_spec hex
  have h3 : 2 < Nat.find hex := by
    have : (1 / 2 : ℝ) ^ (Nat.find hex) < (1 / 2) ^ 2 := by
      have : ((1 : ℝ)/2) ^ 2 = 1 / 4 := by norm_num
      linarith
    exact (pow_lt_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).1 this
  have hmin : ¬ (1 / 2 : ℝ) ^ (Nat.find hex - 1) < s := Nat.find_min hex (by omega)
  refine ⟨Nat.find hex - 3, ?_, ?_⟩
  · have : Nat.find hex - 3 + 3 = Nat.find hex := by omega
    rw [this]; exact hspec
  · have : Nat.find hex - 3 + 2 = Nat.find hex - 1 := by omega
    rw [this]; exact not_lt.1 hmin

/-! ### The dyadic Hedberg–Wolff argument -/

/-- The dyadic weights `c j = 2^{(j+3)(n-1)}`. -/
noncomputable def F3a_c (n j : ℕ) : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (((j : ℝ) + 3) * ((n : ℝ) - 1))

/-- The dyadic pieces `a_j(y) = μ(B(y, 2^{-(j+2)})) c_j` of the potential. -/
noncomputable def F3a_a (μ : Measure (Fin n → ℝ)) (y : Fin n → ℝ) (j : ℕ) : ℝ≥0∞ :=
  μ {z | len (z - y) < F3a_u (j + 2)} * F3a_c n j

/-- The enlarged dyadic pieces `b_j(x) = μ(B(x, 2^{-(j+1)})) c_j`. -/
noncomputable def F3a_b (μ : Measure (Fin n → ℝ)) (x : Fin n → ℝ) (j : ℕ) : ℝ≥0∞ :=
  μ {z | len (z - x) < F3a_u (j + 1)} * F3a_c n j

theorem F3a_Ioc_subset_iUnion :
    Ioc (0 : ℝ) (1 / 4) ⊆ ⋃ k : ℕ, Ioc (F3a_u (k + 3)) (F3a_u (k + 2)) := by
  intro s hs
  obtain ⟨k, hk1, hk2⟩ := F3a_exists_dyadic hs.1 hs.2
  exact mem_iUnion.2 ⟨k, hk1, hk2⟩

theorem F3a_piece_le (μ : Measure (Fin n → ℝ)) (y : Fin n → ℝ) (k : ℕ) :
    ∫⁻ s in Ioc (F3a_u (k + 3)) (F3a_u (k + 2)),
        (ENNReal.ofReal (s ^ n))⁻¹ * μ {z | len (z - y) < s} ≤ F3a_a μ y k := by
  have hr1 := F3a_u_pos (k + 3)
  calc ∫⁻ s in Ioc (F3a_u (k + 3)) (F3a_u (k + 2)),
        (ENNReal.ofReal (s ^ n))⁻¹ * μ {z | len (z - y) < s}
      ≤ ∫⁻ s in Ioc (F3a_u (k + 3)) (F3a_u (k + 2)),
          (ENNReal.ofReal (F3a_u (k + 3) ^ n))⁻¹ * μ {z | len (z - y) < F3a_u (k + 2)} := by
        refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
        gcongr
        · exact hs.1.le
        · exact hs.2
    _ = ENNReal.ofReal (F3a_u (k + 2) - F3a_u (k + 3)) *
          ((ENNReal.ofReal (F3a_u (k + 3) ^ n))⁻¹ * μ {z | len (z - y) < F3a_u (k + 2)}) := by
        rw [setLIntegral_const, Real.volume_Ioc, mul_comm]
    _ = F3a_a μ y k := by
        have hsub : F3a_u (k + 2) - F3a_u (k + 3) = F3a_u (k + 3) := by
          rw [F3a_u_succ (k + 2)]; ring
        rw [hsub, F3a_ofReal_u, F3a_ofReal_u_pow, ← ENNReal.rpow_neg, ← mul_assoc,
          F3a_two_rpow_add, mul_comm, F3a_a, F3a_c]
        congr 2
        push_cast
        ring

theorem F3a_pot_le_tsum (μ : Measure (Fin n → ℝ)) (y : Fin n → ℝ) :
    F3a_pot μ y ≤ ∑' k, F3a_a μ y k := by
  unfold F3a_pot
  calc ∫⁻ s in Ioc (0 : ℝ) (1 / 4), (ENNReal.ofReal (s ^ n))⁻¹ * μ {z | len (z - y) < s}
      ≤ ∫⁻ s in ⋃ k : ℕ, Ioc (F3a_u (k + 3)) (F3a_u (k + 2)),
          (ENNReal.ofReal (s ^ n))⁻¹ * μ {z | len (z - y) < s} :=
        lintegral_mono_set F3a_Ioc_subset_iUnion
    _ ≤ ∑' k : ℕ, ∫⁻ s in Ioc (F3a_u (k + 3)) (F3a_u (k + 2)),
          (ENNReal.ofReal (s ^ n))⁻¹ * μ {z | len (z - y) < s} :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' k, F3a_a μ y k := tsum_le_tsum fun k => F3a_piece_le μ y k

theorem F3a_lintegral_measure_ball_mul_le (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ]
    {r : ℝ} (hr : 0 < r) (h H : (Fin n → ℝ) → ℝ≥0∞) (hh : Measurable h)
    (hH : ∀ x y, len (y - x) < r → h y ≤ H x) :
    ∫⁻ y, μ {z | len (z - y) < r} * h y ≤ ENNReal.ofReal ((2 * r) ^ n) * ∫⁻ x, H x ∂μ := by
  set S := {q : (Fin n → ℝ) × (Fin n → ℝ) | len (q.2 - q.1) < r} with hS
  have hSm : MeasurableSet S :=
    (isOpen_lt (PLaplace.continuous_len.comp (continuous_snd.sub continuous_fst))
      continuous_const).measurableSet
  have hF : Measurable (S.indicator (fun q => h q.1)) := (hh.comp measurable_fst).indicator hSm
  have e1 : ∀ y, μ {z | len (z - y) < r} * h y =
      ∫⁻ x, S.indicator (fun q => h q.1) (y, x) ∂μ := by
    intro y
    have : (fun x => S.indicator (fun q => h q.1) (y, x)) =
        {z | len (z - y) < r}.indicator (fun _ => h y) := by
      funext x; simp only [S, Set.indicator, Set.mem_ofPred_eq]
    rw [this, lintegral_indicator_const (F3a_measurableSet_ball y r), mul_comm]
  calc ∫⁻ y, μ {z | len (z - y) < r} * h y
      = ∫⁻ y, ∫⁻ x, S.indicator (fun q => h q.1) (y, x) ∂μ := lintegral_congr e1
    _ = ∫⁻ x, (∫⁻ y, S.indicator (fun q => h q.1) (y, x)) ∂μ :=
        lintegral_lintegral_swap hF.aemeasurable
    _ ≤ ∫⁻ x, ENNReal.ofReal ((2 * r) ^ n) * H x ∂μ := by
        refine lintegral_mono fun x => ?_
        calc ∫⁻ y, S.indicator (fun q => h q.1) (y, x)
            ≤ ∫⁻ y, {y | len (y - x) < r}.indicator (fun _ => H x) y := by
              refine lintegral_mono fun y => ?_
              by_cases hxy : len (y - x) < r
              · have hm : (y, x) ∈ S := by
                  change len (x - y) < r
                  rwa [PLaplace.len_sub_comm]
                rw [Set.indicator_of_mem hm,
                  Set.indicator_of_mem (show y ∈ {y | len (y - x) < r} from hxy)]
                exact hH x y hxy
              · have hm : (y, x) ∉ S := by
                  intro hm'
                  have : len (x - y) < r := hm'
                  rw [PLaplace.len_sub_comm] at this
                  exact hxy this
                rw [Set.indicator_of_notMem hm]
                exact zero_le
          _ = H x * volume {y | len (y - x) < r} :=
              lintegral_indicator_const (F3a_measurableSet_ball x r) _
          _ ≤ H x * ENNReal.ofReal ((2 * r) ^ n) := by
              gcongr; exact F3a_volume_ball_le x hr
          _ = _ := mul_comm _ _
    _ = ENNReal.ofReal ((2 * r) ^ n) * ∫⁻ x, H x ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem F3a_measurable_a (μ : Measure (Fin n → ℝ)) [SFinite μ] (j : ℕ) :
    Measurable (fun y => F3a_a μ y j) :=
  (F3a_measurable_measure_ball_center μ _).mul_const _

theorem F3a_measurable_b (μ : Measure (Fin n → ℝ)) [SFinite μ] (j : ℕ) :
    Measurable (fun x => F3a_b μ x j) :=
  (F3a_measurable_measure_ball_center μ _).mul_const _

theorem F3a_D3 (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ] {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    ∫⁻ y, F3a_a μ y k * (∑ j ∈ Finset.range (k + 1), F3a_a μ y j) ^ s ≤
      (2 : ℝ≥0∞) ^ (2 * (n : ℝ) - 3) * ((2 : ℝ≥0∞)⁻¹ ^ k *
        ∫⁻ x, (∑ j ∈ Finset.range (k + 1), F3a_b μ x j) ^ s ∂μ) := by
  have hmono : ∀ x y, len (y - x) < F3a_u (k + 2) →
      ∑ j ∈ Finset.range (k + 1), F3a_a μ y j ≤ ∑ j ∈ Finset.range (k + 1), F3a_b μ x j := by
    intro x y hxy
    refine Finset.sum_le_sum fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    unfold F3a_a F3a_b
    refine mul_le_mul_left (measure_mono fun z hz => ?_) _
    have h1 : F3a_u (k + 2) ≤ F3a_u (j + 2) := F3a_u_anti (by omega)
    have h2 := PLaplace.len_add_le (z - y) (y - x)
    rw [sub_add_sub_cancel] at h2
    have h3 : len (z - y) < F3a_u (j + 2) := hz
    change len (z - x) < F3a_u (j + 1)
    rw [F3a_u_succ (j + 1)]
    linarith
  have hmeas : Measurable (fun y => F3a_c n k *
      (∑ j ∈ Finset.range (k + 1), F3a_a μ y j) ^ s) :=
    ((Finset.measurable_sum _ fun j _ => F3a_measurable_a μ j).pow_const s).const_mul _
  have key := F3a_lintegral_measure_ball_mul_le μ (F3a_u_pos (k + 2))
    (fun y => F3a_c n k * (∑ j ∈ Finset.range (k + 1), F3a_a μ y j) ^ s)
    (fun x => F3a_c n k * (∑ j ∈ Finset.range (k + 1), F3a_b μ x j) ^ s) hmeas
    (fun x y hxy => mul_le_mul_right (ENNReal.rpow_le_rpow (hmono x y hxy) hs) _)
  have hc : F3a_c n k ≠ ⊤ := F3a_two_rpow_ne_top _
  calc ∫⁻ y, F3a_a μ y k * (∑ j ∈ Finset.range (k + 1), F3a_a μ y j) ^ s
      = ∫⁻ y, μ {z | len (z - y) < F3a_u (k + 2)} *
          (F3a_c n k * (∑ j ∈ Finset.range (k + 1), F3a_a μ y j) ^ s) := by
        refine lintegral_congr fun y => ?_
        rw [F3a_a, mul_assoc]
    _ ≤ ENNReal.ofReal ((2 * F3a_u (k + 2)) ^ n) *
          ∫⁻ x, F3a_c n k * (∑ j ∈ Finset.range (k + 1), F3a_b μ x j) ^ s ∂μ := key
    _ = (2 : ℝ≥0∞) ^ (2 * (n : ℝ) - 3) * ((2 : ℝ≥0∞)⁻¹ ^ k *
          ∫⁻ x, (∑ j ∈ Finset.range (k + 1), F3a_b μ x j) ^ s ∂μ) := by
        rw [lintegral_const_mul' _ _ hc, ← F3a_u_succ, F3a_ofReal_u_pow, ← mul_assoc,
          ← mul_assoc, F3a_c, F3a_two_rpow_add, F3a_two_inv_pow, F3a_two_rpow_add]
        congr 2
        push_cast
        ring

theorem F3a_D5 (p : ℝ) (hp : 1 < p) (hpn : p < (n : ℝ)) (μ : Measure (Fin n → ℝ))
    (x : Fin n → ℝ) :
    ∑' j, (2 : ℝ≥0∞)⁻¹ ^ j * F3a_b μ x j ^ (1 / (p - 1)) ≤
      (2 : ℝ≥0∞) ^ (3 * ((n : ℝ) - 1) * (1 / (p - 1)) + 1) * wolff p hp μ x 1 := by
  set s : ℝ := 1 / (p - 1) with hs
  have hp1 : 0 < p - 1 := by linarith
  have hs0 : 0 < s := by positivity
  have hsp : s * (p - 1) = 1 := by rw [hs]; field_simp
  set K : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (3 * ((n : ℝ) - 1) * s + 1) with hK
  set f : ℝ → ℝ≥0∞ := fun t => ((μ {y | len (y - x) < t} /
    ENNReal.ofReal t ^ ((n : ℝ) - p)) ^ s) / ENNReal.ofReal t with hf
  have hw : wolff p hp μ x 1 = ∫⁻ t in Ioo 0 1, f t := rfl
  -- each dyadic piece
  have hA : ∀ j : ℕ, (2 : ℝ≥0∞)⁻¹ ^ j * F3a_b μ x j ^ s ≤
      K * ∫⁻ t in Ioo (F3a_u (j + 1)) (F3a_u j), f t := by
    intro j
    set M := μ {z | len (z - x) < F3a_u (j + 1)} with hM
    set L : ℝ≥0∞ := (M / (2 : ℝ≥0∞) ^ (-(j : ℝ) * ((n : ℝ) - p))) ^ s / (2 : ℝ≥0∞) ^ (-(j : ℝ))
      with hL
    have hLf : ∀ t ∈ Ioo (F3a_u (j + 1)) (F3a_u j), L ≤ f t := by
      intro t ht
      have ht0 : 0 < t := (F3a_u_pos (j + 1)).trans ht.1
      have hC : ENNReal.ofReal t ≤ (2 : ℝ≥0∞) ^ (-(j : ℝ)) := by
        rw [← F3a_ofReal_u]; exact ENNReal.ofReal_le_ofReal ht.2.le
      have hB : ENNReal.ofReal t ^ ((n : ℝ) - p) ≤ (2 : ℝ≥0∞) ^ (-(j : ℝ) * ((n : ℝ) - p)) := by
        rw [ENNReal.rpow_mul]
        exact ENNReal.rpow_le_rpow hC (by linarith)
      have hMt : M ≤ μ {y | len (y - x) < t} :=
        measure_mono fun z hz => lt_trans (show len (z - x) < F3a_u (j + 1) from hz) ht.1
      exact ENNReal.div_le_div (ENNReal.rpow_le_rpow (ENNReal.div_le_div hMt hB) hs0.le) hC
    have hint : L * (2 : ℝ≥0∞) ^ (-((j : ℝ) + 1)) ≤ ∫⁻ t in Ioo (F3a_u (j + 1)) (F3a_u j), f t := by
      calc L * (2 : ℝ≥0∞) ^ (-((j : ℝ) + 1))
          = ∫⁻ _ in Ioo (F3a_u (j + 1)) (F3a_u j), L := by
            rw [setLIntegral_const, Real.volume_Ioo]
            congr 1
            rw [F3a_u_succ j, show 2 * F3a_u (j + 1) - F3a_u (j + 1) = F3a_u (j + 1) by ring,
              F3a_ofReal_u]
            push_cast
            ring_nf
        _ ≤ _ := setLIntegral_mono' measurableSet_Ioo hLf
    refine le_trans (le_of_eq ?_) (mul_le_mul_right hint K)
    rw [F3a_b, F3a_c, ← hM, F3a_two_inv_pow, ENNReal.mul_rpow_of_nonneg _ _ hs0.le,
      ← ENNReal.rpow_mul, mul_left_comm, F3a_two_rpow_add, hL,
      ENNReal.div_rpow_of_nonneg _ _ hs0.le, ← ENNReal.rpow_mul, F3a_div_two_rpow,
      F3a_div_two_rpow]
    rw [show K * (M ^ s * (2 : ℝ≥0∞) ^ (-(-(j : ℝ) * ((n : ℝ) - p) * s)) * 2 ^ (-(-(j : ℝ))) *
        2 ^ (-((j : ℝ) + 1))) = M ^ s * (K * 2 ^ (-(-(j : ℝ) * ((n : ℝ) - p) * s)) *
        2 ^ (-(-(j : ℝ))) * 2 ^ (-((j : ℝ) + 1))) by ring]
    rw [hK, F3a_two_rpow_add, F3a_two_rpow_add, F3a_two_rpow_add]
    congr 2
    linear_combination (j : ℝ) * hsp
  -- the pieces are disjoint subintervals of `(0, 1)`
  have hdisj : Pairwise (Function.onFun Disjoint fun j : ℕ => Ioo (F3a_u (j + 1)) (F3a_u j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · refine Set.disjoint_left.2 fun t ht1 ht2 => ?_
      have : F3a_u j ≤ F3a_u (i + 1) := F3a_u_anti h
      exact lt_irrefl _ ((ht1.1.trans ht2.2).trans_le this)
    · refine Set.disjoint_left.2 fun t ht1 ht2 => ?_
      have : F3a_u i ≤ F3a_u (j + 1) := F3a_u_anti h
      exact lt_irrefl _ ((ht2.1.trans ht1.2).trans_le this)
  have hsub : (⋃ j : ℕ, Ioo (F3a_u (j + 1)) (F3a_u j)) ⊆ Ioo 0 1 := by
    refine iUnion_subset fun j => Ioo_subset_Ioo (F3a_u_pos (j + 1)).le ?_
    have h0 : F3a_u 0 = 1 := by simp [F3a_u]
    exact (F3a_u_anti (Nat.zero_le j)).trans_eq h0
  calc ∑' j, (2 : ℝ≥0∞)⁻¹ ^ j * F3a_b μ x j ^ s
      ≤ ∑' j, K * ∫⁻ t in Ioo (F3a_u (j + 1)) (F3a_u j), f t := tsum_le_tsum hA
    _ = K * ∫⁻ t in ⋃ j : ℕ, Ioo (F3a_u (j + 1)) (F3a_u j), f t := by
        rw [ENNReal.tsum_mul_left, lintegral_iUnion (fun j => measurableSet_Ioo) hdisj]
    _ ≤ K * wolff p hp μ x 1 := by
        rw [hw]
        exact mul_le_mul_right (lintegral_mono_set hsub) K

/-- **Hedberg–Wolff inequality** (order one, unit cutoff), for the truncated order-one potential
`F3a_pot`: `∫ (pot μ)^{p'} ≤ A E(p, μ, 1)` with `A = A(n, p)`. -/
theorem F3a_hedbergWolff (p : ℝ) (hp : 1 < p) (hpn : p < (n : ℝ)) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ],
      ∫⁻ y, F3a_pot μ y ^ (p / (p - 1)) ≤ A * wolffEnergy p hp μ 1 := by
  set q : ℝ := p / (p - 1) with hq
  have hp1 : 0 < p - 1 := by linarith
  have hq1 : 1 ≤ q := by rw [hq, le_div_iff₀ hp1]; linarith
  have hqs : q - 1 = 1 / (p - 1) := by rw [hq]; field_simp; ring
  have hs0 : 0 < 1 / (p - 1) := by positivity
  obtain ⟨H, hH, hHardy⟩ := F3a_hardy hs0
  set K : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (3 * ((n : ℝ) - 1) * (1 / (p - 1)) + 1) with hK
  refine ⟨ENNReal.ofReal q * (2 : ℝ≥0∞) ^ (2 * (n : ℝ) - 3) * H * K,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (F3a_two_rpow_ne_top _)) hH) (F3a_two_rpow_ne_top _), fun μ _ => ?_⟩
  have hmA : ∀ k, Measurable (fun y => F3a_a μ y k *
      (∑ j ∈ Finset.range (k + 1), F3a_a μ y j) ^ (1 / (p - 1))) := fun k =>
    (F3a_measurable_a μ k).mul
      ((Finset.measurable_sum _ fun j _ => F3a_measurable_a μ j).pow_const _)
  have hmB : ∀ k, Measurable (fun x => (2 : ℝ≥0∞)⁻¹ ^ k *
      (∑ j ∈ Finset.range (k + 1), F3a_b μ x j) ^ (1 / (p - 1))) := fun k =>
    ((Finset.measurable_sum _ fun j _ => F3a_measurable_b μ j).pow_const _).const_mul _
  calc ∫⁻ y, F3a_pot μ y ^ q
      ≤ ∫⁻ y, (∑' k, F3a_a μ y k) ^ q :=
        lintegral_mono fun y => ENNReal.rpow_le_rpow (F3a_pot_le_tsum μ y) (by linarith)
    _ ≤ ∫⁻ y, ENNReal.ofReal q * ∑' k, F3a_a μ y k *
          (∑ j ∈ Finset.range (k + 1), F3a_a μ y j) ^ (1 / (p - 1)) := by
        refine lintegral_mono fun y => ?_
        have := F3a_tsum_rpow_le (F3a_a μ y) hq1
        rwa [hqs] at this
    _ = ENNReal.ofReal q * ∑' k, ∫⁻ y, F3a_a μ y k *
          (∑ j ∈ Finset.range (k + 1), F3a_a μ y j) ^ (1 / (p - 1)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_tsum fun k => (hmA k).aemeasurable]
    _ ≤ ENNReal.ofReal q * ∑' k, (2 : ℝ≥0∞) ^ (2 * (n : ℝ) - 3) * ((2 : ℝ≥0∞)⁻¹ ^ k *
          ∫⁻ x, (∑ j ∈ Finset.range (k + 1), F3a_b μ x j) ^ (1 / (p - 1)) ∂μ) := by
        gcongr with k
        exact F3a_D3 μ hs0.le k
    _ = ENNReal.ofReal q * (2 : ℝ≥0∞) ^ (2 * (n : ℝ) - 3) * ∫⁻ x, ∑' k, (2 : ℝ≥0∞)⁻¹ ^ k *
          (∑ j ∈ Finset.range (k + 1), F3a_b μ x j) ^ (1 / (p - 1)) ∂μ := by
        rw [lintegral_tsum fun k => (hmB k).aemeasurable, ENNReal.tsum_mul_left, mul_assoc]
        congr 2
        refine tsum_congr fun k => ?_
        rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 two_ne_zero))]
    _ ≤ ENNReal.ofReal q * (2 : ℝ≥0∞) ^ (2 * (n : ℝ) - 3) *
          ∫⁻ x, H * (K * wolff p hp μ x 1) ∂μ := by
        gcongr with x
        exact (hHardy (F3a_b μ x)).trans (by gcongr; exact F3a_D5 p hp hpn μ x)
    _ = ENNReal.ofReal q * (2 : ℝ≥0∞) ^ (2 * (n : ℝ) - 3) * H * K * wolffEnergy p hp μ 1 := by
        rw [lintegral_const_mul' _ _ hH, lintegral_const_mul' _ _ (F3a_two_rpow_ne_top _)]
        unfold wolffEnergy
        ring

/-! ### The graph norm of `w` -/

theorem F3a_lintegral_abs_rpow_le (D : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    [Fact (1 ≤ p)] (hp : 1 < p) {φ : (Fin n → ℝ) → ℝ}
    (hsupp : tsupport φ ⊆ (D : Set (Fin n → ℝ))) (w : zeroTraceSubspace D p)
    (hval : (w : SobolevSpace D p).value =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] φ) :
    (∫⁻ x, ENNReal.ofReal |φ x| ^ p) ^ (1 / p) ≤ ENNReal.ofReal ‖w‖ := by
  have hp0 : 0 < p := by linarith
  have hsup : (Function.support fun x => ENNReal.ofReal |φ x| ^ p) ⊆
      (D : Set (Fin n → ℝ)) := by
    intro x hx
    by_contra hxD
    apply hx
    have : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxD (hsupp h))
    simp [this, ENNReal.zero_rpow_of_pos hp0]
  have e1 : ∫⁻ x, ENNReal.ofReal |φ x| ^ p = eLpNorm' (w : SobolevSpace D p).value p
      (volume.restrict (D : Set (Fin n → ℝ))) ^ p := by
    rw [← setLIntegral_eq_of_support_subset hsup, ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp0]
    refine lintegral_congr_ae ?_
    filter_upwards [hval] with x hx
    rw [hx, Real.eNorm_eq_ofReal_abs]
  have e2 : eLpNorm' (w : SobolevSpace D p).value p (volume.restrict (D : Set (Fin n → ℝ))) =
      ENNReal.ofReal ‖(w : SobolevSpace D p).value‖ := by
    rw [ofReal_norm, Lp.eNorm_def,
      eLpNorm_eq_eLpNorm' (by simpa using hp0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    exact Lp.aestronglyMeasurable _
  rw [e1, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one, e2]
  exact ENNReal.ofReal_le_ofReal (WithLp.norm_fst_le (x := ((w : SobolevSpace D p) :
    WithLp (ENNReal.ofReal p) (Lp ℝ (ENNReal.ofReal p) (volume.restrict (D : Set (Fin n → ℝ))) ×
      Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) (volume.restrict (D : Set (Fin n → ℝ)))))))

theorem F3a_lintegral_grad_rpow_le (D : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    [Fact (1 ≤ p)] (hp : 1 < p) {φ : (Fin n → ℝ) → ℝ}
    (hsupp : tsupport φ ⊆ (D : Set (Fin n → ℝ))) (w : zeroTraceSubspace D p)
    (hgrad : (fun x => WithLp.ofLp ((w : SobolevSpace D p).grad x))
      =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] (fun x i => fderiv ℝ φ x (Pi.single i 1))) :
    (∫⁻ x, ENNReal.ofReal (len (fun i => fderiv ℝ φ x (Pi.single i 1))) ^ p) ^ (1 / p) ≤
      ENNReal.ofReal ‖w‖ := by
  have hp0 : 0 < p := by linarith
  have hsup : (Function.support fun x =>
      ENNReal.ofReal (len (fun i => fderiv ℝ φ x (Pi.single i 1))) ^ p) ⊆
      (D : Set (Fin n → ℝ)) := by
    intro x hx
    by_contra hxD
    apply hx
    have : fderiv ℝ φ x = 0 :=
      Function.notMem_support.1 (fun h => hxD (hsupp (support_fderiv_subset ℝ h)))
    simp [this, len, dot, ENNReal.zero_rpow_of_pos hp0]
  have e1 : ∫⁻ x, ENNReal.ofReal (len (fun i => fderiv ℝ φ x (Pi.single i 1))) ^ p =
      eLpNorm' (w : SobolevSpace D p).grad p (volume.restrict (D : Set (Fin n → ℝ))) ^ p := by
    rw [← setLIntegral_eq_of_support_subset hsup, ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp0]
    refine lintegral_congr_ae ?_
    filter_upwards [hgrad] with x hx
    have : ‖(w : SobolevSpace D p).grad x‖ = len (WithLp.ofLp ((w : SobolevSpace D p).grad x)) := by
      rw [PLaplace.len_eq_euclideanNorm, WithLp.toLp_ofLp]
    rw [← ofReal_norm, this, hx]
  have e2 : eLpNorm' (w : SobolevSpace D p).grad p (volume.restrict (D : Set (Fin n → ℝ))) =
      ENNReal.ofReal ‖(w : SobolevSpace D p).grad‖ := by
    rw [ofReal_norm, Lp.eNorm_def,
      eLpNorm_eq_eLpNorm' (by simpa using hp0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    exact Lp.aestronglyMeasurable _
  rw [e1, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one, e2]
  exact ENNReal.ofReal_le_ofReal (WithLp.norm_snd_le (x := ((w : SobolevSpace D p) :
    WithLp (ENNReal.ofReal p) (Lp ℝ (ENNReal.ofReal p) (volume.restrict (D : Set (Fin n → ℝ))) ×
      Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) (volume.restrict (D : Set (Fin n → ℝ)))))))

theorem F3a_lintegral_G_rpow_le (D : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    [Fact (1 ≤ p)] (hp : 1 < p) {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : tsupport φ ⊆ (D : Set (Fin n → ℝ))) (w : zeroTraceSubspace D p)
    (hval : (w : SobolevSpace D p).value =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] φ)
    (hgrad : (fun x => WithLp.ofLp ((w : SobolevSpace D p).grad x))
      =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] (fun x i => fderiv ℝ φ x (Pi.single i 1))) :
    (∫⁻ y, ENNReal.ofReal (F3a_G φ y) ^ p) ^ (1 / p) ≤ 5 * ENNReal.ofReal ‖w‖ := by
  have hp0 : 0 < p := by linarith
  set f1 : (Fin n → ℝ) → ℝ≥0∞ := fun y => 4 * ENNReal.ofReal |φ y| with hf1def
  set f2 : (Fin n → ℝ) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (len (fun i => fderiv ℝ φ y (Pi.single i 1))) with hf2def
  have hG : ∀ y, ENNReal.ofReal (F3a_G φ y) = (f1 + f2) y := by
    intro y
    simp only [F3a_G, f1, f2, Pi.add_apply]
    rw [ENNReal.ofReal_add (by positivity) (PLaplace.len_nonneg _), ENNReal.ofReal_mul (by
        norm_num),
      ENNReal.ofReal_ofNat]
  have hf1 : Measurable f1 :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.comp hφ.continuous).measurable).const_mul 4
  have hf2 : Measurable f2 :=
    ENNReal.measurable_ofReal.comp
      (PLaplace.continuous_len.comp (F3a_continuous_grad hφ)).measurable
  have h4 : (∫⁻ y, f1 y ^ p) ^ (1 / p) =
      4 * (∫⁻ y, ENNReal.ofReal |φ y| ^ p) ^ (1 / p) := by
    simp only [f1]
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofNat_ne_top),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  calc (∫⁻ y, ENNReal.ofReal (F3a_G φ y) ^ p) ^ (1 / p)
      = (∫⁻ y, (f1 + f2) y ^ p) ^ (1 / p) := by simp_rw [hG]
    _ ≤ (∫⁻ y, f1 y ^ p) ^ (1 / p) + (∫⁻ y, f2 y ^ p) ^ (1 / p) :=
        ENNReal.lintegral_Lp_add_le hf1.aemeasurable hf2.aemeasurable hp.le
    _ ≤ 4 * ENNReal.ofReal ‖w‖ + ENNReal.ofReal ‖w‖ := by
        rw [h4]
        exact add_le_add (mul_le_mul_right (F3a_lintegral_abs_rpow_le D p hp hsupp w hval) 4)
          (F3a_lintegral_grad_rpow_le D p hp hsupp w hgrad)
    _ = 5 * ENNReal.ofReal ‖w‖ := by ring

end F3aHelpers

/-- For `1 < p < n` there is `C = C(n, p) > 0` such that
for every open `D`, every finite positive measure `σ` on `D` with finite Wolff energy at cutoff
`1`, and every smooth test `φ` compactly supported in `D`, with graph class `w` in
`W^{1,p}_0(D)`, `|∫ φ dσ| ≤ C E(p, σ, 1)^{1/p'} ‖(φ, Dφ)‖_{W^{1,p}}`, `p' = p/(p - 1)`, in the
full graph norm of `w` (Hedberg–Wolff with order-one Bessel duality). This yields the unique
extension
to the Sobolev dual in `exists_unique_dual_of_wolffEnergy`. -/
theorem abs_integral_le_wolffEnergy_rpow_mul_norm {n : ℕ} (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p < (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : TopologicalSpace.Opens (Fin n → ℝ)) (σ : Measure D)
      [IsFiniteMeasure σ], wolffEnergy p hp (σ.map Subtype.val) 1 < ⊤ →
      ∀ (φ : (Fin n → ℝ) → ℝ) (w : zeroTraceSubspace D p),
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ (D : Set (Fin n → ℝ)) →
        (w : SobolevSpace D p).value =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] φ →
        (fun x => WithLp.ofLp ((w : SobolevSpace D p).grad x))
          =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] (fun x i => fderiv ℝ φ x (Pi.single i 1)) →
        ENNReal.ofReal |∫ y, φ y ∂σ| ≤
          ENNReal.ofReal C * wolffEnergy p hp (σ.map Subtype.val) 1 ^ (1 / (p / (p - 1))) *
            ENNReal.ofReal ‖w‖ := by
  obtain ⟨A, hA, hHW⟩ := F3a_hedbergWolff (n := n) p hp hpn
  have hp1 : 0 < p - 1 := by linarith
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  have hκ0 : F3a_κ n ≠ 0 := F3a_κ_pos.ne'
  have hκt : F3a_κ n ≠ ⊤ := F3a_κ_lt_top.ne
  set K : ENNReal := (F3a_κ n)⁻¹ * 5 * A ^ (1 / (p / (p - 1))) with hKdef
  have hK : K ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hκ0) (by norm_num))
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hA)
  refine ⟨K.toReal + 1, by positivity, ?_⟩
  intro D σ _ _ φ w hφ _ hsupp hval hgrad
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  set μ : Measure (Fin n → ℝ) := σ.map Subtype.val with hμ
  have hφm : Measurable (fun x => ENNReal.ofReal |φ x|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.comp hφ.continuous).measurable
  have h1 : ENNReal.ofReal |∫ y, φ y ∂σ| ≤ ∫⁻ x, ENNReal.ofReal |φ x| ∂μ := by
    calc ENNReal.ofReal |∫ y, φ y ∂σ| = ‖∫ y, φ y ∂σ‖ₑ := (Real.eNorm_eq_ofReal_abs _).symm
      _ ≤ ∫⁻ y, ‖φ y‖ₑ ∂σ := eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ y, ENNReal.ofReal |φ y| ∂σ := by simp_rw [Real.eNorm_eq_ofReal_abs]
      _ = ∫⁻ x, ENNReal.ofReal |φ x| ∂μ := (lintegral_map hφm measurable_subtype_coe).symm
  have h2 := F3a_rep μ hφ1
  have h3 : ∫⁻ y, ENNReal.ofReal (F3a_G φ y) * F3a_pot μ y ≤
      (∫⁻ y, ENNReal.ofReal (F3a_G φ y) ^ p) ^ (1 / p) *
        (∫⁻ y, F3a_pot μ y ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
      (ENNReal.measurable_ofReal.comp (F3a_continuous_G hφ1).measurable).aemeasurable
      (F3a_measurable_pot μ).aemeasurable
  have h4 : (∫⁻ y, F3a_pot μ y ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) ≤
      A ^ (1 / (p / (p - 1))) * wolffEnergy p hp μ 1 ^ (1 / (p / (p - 1))) := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    exact ENNReal.rpow_le_rpow (hHW μ) (by positivity)
  have h5 := F3a_lintegral_G_rpow_le D p hp hφ1 hsupp w hval hgrad
  have hX : ∫⁻ x, ENNReal.ofReal |φ x| ∂μ ≤
      (F3a_κ n)⁻¹ * ∫⁻ y, ENNReal.ofReal (F3a_G φ y) * F3a_pot μ y := by
    calc ∫⁻ x, ENNReal.ofReal |φ x| ∂μ
        = (F3a_κ n)⁻¹ * (F3a_κ n * ∫⁻ x, ENNReal.ofReal |φ x| ∂μ) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hκ0 hκt, one_mul]
      _ ≤ _ := mul_le_mul_right h2 _
  calc ENNReal.ofReal |∫ y, φ y ∂σ|
      ≤ (F3a_κ n)⁻¹ * ((5 * ENNReal.ofReal ‖w‖) *
          (A ^ (1 / (p / (p - 1))) * wolffEnergy p hp μ 1 ^ (1 / (p / (p - 1))))) :=
        h1.trans (hX.trans (mul_le_mul_right (h3.trans (mul_le_mul' h5 h4)) _))
    _ = K * wolffEnergy p hp μ 1 ^ (1 / (p / (p - 1))) * ENNReal.ofReal ‖w‖ := by
        rw [hKdef]; ring
    _ ≤ ENNReal.ofReal (K.toReal + 1) * wolffEnergy p hp μ 1 ^ (1 / (p / (p - 1))) *
          ENNReal.ofReal ‖w‖ := by
        refine mul_le_mul_left (mul_le_mul_left ?_ _) _
        calc K = ENNReal.ofReal K.toReal := (ENNReal.ofReal_toReal hK).symm
          _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

end PLaplace

end
