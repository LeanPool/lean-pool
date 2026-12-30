/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Classical.CoordinateSlice.Defs
public import LeanPool.SolaUnique.Library.Classical.CoordinateSlice.Trace
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Tested slices at prescribed heights

Points of `ℝ^{m+1}` are split as `(r, y)`, with `I = (a, b)`, `B = ∏ᵢ (lᵢ, hᵢ)` and
`νQ = νI.prod νB`. Let `g ∈ L¹(νQ)` be the weak first partial of `u ∈ L¹(νQ)` and let
`U: C([a, b], L¹(νB))` be the continuous slice representative of `u`. For a smooth
test `ψ` with compact support in `Q`:

* `tested_slice_representation`: `t ↦ ∫_B ψ(t, y) U(t)(y) dy` is continuous on `[a, b]`, agrees
  a.e. with `r ↦ ∫_B ψ(r, y) u(r, y) dy`, and is bounded by `sup |ψ| · (‖u‖₁ / (b - a) + ‖g‖₁)`;
* `tendsto_smooth_tested_slices`: if `C¹` functions `wⱼ` converge to `u` in `L¹(νQ)` and their
  first partials converge to `g`, then `∫_B ψ(t, y) wⱼ(t, y) dy → ∫_B ψ(t, y) U(t)(y) dy` at every
  `t ∈ [a, b]`.

For the second statement, classical integration by parts makes `∂₁wⱼ` the weak first partial of
`wⱼ` on `Q`, so `g - ∂₁wⱼ` is the weak first partial of `u - wⱼ`. Its continuous slice `Vⱼ`
obeys `‖Vⱼ t‖ ≤ ‖u - wⱼ‖₁ / (b - a) + ‖g - ∂₁wⱼ‖₁` by the slice estimate. The tested slices of
`Vⱼ` and the
difference of the tested slices of `U` and of `wⱼ` are continuous and agree a.e. on `(a, b)`,
hence everywhere on `[a, b]` (`S2_tested_difference_le`).
-/

public section

section S2Helpers

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace

/-- Testing an `L¹` class against a function bounded by `M` costs at most `M ‖f‖₁`. -/
theorem S2_abs_integral_mul_le {β : Type*} [MeasurableSpace β] {ν : Measure β}
    (φ : β → ℝ) {M : ℝ} (hM : ∀ y, |φ y| ≤ M) (f : Lp ℝ 1 ν) :
    |∫ y, φ y * f y ∂ν| ≤ M * ‖f‖ := by
  rw [L1.norm_eq_integral_norm, ← integral_const_mul]
  have h1 := norm_integral_le_integral_norm (μ := ν) (fun y => φ y * f y)
  rw [Real.norm_eq_abs] at h1
  refine h1.trans (integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg _)
    ((L1.integrable_coeFn f).norm.const_mul M) (ae_of_all _ fun y => ?_))
  change ‖φ y * f y‖ ≤ M * ‖f y‖
  rw [norm_mul, Real.norm_eq_abs (φ y)]
  exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _)

/-- A continuous `L¹`-valued map tested against uniformly bounded tests that depend continuously
on the parameter gives a continuous scalar function. -/
theorem S2_continuous_tested {X β : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [MeasurableSpace β]
    {ν : Measure β} (F : X → Lp ℝ 1 ν) (hF : Continuous F) (Φ : X → β → ℝ)
    (hΦc : ∀ y, Continuous fun x => Φ x y) (hΦm : ∀ x, AEStronglyMeasurable (Φ x) ν)
    {M : ℝ} (hM : ∀ x y, |Φ x y| ≤ M) :
    Continuous fun x => ∫ y, Φ x y * F x y ∂ν := by
  rw [continuous_iff_continuousAt]
  intro x0
  have hS : Continuous fun x => ∫ y, Φ x y * F x0 y ∂ν := by
    refine continuous_of_dominated (bound := fun y => M * ‖F x0 y‖)
      (fun x => (hΦm x).mul (Lp.aestronglyMeasurable _)) (fun x => ae_of_all _ fun y => ?_)
      ((L1.integrable_coeFn _).norm.const_mul M)
      (ae_of_all _ fun y => (hΦc y).mul continuous_const)
    rw [norm_mul, Real.norm_eq_abs (Φ x y)]
    exact mul_le_mul_of_nonneg_right (hM x y) (norm_nonneg _)
  have hD : Tendsto (fun x => ∫ y, Φ x y * F x y ∂ν - ∫ y, Φ x y * F x0 y ∂ν) (𝓝 x0)
      (𝓝 0) := by
    have hlim : Tendsto (fun x => M * ‖F x - F x0‖) (𝓝 x0) (𝓝 0) := by
      have h0 : Tendsto (fun x => F x - F x0) (𝓝 x0) (𝓝 0) := by
        simpa using (hF.tendsto x0).sub_const (F x0)
      simpa using h0.norm.const_mul M
    refine squeeze_zero_norm (fun x => ?_) hlim
    have hint : ∀ G : Lp ℝ 1 ν, Integrable (fun y => Φ x y * G y) ν := fun G =>
      (L1.integrable_coeFn G).bdd_mul (hΦm x)
        (ae_of_all _ fun y => (Real.norm_eq_abs _).le.trans (hM x y))
    rw [← integral_sub (hint _) (hint _), Real.norm_eq_abs]
    have e : ∫ y, (Φ x y * F x y - Φ x y * F x0 y) ∂ν = ∫ y, Φ x y * (F x - F x0) y ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (F x) (F x0)] with y hy
      rw [hy, Pi.sub_apply, mul_sub]
    rw [e]
    exact S2_abs_integral_mul_le (Φ x) (hM x) _
  have h := hD.add (hS.tendsto x0)
  simp only [sub_add_cancel, zero_add] at h
  exact h

/-- A continuous function on `ℝ × ℝᵐ` is integrable on the box `Q`. -/
theorem S2_integrable_of_continuous {m : ℕ} (a b : ℝ) (l h : Fin m → ℝ)
    {f : ℝ × (Fin m → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f ((volume.restrict (Set.Ioo a b)).prod
      (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))) := by
  rw [Measure.prod_restrict]
  change IntegrableOn f _ volume
  exact (hf.continuousOn.integrableOn_compact
    (isCompact_Icc.prod (isCompact_univ_pi fun i => isCompact_Icc))).mono_set
    (Set.prod_mono Set.Ioo_subset_Icc_self (Set.pi_mono fun i _ => Set.Ioo_subset_Icc_self))

/-- Classical integration by parts in the first coordinate on the box `Q`, for a `C¹` function
against a smooth test with compact support in `Q`. -/
theorem S2_ibp {m : ℕ} (a b : ℝ) (l h : Fin m → ℝ) {w : ℝ × (Fin m → ℝ) → ℝ}
    (hw : ContDiff ℝ 1 w) (ψ : ℝ × (Fin m → ℝ) → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Set.Ioo a b ×ˢ Set.univ.pi (fun i => Set.Ioo (l i) (h i))) :
    ∫ z, w z * fderiv ℝ ψ z (1, 0) ∂((volume.restrict (Set.Ioo a b)).prod
        (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))) =
      -∫ z, fderiv ℝ w z (1, 0) * ψ z ∂((volume.restrict (Set.Ioo a b)).prod
        (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))) := by
  rw [Measure.prod_restrict]
  change ∫ z in Set.Ioo a b ×ˢ Set.univ.pi (fun i => Set.Ioo (l i) (h i)),
      w z * fderiv ℝ ψ z (1, 0) =
    -∫ z in Set.Ioo a b ×ˢ Set.univ.pi (fun i => Set.Ioo (l i) (h i)), fderiv ℝ w z (1, 0) * ψ z
  have hdψ : Continuous fun z => fderiv ℝ ψ z (1, 0) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdw : Continuous fun z => fderiv ℝ w z (1, 0) :=
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have e1 : ∫ z in Set.Ioo a b ×ˢ Set.univ.pi (fun i => Set.Ioo (l i) (h i)),
      w z * fderiv ℝ ψ z (1, 0) = ∫ z, w z * fderiv ℝ ψ z (1, 0) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    rw [fderiv_of_notMem_tsupport ℝ (fun hz' => hz (hψs hz')), zero_apply,
      mul_zero]
  have e2 : ∫ z in Set.Ioo a b ×ˢ Set.univ.pi (fun i => Set.Ioo (l i) (h i)),
      fderiv ℝ w z (1, 0) * ψ z = ∫ z, fderiv ℝ w z (1, 0) * ψ z := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    rw [image_eq_zero_of_notMem_tsupport (fun hz' => hz (hψs hz')), mul_zero]
  rw [e1, e2]
  have c1 : HasCompactSupport fun z => fderiv ℝ w z (1, 0) * ψ z := hψc.mul_left
  have c2 : HasCompactSupport fun z => w z * fderiv ℝ ψ z (1, 0) :=
    (hψc.fderiv_apply (𝕜 := ℝ) (1, 0)).mul_left
  have c3 : HasCompactSupport fun z => w z * ψ z := hψc.mul_left
  have := isAddHaarMeasure_volume_pi (Fin m)
  have : (volume : Measure (ℝ × (Fin m → ℝ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hdw.mul hψ.continuous).integrable_of_hasCompactSupport c1)
    ((hw.continuous.mul hdψ).integrable_of_hasCompactSupport c2)
    ((hw.continuous.mul hψ.continuous).integrable_of_hasCompactSupport c3)
    (fun z _ => (hw.differentiable (by simp)) z)
    (fun z _ => (hψ.differentiable (by simp)) z)

/-- If `g` is the weak first partial of `u` and `w` is `C¹`, then `g - ∂₁w` is the weak first
partial of `u - w` on `Q`. -/
theorem S2_hasWeak_sub {m : ℕ} (a b : ℝ) (l h : Fin m → ℝ)
    (u g W D : Lp ℝ 1 ((volume.restrict (Set.Ioo a b)).prod
      (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))))
    (hd : HasWeakFirstPartialOnBox a b l h u g) {w : ℝ × (Fin m → ℝ) → ℝ}
    (hw : ContDiff ℝ 1 w)
    (hW : ⇑W =ᵐ[(volume.restrict (Set.Ioo a b)).prod
      (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))] w)
    (hD : ⇑D =ᵐ[(volume.restrict (Set.Ioo a b)).prod
      (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))]
        fun z => fderiv ℝ w z (1, 0)) :
    HasWeakFirstPartialOnBox a b l h (u - W) (g - D) := by
  intro ψ hψ hψc hψs
  have key := hd ψ hψ hψc hψs
  have ibp := S2_ibp a b l h hw ψ hψ hψc hψs
  have hdψ : Continuous fun z => fderiv ℝ ψ z (1, 0) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C1, hC1⟩ := hdψ.bounded_above_of_compact_support (hψc.fderiv_apply (𝕜 := ℝ) (1, 0))
  obtain ⟨C0, hC0⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  have hwi := (L1.integrable_coeFn W).congr hW
  have hdwi := (L1.integrable_coeFn D).congr hD
  have i1 := ((L1.integrable_coeFn u).bdd_mul hdψ.aestronglyMeasurable
    (ae_of_all _ hC1)).congr (ae_of_all _ fun z => mul_comm _ _)
  have i2 := (hwi.bdd_mul hdψ.aestronglyMeasurable
    (ae_of_all _ hC1)).congr (ae_of_all _ fun z => mul_comm _ _)
  have i3 := ((L1.integrable_coeFn g).bdd_mul hψ.continuous.aestronglyMeasurable
    (ae_of_all _ hC0)).congr (ae_of_all _ fun z => mul_comm _ _)
  have i4 := (hdwi.bdd_mul hψ.continuous.aestronglyMeasurable
    (ae_of_all _ hC0)).congr (ae_of_all _ fun z => mul_comm _ _)
  calc ∫ z, (u - W) z * fderiv ℝ ψ z (1, 0) ∂((volume.restrict (Set.Ioo a b)).prod
        (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i))))
      = ∫ z, (u z * fderiv ℝ ψ z (1, 0) - w z * fderiv ℝ ψ z (1, 0))
          ∂((volume.restrict (Set.Ioo a b)).prod
            (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))) := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub u W, hW] with z h1 h2
        rw [h1, Pi.sub_apply, h2, sub_mul]
    _ = ∫ z, u z * fderiv ℝ ψ z (1, 0) ∂((volume.restrict (Set.Ioo a b)).prod
            (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))) -
          ∫ z, w z * fderiv ℝ ψ z (1, 0) ∂((volume.restrict (Set.Ioo a b)).prod
            (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))) :=
        integral_sub i1 i2
    _ = -(∫ z, g z * ψ z ∂((volume.restrict (Set.Ioo a b)).prod
            (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))) -
          ∫ z, fderiv ℝ w z (1, 0) * ψ z ∂((volume.restrict (Set.Ioo a b)).prod
            (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i))))) := by
        rw [key, ibp]
        ring
    _ = -∫ z, (g z * ψ z - fderiv ℝ w z (1, 0) * ψ z) ∂((volume.restrict (Set.Ioo a b)).prod
            (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))) := by
        rw [integral_sub i3 i4]
    _ = -∫ z, (g - D) z * ψ z ∂((volume.restrict (Set.Ioo a b)).prod
            (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))) := by
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub g D, hD] with z h1 h2
        rw [h1, Pi.sub_apply, h2, sub_mul]

/-- At every height, the tested slice of a `C¹` function `w` differs from the tested continuous
slice of `u` by at most `sup |ψ| · (‖w - u‖₁ / (b - a) + ‖∂₁w - g‖₁)`. -/
theorem S2_tested_difference_le {m : ℕ} (a b : ℝ) (hab : a < b) (l h : Fin m → ℝ)
    (hlh : ∀ i, l i < h i)
    (u g : Lp ℝ 1 ((volume.restrict (Set.Ioo a b)).prod
      (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))))
    (hd : HasWeakFirstPartialOnBox a b l h u g)
    (U : C(Set.Icc a b, Lp ℝ 1 (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))))
    (hU : IsSliceRep a b hab l h u U)
    (ψ : ℝ × (Fin m → ℝ) → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {C : ℝ} (hC : ∀ z, |ψ z| ≤ C)
    {w : ℝ × (Fin m → ℝ) → ℝ} (hw : ContDiff ℝ 1 w) (t : Set.Icc a b) :
    |∫ y, ψ (t.val, y) * w (t.val, y)
        ∂volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)) -
      ∫ y, ψ (t.val, y) * U t y ∂volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i))| ≤
      C * ((b - a)⁻¹ * (eLpNorm (fun z => w z - u z) 1
          ((volume.restrict (Set.Ioo a b)).prod
            (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i))))).toReal +
        (eLpNorm (fun z => fderiv ℝ w z (1, 0) - g z) 1
          ((volume.restrict (Set.Ioo a b)).prod
            (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i))))).toReal) := by
  have hWi := S2_integrable_of_continuous a b l h hw.continuous
  have hdw : Continuous fun z => fderiv ℝ w z (1, 0) :=
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDi := S2_integrable_of_continuous a b l h hdw
  have hW := hWi.coeFn_toL1
  have hD := hDi.coeFn_toL1
  have hdV := S2_hasWeak_sub a b l h u g _ _ hd hw hW hD
  obtain ⟨V, hV, -, -, -, hVb⟩ :=
    exists_unique_continuous_slice a b hab l h hlh _ _ hdV
  have hBfin : volume (Set.univ.pi fun i => Set.Ioo (l i) (h i)) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (Set.pi_mono fun i _ => Set.Ioo_subset_Icc_self))
      (isCompact_univ_pi fun i => isCompact_Icc (a := l i) (b := h i)).measure_lt_top).ne
  have : IsFiniteMeasure (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i))) :=
    isFiniteMeasure_restrict.2 hBfin
  have hpw : Continuous fun z => ψ z * w z := hψ.continuous.mul hw.continuous
  obtain ⟨K, hK⟩ := hpw.bounded_above_of_compact_support (hψc.mul_right (f' := w))
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hM : ∀ (s : Set.Icc a b) y, |ψ (s.val, y)| ≤ C := fun s y => hC _
  have hψt : ∀ y, Continuous fun s : Set.Icc a b => ψ (s.val, y) := fun y =>
    hψ.continuous.comp (continuous_subtypeVal.prodMk continuous_const)
  have hψm : ∀ (x : ℝ), AEStronglyMeasurable (fun y => ψ (x, y))
      (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i))) := fun x =>
    (hψ.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hT := S2_continuous_tested (fun s => V s) V.continuous (fun s y => ψ (s.val, y)) hψt
    (fun s => hψm s.val) hM
  have hS := S2_continuous_tested (fun s => U s) U.continuous (fun s y => ψ (s.val, y)) hψt
    (fun s => hψm s.val) hM
  have hP : Continuous fun s : Set.Icc a b => ∫ y, ψ (s.val, y) * w (s.val, y)
      ∂volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)) :=
    continuous_of_dominated (bound := fun _ => K)
      (fun s => (hpw.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun s => ae_of_all _ fun y => hK _) (integrable_const K)
      (ae_of_all _ fun y => hpw.comp (continuous_subtypeVal.prodMk continuous_const))
  have hprod : ∀ᵐ z ∂(volume.restrict (Set.Ioo a b)).prod
      (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i))),
      (u - hWi.toL1 w) z = u z - w z := by
    filter_upwards [Lp.coeFn_sub u (hWi.toL1 w), hW] with z h1 h2
    rw [h1, Pi.sub_apply, h2]
  unfold IsSliceRep at hU hV
  have hae : ∀ᵐ r ∂volume.restrict (Set.Ioo a b),
      ∫ y, ψ ((Set.projIcc a b hab.le r).val, y) * V (Set.projIcc a b hab.le r) y
          ∂volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)) =
        ∫ y, ψ ((Set.projIcc a b hab.le r).val, y) * U (Set.projIcc a b hab.le r) y
            ∂volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)) -
          ∫ y, ψ ((Set.projIcc a b hab.le r).val, y) * w ((Set.projIcc a b hab.le r).val, y)
            ∂volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)) := by
    filter_upwards [hV, hU, Measure.ae_ae_of_ae_prod hprod, ae_restrict_mem measurableSet_Ioo]
      with r hVr hUr hpr hrI
    have hv : ((Set.projIcc a b hab.le r) : ℝ) = r := by
      rw [Set.projIcc_of_mem _ (Set.Ioo_subset_Icc_self hrI)]
    rw [hv]
    have i1 : Integrable (fun y => ψ (r, y) * U (Set.projIcc a b hab.le r) y)
        (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i))) :=
      (L1.integrable_coeFn _).bdd_mul (hψm r)
        (ae_of_all _ fun y => (Real.norm_eq_abs _).le.trans (hC _))
    have i2 : Integrable (fun y => ψ (r, y) * w (r, y))
        (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i))) :=
      (integrable_const K).mono'
        (hpw.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun y => hK _)
    rw [← integral_sub i1 i2]
    refine integral_congr_ae ?_
    filter_upwards [hVr, hUr, hpr] with y h1 h2 h3
    rw [h1, h3, h2]
    ring
  have hEq := Measure.eqOn_Icc_of_ae_eq (μ := volume) hab.ne
    (f := fun r => ∫ y, ψ ((Set.projIcc a b hab.le r).val, y) * V (Set.projIcc a b hab.le r) y
      ∂volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))
    (g := fun r =>
      ∫ y, ψ ((Set.projIcc a b hab.le r).val, y) * U (Set.projIcc a b hab.le r) y
          ∂volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)) -
        ∫ y, ψ ((Set.projIcc a b hab.le r).val, y) * w ((Set.projIcc a b hab.le r).val, y)
          ∂volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))
    (by rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact hae)
    (hT.comp continuous_projIcc).continuousOn
    ((hS.sub hP).comp continuous_projIcc).continuousOn
  have heq : ∫ y, ψ (t.val, y) * V t y
        ∂volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)) =
      ∫ y, ψ (t.val, y) * U t y ∂volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)) -
        ∫ y, ψ (t.val, y) * w (t.val, y)
          ∂volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)) := by
    simpa [Set.projIcc_val] using hEq t.property
  have hbd := S2_abs_integral_mul_le (fun y => ψ (t.val, y)) (fun y => hC _) (V t)
  rw [heq, abs_sub_comm] at hbd
  refine hbd.trans (mul_le_mul_of_nonneg_left ((hVb t).trans_eq ?_) hC0)
  have e1 : ⇑(u - hWi.toL1 w) =ᵐ[(volume.restrict (Set.Ioo a b)).prod
      (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))]
      -(fun z => w z - u z) := by
    filter_upwards [hprod] with z hz
    rw [hz, Pi.neg_apply]
    ring
  have e2 : ⇑(g - hDi.toL1 (fun z => fderiv ℝ w z (1, 0))) =ᵐ[(volume.restrict (Set.Ioo a b)).prod
      (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))]
      -(fun z => fderiv ℝ w z (1, 0) - g z) := by
    filter_upwards [Lp.coeFn_sub g (hDi.toL1 _), hD] with z h1 h2
    rw [h1, Pi.sub_apply, h2, Pi.neg_apply]
    ring
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae e1, eLpNorm_congr_ae e2, eLpNorm_neg,
    eLpNorm_neg]

end PLaplace

end S2Helpers

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace

/-- Against a smooth test `ψ` on the box, the tested slices `t ↦ ∫_B ψ(t, y) U(t)(y) dy` are
continuous on `[a, b]`, agree a.e. with the tested scalar slices of `u`, and are bounded by
`sup |ψ| · (‖u‖₁ / (b - a) + ‖g‖₁)` at every height. -/
theorem tested_slice_representation {m : ℕ} (a b : ℝ) (hab : a < b) (l h : Fin m → ℝ)
    (hlh : ∀ i, l i < h i)
    (u g : Lp ℝ 1 ((volume.restrict (Set.Ioo a b)).prod
      (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))))
    (hd : HasWeakFirstPartialOnBox a b l h u g)
    (U : C(Set.Icc a b, Lp ℝ 1 (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))))
    (hU : IsSliceRep a b hab l h u U)
    (ψ : ℝ × (Fin m → ℝ) → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Set.Ioo a b ×ˢ Set.univ.pi (fun i => Set.Ioo (l i) (h i))) :
    Continuous (fun t : Set.Icc a b =>
      ∫ y, ψ (t.val, y) * U t y ∂volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i))) ∧
    (∀ᵐ r ∂volume.restrict (Set.Ioo a b),
      ∫ y, ψ ((Set.projIcc a b hab.le r).val, y) * U (Set.projIcc a b hab.le r) y
          ∂volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)) =
        ∫ y, ψ (r, y) * u (r, y) ∂volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i))) ∧
    (∀ t : Set.Icc a b,
      |∫ y, ψ (t.val, y) * U t y ∂volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i))| ≤
        sSup (Set.range fun z => |ψ z|) * ((b - a)⁻¹ * ‖u‖ + ‖g‖)) := by
  have _ : tsupport ψ ⊆ Set.Ioo a b ×ˢ Set.univ.pi (fun i => Set.Ioo (l i) (h i)) := hψs
  obtain ⟨U0, -, huniq, -, -, hbd⟩ := exists_unique_continuous_slice a b hab l h hlh u g hd
  have hUeq : U = U0 := huniq U hU
  obtain ⟨C, hC⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  have hbdd : BddAbove (Set.range fun z => |ψ z|) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨z, rfl⟩
    change |ψ z| ≤ C
    rw [← Real.norm_eq_abs]
    exact hC z
  have hM : ∀ z, |ψ z| ≤ sSup (Set.range fun z => |ψ z|) := fun z => le_csSup hbdd ⟨z, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · exact S2_continuous_tested (fun t => U t) U.continuous (fun t y => ψ (t.val, y))
      (fun y => hψ.continuous.comp (continuous_subtypeVal.prodMk continuous_const))
      (fun t => (hψ.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun t y => hM _)
  · unfold IsSliceRep at hU
    filter_upwards [hU, ae_restrict_mem measurableSet_Ioo] with r hr hrI
    have hv : ((Set.projIcc a b hab.le r) : ℝ) = r := by
      rw [Set.projIcc_of_mem _ (Set.Ioo_subset_Icc_self hrI)]
    rw [hv]
    exact integral_congr_ae (by filter_upwards [hr] with y hy; rw [hy])
  · intro t
    refine (S2_abs_integral_mul_le (fun y => ψ (t.val, y)) (fun y => hM _) (U t)).trans ?_
    have hUt : ‖U t‖ ≤ (b - a)⁻¹ * ‖u‖ + ‖g‖ := by
      rw [hUeq]
      exact hbd t
    exact mul_le_mul_of_nonneg_left hUt ((abs_nonneg (ψ 0)).trans (hM 0))

/-- At every prescribed height `t ∈ [a, b]`, the tested slices of `C¹` approximants whose values
and first partials converge in `L¹(Q)` converge to the tested continuous slice. -/
theorem tendsto_smooth_tested_slices {m : ℕ} (a b : ℝ) (hab : a < b) (l h : Fin m → ℝ)
    (hlh : ∀ i, l i < h i)
    (u g : Lp ℝ 1 ((volume.restrict (Set.Ioo a b)).prod
      (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))))
    (hd : HasWeakFirstPartialOnBox a b l h u g)
    (U : C(Set.Icc a b, Lp ℝ 1 (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))))
    (hU : IsSliceRep a b hab l h u U)
    (ψ : ℝ × (Fin m → ℝ) → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Set.Ioo a b ×ˢ Set.univ.pi (fun i => Set.Ioo (l i) (h i)))
    (w : ℕ → ℝ × (Fin m → ℝ) → ℝ) (hw : ∀ j, ContDiff ℝ 1 (w j))
    (hu : Tendsto (fun j => eLpNorm (fun z => w j z - u z) 1
      ((volume.restrict (Set.Ioo a b)).prod
        (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i))))) atTop (𝓝 0))
    (hg : Tendsto (fun j => eLpNorm (fun z => fderiv ℝ (w j) z (1, 0) - g z) 1
      ((volume.restrict (Set.Ioo a b)).prod
        (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i))))) atTop (𝓝 0))
    (t : Set.Icc a b) :
    Tendsto (fun j => ∫ y, ψ (t.val, y) * w j (t.val, y)
        ∂volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i))) atTop
      (𝓝 (∫ y, ψ (t.val, y) * U t y
        ∂volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))) := by
  have _ : tsupport ψ ⊆ Set.Ioo a b ×ˢ Set.univ.pi (fun i => Set.Ioo (l i) (h i)) := hψs
  obtain ⟨C, hC⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  have hC' : ∀ z, |ψ z| ≤ C := fun z => by rw [← Real.norm_eq_abs]; exact hC z
  have h1 : Tendsto (fun j => (eLpNorm (fun z => w j z - u z) 1
      ((volume.restrict (Set.Ioo a b)).prod
        (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i))))).toReal) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hu
  have h2 : Tendsto (fun j => (eLpNorm (fun z => fderiv ℝ (w j) z (1, 0) - g z) 1
      ((volume.restrict (Set.Ioo a b)).prod
        (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i))))).toReal) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hg
  have hlim := ((h1.const_mul (b - a)⁻¹).add h2).const_mul C
  rw [mul_zero, add_zero, mul_zero] at hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) hlim
  rw [Real.norm_eq_abs]
  exact S2_tested_difference_le a b hab l h hlh u g hd U hU ψ hψ hψc hC' (hw j) t

end PLaplace

end
