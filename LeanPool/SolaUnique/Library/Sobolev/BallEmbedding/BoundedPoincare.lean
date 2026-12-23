/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# Zero-trace Poincaré inequality on bounded open sets

For a bounded open `D ⊆ ℝⁿ` (`n ≥ 1`) and a finite `r ≥ 1`, every `w ∈ W^{1,r}_0(D)` satisfies
`‖w‖_{Lʳ(D)} ≤ C ‖grad w‖_{Lʳ(D)}` with `C = 2R + 2`, where `D ⊆ {|x| ≤ R}`.

The proof follows the slab route. On a line in the first coordinate direction, a `C¹` function
vanishing for `|t| > R` is the integral of its derivative from `-(R + 1)`, so Hölder's inequality
on the interval of length `L = 2R + 2` gives `‖g‖_{Lʳ(ℝ)} ≤ L ‖g'‖_{Lʳ(ℝ)}`
`E5_eLpNorm_le_of_hasDerivAt`. Integrating over the remaining coordinates with the marginal
integral `∫⋯∫⁻` gives the same bound for a smooth compactly supported `φ` on `ℝⁿ`, with the first
partial derivative on the right (`E5_eLpNorm_le_of_coord`). The classes of tests form a linear
subspace (`E5_mem_of_mem_span`), the first partial derivative is dominated by the Euclidean length
of the gradient, and the inequality passes to the closure because both sides are continuous on
`W^{1,r}(D)`.
-/

public section

section E5Helpers

open MeasureTheory Set Function
open scoped ContDiff

namespace PLaplace

/-- One-dimensional Poincaré: a `C¹` function `g` on `ℝ` vanishing for `|t| > R` satisfies
`‖g‖_{Lʳ} ≤ (2R + 2) ‖g'‖_{Lʳ}`. -/
theorem E5_eLpNorm_le_of_hasDerivAt {g g' : ℝ → ℝ} {R r : ℝ} (hr : 1 ≤ r) (hR : 0 ≤ R)
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g') (hs : ∀ t, R < |t| → g t = 0) :
    eLpNorm g (ENNReal.ofReal r) volume ≤
      ENNReal.ofReal (2 * R + 2) * eLpNorm g' (ENNReal.ofReal r) volume := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have hr0 : 0 < r := by linarith
  have hpr : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr0.le
  have hp1 : (1 : ENNReal) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr
  have hL0 : ENNReal.ofReal (2 * R + 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hlen : R + 1 - -(R + 1) = 2 * R + 2 := by ring
  have hga : g (-(R + 1)) = 0 := hs _ (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
  have hbound : ∀ t, ‖g t‖ₑ ≤ ∫⁻ s in Ioc (-(R + 1)) (R + 1), ‖g' s‖ₑ := by
    intro t
    by_cases ht : R < |t|
    · simp [hs t ht]
    · rw [not_lt] at ht
      obtain ⟨h1, h2⟩ := abs_le.1 ht
      have hat : -(R + 1) ≤ t := by linarith
      have htb : t ≤ R + 1 := by linarith
      have hft : g t = ∫ s in (-(R + 1))..t, g' s := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hg s)
          (hg'.intervalIntegrable _ _), hga, sub_zero]
      rw [hft, intervalIntegral.integral_of_le hat]
      exact (eNorm_integral_le_lintegral_eNorm _).trans
        (lintegral_mono_set (Ioc_subset_Ioc_right htb))
  have hM : ∫⁻ s in Ioc (-(R + 1)) (R + 1), ‖g' s‖ₑ ≤
      eLpNorm g' (ENNReal.ofReal r) volume * ENNReal.ofReal (2 * R + 2) ^ (1 - 1 / r) := by
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := volume.restrict (Ioc (-(R + 1)) (R + 1))) hp1 hg'.aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm hg'.aestronglyMeasurable, Measure.restrict_apply_univ,
      Real.volume_Ioc, ENNReal.toReal_one, hpr, hlen, div_one] at h1
    refine h1.trans ?_
    gcongr
    exact Measure.restrict_le_self
  have hsupp : support g ⊆ Icc (-(R + 1)) (R + 1) := by
    intro t ht
    by_contra h
    apply ht
    apply hs
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    rw [lt_abs]
    rcases h with h | h
    · right; linarith
    · left; linarith
  calc eLpNorm g (ENNReal.ofReal r) volume
      = eLpNorm g (ENNReal.ofReal r) (volume.restrict (Icc (-(R + 1)) (R + 1))) :=
        (eLpNorm_restrict_eq_of_support_subset hgc.aestronglyMeasurable hsupp).symm
    _ ≤ (∫⁻ s in Ioc (-(R + 1)) (R + 1), ‖g' s‖ₑ) •
          (volume.restrict (Icc (-(R + 1)) (R + 1))) univ ^ (ENNReal.ofReal r).toReal⁻¹ :=
        eLpNorm_le_of_ae_eNorm_bound hgc.aestronglyMeasurable.restrict (ae_of_all _ hbound)
    _ = (∫⁻ s in Ioc (-(R + 1)) (R + 1), ‖g' s‖ₑ) * ENNReal.ofReal (2 * R + 2) ^ (1 / r) := by
        rw [Measure.restrict_apply_univ, Real.volume_Icc, hpr, smul_eq_mul, one_div, hlen]
    _ ≤ eLpNorm g' (ENNReal.ofReal r) volume * ENNReal.ofReal (2 * R + 2) ^ (1 - 1 / r) *
          ENNReal.ofReal (2 * R + 2) ^ (1 / r) := by gcongr
    _ = ENNReal.ofReal (2 * R + 2) * eLpNorm g' (ENNReal.ofReal r) volume := by
        rw [mul_assoc, ← ENNReal.rpow_add _ _ hL0 ENNReal.ofReal_ne_top, sub_add_cancel,
          ENNReal.rpow_one, mul_comm]

/-- The `r`-th power of the `Lʳ` seminorm as a lower integral. -/
theorem E5_lintegral_rpow_eq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} (hf : AEStronglyMeasurable f μ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, ‖f x‖ₑ ^ r ∂μ = eLpNorm f (ENNReal.ofReal r) μ ^ r := by
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hr.le, lintegral_rpow_eNorm_eq_rpow_eLpNorm' hr]

/-- An integral bound on `r`-th powers gives the corresponding `Lʳ` bound. -/
theorem E5_eLpNorm_le_of_lintegral {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f : α → E} {g : α → F}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) {r : ℝ} (hr : 0 < r)
    {K : ENNReal} (h : ∫⁻ x, ‖f x‖ₑ ^ r ∂μ ≤ K ^ r * ∫⁻ x, ‖g x‖ₑ ^ r ∂μ) :
    eLpNorm f (ENNReal.ofReal r) μ ≤ K * eLpNorm g (ENNReal.ofReal r) μ := by
  rw [E5_lintegral_rpow_eq hf hr, E5_lintegral_rpow_eq hg hr,
    ← ENNReal.mul_rpow_of_nonneg _ _ hr.le] at h
  exact (ENNReal.rpow_le_rpow_iff hr).1 h

/-- Poincaré along one coordinate: a `C¹` function `φ` on `ℝⁿ` vanishing where `|xᵢ| > R`
satisfies `‖φ‖_{Lʳ} ≤ (2R + 2) ‖∂ᵢφ‖_{Lʳ}`. -/
theorem E5_eLpNorm_le_of_coord {n : ℕ} {φ : (Fin n → ℝ) → ℝ} {k : WithTop ℕ∞}
    (hφ : ContDiff ℝ k φ) (hk : k ≠ 0) (i : Fin n) {R r : ℝ} (hr : 1 ≤ r) (hR : 0 ≤ R)
    (hs : ∀ x, R < |x i| → φ x = 0) :
    eLpNorm φ (ENNReal.ofReal r) volume ≤
      ENNReal.ofReal (2 * R + 2) *
        eLpNorm (fun x => fderiv ℝ φ x (Pi.single i 1)) (ENNReal.ofReal r) volume := by
  have hr0 : 0 < r := by linarith
  have hd : Differentiable ℝ φ := hφ.differentiable hk
  have hc' : Continuous (fun x => fderiv ℝ φ x (Pi.single i 1)) :=
    (hφ.continuous_fderiv hk).clm_apply continuous_const
  refine E5_eLpNorm_le_of_lintegral hφ.continuous.aestronglyMeasurable
    hc'.aestronglyMeasurable hr0 ?_
  have hF : Measurable fun x => ‖φ x‖ₑ ^ r := hφ.continuous.measurable.eNorm.pow_const r
  have hG : Measurable fun x => ENNReal.ofReal (2 * R + 2) ^ r *
      ‖fderiv ℝ φ x (Pi.single i 1)‖ₑ ^ r :=
    (hc'.measurable.eNorm.pow_const r).const_mul _
  have key : ∀ x : Fin n → ℝ, ∫⁻ t, ‖φ (update x i t)‖ₑ ^ r ≤
      ∫⁻ t, ENNReal.ofReal (2 * R + 2) ^ r * ‖fderiv ℝ φ (update x i t) (Pi.single i 1)‖ₑ ^ r := by
    intro x
    have hu : Continuous (fun t : ℝ => update x i t) := continuous_const.update i continuous_id
    have h1 := E5_eLpNorm_le_of_hasDerivAt (g := fun t => φ (update x i t))
      (g' := fun t => fderiv ℝ φ (update x i t) (Pi.single i 1)) hr hR
      (fun t => (hd _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update x i t))
      (hc'.comp hu) (fun t ht => hs _ (by rwa [update_self]))
    have hm : Measurable fun t => ‖fderiv ℝ φ (update x i t) (Pi.single i 1)‖ₑ ^ r :=
      (hc'.comp hu).measurable.eNorm.pow_const r
    rw [lintegral_const_mul _ hm,
      E5_lintegral_rpow_eq (f := fun t => φ (update x i t))
        (hφ.continuous.comp hu).aestronglyMeasurable hr0,
      E5_lintegral_rpow_eq (f := fun t => fderiv ℝ φ (update x i t) (Pi.single i 1))
        (hc'.comp hu).aestronglyMeasurable hr0,
      ← ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
    exact ENNReal.rpow_le_rpow h1 hr0.le
  rw [← lintegral_const_mul _ (hc'.measurable.eNorm.pow_const r), volume_pi,
    lintegral_eq_lmarginal_univ (0 : Fin n → ℝ), lintegral_eq_lmarginal_univ (0 : Fin n → ℝ),
    lmarginal_erase' _ hF (Finset.mem_univ i), lmarginal_erase' _ hG (Finset.mem_univ i)]
  exact lmarginal_mono key 0

/-- The classes of tests form a linear subspace: every element of their span is a test class. -/
theorem E5_mem_of_mem_span {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    [Fact (1 ≤ r)] {w : SobolevSpace D r}
    (hw : w ∈ Submodule.span ℝ {w : SobolevSpace D r | ∃ φ : (Fin n → ℝ) → ℝ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (D : Set (Fin n → ℝ)) ∧
      w.value =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] φ ∧
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (D : Set (Fin n → ℝ))]
        fun x i => fderiv ℝ φ x (Pi.single i 1)}) :
    ∃ φ : (Fin n → ℝ) → ℝ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (D : Set (Fin n → ℝ)) ∧
      w.value =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] φ ∧
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (D : Set (Fin n → ℝ))]
        fun x i => fderiv ℝ φ x (Pi.single i 1) := by
  induction hw using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp, ?_, ?_⟩
    · exact Lp.coeFn_zero ℝ _ _
    · filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r)
        (volume.restrict (D : Set (Fin n → ℝ)))] with x hx
      have h0 : (0 : SobolevSpace D r).grad = 0 := rfl
      rw [h0, hx]
      ext j
      simp
  | add x y _ _ hx hy =>
    obtain ⟨φ, hφ, hφc, hφs, hφv, hφg⟩ := hx
    obtain ⟨ψ, hψ, hψc, hψs, hψv, hψg⟩ := hy
    refine ⟨φ + ψ, hφ.add hψ, hφc.add hψc,
      (tsupport_add φ ψ).trans (union_subset hφs hψs), ?_, ?_⟩
    · have hv : (x + y).value = x.value + y.value := rfl
      filter_upwards [Lp.coeFn_add x.value y.value, hφv, hψv] with z h1 h2 h3
      rw [hv, h1, Pi.add_apply, h2, h3, Pi.add_apply]
    · have hg : (x + y).grad = x.grad + y.grad := rfl
      filter_upwards [Lp.coeFn_add x.grad y.grad, hφg, hψg] with z h1 h2 h3
      rw [hg, h1, Pi.add_apply, WithLp.ofLp_add, h2, h3,
        fderiv_add ((hφ.differentiable (by simp)) z) ((hψ.differentiable (by simp)) z)]
      ext j
      simp
  | smul a x _ hx =>
    obtain ⟨φ, hφ, hφc, hφs, hφv, hφg⟩ := hx
    have hsub : support (a • φ) ⊆ support φ := fun z hz h0 => hz (by simp [h0])
    refine ⟨a • φ, hφ.const_smul a, hφc.mono hsub, (closure_mono hsub).trans hφs, ?_, ?_⟩
    · have hv : (a • x).value = a • x.value := rfl
      filter_upwards [Lp.coeFn_smul a x.value, hφv] with z h1 h2
      rw [hv, h1, Pi.smul_apply, h2, Pi.smul_apply]
    · have hg : (a • x).grad = a • x.grad := rfl
      filter_upwards [Lp.coeFn_smul a x.grad, hφg] with z h1 h2
      rw [hg, h1, Pi.smul_apply, WithLp.ofLp_smul, h2,
        fderiv_const_smul ((hφ.differentiable (by simp)) z)]
      ext j
      simp

/-- The bound for the class of a single test. -/
theorem E5_test_bound {n : ℕ} (i : Fin n) {D : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    [hr : Fact (1 ≤ r)] {R : ℝ} (hR : 0 ≤ R) (hDR : ∀ x ∈ (D : Set (Fin n → ℝ)), |x i| ≤ R)
    {w : SobolevSpace D r} (hw : ∃ φ : (Fin n → ℝ) → ℝ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (D : Set (Fin n → ℝ)) ∧
      w.value =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] φ ∧
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (D : Set (Fin n → ℝ))]
        fun x i => fderiv ℝ φ x (Pi.single i 1)) :
    eLpNorm (⇑w.value) (ENNReal.ofReal r) (volume.restrict (D : Set (Fin n → ℝ))) ≤
      ENNReal.ofReal (2 * R + 2) *
        eLpNorm (⇑w.grad) (ENNReal.ofReal r) (volume.restrict (D : Set (Fin n → ℝ))) := by
  obtain ⟨φ, hφ, -, hφs, hφv, hφg⟩ := hw
  have hk : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hc' : Continuous (fun x => fderiv ℝ φ x (Pi.single i 1)) :=
    (hφ.continuous_fderiv hk).clm_apply continuous_const
  have hs : ∀ x, R < |x i| → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => (hDR x (hφs h)).not_gt hx
  have hsupp' : support (fun x => fderiv ℝ φ x (Pi.single i 1)) ⊆ (D : Set (Fin n → ℝ)) := by
    intro x hx
    refine hφs (support_fderiv_subset ℝ ?_)
    intro h0
    apply hx
    simp [h0]
  calc eLpNorm (⇑w.value) (ENNReal.ofReal r) (volume.restrict (D : Set (Fin n → ℝ)))
      = eLpNorm φ (ENNReal.ofReal r) (volume.restrict (D : Set (Fin n → ℝ))) :=
        eLpNorm_congr_ae hφv
    _ = eLpNorm φ (ENNReal.ofReal r) volume :=
        eLpNorm_restrict_eq_of_support_subset hφ.continuous.aestronglyMeasurable
          ((subset_tsupport φ).trans hφs)
    _ ≤ ENNReal.ofReal (2 * R + 2) *
          eLpNorm (fun x => fderiv ℝ φ x (Pi.single i 1)) (ENNReal.ofReal r) volume :=
        E5_eLpNorm_le_of_coord hφ hk i hr.out hR hs
    _ = ENNReal.ofReal (2 * R + 2) *
          eLpNorm (fun x => fderiv ℝ φ x (Pi.single i 1)) (ENNReal.ofReal r)
            (volume.restrict (D : Set (Fin n → ℝ))) := by
        rw [eLpNorm_restrict_eq_of_support_subset hc'.aestronglyMeasurable hsupp']
    _ ≤ ENNReal.ofReal (2 * R + 2) *
          eLpNorm (⇑w.grad) (ENNReal.ofReal r) (volume.restrict (D : Set (Fin n → ℝ))) := by
        gcongr 1
        refine eLpNorm_mono_ae hc'.aestronglyMeasurable.restrict ?_
        filter_upwards [hφg] with x hx
        have hxi := congrFun hx i
        rw [← hxi]
        exact PiLp.norm_apply_le (w.grad x) i

/-- The bound on all of `W^{1,r}_0(D)`, for `D` inside the slab `{|xᵢ| ≤ R}`. -/
theorem E5_bound {n : ℕ} (i : Fin n) {D : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    [Fact (1 ≤ r)] {R : ℝ} (hR : 0 ≤ R) (hDR : ∀ x ∈ (D : Set (Fin n → ℝ)), |x i| ≤ R)
    {w : SobolevSpace D r} (hw : w ∈ zeroTraceSubspace D r) :
    eLpNorm (⇑w.value) (ENNReal.ofReal r) (volume.restrict (D : Set (Fin n → ℝ))) ≤
      ENNReal.ofReal (2 * R + 2) *
        eLpNorm (⇑w.grad) (ENNReal.ofReal r) (volume.restrict (D : Set (Fin n → ℝ))) := by
  have hv : Continuous fun w : SobolevSpace D r => w.value :=
    continuous_fst.comp ((WithLp.prod_continuous_ofLp _ _ _).comp continuous_subtype_val)
  have hg : Continuous fun w : SobolevSpace D r => w.grad :=
    continuous_snd.comp ((WithLp.prod_continuous_ofLp _ _ _).comp continuous_subtype_val)
  have hT : IsClosed {w : SobolevSpace D r | ‖w.value‖ₑ ≤ ENNReal.ofReal (2 * R + 2) * ‖w.grad‖ₑ} :=
    isClosed_le (continuous_eNorm.comp hv)
      ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp (continuous_eNorm.comp hg))
  have hsub : (zeroTraceSubspace D r : Set (SobolevSpace D r)) ⊆
      {w : SobolevSpace D r | ‖w.value‖ₑ ≤ ENNReal.ofReal (2 * R + 2) * ‖w.grad‖ₑ} := by
    rw [zeroTraceSubspace, Submodule.topologicalClosure_coe]
    refine closure_minimal (fun v hv => ?_) hT
    have h := E5_test_bound i hR hDR (E5_mem_of_mem_span hv)
    change ‖v.value‖ₑ ≤ ENNReal.ofReal (2 * R + 2) * ‖v.grad‖ₑ
    rwa [Lp.eNorm_def, Lp.eNorm_def]
  have h : ‖w.value‖ₑ ≤ ENNReal.ofReal (2 * R + 2) * ‖w.grad‖ₑ := hsub hw
  rwa [Lp.eNorm_def, Lp.eNorm_def] at h

end PLaplace

end E5Helpers

open MeasureTheory

namespace PLaplace

/-- Zero-trace Poincaré on a bounded open set, in every positive dimension and for every finite
`r ≥ 1` (also `r ≥ n`): `‖w‖_{Lʳ(D)} ≤ C(D, n, r) ‖grad w‖_{Lʳ(D)}` on `W^{1,r}_0(D)`. -/
theorem norm_le_grad_of_memW10_boundedOpen {n : ℕ} (hn : 1 ≤ n) (r : ℝ) [Fact (1 ≤ r)]
    (D : TopologicalSpace.Opens (Fin n → ℝ)) (hD : Bornology.IsBounded (D : Set (Fin n → ℝ))) :
    ∃ C : NNReal, ∀ w : zeroTraceSubspace D r,
      eLpNorm (⇑(w : SobolevSpace D r).value) (ENNReal.ofReal r)
          (volume.restrict (D : Set (Fin n → ℝ))) ≤
        (C : ENNReal) * eLpNorm (⇑(w : SobolevSpace D r).grad) (ENNReal.ofReal r)
          (volume.restrict (D : Set (Fin n → ℝ))) := by
  obtain ⟨R, hR, hDR⟩ := hD.subset_closedBall_lt 0 0
  refine ⟨Real.toNNReal (2 * R + 2), fun w => ?_⟩
  refine E5_bound ⟨0, hn⟩ hR.le (fun x hx => ?_) w.2
  have hx' := mem_closedBall_zero_iff.1 (hDR hx)
  exact (Real.norm_eq_abs (x ⟨0, hn⟩) ▸ norm_le_pi_norm x ⟨0, hn⟩).trans hx'

end PLaplace

end
