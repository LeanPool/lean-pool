/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Smooth
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-!
# Critical Sobolev embedding on the zero-trace space

This file proves `PLaplace.sobolev_zero`: for `n ≥ 2` and `1 ≤ s < n`, every element of the
zero-trace space `W^{1,s}_0(D)` (`PLaplace.zeroTraceSubspace D s`) of an arbitrary open
`D ⊆ ℝⁿ` has value in `L^{s*}(D)`, `s* = ns/(n - s)`, with
`‖value‖_{s*} ≤ C(n, s) ‖grad‖_s`.

For a test `φ ∈ C^∞_c(D)` the bound is the smooth inequality `PLaplace.smooth_sobolev_eLpNorm`
on `ℝⁿ`, together with the pointwise comparison `‖fderiv ℝ φ x‖ ≤ n |∇φ(x)|` between the
operator norm on the sup-normed space and the Euclidean length (`PLaplace.E2_opNorm_le`), and
the fact that `φ` and `fderiv ℝ φ` vanish off `D`. The classes of tests form a linear subspace
`PLaplace.E2_isTest_of_mem_span`, so the bound holds on the span; it passes to the closure
by an a.e.-convergent subsequence of the values and Fatou's lemma for `eLpNorm`
`MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm`, the gradient norms converging.
-/

public section

section E2Helpers

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace

/-- The operator norm of a linear form on the sup-normed `Fin n → ℝ` is at most `n` times the
Euclidean length of its coordinate vector. -/
theorem E2_opNorm_le {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ) (g : EuclideanSpace ℝ (Fin n))
    (hg : WithLp.ofLp g = fun i => L (Pi.single i 1)) : ‖L‖ ≤ (n : ℝ) * ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv : v = ∑ i, v i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hLv : L v = ∑ i, v i * WithLp.ofLp g i := by
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, hg]
  rw [hLv]
  calc ‖∑ i, v i * WithLp.ofLp g i‖ ≤ ∑ i, ‖v i * WithLp.ofLp g i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ‖g‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, mul_comm]
        exact mul_le_mul (PiLp.norm_apply_le g i) (norm_le_pi_norm v i) (norm_nonneg _)
          (norm_nonneg _)
    _ = (n : ℝ) * ‖g‖ * ‖v‖ := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

theorem E2_value_add {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ} [Fact (1 ≤ s)]
    (w w' : SobolevSpace D s) : (w + w').value = w.value + w'.value := rfl

theorem E2_grad_add {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ} [Fact (1 ≤ s)]
    (w w' : SobolevSpace D s) : (w + w').grad = w.grad + w'.grad := rfl

theorem E2_value_smul {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ} [Fact (1 ≤ s)]
    (c : ℝ) (w : SobolevSpace D s) : (c • w).value = c • w.value := rfl

theorem E2_grad_smul {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ} [Fact (1 ≤ s)]
    (c : ℝ) (w : SobolevSpace D s) : (c • w).grad = c • w.grad := rfl

theorem E2_value_zero {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ} [Fact (1 ≤ s)] :
    (0 : SobolevSpace D s).value = 0 := rfl

theorem E2_grad_zero {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ} [Fact (1 ≤ s)] :
    (0 : SobolevSpace D s).grad = 0 := rfl

theorem E2_continuous_value {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ}
    [Fact (1 ≤ s)] : Continuous fun w : SobolevSpace D s => w.value :=
  continuous_fst.comp ((WithLp.prod_continuous_ofLp _ _ _).comp continuous_subtype_val)

theorem E2_continuous_grad {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ}
    [Fact (1 ≤ s)] : Continuous fun w : SobolevSpace D s => w.grad :=
  continuous_snd.comp ((WithLp.prod_continuous_ofLp _ _ _).comp continuous_subtype_val)

/-- The classes of `C^∞_c(D)` tests form a linear subspace: every element of their span is
itself such a class. -/
theorem E2_isTest_of_mem_span {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ}
    [Fact (1 ≤ s)] {w : SobolevSpace D s}
    (hw : w ∈ Submodule.span ℝ {w : SobolevSpace D s | ∃ φ : (Fin n → ℝ) → ℝ,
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
    refine ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero, by simp, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_zero ℝ (ENNReal.ofReal s)
        (volume.restrict (D : Set (Fin n → ℝ)))] with x hx
      rw [E2_value_zero, hx]
      rfl
    · filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal s)
        (volume.restrict (D : Set (Fin n → ℝ)))] with x hx
      rw [E2_grad_zero, hx]
      ext i
      simp
  | add x y _ _ hx hy =>
    obtain ⟨φ, hφ, hcφ, hsφ, hvφ, hgφ⟩ := hx
    obtain ⟨ψ, hψ, hcψ, hsψ, hvψ, hgψ⟩ := hy
    have hdφ : Differentiable ℝ φ := hφ.differentiable (by simp)
    have hdψ : Differentiable ℝ ψ := hψ.differentiable (by simp)
    refine ⟨φ + ψ, hφ.add hψ, hcφ.add hcψ,
      (tsupport_add φ ψ).trans (Set.union_subset hsφ hsψ), ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add x.value y.value, hvφ, hvψ] with z h1 h2 h3
      rw [E2_value_add, h1, Pi.add_apply, h2, h3, Pi.add_apply]
    · filter_upwards [Lp.coeFn_add x.grad y.grad, hgφ, hgψ] with z h1 h2 h3
      rw [E2_grad_add, h1, Pi.add_apply, WithLp.ofLp_add, h2, h3,
        fderiv_add (hdφ z) (hdψ z)]
      ext i
      simp
  | smul c x _ hx =>
    obtain ⟨φ, hφ, hcφ, hsφ, hvφ, hgφ⟩ := hx
    have hdφ : Differentiable ℝ φ := hφ.differentiable (by simp)
    refine ⟨c • φ, hφ.const_smul c, hcφ.smul_left,
      (tsupport_smul_subset_right (fun _ => c) φ).trans hsφ, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul c x.value, hvφ] with z h1 h2
      rw [E2_value_smul, h1, Pi.smul_apply, h2, Pi.smul_apply]
    · filter_upwards [Lp.coeFn_smul c x.grad, hgφ] with z h1 h2
      rw [E2_grad_smul, h1, Pi.smul_apply, WithLp.ofLp_smul, h2, fderiv_const_smul (hdφ z)]
      ext i
      simp

/-- The bound for the class of one test `φ ∈ C^∞_c(D)`. -/
theorem E2_bound_of_isTest {n : ℕ} (hn : 2 ≤ n) {s : ℝ} [Fact (1 ≤ s)] (hsn : s < (n : ℝ))
    {D : TopologicalSpace.Opens (Fin n → ℝ)} {w : SobolevSpace D s} {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ (D : Set (Fin n → ℝ)))
    (hv : w.value =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] φ)
    (hg : (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (D : Set (Fin n → ℝ))]
      fun x i => fderiv ℝ φ x (Pi.single i 1)) :
    eLpNorm (⇑w.value) (ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s)))
        (volume.restrict (D : Set (Fin n → ℝ))) ≤
      ENNReal.ofReal ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Fin n → ℝ)) s : ℝ) * n) *
        eLpNorm (⇑w.grad) (ENNReal.ofReal s) (volume.restrict (D : Set (Fin n → ℝ))) := by
  have hs1 : 1 ≤ s := Fact.out
  have hs0 : 0 < s := by linarith
  have hns : 0 < (n : ℝ) - s := by linarith
  have hfin : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
  have ha : 1 ≤ s.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs0.le]
    exact hs1
  have hab : (((n : ℝ) * s / ((n : ℝ) - s)).toNNReal : ℝ)⁻¹ =
      ((s.toNNReal : ℝ))⁻¹ - (Module.finrank ℝ (Fin n → ℝ) : ℝ)⁻¹ := by
    rw [hfin, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hs0.le]
    have hn0 : (0 : ℝ) < n := by linarith
    field_simp
  have hE1 := smooth_sobolev_eLpNorm (hφ.of_le (by exact_mod_cast le_top)) hc ha
    (by rw [hfin]; omega) hab
  rw [Real.coe_toNNReal _ hs0.le] at hE1
  have hfm : AEStronglyMeasurable (fderiv ℝ φ) volume :=
    (hφ.continuous_fderiv (by simp)).aestronglyMeasurable
  have hsupp : Function.support (fderiv ℝ φ) ⊆ (D : Set (Fin n → ℝ)) :=
    (support_fderiv_subset ℝ).trans hs
  have hpt : ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))),
      ‖fderiv ℝ φ x‖ ≤ (n : ℝ) * ‖w.grad x‖ :=
    hg.mono fun x hx => E2_opNorm_le _ _ hx
  calc eLpNorm (⇑w.value) (ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s)))
        (volume.restrict (D : Set (Fin n → ℝ)))
      = eLpNorm φ (ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s)))
        (volume.restrict (D : Set (Fin n → ℝ))) := eLpNorm_congr_ae hv
    _ ≤ eLpNorm φ (ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s))) volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Fin n → ℝ)) s : ENNReal) *
          eLpNorm (fderiv ℝ φ) (ENNReal.ofReal s) volume := hE1
    _ = (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Fin n → ℝ)) s : ENNReal) *
          eLpNorm (fderiv ℝ φ) (ENNReal.ofReal s) (volume.restrict (D : Set (Fin n → ℝ))) := by
        rw [eLpNorm_restrict_eq_of_support_subset hfm hsupp]
    _ ≤ (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Fin n → ℝ)) s : ENNReal) *
          (ENNReal.ofReal n * eLpNorm (⇑w.grad) (ENNReal.ofReal s)
            (volume.restrict (D : Set (Fin n → ℝ)))) := by
        gcongr
        exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hfm.restrict hpt _
    _ = ENNReal.ofReal
          ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Fin n → ℝ)) s : ℝ) * n) *
        eLpNorm (⇑w.grad) (ENNReal.ofReal s) (volume.restrict (D : Set (Fin n → ℝ))) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal, mul_assoc]

/-- The bound on the whole zero-trace space, with the constant of `PLaplace.E2_bound_of_isTest`. -/
theorem E2_bound {n : ℕ} (hn : 2 ≤ n) {s : ℝ} [Fact (1 ≤ s)] (hsn : s < (n : ℝ))
    (D : TopologicalSpace.Opens (Fin n → ℝ)) (w : zeroTraceSubspace D s) :
    eLpNorm (⇑(w : SobolevSpace D s).value) (ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s)))
        (volume.restrict (D : Set (Fin n → ℝ))) ≤
      ENNReal.ofReal ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Fin n → ℝ)) s : ℝ) * n) *
        eLpNorm (⇑(w : SobolevSpace D s).grad) (ENNReal.ofReal s)
          (volume.restrict (D : Set (Fin n → ℝ))) := by
  have hw : (w : SobolevSpace D s) ∈ closure (Submodule.span ℝ {w : SobolevSpace D s |
      ∃ φ : (Fin n → ℝ) → ℝ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (D : Set (Fin n → ℝ)) ∧
      w.value =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] φ ∧
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (D : Set (Fin n → ℝ))]
        fun x i => fderiv ℝ φ x (Pi.single i 1)} : Set (SobolevSpace D s)) := w.2
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hw
  have hk : ∀ k, eLpNorm (⇑(u k).value) (ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s)))
        (volume.restrict (D : Set (Fin n → ℝ))) ≤
      ENNReal.ofReal ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Fin n → ℝ)) s : ℝ) * n) *
        eLpNorm (⇑(u k).grad) (ENNReal.ofReal s) (volume.restrict (D : Set (Fin n → ℝ))) := by
    intro k
    obtain ⟨φ, h1, h2, h3, h4, h5⟩ := E2_isTest_of_mem_span (hu k)
    exact E2_bound_of_isTest hn hsn h1 h2 h3 h4 h5
  have hval : Tendsto (fun k => (u k).value) atTop (𝓝 (w : SobolevSpace D s).value) :=
    (E2_continuous_value.tendsto _).comp hlim
  have hgrad : Tendsto (fun k => (u k).grad) atTop (𝓝 (w : SobolevSpace D s).grad) :=
    (E2_continuous_grad.tendsto _).comp hlim
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hval).exists_seq_tendsto_ae
  have hgn : Tendsto (fun i => eLpNorm (⇑(u (ns i)).grad) (ENNReal.ofReal s)
      (volume.restrict (D : Set (Fin n → ℝ)))) atTop
      (𝓝 (eLpNorm (⇑(w : SobolevSpace D s).grad) (ENNReal.ofReal s)
        (volume.restrict (D : Set (Fin n → ℝ))))) := by
    have := (continuous_eNorm.tendsto _).comp (hgrad.comp hns.tendsto_atTop)
    simpa only [Function.comp_def, Lp.eNorm_def] using this
  calc eLpNorm (⇑(w : SobolevSpace D s).value) (ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s)))
        (volume.restrict (D : Set (Fin n → ℝ)))
      ≤ atTop.liminf fun i => eLpNorm (⇑(u (ns i)).value)
          (ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s)))
          (volume.restrict (D : Set (Fin n → ℝ))) :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun _ => Lp.aestronglyMeasurable _) _
          (Lp.aestronglyMeasurable _) hae
    _ ≤ atTop.liminf fun i =>
          ENNReal.ofReal
            ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Fin n → ℝ)) s : ℝ) * n) *
          eLpNorm (⇑(u (ns i)).grad) (ENNReal.ofReal s)
            (volume.restrict (D : Set (Fin n → ℝ))) :=
        liminf_le_liminf (Eventually.of_forall fun i => hk (ns i))
    _ = ENNReal.ofReal ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Fin n → ℝ)) s : ℝ) * n) *
        eLpNorm (⇑(w : SobolevSpace D s).grad) (ENNReal.ofReal s)
          (volume.restrict (D : Set (Fin n → ℝ))) :=
        (ENNReal.Tendsto.const_mul hgn (Or.inr ENNReal.ofReal_ne_top)).liminf_eq

end PLaplace

end E2Helpers

open MeasureTheory

namespace PLaplace

/-- Sobolev embedding on `W^{1,s}_0(D)` for every open `D`: for `n ≥ 2` and `1 ≤ s < n`, the value
lies in `L^{s*}(D)`, `s* = ns/(n - s)`, with norm at most `C(n, s)` times the Euclidean gradient
`Lˢ` norm. -/
theorem sobolev_zero {n : ℕ} (hn : 2 ≤ n) (s : ℝ) [Fact (1 ≤ s)] (hsn : s < (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : TopologicalSpace.Opens (Fin n → ℝ)) (w : zeroTraceSubspace D s),
      MemLp (⇑(w : SobolevSpace D s).value) (ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s)))
          (volume.restrict (D : Set (Fin n → ℝ))) ∧
        eLpNorm (⇑(w : SobolevSpace D s).value) (ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s)))
            (volume.restrict (D : Set (Fin n → ℝ))) ≤
          ENNReal.ofReal C * eLpNorm (⇑(w : SobolevSpace D s).grad) (ENNReal.ofReal s)
            (volume.restrict (D : Set (Fin n → ℝ))) := by
  refine ⟨(SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Fin n → ℝ)) s : ℝ) * n + 1,
    by positivity, fun D w => ?_⟩
  have hb := (E2_bound hn hsn D w).trans (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)) (by positivity))
  exact ⟨memLp_iff.mpr
    (hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top _))), hb⟩

end PLaplace

end
