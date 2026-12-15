/-
Copyright (c) 2026 Djalil Chafaï. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Djalil Chafaï
-/

-- Adapted from CutoffRigidity/Riemann/DiffKer6.lean and DiffKer7.lean for Lean Pool.

module

public import LeanPool.CutoffRigidity.Friedrichs.DiffusionTransitionKernel
import LeanPool.CutoffRigidity.RiemannianSplitting.Riemann.WeightedSupport

/-! # Positive-time derivatives of the weighted transition kernels -/

public section

open Bundle Filter MeasureTheory ProbabilityTheory
open scoped ContDiff Manifold NNReal Topology

namespace CutoffRigidity.Riemann.Diff

open CutCur

variable (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {M : Type} [EMetricSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, F) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : M => TangentSpace 𝓘(ℝ, F) x)]
  [MeasurableSpace M] [BorelSpace M]
  {V : M → ℝ} (hV : MSmooth F V) {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : IsWeightedVolume F μ V)

private theorem hasDerivAt_semigroup_test {t : ℝ} (ht : 0 < t) (f : testSub F M) :
    HasDerivAt
      (fun r : ℝ => (diffFormData F hV hμ).semigroup r.toNNReal (testToL2 F μ f))
      ((diffFormData F hV hμ).semigroup t.toNNReal (testToL2 F μ (testGen F hV f))) t := by
  let S := diffFormData F hV hμ
  let u : S.D := ⟨testToL2 F μ f, f, rfl⟩
  have hA : S.A u = -testToL2 F μ (testGen F hV f) := diffA_toL2 F hV hμ f
  have hR : S.R ((u : M →₂[μ] ℝ) + S.A u) = u := S.R_resolvent u
  have h := S.hasDerivAt_semigroup ht ((u : M →₂[μ] ℝ) + S.A u)
  rw [hR, add_sub_cancel_left, hA, map_neg, neg_neg] at h
  exact h

variable (regular : HasContinuousDiffusion F hV hμ)

/-- Application of the transition kernel to a smooth, compactly supported test function. -/
@[expose] noncomputable def diffusionTestOrbit (f : testSub F M) (x : M) (t : ℝ≥0) : ℝ :=
  ∫ y, (f : M → ℝ) y ∂diffusionTransitionKernel F hV hμ regular t x

theorem diffusionTestOrbit_eq_representative {t : ℝ≥0} (ht : t ≠ 0) (f : testSub F M) (x : M) :
    diffusionTestOrbit F hV hμ regular f x t =
      (regular t ht).representative (testToL2 F μ f) x := by
  unfold diffusionTestOrbit
  rw [← (diffusionTransitionKernel_integral F hV hμ regular ht x (testToL2 F μ f)).2]
  exact integral_congr_ae <| (diffusionTransitionKernel_ac F hV hμ regular ht x).ae_le <|
    (coeFn_testToL2 F μ f).symm

@[simp] theorem diffusionTestOrbit_zero (f : testSub F M) (x : M) :
    diffusionTestOrbit F hV hμ regular f x 0 = (f : M → ℝ) x := by
  rw [diffusionTestOrbit, diffusionTransitionKernel_zero, Kernel.id_apply,
    integral_dirac (f : M → ℝ) x]

private theorem diffusionTestOrbit_shift (a b : ℝ≥0) (ha : a ≠ 0) (f : testSub F M) (x : M) :
    diffusionTestOrbit F hV hμ regular f x (a + b) =
      (regular a ha).representative ((diffFormData F hV hμ).semigroup b (testToL2 F μ f)) x := by
  let : μ.IsOpenPosMeasure := isOpenPosMeasure_of_weighted F hV hμ
  have hab : a + b ≠ 0 := fun h => ha (add_eq_zero.mp h).1
  rw [diffusionTestOrbit_eq_representative F hV hμ regular hab]
  congr 1
  apply (regular (a + b) hab).representative_eq
  rw [(diffFormData F hV hμ).semigroup_add, mul_apply_eq_comp]
  exact (regular a ha).ae_representative _

/-- At positive time the derivative of a test orbit is the orbit of its weighted generator. -/
theorem hasDerivAt_diffusionTestOrbit {t : ℝ} (ht : 0 < t) (f : testSub F M) (x : M) :
    HasDerivAt (fun r : ℝ => diffusionTestOrbit F hV hμ regular f x r.toNNReal)
      (diffusionTestOrbit F hV hμ regular (testGen F hV f) x t.toNNReal) t := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace F M
  let : μ.IsOpenPosMeasure := isOpenPosMeasure_of_weighted F hV hμ
  let a : ℝ := t / 2
  have ha : 0 < a := half_pos ht
  have hat : a < t := half_lt_self ht
  have ha' : a.toNNReal ≠ 0 := by simpa using ha
  let evaluation := innerSL ℝ ((regular a.toNNReal ha').density x)
  have shift (g : testSub F M) {r : ℝ} (hr : a < r) :
      diffusionTestOrbit F hV hμ regular g x r.toNNReal =
        evaluation ((diffFormData F hV hμ).semigroup (r - a).toNNReal (testToL2 F μ g)) := by
    have hSplit := Real.toNNReal_add ha.le (sub_nonneg.mpr hr.le)
    rw [add_comm a, sub_add_cancel] at hSplit
    rw [hSplit, diffusionTestOrbit_shift F hV hμ regular _ _ ha']
    simp only [evaluation, innerSL_apply_apply, L2Kernel.HasContinuousRepresentatives.inner_density]
  have hd := (hasDerivAt_semigroup_test F hV hμ (sub_pos.mpr hat) f).comp_sub_const t a
  have he := evaluation.hasFDerivAt.comp_hasDerivAt t hd
  rw [shift (testGen F hV f) hat]
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hat] with r hr
  exact shift f hr

end CutoffRigidity.Riemann.Diff
