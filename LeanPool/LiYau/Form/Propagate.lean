/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.PatchOrder

/-! # Extended nonnegative semigroup and a criterion for equality -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [SecondCountableTopology X]
  [BorelSpace X] (h : D.IsDirichlet)
variable [SigmaFinite μ]
variable
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t a b c A Λ δ : ℝ} {S : Set ℝ}
  {v : ℝ → X → ℝ} {E : Set X}
namespace Kernel
open scoped ENNReal
variable {w u : X → ℝ≥0∞}
include K

theorem propagate_add (hs : 0 < s) (ht : 0 < t) (e : Measurable w) (x : X) :
    propagate μ p (s+t) w x = propagate μ p s (propagate μ p t w) x := by
  have C : Continuous (p s x) := (K.spatial s hs).comp (continuous_const.prodMk continuous_id)
  let g (y z : X) := ENNReal.ofReal (p s x z) * (ENNReal.ofReal (p t z y) * w y)
  have M : Measurable (Function.uncurry g) :=
    (C.measurable.ennreal_ofReal.comp measurable_snd).mul
      (((K.spatial t ht).measurable.ennreal_ofReal.comp
        (measurable_snd.prodMk measurable_fst)).mul (e.comp measurable_fst))
  refine Eq.trans ?_ ((lintegral_lintegral_swap (μ := μ) (ν := μ) M.aemeasurable).trans ?_)
  · apply lintegral_congr
    intro y
    have H : Integrable (fun z => p s x z * p t z y) μ := by
      simp_rw [K.symm t ht _ y]
      exact (K.mem hs x).integrable_mul (K.mem ht y)
    have measurableRow : Measurable (fun z => p t z y) :=
      (K.spatial t ht).measurable.comp (measurable_id.prodMk (measurable_const (a := y)))
    have measurableProduct : Measurable (fun z => ENNReal.ofReal (p s x z * p t z y)) :=
      (C.measurable.mul measurableRow).ennreal_ofReal
    rw [K.ck _ hs _ ht, ofReal_integral_eq_lintegral_ofReal H
      (Eventually.of_forall fun z => mul_nonneg (K.pos _ hs _ _).le (K.pos _ ht _ _).le),
      ← lintegral_mul_const _ measurableProduct]
    apply lintegral_congr
    intro z
    simp [g,ENNReal.ofReal_mul (K.pos _ hs x z).le,mul_assoc]
  · apply lintegral_congr
    intro z
    have H : Continuous (p t z) := (K.spatial t ht).comp (continuous_const.prodMk continuous_id)
    exact lintegral_const_mul _ (H.measurable.ennreal_ofReal.mul e)

omit [SecondCountableTopology X] [SigmaFinite μ] in
theorem propagate_rigid (ht : 0 < t) (e : Measurable u) (l : w ≤ᵐ[μ] u) (x : X)
    (b : propagate μ p t w x ≠ ⊤)
    (j : propagate μ p t u x ≤ propagate μ p t w x) : w =ᵐ[μ] u := by
  have C : Continuous (p t x) := (K.spatial t ht).comp (continuous_const.prodMk continuous_id)
  have E := ae_eq_of_ae_le_of_lintegral_le (f := fun y => ENNReal.ofReal (p t x y) * w y)
    (l.mono fun y hy => mul_le_mul_right hy _) b (C.measurable.ennreal_ofReal.mul e).aemeasurable j
  filter_upwards [E] with y hy
  have i := congrArg (fun r => (ENNReal.ofReal (p t x y))⁻¹ * r) hy
  simpa only [← mul_assoc,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr
    (K.pos _ ht x y)).ne' ENNReal.ofReal_ne_top,one_mul] using i
end Kernel
end
end LiYau.FormData.IsDirichlet
