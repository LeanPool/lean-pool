/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.KernelSlope

/-! # A joint representative for the gradient of every kernel column

The exceptional set in the spatial variable may depend on the pole. Measurability
on the product lets us compare two such representatives by Fubini.
-/

@[expose] public section

open Filter MeasureTheory

namespace LiYau.FormData.IsDirichlet.Kernel

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] [SigmaFinite μ]
  (h : D.IsDirichlet) (d : h.EnergyDominant)
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {t : ℝ}

include K in
/-- Lemma 2.5(a), `lem:kernel-gradient`. At each positive time the Borel representative
is nonnegative everywhere, agrees with the gradient norm for every pole and is unique
up to a null set for the product measure. -/
theorem kernel_gradient_version (ht : 0 < t) :
    ∃ G : X × X → ℝ, Measurable G ∧ (∀ q, 0 ≤ G q) ∧
      (∀ y, ∀ᵐ z ∂μ, G (z, y) = Real.sqrt (h.localGamma d (fun w => p t w y) z)) ∧
      ∀ H : X × X → ℝ, Measurable H →
        (∀ y, ∀ᵐ z ∂μ, H (z, y) = Real.sqrt (h.localGamma d (fun w => p t w y) z)) →
        G =ᵐ[μ.prod μ] H := by
  obtain ⟨g, hg, cols⟩ := K.slope_version h d ht
  let G := fun q : X × X => |g q.1 q.2|
  have meas : Measurable G := hg.abs
  have slice (y : X) : ∀ᵐ z ∂μ, G (z, y) = Real.sqrt (h.localGamma d (fun w => p t w y) z) := by
    filter_upwards [cols y] with z hz
    exact (congrArg abs hz).trans (abs_of_nonneg (Real.sqrt_nonneg _))
  refine ⟨G, meas, fun _ => abs_nonneg _, slice, ?_⟩
  intro H hH hcols
  have m := measurableSet_eq_fun meas hH
  apply (Measure.ae_prod_iff_ae_ae m).mpr
  apply (Measure.ae_ae_comm (p := fun z y => G (z, y) = H (z, y)) m).mpr
  refine ae_of_all _ fun y => ?_
  filter_upwards [slice y, hcols y] with z hz hz'
  exact hz.trans hz'.symm

end LiYau.FormData.IsDirichlet.Kernel
