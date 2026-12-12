/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173RootStrongSlopeBridge
import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! # Generate the dominating (L^2) slope residual from scalar derivatives -/
@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C173.Call47

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- One common square-integrable pointwise bound on all scalar derivatives
on a convex parameter segment suffices for a genuine strong (L^2)
derivative, including at a one-sided endpoint. The slope bound follows
from the scalar mean-value estimate and is not an additional hypothesis. -/
theorem hasDerivWithinAt_toL2_of_derivative_majorant {s : Set ℝ} (hs : Convex ℝ s)
    {a : ℝ} (ha : a ∈ s) {f D : ℝ → Ω → ℝ} {E : Ω → ℝ}
    (hf : ∀ t, MemLp (f t) 2 μ) (hD : MemLp (D a) 2 μ)
    (hE : Integrable (fun x ↦ (2 * E x) ^ 2) μ)
    (hDer : ∀ᵐ x ∂μ, ∀ t ∈ s, HasDerivWithinAt (fun z ↦ f z x) (D t x) s t ∧
      ‖D t x‖ ≤ E x) :
    HasDerivWithinAt (fun t ↦ (hf t).toLp (f t)) (hD.toLp (D a)) s a := by
  apply hasDerivWithinAt_toL2_of_dominated_slopes hf hD
    (hDer.mono fun _ hx ↦ (hx a ha).1) (fun x ↦ ENNReal.ofReal ((2*E x)^2))
  · rw [← ofReal_integral_eq_lintegral_ofReal hE (Eventually.of_forall (fun x ↦ sq_nonneg _))]
    exact ENNReal.ofReal_ne_top
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t ∈ s \ {a})
    filter_upwards [hDer] with x hx
    have ht' : t ≠ a := fun e ↦ ht.2 (Set.mem_singleton_iff.mpr e)
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz ↦ (hx z hz).1) (fun z hz ↦ (hx z hz).2) hs ha ht.1
    have hSlope : ‖slope (fun z ↦ f z x) a t‖ ≤ E x := by
      rw [slope_def_field, norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr ht'))]
      exact hh
    have hErr : ‖slope (fun z ↦ f z x) a t - D a x‖ ≤ 2*E x := calc
      _ ≤ ‖slope (fun z ↦ f z x) a t‖ + ‖D a x‖ := norm_sub_le _ _
      _ ≤ E x + E x := add_le_add hSlope (hx a ha).2
      _ = _ := (two_mul _).symm
    rw [← ofReal_norm, ENNReal.toReal_ofNat, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hErr 2)

end C173.Call47
