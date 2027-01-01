/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.FluxDecay

/-! # The flux estimate integrated over a positive time window -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t : ℝ} {f : X → ℝ}

open Real Metric
variable {R S T ε : ℝ} {a : F} {v : Lp ℝ 2 μ} {χ : X → ℝ} {U V : Set X}
variable {α C : ℝ} {w : F} {o : X}

omit [CompleteSpace X] [μ.IsOpenPosMeasure] [BorelSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [μ.Regular] [SigmaFinite μ] in
theorem heat_pair_diff (w : F) (v : Lp ℝ 2 μ) (ht : 0 < t) :
    HasDerivAt (fun r => inner ℝ (D.j w) (h.heat r v)) (-D.energy (h.heatLift v t) w) t := by
  obtain ⟨g,⟨u,i,j⟩,q,_⟩ := h.heat_equation ht v
  apply ((hasDerivAt_const t (D.j w)).inner ℝ q).congr_deriv
  rw [h.injective ((h.j_heatLift _ ht).trans i.symm),j,inner_zero_left,add_zero,inner_neg_right,
    real_inner_comm]

include m K in
theorem flux_window (grow : ∀ r > 0, μ (ball o r) ≤ ENNReal.ofReal (C * exp (α * r)))
    (p : 1 ≤ R) (k : 4 * T * (5 * |α| + 2) ≤ R) (j : ∀ᵐ x ∂μ, x ∉ ball o R → v x = 0)
    (i : ⇑(D.j w) =ᵐ[μ] LiYau.cutoff o (2 * R + 1) 1) (hs : 0 < s) (l : s ≤ T) :
    inner ℝ (D.j w) (h.heat s v) ≤ inner ℝ (D.j w) (h.heat T v) +
      ((2/s+4)*‖v‖^2 + |C|) * exp (-R) * ‖s-T‖ := by
  have a := (convex_Icc s T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (𝕜 := ℝ) (s := Icc s T)
    (f := fun t => inner ℝ (D.j w) (h.heat t v))
    (f' := fun t => -D.energy (h.heatLift v t) w)
    (C := ((2/s+4)*‖v‖^2 + |C|) * exp (-R))
    (fun t ht => (h.heat_pair_diff w v (hs.trans_le ht.1)).hasDerivWithinAt)
    (fun t ht => by
      rw [norm_neg, Real.norm_eq_abs]
      exact h.flux_decay d m K grow p k j i hs ht.1 ht.2)
    (right_mem_Icc.mpr l) (left_mem_Icc.mpr l)
  rw [Real.norm_eq_abs] at a
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans a)

omit [CompleteSpace X] [μ.IsOpenPosMeasure] [BorelSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [μ.Regular] [SigmaFinite μ] in
theorem heat_pair_mono (hs : 0 < s) (a : ∀ᵐ x ∂μ, 0 ≤ v x)
    (b : ∀ᵐ x ∂μ, v x ≤ D.j w x) :
    inner ℝ v (h.heat s v) ≤ inner ℝ (D.j w) (h.heat s v) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) v (h.heat s v))
    (L2.integrable_inner (𝕜 := ℝ) (D.j w) (h.heat s v))
  filter_upwards [h.heat_nonneg hs.le v a,b] with x hx he
  exact mul_le_mul_of_nonneg_left he hx

end
end LiYau.FormData.IsDirichlet
