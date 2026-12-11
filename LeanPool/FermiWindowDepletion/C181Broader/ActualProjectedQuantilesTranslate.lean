/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.PhysicalMidpointQuantileComparison
import all LeanPool.FermiWindowDepletion.C181Broader.MixedQuantileRigidity
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Actual Projected Quantiles Translate -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology Pointwise
namespace C181Broader

/-- The needed local Lipschitz estimate for the actual inverse-mass quantile:
Q(t)=Q((t^(1/p))^p), a locally Lipschitz convex function composed with the
smooth power t^(1/p) on an open interior. No regularity supplied by the caller. -/
theorem actual_quantile_locally_lipschitz {d : ℕ} (K : Set ((Fin d → ℝ) × ℝ)) (kc : IsCompact K)
    (kn : K.Nonempty) (cv : Convex ℝ K) (one : volume.real K = 1)
    (u : ((Fin d → ℝ) × ℝ) →L[ℝ] ℝ) (onto : Function.Surjective u) :
    LocallyLipschitzOn (Ioo (0 : ℝ) 1) (roofQuantile K u) := by
  let D := (d : ℝ) + 1
  let r := D⁻¹
  have dp : 0<D := by dsimp only [D];positivity
  have rp : 0 < r := inv_pos.mpr dp
  intro x hx
  have fprob : x^r ∈ Ioo (0 : ℝ) 1 := ⟨Real.rpow_pos_of_pos hx.1 _, (Real.rpow_lt_one_iff' hx.1.le
    rp).2 hx.2⟩
  have cvq := normalized_roof_power_quantile_convex K kc kn cv one u onto
  obtain ⟨k, U, hu, hk⟩ := (cvq.locallyLipschitzOn isOpen_Ioo) fprob
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds fprob)] at hu
  have dd : ContDiffAt ℝ 1 (fun z : ℝ => z^r) x := Real.contDiffAt_rpow_const_of_ne hx.1.ne'
  obtain ⟨L, V, hV, hL⟩ := dd.exists_lipschitzOnWith
  let W := V ∩ (fun z : ℝ => z^r) ⁻¹' U ∩ Ioi 0
  have near : W ∈ 𝓝 x := inter_mem (inter_mem hV (dd.continuousAt.tendsto hu)) (Ioi_mem_nhds hx.1)
  refine ⟨k * L, W, mem_nhdsWithin_of_mem_nhds near, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro a ha b hb
  have hbnd := hk.dist_le_mul (a^r) ha.1.2 (b^r) hb.1.2
  change dist (roofQuantile K u ((a^r)^D)) (roofQuantile K u ((b^r)^D)) ≤ _ at hbnd
  rw [Real.rpow_inv_rpow ha.2.le dp.ne', Real.rpow_inv_rpow hb.2.le dp.ne'] at hbnd
  have inner := hL.dist_le_mul a ha.1.1 b hb.1.1
  simpa only [NNReal.coe_mul, mul_assoc] using hbnd.trans (mul_le_mul_of_nonneg_left inner
    k.coe_nonneg)

private theorem both_cut_to_x {r x : ℝ} (r0 : 0 < r) (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (lowerCut r x) (𝓝 x) (𝓝 x) ∧ Tendsto (upperCut r x) (𝓝 x) (𝓝 x) := by
  have id (s) (h : 0<s) : lowerCut r s s=s := by
    unfold lowerCut
    rw [show (s^r + s^r) / 2=s^r by ring, Real.rpow_rpow_inv h.le r0.ne']
  have h1 := (half_slope r0 hx.1).continuousAt.tendsto
  rw [id x hx.1] at h1
  have h2 := (half_slope r0 (sub_pos.mpr hx.2)).continuousAt.tendsto
  rw [id (1-x) (sub_pos.mpr hx.2)] at h2
  have sh : Tendsto (fun t : ℝ => 1-t) (𝓝 x) (𝓝 (1-x)) := tendsto_const_nhds.sub tendsto_id
  have up := (tendsto_const_nhds (x:=(1 : ℝ))).sub (h2.comp sh)
  rw [show 1-(1-x)=x by ring] at up
  exact ⟨h1, up⟩

/-- For actual compact, convex equal-unit-volume midpoint bodies (inclusions
are enough), every projected mass-quantile is a translate. This is the strict
BM rigidity mechanism; c may at this point still depend on the linear probe. -/
theorem actual_midpoint_projected_quantiles_translate {d : ℕ} (X Y M : Set ((Fin d → ℝ) × ℝ))
    (xc : IsCompact X) (yc : IsCompact Y) (mc : IsCompact M) (xn : X.Nonempty) (yn : Y.Nonempty)
    (mn : M.Nonempty) (xv : Convex ℝ X) (yv : Convex ℝ Y) (mv : Convex ℝ M)
    (ox : volume.real X = 1) (oy : volume.real Y = 1) (om : volume.real M = 1)
    (inc : (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y ⊆ M) (u : ((Fin d → ℝ) × ℝ) →L[ℝ] ℝ) (onto :
      Function.Surjective
      u) :
    ∃ c : ℝ, ∀ p ∈ Ioo (0 : ℝ) 1, roofQuantile X u p = roofQuantile Y u p + c := by
  let r := ((d : ℝ) + 1)⁻¹
  have rp : 0 < r := by dsimp only [r];positivity
  apply mixed_sublevel_quantiles_translate rp (roofQuantile X u) (roofQuantile Y u) (roofQuantile
    M u)
  · intro x hx y hy
    exact actual_midpoint_quantile_cuts X Y M xc yc mc xn yn mn xv yv mv ox oy om inc u onto hx hy
  · intro x hx
    obtain ⟨k, V, near, lip⟩ := actual_quantile_locally_lipschitz M mc mn mv om u onto hx
    rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds hx)] at near
    obtain ⟨lo, hi⟩ := both_cut_to_x rp hx
    refine ⟨k, ?_⟩
    filter_upwards [lo near, hi near] with y a b
    simpa only [Real.dist_eq] using lip.dist_le_mul (upperCut r x y) b (lowerCut r x y) a

end C181Broader
