/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ExistsUnique
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.TimeConstantNorm
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Power bounds for the fluctuation scale and differentiation of the dual norm

The scale equation converts a local lower power bound into a bound for all radii.
The derivative of the dual support function is represented by its unique maximizer.
-/

public section

open Set Filter
open scoped Topology

namespace FPPLattice

open CurvatureVariance

private theorem pow_secondDiff_ge_of_tangent (μ : PtNorm 1) (p c t : ℝ)
    (htangent : ∀ u : ℝ, |u| ≤ 1 →
      c * |u| ^ p ≤ slopeCost μ (t + u) - slopeCost μ t - deriv (slopeCost μ) t * u)
    {u : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ 1) : c * u ^ p ≤ secondDiff μ t u := by
  have hplus := htangent u (by rwa [abs_of_nonneg hu])
  have hminus := htangent (-u) (by rwa [abs_neg, abs_of_nonneg hu])
  rw [abs_of_nonneg hu] at hplus
  rw [abs_neg, abs_of_nonneg hu, ← sub_eq_add_neg, mul_neg] at hminus
  unfold secondDiff
  linarith only [hplus, hminus]

-- At a positive solution of the scale equation the factors can be divided out.
private theorem pow_scale_bound_from_local_power {p c r R : ℝ} (hp : 2 ≤ p) (hc : 0 < c)
    (hr : 0 < r) (hR : 0 < R) (h : r * (c * (R ^ 2 / r) ^ p) ≤ R) :
    R ≤ (1 / c) ^ (1 / (2 * p - 1)) * r ^ ((p - 1) / (2 * p - 1)) := by
  have hd : 0 < 2 * p - 1 := by linarith only [hp]
  have hRp : R ^ (2 * p - 1) ≤ r ^ (p - 1) / c := by
    rw [Real.div_rpow (sq_nonneg R) hr.le, ← Real.rpow_natCast_mul hR.le] at h
    norm_num at h
    rw [Real.rpow_sub hR, Real.rpow_sub hr, Real.rpow_one, Real.rpow_one]
    have h' : (r * (c * R ^ (2 * p))) / r ^ p ≤ R := by
      convert h using 1
      ring
    have h'' := (div_le_iff₀ (Real.rpow_pos_of_pos hr p)).mp h'
    rw [le_div_iff₀ hc, div_mul_eq_mul_div, div_le_div_iff₀ hR hr]
    nlinarith only [h'']
  apply (Real.rpow_le_rpow_iff hR.le (by positivity) hd).mp
  calc
    R ^ (2 * p - 1) ≤ r ^ (p - 1) / c := hRp
    _ = ((1 / c) ^ (1 / (2 * p - 1)) * r ^ ((p - 1) / (2 * p - 1))) ^
        (2 * p - 1) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity :
        0 ≤ 1 / c), ← Real.rpow_mul hr.le, div_mul_cancel₀ _ hd.ne',
        div_mul_cancel₀ _ hd.ne', Real.rpow_one]
      ring

/-- power.tex l.757. A local power bound on the tangent remainder bounds the scale. -/
theorem pow_scaleR_le_rpow_of_tangent (μ : PtNorm 1) (p c : ℝ) (hp : 2 ≤ p) (hc : 0 < c)
    (_hd : Differentiable ℝ (slopeCost μ))
    (htangent : ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, |u| ≤ 1 →
      c * |u| ^ p ≤ slopeCost μ (t + u) - slopeCost μ t - deriv (slopeCost μ) t * u) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ r : ℝ, 1 ≤ r →
      scaleR μ r t ≤ C * r ^ ((p - 1) / (2 * p - 1)) := by
  let K := (1 / c) ^ (1 / (2 * p - 1))
  refine ⟨max K (1 / c), lt_of_lt_of_le (by positivity : 0 < 1 / c) (le_max_right ..), ?_⟩
  intro t ht r hr
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  let R := scaleR μ r t
  obtain ⟨hR, heq⟩ := scaleR_spec μ hr₀ t
  change 0 < R at hR
  change r * secondDiff μ t (R ^ 2 / r) = R at heq
  change R ≤ _
  let u := R ^ 2 / r
  have hu : 0 < u := by dsimp [u]; positivity
  have hlocal {v : ℝ} (hv : 0 ≤ v) (hv₁ : v ≤ 1) : c * v ^ p ≤ secondDiff μ t v :=
    pow_secondDiff_ge_of_tangent μ p c t (htangent t ht) hv hv₁
  by_cases hu₁ : u ≤ 1
  · have h := mul_le_mul_of_nonneg_left (hlocal hu.le hu₁) hr₀.le
    change r * (c * u ^ p) ≤ r * secondDiff μ t (R ^ 2 / r) at h
    rw [heq] at h
    exact (pow_scale_bound_from_local_power hp hc hr₀ hR h).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  · have hu₁ : 1 ≤ u := le_of_lt (lt_of_not_ge hu₁)
    have hsec := secondDiff_div_le μ t hu.le hu₁
    rw [div_self hu.ne'] at hsec
    have hc₁ := hlocal zero_le_one le_rfl
    rw [Real.one_rpow, mul_one] at hc₁
    have hlin : c * u ≤ secondDiff μ t u :=
      (le_div_iff₀ hu).mp (hc₁.trans hsec)
    have hquad := mul_le_mul_of_nonneg_left hlin hr₀.le
    change r * (c * (R ^ 2 / r)) ≤ r * secondDiff μ t (R ^ 2 / r) at hquad
    rw [heq, show r * (c * (R ^ 2 / r)) = (c * R) * R by field_simp] at hquad
    have hconst : R ≤ 1 / c := (le_div_iff₀ hc).mpr (by
      rw [mul_comm]
      exact (mul_le_mul_iff_of_pos_right hR).mp (by simpa only [one_mul] using hquad))
    have hexp : 0 ≤ (p - 1) / (2 * p - 1) :=
      div_nonneg (by linarith only [hp]) (by linarith only [hp])
    exact hconst.trans ((le_max_right K (1 / c)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hr hexp)))

/-- The support function of the unit ball of `μ`. -/
@[expose] noncomputable def powDualCost (μ : PtNorm 1) (z : Pt 1) : ℝ :=
  sSup ((fun v : Pt 1 => inner ℝ z v) '' {v | μ.val v ≤ 1})

private theorem pow_unit_ball_compact_bounded (μ : PtNorm 1) :
    ∃ M : ℝ, 0 < M ∧ IsCompact {x : Pt 1 | μ.val x ≤ 1} ∧
      ∀ x : Pt 1, μ.val x ≤ 1 → ‖x‖ ≤ M := by
  obtain ⟨lo, _, hlo, _, hμ⟩ := CurvatureVariance.Infra.FPP.PtNorm.exists_bounds μ
  have hb (x : Pt 1) (hx : μ.val x ≤ 1) : ‖x‖ ≤ 1 / lo :=
    (le_div_iff₀ hlo).mpr (by rw [mul_comm]; exact (hμ x).1.trans hx)
  have hc : Continuous (fun x => μ.val x) :=
    continuousOn_univ.mp (μ.val.convexOn.continuousOn isOpen_univ)
  refine ⟨1 / lo, by positivity, (isCompact_closedBall (0 : Pt 1) (1 / lo)).of_isClosed_subset
    (isClosed_le hc continuous_const) ?_, hb⟩
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hb x hx

private theorem pow_support_attained (μ : PtNorm 1)
    (hK : IsCompact {x : Pt 1 | μ.val x ≤ 1}) (z : Pt 1) :
    ∃ v : Pt 1, v ∈ {x : Pt 1 | μ.val x ≤ 1} ∧
      IsMaxOn (fun x => inner ℝ z x) {x : Pt 1 | μ.val x ≤ 1} v ∧
      powDualCost μ z = inner ℝ z v := by
  have hne : ({x : Pt 1 | μ.val x ≤ 1} : Set (Pt 1)).Nonempty :=
    ⟨0, by simp only [mem_ofPred_eq, map_zero, zero_le_one]⟩
  obtain ⟨v, hv, hmax⟩ := hK.exists_isMaxOn hne (innerSL ℝ z).continuous.continuousOn
  refine ⟨v, hv, hmax, ?_⟩
  apply IsGreatest.csSup_eq
  exact ⟨⟨v, hv, rfl⟩, by
    rintro _ ⟨x, hx, rfl⟩
    exact isMaxOn_iff.mp hmax x hx⟩

private theorem pow_support_not_interior (μ : PtNorm 1) {z v : Pt 1} (hz : z ≠ 0)
    (hmax : IsMaxOn (fun x => inner ℝ z x) {x : Pt 1 | μ.val x ≤ 1} v) :
    v ∉ interior {x : Pt 1 | μ.val x ≤ 1} := by
  intro hv
  have hzero := (hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hv)).hasFDerivAt_eq_zero
    (innerSL ℝ z).hasFDerivAt
  have hn := congrArg norm hzero
  rw [innerSL_apply_norm, norm_zero] at hn
  exact hz (norm_eq_zero.mp hn)

private theorem pow_support_unique (μ : PtNorm 1)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) {z v w : Pt 1} (hz : z ≠ 0)
    (hv : v ∈ {x : Pt 1 | μ.val x ≤ 1}) (hw : w ∈ {x : Pt 1 | μ.val x ≤ 1})
    (hmax : IsMaxOn (fun x => inner ℝ z x) {x : Pt 1 | μ.val x ≤ 1} v)
    (heq : inner ℝ z w = inner ℝ z v) : w = v := by
  by_contra hne
  have hm := hS.openSegment_subset hw hv hne (midpoint_mem_openSegment (𝕜 := ℝ) w v)
  have hmid : inner ℝ z (midpoint ℝ w v) = inner ℝ z v := by
    change innerSL ℝ z (midpoint ℝ w v) = innerSL ℝ z v
    rw [midpoint_eq_smul_add, map_smul, map_add, smul_eq_mul, invOf_eq_inv]
    change (2 : ℝ)⁻¹ * (inner ℝ z w + inner ℝ z v) = inner ℝ z v
    rw [heq]
    ring
  have hmmax : IsMaxOn (fun x => inner ℝ z x) {x : Pt 1 | μ.val x ≤ 1} (midpoint ℝ w v) :=
    isMaxOn_iff.mpr fun x hx => hmid ▸ isMaxOn_iff.mp hmax x hx
  exact pow_support_not_interior μ hz hmmax hm

-- Compactness separates the maximum from the support values of points outside
-- any ball around its unique maximizer. A small perturbation preserves this gap.
private theorem pow_support_near (μ : PtNorm 1) {M : ℝ} (hM : 0 < M)
    (hK : IsCompact {x : Pt 1 | μ.val x ≤ 1})
    (hb : ∀ x : Pt 1, μ.val x ≤ 1 → ‖x‖ ≤ M) {z v : Pt 1}
    (hv : v ∈ {x : Pt 1 | μ.val x ≤ 1})
    (hmax : IsMaxOn (fun x => inner ℝ z x) {x : Pt 1 | μ.val x ≤ 1} v)
    (hun : ∀ w ∈ {x : Pt 1 | μ.val x ≤ 1}, inner ℝ z w = inner ℝ z v → w = v)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : Pt 1 in 𝓝 0, ∀ w ∈ {x : Pt 1 | μ.val x ≤ 1},
      IsMaxOn (fun x => inner ℝ (z + h) x) {x : Pt 1 | μ.val x ≤ 1} w → ‖w - v‖ < ε := by
  let S : Set (Pt 1) := {w | μ.val w ≤ 1} ∩ {w | ε ≤ ‖w - v‖}
  have hS : IsCompact S := hK.inter_right
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  rcases S.eq_empty_or_nonempty with hempty | hne
  · filter_upwards [] with h w hw _
    by_contra! hdist
    exact (Set.notMem_empty w) (hempty ▸ (show w ∈ S from ⟨hw, hdist⟩))
  obtain ⟨w₀, hw₀, hm⟩ := hS.exists_isMaxOn hne (innerSL ℝ z).continuous.continuousOn
  have hw₀' : w₀ ∈ {x : Pt 1 | μ.val x ≤ 1} := hw₀.1
  have hgap : 0 < inner ℝ z v - inner ℝ z w₀ := by
    apply sub_pos.mpr
    refine lt_of_le_of_ne (isMaxOn_iff.mp hmax w₀ hw₀') fun heq => ?_
    have hdist : ε ≤ ‖w₀ - v‖ := hw₀.2
    rw [hun w₀ hw₀' heq, sub_self, norm_zero] at hdist
    exact hε.not_ge hdist
  let δ := (inner ℝ z v - inner ℝ z w₀) / (2 * M)
  have hδ : 0 < δ := div_pos hgap (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : Pt 1) hδ] with h hh w hw hmw
  rw [Metric.mem_ball, dist_zero_right] at hh
  by_contra! hdist
  have hmax₀ : inner ℝ z w ≤ inner ℝ z w₀ := isMaxOn_iff.mp hm w ⟨hw, hdist⟩
  have hpert := isMaxOn_iff.mp hmw v hv
  simp only [inner_add_left] at hpert
  have hdiff : inner ℝ h w - inner ℝ h v ≤ ‖h‖ * (2 * M) := by
    rw [← inner_sub_right]
    have hradius : ‖w‖ + ‖v‖ ≤ 2 * M := by linarith only [hb w hw, hb v hv]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm (𝕜 := ℝ) h (w - v)).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans hradius) (norm_nonneg h))
  have hlt : ‖h‖ * (2 * M) < inner ℝ z v - inner ℝ z w₀ :=
    (lt_div_iff₀ (by positivity : 0 < 2 * M)).mp hh
  linarith only [hpert, hmax₀, hdiff, hlt]

private theorem pow_support_hasFDerivAt (μ : PtNorm 1) {M : ℝ} (hM : 0 < M)
    (hK : IsCompact {x : Pt 1 | μ.val x ≤ 1})
    (hb : ∀ x : Pt 1, μ.val x ≤ 1 → ‖x‖ ≤ M) {z v : Pt 1}
    (hv : v ∈ {x : Pt 1 | μ.val x ≤ 1})
    (hmax : IsMaxOn (fun x => inner ℝ z x) {x : Pt 1 | μ.val x ≤ 1} v)
    (hval : powDualCost μ z = inner ℝ z v)
    (hun : ∀ w ∈ {x : Pt 1 | μ.val x ≤ 1}, inner ℝ z w = inner ℝ z v → w = v) :
    HasFDerivAt (powDualCost μ) (innerSL ℝ v) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [pow_support_near μ hM hK hb hv hmax hun hε] with h hh
  obtain ⟨w, hw, hwm, hval'⟩ := pow_support_attained μ hK (z + h)
  have hlo := isMaxOn_iff.mp hwm v hv
  have hhi := isMaxOn_iff.mp hmax w hw
  simp only [inner_add_left] at hlo
  rw [hval', hval, innerSL_apply_apply, real_inner_comm h v, inner_add_left, Real.norm_eq_abs]
  rw [abs_of_nonneg (by linarith only [hlo])]
  calc
    _ ≤ inner ℝ h w - inner ℝ h v := by linarith only [hhi]
    _ = inner ℝ h (w - v) := (inner_sub_right ..).symm
    _ ≤ ‖h‖ * ‖w - v‖ := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      exact norm_inner_le_norm (𝕜 := ℝ) h (w - v)
    _ ≤ ε * ‖h‖ := by
      rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_left (hh w hw hwm).le (norm_nonneg _)

/-- power.tex l.753. The unique supporting point is on the unit sphere and represents the
derivative.
-/
theorem pow_dualCost_hasFDerivAt_of_argmax (μ : PtNorm 1) (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤
  1})
    (z : Pt 1) (hz : z ≠ 0) :
    ∃! v : Pt 1, μ.val v = 1 ∧ powDualCost μ z = inner ℝ z v ∧
      HasFDerivAt (powDualCost μ) (innerSL ℝ v) z := by
  obtain ⟨M, hM, hK, hb⟩ := pow_unit_ball_compact_bounded μ
  obtain ⟨v, hv, hmax, hval⟩ := pow_support_attained μ hK z
  have hun (w : Pt 1) (hw : μ.val w ≤ 1) (heq : inner ℝ z w = inner ℝ z v) : w = v :=
    pow_support_unique μ hS hz hv hw hmax heq
  have hunit : μ.val v = 1 := by
    apply le_antisymm hv
    by_contra! hlt
    have hc : Continuous (fun x => μ.val x) :=
      continuousOn_univ.mp (μ.val.convexOn.continuousOn isOpen_univ)
    have hopen : IsOpen {x : Pt 1 | μ.val x < 1} := isOpen_lt hc continuous_const
    have hsub : {x : Pt 1 | μ.val x < 1} ⊆ {x : Pt 1 | μ.val x ≤ 1} :=
      fun x hx => (show μ.val x < 1 from hx).le
    exact pow_support_not_interior μ hz hmax
      (interior_maximal hsub hopen (show v ∈ {x : Pt 1 | μ.val x < 1} from hlt))
  refine ⟨v, ⟨hunit, hval, pow_support_hasFDerivAt μ hM hK hb hv hmax hval hun⟩, ?_⟩
  rintro w ⟨hw, hval', _⟩
  exact hun w hw.le (hval'.symm.trans hval)

end FPPLattice
