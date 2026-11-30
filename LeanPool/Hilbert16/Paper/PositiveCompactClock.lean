/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith

/-!
# Positive clocks on a compact passage interval

Source: PROOF_ROUTE.md §2 item 4, recovering physical time after solving the
corrected orbit equation. A continuous positive speed is sufficient. Extending
its reciprocal constantly outside the interval provides an inverse clock with
ordinary derivatives at both endpoints.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16

/-- A positive continuous speed on a nontrivial compact interval admits a finite
strictly increasing clock parametrization, including ordinary endpoint derivatives.

Source: manuscript §2.4, draft Lemma 2.3 (published as Lemma 7.1), corrected orbit construction
in PROOF_ROUTE.md
§2 item 4. Extend the reciprocal speed by clamping its argument to [a,b]. This is
globally continuous and has a positive lower bound by compactness. Its integral
from a is strictly increasing and grows at least linearly in both directions,
so it is a bijection of the real line. The inverse is continuous by its order
isomorphism, and the inverse derivative theorem gives speed w on [a,b]. Take
T to be the integral at b. Strict increase supplies all interval bounds.
-/
theorem positive_compact_clock (a b : ℝ) (hab : a < b) (w : ℝ → ℝ)
    (hw : ContinuousOn w (Icc a b)) (hpos : ∀ x ∈ Icc a b, 0 < w x) :
    ∃ (T : ℝ) (theta : ℝ → ℝ),
      0 < T ∧ theta 0 = a ∧ theta T = b ∧ StrictMono theta ∧
      (∀ s ∈ Icc 0 T, theta s ∈ Icc a b) ∧
      (∀ s ∈ Ico 0 T, theta s < b) ∧
      (∀ s ∈ Icc 0 T, HasDerivAt theta (w (theta s)) s) := by
  let q : ℝ → ℝ := fun x ↦ (w (projIcc a b hab.le x))⁻¹
  have hqpos (x) : 0 < q x := inv_pos.mpr (hpos _ (projIcc a b hab.le x).property)
  have hqc : Continuous q :=
    (hw.domRestrict.comp continuous_projIcc).inv₀
      (fun x ↦ (hpos _ (projIcc a b hab.le x).property).ne')
  have hqeq (x) (hx : x ∈ Icc a b) : q x = (w x)⁻¹ := by
    simp only [q, projIcc_of_mem hab.le hx]
  obtain ⟨k, hk, hkb⟩ := isCompact_Icc.exists_forall_le'
    (hw.inv₀ (fun x hx ↦ (hpos x hx).ne')) (fun x hx ↦ inv_pos.mpr (hpos x hx))
  have hqbound (x) : k ≤ q x := hkb _ (projIcc a b hab.le x).property
  let clock : ℝ → ℝ := fun x ↦ ∫ v in a..x, q v
  have hclock (x) : HasDerivAt clock (q x) x :=
    intervalIntegral.integral_hasDerivAt_right (hqc.intervalIntegrable _ _)
      hqc.stronglyMeasurable.stronglyMeasurableAtFilter hqc.continuousAt
  have hclock_diff : Differentiable ℝ clock := fun x ↦ (hclock x).differentiableAt
  have hclock_mono : StrictMono clock := strictMono_of_deriv_pos
    (fun x ↦ by simpa only [(hclock x).deriv] using hqpos x)
  have hclock_a : clock a = 0 := intervalIntegral.integral_same
  have hbound {x y : ℝ} (hxy : x ≤ y) : k * (y - x) ≤ clock y - clock x :=
    mul_sub_le_image_sub_of_le_deriv hclock_diff
      (fun x ↦ by simpa only [(hclock x).deriv] using hqbound x) hxy
  have hsurj : Function.Surjective clock := by
    intro z
    let d := (|z| + 1) / k
    have hd : 0 < d := div_pos (by positivity) hk
    have hkd : k * d = |z| + 1 := by dsimp [d]; exact mul_div_cancel₀ _ hk.ne'
    have hl := hbound (x := a - d) (y := a) (by linarith)
    have hr := hbound (x := a) (y := a + d) (by linarith)
    rw [hclock_a] at hl hr
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (a := a - d) (b := a + d)
      (by linarith) hclock_diff.continuous.continuousOn
      (show z ∈ Icc (clock (a - d)) (clock (a + d)) from
        ⟨by nlinarith [neg_abs_le z], by nlinarith [le_abs_self z]⟩)
    exact ⟨x, hx⟩
  let e : ℝ ≃o ℝ := hclock_mono.orderIsoOfSurjective clock hsurj
  let theta : ℝ → ℝ := e.symm
  have hright (s) : clock (theta s) = s := e.apply_symm_apply s
  have hleft (x) : theta (clock x) = x := e.symm_apply_apply x
  have htheta_mono : StrictMono theta := e.symm.strictMono
  have htheta_cont : Continuous theta := e.symm.continuous
  have htheta0 : theta 0 = a := hclock_a ▸ hleft a
  have hthetaT : theta (clock b) = b := hleft b
  have hmem (s) (hs : s ∈ Icc 0 (clock b)) : theta s ∈ Icc a b := by
    constructor
    · simpa only [htheta0] using htheta_mono.monotone hs.1
    · simpa only [hthetaT] using htheta_mono.monotone hs.2
  refine ⟨clock b, theta, ?_, htheta0, hthetaT, htheta_mono, hmem, ?_, ?_⟩
  · simpa only [hclock_a] using hclock_mono hab
  · intro s hs
    simpa only [hthetaT] using htheta_mono hs.2
  · intro s hs
    have hi := HasDerivAt.of_local_left_inverse
      htheta_cont.continuousAt
      (hclock (theta s)) (hqpos (theta s)).ne' (Eventually.of_forall hright)
    simpa only [hqeq _ (hmem s hs), inv_inv] using hi

end Hilbert16
