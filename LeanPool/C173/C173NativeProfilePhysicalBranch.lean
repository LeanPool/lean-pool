/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileIFTChart
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The physical half of the Appendix F matching branch -/
@[expose] public section
noncomputable section

open Filter Set
open scoped Topology

namespace C173.Call47

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The exact local regular matching equation, same-spring inverse
bound, and harmonic spring-axis identity force the entire matched
zero-coupling axis to be the original physical one. -/
theorem nativeProfile_chart_harmonic_axis {f : NativeGraphParams → F} {g : ℝ → F}
    (x y : F) {α κ ε L : ℝ} (hε : 0 < ε) (χ : ℝ × ℝ → NativeGraphParams)
    (hMatch : ∀ᶠ z in 𝓝 ((0, κ) : ℝ × ℝ),
      χ z ∈ Metric.closedBall (α, κ, 0) ε ∧ (χ z).2.1 = z.2 ∧
        nativeRegularReadout x y (f (χ z)) = nativeRegularReadout x y (g z.1))
    (hInv : ∀ a ∈ Metric.closedBall (α, κ, 0) ε, ∀ a' ∈ Metric.closedBall (α, κ, 0) ε,
      a.2.1 = a'.2.1 → |a.1 - a'.1| + |a.2.2 - a'.2.2| ≤
        L * ‖nativeRegularReadout x y (f a) - nativeRegularReadout x y (f a')‖)
    (hAxis : ∀ᶠ k in 𝓝 κ, f (α, k, 0) = g 0) :
    ∀ᶠ k in 𝓝 κ, χ (0, k) = (α, k, 0) := by
  let ins (k : ℝ) : ℝ × ℝ := (0, k)
  let base (k : ℝ) : NativeGraphParams := (α, k, 0)
  have hi : Continuous ins := by unfold ins; fun_prop
  have hb : Continuous base := by unfold base; fun_prop
  have hχ := (hi.tendsto κ).eventually hMatch
  have hB : ∀ᶠ k in 𝓝 κ, base k ∈ Metric.closedBall (α, κ, 0) ε :=
    (hb.tendsto κ).eventually (Metric.closedBall_mem_nhds _ hε)
  filter_upwards [hχ, hB, hAxis] with k hk hkb hka
  have he := hInv (χ (0, k)) hk.1 (base k) hkb hk.2.1
  have hu : nativeRegularReadout x y (f (χ (0, k))) = nativeRegularReadout x y (f (base k)) :=
    hk.2.2.trans (congrArg (nativeRegularReadout x y) hka.symm)
  rw [hu, sub_self, norm_zero, mul_zero] at he
  have ha : (χ (0, k)).1 = α := by
    have h : |(χ (0, k)).1-α| = 0 := le_antisymm
      ((le_add_of_nonneg_right (abs_nonneg _)).trans he) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp h)
  have hu : (χ (0, k)).2.2 = 0 := by
    have h : |(χ (0, k)).2.2-0| = 0 := le_antisymm
      ((le_add_of_nonneg_left (abs_nonneg _)).trans he) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp h)
  exact Prod.ext ha (Prod.ext hk.2.1 hu)

/-- At the reference spring, matching the actual first quartic root
tangent in both laws forces the derivative of the chart to be exactly
the physical quartic direction. -/
theorem nativeProfile_chart_center_quartic_deriv {f : NativeGraphParams → F} {g : ℝ → F}
    {D : NativeGraphParams →L[ℝ] F} {α κ : ℝ} (x y : F) (χ : ℝ × ℝ → NativeGraphParams)
    (hχ₀ : χ (0, κ) = (α, κ, 0)) (hχd : DifferentiableAt ℝ χ (0, κ))
    (hD : HasFDerivAt f D (α, κ, 0)) (hg : HasDerivAt g y 0)
    (hx : D (nativeGraphBasis 0) = x) (hy : D (nativeGraphBasis 2) = y)
    (hRank : ∀ a b : ℝ, a • x + b • y = 0 → a = 0 ∧ b = 0)
    (hMatch : ∀ᶠ z in 𝓝 ((0, κ) : ℝ × ℝ), (χ z).2.1 = z.2 ∧
      nativeRegularReadout x y (f (χ z)) = nativeRegularReadout x y (g z.1)) :
    HasDerivAt (fun u ↦ χ (u, κ)) (nativeGraphBasis 2) 0 := by
  let I (u : ℝ) := (u, κ)
  let J := fderiv ℝ χ (0, κ)
  let v := J ((1, 0) : ℝ × ℝ)
  let A := innerSL ℝ ((2 : ℝ) • x)
  let B := innerSL ℝ ((2 : ℝ) • y)
  let Φ := nativeRegularMatching x y f
  let DΦ := nativeRegularMatchingDeriv x y D
  have hI : HasDerivAt I (1, 0) 0 := (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 κ)
  have hχLine : HasDerivAt (fun u ↦ χ (I u)) v 0 :=
    hχd.hasFDerivAt.comp_hasDerivAt 0 hI
  have hv := (nativeRegularMatchingDeriv_injective hx hy hRank)
  have hΦ₀ : HasFDerivAt Φ DΦ (α, κ, 0) :=
    (A.hasFDerivAt.comp _ hD).prodMk ((nativeGraphCoord 1).hasFDerivAt.prodMk
      (B.hasFDerivAt.comp _ hD))
  have hΦ' : HasFDerivAt Φ DΦ (χ (I 0)) := by
    change HasFDerivAt Φ DΦ (χ (0, κ))
    rw [hχ₀]
    exact hΦ₀
  have hL := hΦ'.comp_hasDerivAt 0 hχLine
  let F₀ (u : ℝ) : NativeGraphParams := (A (g u), κ, B (g u))
  have hR : HasDerivAt F₀ (DΦ (nativeGraphBasis 2)) 0 := by
    have hd := (A.hasFDerivAt.comp_hasDerivAt 0 hg).prodMk
      ((hasDerivAt_const 0 κ).prodMk (B.hasFDerivAt.comp_hasDerivAt 0 hg))
    change HasDerivAt F₀ (A y, 0, B y) 0 at hd
    change HasDerivAt F₀ (A (D (nativeGraphBasis 2)), nativeGraphCoord 1 (nativeGraphBasis 2),
      B (D (nativeGraphBasis 2))) 0
    rw [hy, nativeGraphCoord_basis, ite_eq_right (by decide : (1 : Fin 3) ≠ 2)]
    exact hd
  have he : (fun u ↦ Φ (χ (I u))) =ᶠ[𝓝 (0 : ℝ)] F₀ := by
    filter_upwards [hI.continuousAt.tendsto.eventually hMatch] with u hu
    change ((nativeRegularReadout x y (f (χ (I u)))).1, (χ (I u)).2.1,
      (nativeRegularReadout x y (f (χ (I u)))).2) =
      ((nativeRegularReadout x y (g (I u).1)).1, (I u).2,
        (nativeRegularReadout x y (g (I u).1)).2)
    rw [hu.1, hu.2]
  have heq : v = nativeGraphBasis 2 := hv (hL.unique (hR.congr_of_eventuallyEq he))
  exact hχLine.congr_deriv heq

/-- A C¹ local physical chart with zero-coupling axis fixed and unit
quartic slope at the center has a uniform positive quartic coordinate.
All small positive g in one fixed k interval stay physical in u. -/
theorem nativeProfile_chart_uniform_quartic_lower {α κ : ℝ}
    (χ : ℝ × ℝ → NativeGraphParams) (hd : ContDiffAt ℝ 5 χ (0, κ))
    (hAxis : ∀ᶠ k in 𝓝 κ, χ (0, k) = (α, k, 0))
    (hSlope : HasDerivAt (fun u ↦ χ (u, κ)) (nativeGraphBasis 2) 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g k : ℝ, 0 ≤ g → g ≤ ε → |k-κ| ≤ ε →
      g/2 ≤ (χ (g, k)).2.2 := by
  let b : ℝ × ℝ := (0, κ)
  let U (z : ℝ × ℝ) := (χ z).2.2
  let e : ℝ × ℝ := (1, 0)
  let V (z : ℝ × ℝ) := fderiv ℝ U z e
  let Q := nativeGraphCoord 2
  have hu : ContDiffAt ℝ 5 U b := Q.contDiff.contDiffAt.comp b hd
  have hv : ContinuousAt V b :=
    (ContinuousLinearMap.apply ℝ ℝ e).continuous.continuousAt.comp
      (hu.continuousAt_fderiv (by decide))
  have hs₀ : HasDerivAt (fun u ↦ U (u, κ)) (1 : ℝ) 0 := by
    have h := Q.hasFDerivAt.comp_hasDerivAt 0 hSlope
    have hQ : Q (nativeGraphBasis 2) = 1 := by
      rw [nativeGraphCoord_basis, ite_eq_left rfl]
    change HasDerivAt (fun u ↦ U (u, κ)) (Q (nativeGraphBasis 2)) 0 at h
    rw [hQ] at h
    exact h
  have hi (k t : ℝ) : HasDerivAt (fun u : ℝ ↦ (u, k)) e t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t k)
  have hv₀ : V b = 1 := by
    have ht : DifferentiableAt ℝ U b := hu.differentiableAt (by decide)
    have hV : HasDerivAt (fun u ↦ U (u, κ)) (V b) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := U) 0 ht.hasFDerivAt (hi κ 0)
    exact hV.unique hs₀
  have hpos : ∀ᶠ z in 𝓝 b, 1/2 < V z := hv.tendsto.eventually
    (isOpen_Ioi.mem_nhds (by rw [hv₀]; norm_num))
  have hDiff : ∀ᶠ z in 𝓝 b, DifferentiableAt ℝ U z :=
    (hu.eventually (by decide)).mono (fun _ h ↦ h.differentiableAt (by decide))
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 (hpos.and hDiff)
  obtain ⟨r₀, hr₀, hr₀B⟩ := Metric.mem_nhds_iff.1 hAxis
  let ε := min r r₀ / 2
  have hε : 0 < ε := half_pos (lt_min hr hr₀)
  have he₁ : ε < r := (half_lt_self (lt_min hr hr₀)).trans_le (min_le_left _ _)
  have he₂ : ε < r₀ := (half_lt_self (lt_min hr hr₀)).trans_le (min_le_right _ _)
  refine ⟨ε, hε, ?_⟩
  intro g k hg hgε hkε
  have hKu : U (0, k) = 0 := congrArg (fun z ↦ z.2.2)
    (hr₀B (Metric.mem_ball.mpr (by rw [Real.dist_eq]; exact hkε.trans_lt he₂)))
  have hIn (t : ℝ) (ht : t ∈ Icc 0 g) : (t, k) ∈ Metric.ball b r := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero,
      abs_of_nonneg ht.1]
    exact ⟨(ht.2.trans hgε).trans_lt he₁, hkε.trans_lt he₁⟩
  let F₀ (t : ℝ) := U (t, k)
  have hD (t : ℝ) (ht : t ∈ Icc 0 g) : HasDerivAt F₀ (V (t, k)) t := by
    have hDiff' : HasFDerivAt U (fderiv ℝ U (t, k)) (t, k) := (hrB (hIn t ht)).2.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (l := U) t hDiff' (hi k t)
  have hLower (t : ℝ) (ht : t ∈ interior (Icc 0 g)) : (1/2 : ℝ) ≤ deriv F₀ t := by
    have h := hD t (interior_subset ht)
    rw [h.deriv]
    exact (hrB (hIn t (interior_subset ht))).1.le
  have hSec := (convex_Icc (0 : ℝ) g).mul_sub_le_image_sub_of_le_deriv
    (fun t ht ↦ (hD t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hD t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    hLower 0 (left_mem_Icc.mpr hg) g (right_mem_Icc.mpr hg) hg
  change (1/2 : ℝ) * (g-0) ≤ U (g, k)-U (0, k) at hSec
  rw [hKu, sub_zero, sub_zero] at hSec
  change g/2 ≤ U (g, k)
  linarith

end C173.Call47
