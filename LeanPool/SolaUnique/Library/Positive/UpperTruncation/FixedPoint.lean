/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Envelope
public import LeanPool.SolaUnique.Library.Positive.LocalBound.Mean
public import LeanPool.SolaUnique.Library.Positive.WeakHarnack.Assembly
public import LeanPool.SolaUnique.Library.Positive.Holder.Assembly
public import LeanPool.SolaUnique.Library.Capacity.Representative.Existence
public import LeanPool.SolaUnique.Library.Capacity.Representative.Unique
public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Defs
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Library.FunctionalAnalysis.BrowderMinty.Surjective
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Library.Sobolev.Weak.ZeroExtension
public import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Reflexive
public import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Subsequence
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.ZeroTrace
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.BoundedPoincare
public import LeanPool.SolaUnique.Library.Sobolev.Product.CompactSupport
public import LeanPool.SolaUnique.Library.Sobolev.Product.ZeroMultiplier
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousOn
public import LeanPool.SolaUnique.Frozen.Capacity.QuasiEverywhereOn
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.Calculus.Rademacher
public import LeanPool.SolaUnique.Library.Common.Mollification
public import LeanPool.SolaUnique.Library.Common.Potential.CapApproximation

/-!
# The fixed-point identity of superharmonic functions

Target: `eq_lowerRep_of_bSuper` (for `2 < p < n`, a structural, strictly monotone field `b` on `Q`
and a superharmonic `u`, `u` equals its extended essential lower envelope
`x ↦ ⨆_{r > 0} essInf u (vol|Q ∩ B(x, r))` at every point of `Q`).

Route.
1. `u ≤ lowerRep u`: lower semicontinuity of `u` at `x` gives `u > c` on a neighbourhood of `x`
   for every `c < u x`, so `essInf u ≥ c` on small balls.
2. `lowerRep u ≤ u`, at every real level `a < lowerRep u x`, so that `u ≥ a` a.e. on
   `Q ∩ B(x, r)` (`UT3_coe_le_of_ae_le`): the continuous obstacle supersolutions `h_j` of a small
   ball around `x`, with `m ≤ h_j ≤ min(u, a)` and `h_j → min(u, a)` pointwise
   (`PLaplace.exists_continuous_approx_cap`), give the nonnegative reflected subsolutions `a - h_j`
   for `-b(x, -ξ)`; the local subsolution estimate bounds `a - h_j` a.e. on `B(x, ρ)` by `C
   ⨍_{B(x, 2ρ)}
   (a - h_j)`, by continuity also at `x`, and the means tend to `0` by dominated convergence
   since `min(u, a) = a` a.e. near `x`. Hence `a - min(u, a)(x) ≤ 0`, i.e. `u x ≥ a`.
3. The cap is a comparison function (`PLaplace.isSuperharmonic_min`). The shared approximation
   uses Lipschitz obstacles below
   the cap (`PLaplace.exists_lipschitz_approx_cap`), obstacle solutions by penalization and
   Browder–Minty (`PLaplace.exists_obstacle_VI`), their continuity up to the sphere
   (`PLaplace.obstacleRegular`, by the local subsolution bound and the weak Harnack inequality),
   their order
   (`PLaplace.obstacle_VI_le`) and the comparison with the cap (`PLaplace.le_of_contact`).

Instance search uses `PLaplace.completeSpace_w1pZero` for the `CompleteSpace`
argument of Browder–Minty or weak subsequence compactness in `PLaplace.exists_penalized_solution`,
`PLaplace.exists_obstacle_VI` and
`PLaplace.exists_posPart_zeroTrace`.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Positive

section UT3Helpers

open Metric
open scoped Convolution ENNReal NNReal

end UT3Helpers

/-! ### The fixed-point identity at one point -/

/-- **The hard direction at one point.** If a superharmonic `u` is `≥ a` a.e. on `Q ∩ B(x, r)`,
then `u(x) ≥ a`. The continuous supersolutions `h_j ≤ min(u, a)` of a small ball around `x`
converge to `min(u, a) = a` a.e. near `x`; the local subsolution bound for the reflected
subsolutions
`a - h_j` bounds `a - h_j(x)` by `C ⨍ (a - h_j)`, which tends to `0` by dominated convergence. -/
theorem UT3_coe_le_of_ae_le {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : StructureOn Q p ν Λ b)
    {u : (Fin n → ℝ) → EReal} (hu : IsSuperharmonic Q p b u) {x : Fin n → ℝ}
    (hx : x ∈ (Q : Set (Fin n → ℝ))) {a r : ℝ} (hr : 0 < r)
    (hae : ∀ᵐ y ∂(volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r)), (a : EReal) ≤ u y) :
    (a : EReal) ≤ u x := by
  have hbot : ∀ y ∈ (Q : Set (Fin n → ℝ)), u y ≠ ⊥ := hu.2.2.1
  have hne : ∀ y ∈ (Q : Set (Fin n → ℝ)), min (u y) (a : EReal) ≠ ⊥ := fun y hy =>
    (lt_min (bot_lt_iff_ne_bot.2 (hbot y hy)) (EReal.bot_lt_coe a)).ne'
  have hnt : ∀ y, min (u y) (a : EReal) ≠ ⊤ := fun y =>
    ((min_le_right _ _).trans_lt (EReal.coe_lt_top a)).ne
  have hcap : ∀ y ∈ (Q : Set (Fin n → ℝ)),
      ((min (u y) (a : EReal)).toReal : EReal) = min (u y) (a : EReal) := fun y hy =>
    EReal.coe_toReal (hnt y) (hne y hy)
  have hcap_le : ∀ y ∈ (Q : Set (Fin n → ℝ)), (min (u y) (a : EReal)).toReal ≤ a := by
    intro y hy
    have h1 : ((min (u y) (a : EReal)).toReal : EReal) ≤ (a : EReal) := by
      rw [hcap y hy]
      exact min_le_right _ _
    exact EReal.coe_le_coe_iff.1 h1
  -- the continuous supersolutions `h_j` approximating the cap `min(u, a)` near `x`
  obtain ⟨r0, hr0, hr0Q, h, H, m, hsup, hcont, hbd, -, hlim⟩ :=
    PLaplace.exists_continuous_approx_cap hp hνΛ hb hu a x hx
  -- a radius `ρ` with `B(x, 2ρ)` inside both balls
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min r r0 / 4 := ⟨_, rfl⟩
  have hmin : 0 < min r r0 := lt_min hr hr0
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρr : 2 * ρ < r := by
    have := min_le_left r r0
    rw [hρ]
    linarith
  have hρr0 : 2 * ρ < r0 := by
    have := min_le_right r r0
    rw [hρ]
    linarith
  have hlen : ∀ y, dist y x ≤ len (y - x) := fun y => by
    rw [dist_eq_norm]
    exact PLaplace.norm_le_len _
  have hS2 : {y : Fin n → ℝ | len (y - x) ≤ 2 * ρ} ⊆ Metric.ball x r0 := fun y hy =>
    Metric.mem_ball.2 ((hlen y).trans_lt (lt_of_le_of_lt hy hρr0))
  have hE2 : (euclidBall x (2 * ρ) : Set (Fin n → ℝ)) ⊆ Metric.ball x r0 := fun y hy =>
    hS2 (le_of_lt (show len (y - x) < 2 * ρ from hy))
  have hE2Q : (euclidBall x (2 * ρ) : Set (Fin n → ℝ)) ⊆
      (Q : Set (Fin n → ℝ)) ∩ euclidBall x r := fun y hy =>
    ⟨hr0Q (Metric.ball_subset_closedBall (hE2 hy)),
      show len (y - x) < r from lt_trans (show len (y - x) < 2 * ρ from hy) hρr⟩
  have hEρ : (euclidBall x ρ : Set (Fin n → ℝ)) ⊆ Metric.ball x r0 := fun y hy =>
    hE2 (show len (y - x) < 2 * ρ by
      have : len (y - x) < ρ := hy
      linarith)
  -- the reflected subsolutions `a - h_j` and the local subsolution bound
  set B : TopologicalSpace.Opens (Fin n → ℝ) := ⟨Metric.ball x r0, Metric.isOpen_ball⟩ with hB
  have hBQ : (B : Set (Fin n → ℝ)) ⊆ Q := Metric.ball_subset_closedBall.trans hr0Q
  have hκ : 1 ≤ Λ / ν := (one_le_div hνΛ.1).2 hνΛ.2
  have hbB : StructureOn B p ν (Λ / ν * ν) (fun y ξ => -b y (-ξ)) := by
    rw [div_mul_cancel₀ Λ hνΛ.1.ne']
    exact PLaplace.structureOn_reflect (PLaplace.structureOn_mono hb hBQ)
  obtain ⟨C, -, hU5⟩ := essSup_posPart_le_mean n p (Λ / ν) hp hκ
  have hsub : ∀ j, IsSubsolution B p (fun y ξ => -b y (-ξ)) (fun y => -(-a + h j y))
      (fun y => -H j y) := fun j =>
    PLaplace.isSubsolution_reflect (PLaplace.isSupersolution_const_add (hsup j) (-a))
  have hU := fun j => hU5 B (fun y ξ => -b y (-ξ)) ν hνΛ.1 hbB _ _ (hsub j) x ρ hρ0 hS2
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℝ, M = fun j =>
      ⨍ y in (euclidBall x (2 * ρ) : Set (Fin n → ℝ)), max (-(-a + h j y)) 0 := ⟨_, rfl⟩
  -- the value at `x`: `a - h_j(x) ≤ C ⨍ (a - h_j)₊`, by continuity
  have hpt : ∀ j, a - (min (u x) (a : EReal)).toReal ≤ C * M j := by
    intro j
    obtain ⟨-, hess⟩ := hU j
    have hae1 : ∀ᵐ y ∂(volume.restrict (euclidBall x ρ : Set (Fin n → ℝ))),
        max (-(-a + h j y)) 0 ≤ C * M j := by
      filter_upwards [ae_le_essSup (f := fun y => ((max (-(-a + h j y)) 0 : ℝ) : EReal))
        (μ := volume.restrict (euclidBall x ρ : Set (Fin n → ℝ)))] with y hy
      rw [hM]
      exact EReal.coe_le_coe_iff.1 (hy.trans hess)
    have hcj : ContinuousOn (fun y => -(-a + h j y)) (euclidBall x ρ : Set (Fin n → ℝ)) :=
      (continuousOn_const.add ((hcont j).mono (hEρ.trans Metric.ball_subset_closedBall))).neg
    have hc : ContinuousOn (fun y => max (-(-a + h j y)) 0) (euclidBall x ρ : Set (Fin n → ℝ)) :=
      continuous_max.comp_continuousOn (hcj.prodMk continuousOn_const)
    have hxρ : x ∈ (euclidBall x ρ : Set (Fin n → ℝ)) := by
      change len (x - x) < ρ
      simp [len, dot, hρ0]
    have h1 := PLaplace.le_of_ae_le (euclidBall x ρ).isOpen hc continuousOn_const hae1 x hxρ
    have h2 : h j x ≤ (min (u x) (a : EReal)).toReal :=
      (hbd j x (Metric.mem_ball_self hr0)).2
    have h3 := le_max_left (-(-a + h j x)) 0
    linarith
  -- the means tend to `0` by dominated convergence
  have : IsFiniteMeasure (volume.restrict (euclidBall x (2 * ρ) : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 ((Metric.isBounded_ball.subset hE2).measure_lt_top).ne
  have hint : Tendsto (fun j => ∫ y in (euclidBall x (2 * ρ) : Set (Fin n → ℝ)),
      max (-(-a + h j y)) 0) atTop (𝓝 0) := by
    have hlim0 : ∀ᵐ y ∂(volume.restrict (euclidBall x (2 * ρ) : Set (Fin n → ℝ))),
        Tendsto (fun j => max (-(-a + h j y)) 0) atTop (𝓝 0) := by
      filter_upwards [ae_restrict_mem (euclidBall x (2 * ρ)).isOpen.measurableSet,
        ae_restrict_of_ae_restrict_of_subset hE2Q hae] with y hy hay
      have hval : (min (u y) (a : EReal)).toReal = a := by
        rw [min_eq_right hay]
        exact EReal.toReal_coe a
      have h1 := ((tendsto_const_nhds (x := -a)).add (hlim y (hE2 hy))).neg.max
        (tendsto_const_nhds (x := (0 : ℝ)))
      rw [hval] at h1
      simpa using h1
    have h1 := tendsto_integral_of_dominated_convergence (fun _ => a - m)
      (fun j => (hU j).1.aestronglyMeasurable) (integrable_const _) ?_ hlim0
    · simpa using h1
    · intro j
      filter_upwards [ae_restrict_mem (euclidBall x (2 * ρ)).isOpen.measurableSet] with y hy
      have hb1 := hbd j y (hE2 hy)
      have h2 : h j y ≤ a := hb1.2.trans (hcap_le y (hE2Q hy).1)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [hb1.1]) (by linarith [hb1.1])
  have hMlim : Tendsto M atTop (𝓝 0) := by
    have h1 := hint.const_smul ((volume.real (euclidBall x (2 * ρ) : Set (Fin n → ℝ)))⁻¹)
    rw [smul_zero] at h1
    refine h1.congr fun j => ?_
    rw [hM]
    exact (setAverage_eq _ _ _).symm
  have hC : Tendsto (fun j => C * M j) atTop (𝓝 0) := by
    simpa using hMlim.const_mul C
  have hle : a - (min (u x) (a : EReal)).toReal ≤ 0 := ge_of_tendsto' hC hpt
  have h4 : (a : EReal) ≤ min (u x) (a : EReal) := by
    rw [← hcap x hx]
    exact EReal.coe_le_coe_iff.2 (by linarith)
  exact h4.trans (min_le_left _ _)

/-- Under the same hypotheses, every superharmonic `u` equals its extended essential lower
envelope at every point of `Q`. -/
theorem eq_lowerRep_of_bSuper {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {u : (Fin n → ℝ) → EReal} (hu : IsSuperharmonic Q p b u) :
    Set.EqOn u (fun x => ⨆ r : {r : ℝ // 0 < r},
      essInf u (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r.val)))
      (Q : Set (Fin n → ℝ)) := by
  -- the strict monotonicity is also part of `IsSuperharmonic`
  have _ := hm
  intro x hx
  refine le_antisymm ?_ ?_
  · -- `u ≤ lowerRep u`: lower semicontinuity
    refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
    have hev : ∀ᶠ y in 𝓝 x, c < u y := by
      have h1 := lowerSemicontinuousWithinAt_iff.1 (hu.2.2.2.1 x hx) c hc
      rwa [nhdsWithin_eq_nhds.2 (Q.isOpen.mem_nhds hx)] at h1
    obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.1 hev
    refine le_iSup_of_le (⟨ε, hε⟩ : {r : ℝ // 0 < r}) (le_essInf_of_ae_le c ?_)
    filter_upwards [ae_restrict_mem (Q.isOpen.inter (euclidBall x ε).isOpen).measurableSet]
      with y hy
    have h1 : dist y x < ε := by
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (PLaplace.norm_le_len _) (show len (y - x) < ε from hy.2)
    exact (hεb h1).le
  · -- `lowerRep u ≤ u`: the hard direction at every real level below `lowerRep u x`
    refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
    induction c using EReal.rec with
    | bot => exact bot_le
    | top => exact absurd hc (not_lt.2 le_top)
    | coe a =>
      obtain ⟨⟨r, hr⟩, har⟩ := lt_iSup_iff.1 hc
      refine UT3_coe_le_of_ae_le hp hνΛ hb hu hx hr ?_
      filter_upwards [ae_essInf_le (f := u)
        (μ := volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r))] with y hy
      exact har.le.trans hy

end PLaplace.Positive

end
