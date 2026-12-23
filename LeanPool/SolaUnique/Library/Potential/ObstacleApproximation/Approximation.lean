/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Potential.ObstacleApproximation.WeakContinuity
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Moments
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Measure
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Caps
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.FixedPoint
public import LeanPool.SolaUnique.Library.Positive.LocalBound.Mean
public import LeanPool.SolaUnique.Library.Positive.WeakHarnack.Assembly
public import LeanPool.SolaUnique.Library.Positive.Holder.Assembly
public import LeanPool.SolaUnique.Library.Classical.ConvexMinimum
public import LeanPool.SolaUnique.Library.FunctionalAnalysis.BrowderMinty.Surjective
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Reflexive
public import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Subsequence
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.BoundedPoincare
public import LeanPool.SolaUnique.Library.Sobolev.Product.CompactSupport
public import LeanPool.SolaUnique.Library.Sobolev.Product.ZeroMultiplier
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Vague
public import LeanPool.SolaUnique.Library.Measure.VagueCompactness.Subsequence
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Defs
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Defs
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.Instances.EReal.Lemmas
public import LeanPool.SolaUnique.Library.Common.Mollification

/-!
# Increasing obstacle approximation of a superharmonic function on a ball

For `2 < p < n`, a structural strictly monotone field `b` on the open `Q`, a superharmonic `u`
on `Q` with Riesz measure `μ` and a ball `D = B(a, s)` whose closure lies in `Q`, the target
`PLaplace.exists_monotone_obstacleApprox` gives Lipschitz obstacles `ψ_j ↑ u` on the closed ball,
the solutions `h_j` of the obstacle problems on `D` with boundary values `ψ_j`, continuous,
superharmonic and weak supersolutions on `D`, with Riesz measures `m_j`, `h_j ↑ u` at every point
of `D`, `m_j → μ ↾ D` vaguely on `D`, and `h_j ≥ 0` when `u ≥ 0` on the closed ball.

1. Obstacles (`OA4_obstacles`): `ψ_j(y) = inf_{z ∈ S} (min(u z, j) + j |y - z|)` over the closed
   ball `S` (sup-norm distance), `j`-Lipschitz, increasing, below `u`, converging to `u` by lower
   semicontinuity, nonnegative when `u ≥ 0`.
2. Obstacle solutions (`PLaplace.exists_obstacle_VI`):
   penalized operators, monotone, hemicontinuous and coercive, solved by Browder–Minty
   (`surjective_of_monotone_hemicontinuous`); uniform bounds from the zero-trace Poincaré
   inequality; a weakly convergent subsequence;
   nonnegativity and Minty's argument.
3. Continuity and comparison (`OA4_exists_obstacleSolutions`).
   Interior oscillation decay (`PLaplace.interior_decay`, the local subsolution bound and the weak
   Harnack inequality for the cut-off subsolutions
   `PLaplace.isSubsolution_cut`), decay at the sphere (`OA4_boundary_decay`, adapted from the
   upper truncation theorem's cube
   to the Euclidean ball with `OA4_half_outside`), the continuous representative up to the sphere
   (`OA4_continuous_rep`). Where `h_j > ψ_j` it is a solution (`OA4_solvable_of_VI_sol`), so the
   comparison clause of `u` on the noncontact set gives `h_j ≤ u` (`PLaplace.le_of_contact`).
   Ordered
   obstacles give ordered solutions (`PLaplace.obstacle_VI_le`). A continuous supersolution
   satisfies
   the comparison clause of `IsSuperharmonic` (`OA4_le_of_sub_super`, using the obstacle
   comparison); the field guard on the ball restricts `hb` and `hm`. The inequality in the
   target form is `OA4_VI_target`. The measures `m_j` are provided by `existsUnique_rieszMeasure`.
4. Restriction (`OA4_isSuperharmonic_restrict`, `OA4_isRieszMeasure_restrict`): `u` is
   superharmonic on the ball (it is preconnected and `u` is finite a.e. there), and `μ ↾ D` is
   the Riesz measure of `u` on the ball (`μ ↾ D` is the pullback of `μ` along the open inclusion,
   hence regular; the Riesz identity for tests supported in the ball). Then
   `tendsto_rieszMeasure_of_monotone` on the same ball gives `m_j → μ ↾ D`.
5. Nonnegativity: `h_j ≥ ψ_j ≥ 0`.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff CompactlySupported

namespace PLaplace

section OA4_helpers

open _root_.PLaplace.Positive
open Metric
open scoped Convolution ENNReal NNReal

/-! ### Euclidean length -/

/-- The open Euclidean ball is preconnected: it is the image of a ball of `EuclideanSpace`. -/
theorem OA4_isPreconnected_euclidBall {n : ℕ} (a : Fin n → ℝ) (s : ℝ) :
    IsPreconnected (euclidBall a s : Set (Fin n → ℝ)) := by
  have e : (euclidBall a s : Set (Fin n → ℝ)) = (EuclideanSpace.equiv (Fin n) ℝ) ''
      Metric.ball ((EuclideanSpace.equiv (Fin n) ℝ).symm a) s := by
    rw [ContinuousLinearEquiv.image_eq_preimage_symm]
    ext y
    simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, ← map_sub,
      PLaplace.norm_symm_eq_len]
    rfl
  rw [e]
  exact (convex_ball _ _).isPreconnected.image _
    (EuclideanSpace.equiv (Fin n) ℝ).continuous.continuousOn

/-- The closed Euclidean ball is compact. -/
theorem OA4_isCompact_closedEuclidBall {n : ℕ} (a : Fin n → ℝ) (s : ℝ) :
    IsCompact {y : Fin n → ℝ | len (y - a) ≤ s} := by
  refine (isCompact_closedBall a s).of_isClosed_subset
    (isClosed_le (PLaplace.continuous_len.comp (continuous_id.sub continuous_const))
      continuous_const) fun y hy => ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (PLaplace.norm_le_len _).trans hy

/-! ### Step 1: Lipschitz obstacles increasing to `u` -/

/-- **Step 1: the obstacles.** A function `u` with values in `EReal`, never `⊥` and lower
semicontinuous on the nonempty compact `S`, is on `S` the pointwise increasing limit of the
`j`-Lipschitz inf-convolutions `ψ_j(y) = inf_{z ∈ S} (min(u z, j) + j |y - z|)`, which lie below
`u` on `S`, and are nonnegative when `u ≥ 0` on `S`. -/
theorem OA4_obstacles {n : ℕ} {S : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → EReal}
    (hS : IsCompact S) (hne : S.Nonempty) (hbot : ∀ x ∈ S, u x ≠ ⊥)
    (hlsc : LowerSemicontinuousOn u S) :
    ∃ ψ : ℕ → (Fin n → ℝ) → ℝ, (∀ j : ℕ, LipschitzWith (j : NNReal) (ψ j)) ∧
      (∀ (j : ℕ) x, ψ j x ≤ ψ (j + 1) x) ∧ (∀ j : ℕ, ∀ x ∈ S, (ψ j x : EReal) ≤ u x) ∧
      (∀ x ∈ S, Tendsto (fun j => (ψ j x : EReal)) atTop (𝓝 (u x))) ∧
      ((∀ x ∈ S, 0 ≤ u x) → ∀ (j : ℕ) x, 0 ≤ ψ j x) := by
  obtain ⟨a0, ha0, hmin⟩ := hlsc.exists_isMinOn hne hS
  have : Nonempty S := hne.to_subtype
  set m : ℝ := min (u a0).toReal 0 with hm
  set v : ℕ → (Fin n → ℝ) → ℝ := fun j z => (min (u z) ((j : ℝ) : EReal)).toReal with hv
  have hvne : ∀ j : ℕ, ∀ z ∈ S, min (u z) ((j : ℝ) : EReal) ≠ ⊥ := fun j z hz =>
    (lt_min (bot_lt_iff_ne_bot.2 (hbot z hz)) (EReal.bot_lt_coe _)).ne'
  have hvnt : ∀ (j : ℕ) z, min (u z) ((j : ℝ) : EReal) ≠ ⊤ := fun j z =>
    ((min_le_right _ _).trans_lt (EReal.coe_lt_top _)).ne
  have hvcoe : ∀ j : ℕ, ∀ z ∈ S, ((v j z : ℝ) : EReal) = min (u z) ((j : ℝ) : EReal) :=
    fun j z hz => EReal.coe_toReal (hvnt j z) (hvne j z hz)
  have hvge : ∀ j : ℕ, ∀ z ∈ S, ∀ c : ℝ, (c : EReal) ≤ min (u z) ((j : ℝ) : EReal) →
      c ≤ v j z := fun j z hz c hc => by
    rw [← hvcoe j z hz] at hc
    exact EReal.coe_le_coe_iff.1 hc
  have hvm : ∀ j : ℕ, ∀ z ∈ S, m ≤ v j z := by
    intro j z hz
    refine hvge j z hz m (le_min ?_ ?_)
    · rcases eq_or_ne (u a0) ⊤ with htop | htop
      · have : u z = ⊤ := top_le_iff.1 (htop ▸ isMinOn_iff.1 hmin z hz)
        rw [this]
        exact le_top
      · calc (m : EReal) ≤ ((u a0).toReal : EReal) := EReal.coe_le_coe_iff.2 (min_le_left _ _)
          _ = u a0 := EReal.coe_toReal htop (hbot a0 ha0)
          _ ≤ u z := isMinOn_iff.1 hmin z hz
    · exact EReal.coe_le_coe_iff.2 ((min_le_right _ _).trans (Nat.cast_nonneg j))
  have hvmono : ∀ j : ℕ, ∀ z ∈ S, v j z ≤ v (j + 1) z := by
    intro j z hz
    refine hvge (j + 1) z hz _ ?_
    rw [hvcoe j z hz]
    refine min_le_min le_rfl (EReal.coe_le_coe_iff.2 ?_)
    push_cast
    linarith
  set ψ : ℕ → (Fin n → ℝ) → ℝ :=
    fun j y => ⨅ z : S, (v j z + j * dist y (z : Fin n → ℝ)) with hψ
  have hB : ∀ (j : ℕ) (y : Fin n → ℝ),
      BddBelow (Set.range fun z : S => v j z + j * dist y (z : Fin n → ℝ)) := fun j y =>
    ⟨m, by
      rintro w ⟨z, rfl⟩
      have h1 := hvm j z z.2
      have h2 : (0 : ℝ) ≤ j * dist y (z : Fin n → ℝ) := by positivity
      dsimp only
      linarith⟩
  have hle : ∀ (j : ℕ) (y : Fin n → ℝ) (z : S), ψ j y ≤ v j z + j * dist y (z : Fin n → ℝ) :=
    fun j y z => ciInf_le (hB j y) z
  have hge : ∀ (j : ℕ) (y : Fin n → ℝ) (c : ℝ),
      (∀ z : S, c ≤ v j z + j * dist y (z : Fin n → ℝ)) → c ≤ ψ j y :=
    fun j y c h => le_ciInf h
  have hψu : ∀ j : ℕ, ∀ x ∈ S, (ψ j x : EReal) ≤ u x := by
    intro j x hx
    have h1 : ψ j x ≤ v j x := by simpa using hle j x ⟨x, hx⟩
    calc (ψ j x : EReal) ≤ (v j x : EReal) := EReal.coe_le_coe_iff.2 h1
      _ = min (u x) ((j : ℝ) : EReal) := hvcoe j x hx
      _ ≤ u x := min_le_left _ _
  refine ⟨ψ, fun j => ?_, fun j x => ?_, hψu, fun x hx => ?_, fun hnn j x => ?_⟩
  · refine LipschitzWith.of_le_add_mul (j : NNReal) fun x y => ?_
    rw [NNReal.coe_natCast, ← sub_le_iff_le_add]
    refine hge j y _ fun z => ?_
    rw [sub_le_iff_le_add]
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h3 := mul_le_mul_of_nonneg_left (dist_triangle x y (z : Fin n → ℝ)) hj
    rw [mul_add] at h3
    have h4 := hle j x z
    linarith
  · refine hge (j + 1) x _ fun z => (hle j x z).trans ?_
    have := dist_nonneg (x := x) (y := (z : Fin n → ℝ))
    have h5 := hvmono j z z.2
    push_cast
    rw [add_mul, one_mul]
    linarith
  · rw [tendsto_order]
    refine ⟨fun c hc => ?_, fun c hc => Eventually.of_forall fun j => (hψu j x hx).trans_lt hc⟩
    obtain ⟨c', hcc', hc'u⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    have h1 := hlsc x hx (c' : EReal) hc'u
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
    obtain ⟨r, hr, hball⟩ := h1
    obtain ⟨J, hJ⟩ := exists_nat_ge (max c' ((c' - m) / r))
    filter_upwards [eventually_ge_atTop J] with j hj
    have hjJ : (J : ℝ) ≤ j := by exact_mod_cast hj
    refine lt_of_lt_of_le hcc' (EReal.coe_le_coe_iff.2 (hge j x c' fun z => ?_))
    by_cases hz : dist (z : Fin n → ℝ) x < r
    · have h2 := hball hz z.2
      have h3 : (0 : ℝ) ≤ j * dist x z := by positivity
      have h4 : c' ≤ v j z := hvge j z z.2 c' (le_min h2.le (EReal.coe_le_coe_iff.2
        ((le_max_left _ _).trans (hJ.trans hjJ))))
      linarith
    · rw [not_lt, dist_comm] at hz
      have hmz := hvm j z z.2
      have hJr : c' - m ≤ J * r := by
        have := (le_max_right _ _).trans hJ
        rwa [div_le_iff₀ hr] at this
      have h4 := mul_le_mul hjJ hz hr.le (Nat.cast_nonneg j)
      linarith
  · refine hge j x _ fun z => ?_
    have h1 : 0 ≤ v j z := hvge j z z.2 0 (le_min (hnn z z.2)
      (EReal.coe_le_coe_iff.2 (Nat.cast_nonneg j)))
    have h2 : (0 : ℝ) ≤ j * dist x z := by positivity
    linarith

/-! ### Step 4: restriction to the ball -/

/-- **Restriction of superharmonicity.** A superharmonic `u` on `Q` is superharmonic on a
preconnected open `D ⊆ Q` containing a point where `u` is finite. -/
theorem OA4_isSuperharmonic_restrict {n : ℕ} {Q D : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {u : (Fin n → ℝ) → EReal}
    (hu : IsSuperharmonic Q p b u) (hDQ : (D : Set (Fin n → ℝ)) ⊆ Q)
    (hDc : IsPreconnected (D : Set (Fin n → ℝ)))
    (hfin : ∃ y ∈ (D : Set (Fin n → ℝ)), u y ≠ ⊥ ∧ u y ≠ ⊤) : IsSuperharmonic D p b u := by
  obtain ⟨⟨ν, Λ, hν, hΛ, hS, hmono⟩, hp, hbot, hlsc, -, hcomp⟩ := hu
  obtain ⟨y0, hy0, hy0f⟩ := hfin
  refine ⟨⟨ν, Λ, hν, hΛ, PLaplace.structureOn_mono hS hDQ,
    ae_restrict_of_ae_restrict_of_subset hDQ hmono⟩, hp, fun x hx => hbot x (hDQ hx),
    hlsc.mono hDQ, fun x hx => ⟨y0, ?_, hy0f⟩,
    fun V hVc hVD => hcomp V hVc (hVD.trans hDQ)⟩
  rw [hDc.connectedComponentIn hx]
  exact hy0

/-- The restricted measure `μ ↾ D` of a measure `μ` on `Q` is the pullback along the inclusion
`D → Q`. -/
theorem OA4_isOpenEmbedding_inclusion {n : ℕ} {Q D : TopologicalSpace.Opens (Fin n → ℝ)}
    (hDQ : (D : Set (Fin n → ℝ)) ⊆ Q) :
    Topology.IsOpenEmbedding (fun x : D => (⟨x.1, hDQ x.2⟩ : Q)) :=
  (Topology.IsOpenEmbedding.of_comp_iff _ Q.isOpen.isOpenEmbedding_subtypeVal).1
    D.isOpen.isOpenEmbedding_subtypeVal

theorem OA4_comap_eq {n : ℕ} {Q D : TopologicalSpace.Opens (Fin n → ℝ)}
    (hDQ : (D : Set (Fin n → ℝ)) ⊆ Q) (μ : Measure Q) :
    (Measure.comap Subtype.val (μ.map Subtype.val) : Measure D) =
      Measure.comap (fun x : D => (⟨x.1, hDQ x.2⟩ : Q)) μ := by
  have hD : MeasurableEmbedding (Subtype.val : D → Fin n → ℝ) :=
    MeasurableEmbedding.subtype_coe D.isOpen.measurableSet
  have hQ : MeasurableEmbedding (Subtype.val : Q → Fin n → ℝ) :=
    MeasurableEmbedding.subtype_coe Q.isOpen.measurableSet
  have hI : MeasurableEmbedding (fun x : D => (⟨x.1, hDQ x.2⟩ : Q)) :=
    (OA4_isOpenEmbedding_inclusion hDQ).measurableEmbedding
  ext t ht
  rw [hD.comap_apply, hQ.map_apply, hI.comap_apply]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact ⟨y, hy, Subtype.ext hyx⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩

/-- Integrals against `μ ↾ D` of functions vanishing off `D`. -/
theorem OA4_integral_comap {n : ℕ} {Q D : TopologicalSpace.Opens (Fin n → ℝ)} (μ : Measure Q)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ∀ x, x ∉ (D : Set (Fin n → ℝ)) → φ x = 0) :
    ∫ y : D, φ y ∂(Measure.comap Subtype.val (μ.map Subtype.val)) = ∫ y : Q, φ y ∂μ := by
  have hD : MeasurableEmbedding (Subtype.val : D → Fin n → ℝ) :=
    MeasurableEmbedding.subtype_coe D.isOpen.measurableSet
  have hQ : MeasurableEmbedding (Subtype.val : Q → Fin n → ℝ) :=
    MeasurableEmbedding.subtype_coe Q.isOpen.measurableSet
  rw [← hD.integral_map φ, hD.map_comap, Subtype.range_coe,
    setIntegral_eq_integral_of_forall_compl_eq_zero hφ, hQ.integral_map]

/-- **Restriction of the Riesz measure.** If `μ` is the Riesz measure of `u` on `Q` and `D ⊆ Q`
is open, then `μ ↾ D` is the Riesz measure of `u` on `D`. -/
theorem OA4_isRieszMeasure_restrict {n : ℕ} {Q D : TopologicalSpace.Opens (Fin n → ℝ)}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {u : (Fin n → ℝ) → EReal} {μ : Measure Q}
    (hμ : IsRieszMeasure Q b u μ) (hDQ : (D : Set (Fin n → ℝ)) ⊆ Q) :
    IsRieszMeasure D b u (Measure.comap Subtype.val (μ.map Subtype.val)) := by
  obtain ⟨hfin, hreg, hloc, G, hG1, hG2, hid⟩ := hμ
  have hregD : (Measure.comap Subtype.val (μ.map Subtype.val) : Measure D).Regular := by
    rw [OA4_comap_eq hDQ μ]
    exact Measure.Regular.comap' μ (OA4_isOpenEmbedding_inclusion hDQ)
  have : LocallyCompactSpace D := D.isOpen.locallyCompactSpace
  refine ⟨ae_restrict_of_ae_restrict_of_subset hDQ hfin, hregD, inferInstance, G,
    ⟨fun V hV hVD => hG1.1 V hV (hVD.trans hDQ), fun V hV hVD => hG1.2.1 V hV (hVD.trans hDQ),
      PLaplace.hasWeakGradient_mono hG1.2.2 hDQ⟩, fun V hV hVD => hG2 V hV (hVD.trans hDQ), ?_⟩
  intro φ hφ hφc hφD
  rw [OA4_integral_comap μ fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hφD h),
    ← hid φ hφ hφc (hφD.trans hDQ)]
  have z : ∀ x ∈ (Q : Set (Fin n → ℝ)) \ D,
      dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) = 0 := fun x hx => by
    have h0 : (fun i => fderiv ℝ φ x (Pi.single i 1)) = 0 := by
      funext i
      rw [PLaplace.fderiv_eq_zero_of_notMem hφD hx.2]
      simp
    rw [h0]
    simp [dot]
  exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hDQ z).symm

/-- A function finite a.e. on `Q` is finite somewhere on a nonempty open `D ⊆ Q`. -/
theorem OA4_exists_finite {n : ℕ} {Q D : TopologicalSpace.Opens (Fin n → ℝ)}
    {u : (Fin n → ℝ) → EReal}
    (hfin : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), u x ≠ ⊥ ∧ u x ≠ ⊤)
    (hDQ : (D : Set (Fin n → ℝ)) ⊆ Q) (hne : (D : Set (Fin n → ℝ)).Nonempty) :
    ∃ y ∈ (D : Set (Fin n → ℝ)), u y ≠ ⊥ ∧ u y ≠ ⊤ := by
  have hDm : MeasurableSet (D : Set (Fin n → ℝ)) := D.isOpen.measurableSet
  have : (ae (volume.restrict (D : Set (Fin n → ℝ)))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero]
    exact D.isOpen.measure_ne_zero volume hne
  obtain ⟨y, hyD, hy⟩ :=
    ((ae_restrict_mem hDm).and (ae_restrict_of_ae_restrict_of_subset hDQ hfin)).exists
  exact ⟨y, hyD, hy⟩

/-! ### Decay by the weak Harnack inequality -/

/-- **Half of a ball centred on the sphere of a Euclidean ball lies outside it** (adapted from
the cube version of the upper truncation theorem: the point reflection through `x0` maps the
inside half into the outside
half, by convexity of the Euclidean ball). -/
theorem OA4_half_outside {n : ℕ} {c x0 : Fin n → ℝ} {R : ℝ} (hx0 : len (x0 - c) = R) (r : ℝ) :
    volume.real (euclidBall x0 r : Set (Fin n → ℝ)) ≤
      2 * volume.real ((euclidBall x0 r : Set (Fin n → ℝ)) \
        (euclidBall c R : Set (Fin n → ℝ))) := by
  set E : Set (Fin n → ℝ) := (euclidBall x0 r : Set (Fin n → ℝ)) with hE
  set Bc : Set (Fin n → ℝ) := (euclidBall c R : Set (Fin n → ℝ)) with hBc
  have hEfin : volume E ≠ ⊤ := by
    refine ((measure_mono fun y hy => ?_).trans_lt
      (measure_closedBall_lt_top (x := x0) (r := r))).ne
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact ((PLaplace.norm_le_len _).trans (le_of_lt hy))
  set σ : (Fin n → ℝ) → (Fin n → ℝ) := fun y => (2 : ℝ) • x0 + (-1 : ℝ) • y with hσ
  have hpre : σ ⁻¹' (E ∩ Bc) ⊆ E \ Bc := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := hy
    have hσy : σ y - x0 = -(y - x0) := by
      rw [hσ]
      funext j
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
      ring
    refine ⟨?_, fun hyB => ?_⟩
    · change len (y - x0) < r
      have : len (σ y - x0) < r := hy1
      rwa [hσy, PLaplace.len_neg] at this
    · have h1 : len (σ y - c) < R := hy2
      have h2 : len (y - c) < R := hyB
      have e : x0 - c = (1 / 2 : ℝ) • ((σ y - c) + (y - c)) := by
        rw [hσ]
        funext j
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have h3 : len (x0 - c) ≤ 1 / 2 * (len (σ y - c) + len (y - c)) := by
        rw [e, PLaplace.len_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact mul_le_mul_of_nonneg_left (PLaplace.len_add_le _ _) (by norm_num)
      linarith
  have hσm : volume (σ ⁻¹' (E ∩ Bc)) = volume (E ∩ Bc) := by
    have e : σ ⁻¹' (E ∩ Bc) =
        (fun y => (-1 : ℝ) • y) ⁻¹' ((fun h => (2 : ℝ) • x0 + h) ⁻¹' (E ∩ Bc)) := rfl
    rw [e, Measure.addHaar_preimage_smul volume (by norm_num : (-1 : ℝ) ≠ 0),
      measure_preimage_add]
    simp
  have h1 : volume (E ∩ Bc) ≤ volume (E \ Bc) :=
    hσm ▸ measure_mono hpre
  have h2 : volume E ≤ volume (E ∩ Bc) + volume (E \ Bc) :=
    measure_le_inter_add_sdiff _ _ _
  have h3 : volume E ≤ 2 * volume (E \ Bc) := by
    calc volume E ≤ volume (E \ Bc) + volume (E \ Bc) :=
          h2.trans (add_le_add h1 le_rfl)
      _ = 2 * volume (E \ Bc) := by rw [two_mul]
  have hfin2 : volume (E \ Bc) ≠ ⊤ :=
    measure_ne_top_of_subset Set.sdiff_subset hEfin
  rw [measureReal_def, measureReal_def]
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin2) h3
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this

theorem OA4_euclidBall_subset_closedBall {n : ℕ} (c : Fin n → ℝ) (R : ℝ) :
    (euclidBall c R : Set (Fin n → ℝ)) ⊆ Metric.closedBall c R := fun y hy => by
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (PLaplace.norm_le_len _).trans (le_of_lt hy)

/-- **Decay of the obstacle solution at a boundary point of a Euclidean ball** (adapted from the
cube version of the upper truncation theorem, with `OA4_half_outside` for the Euclidean ball). -/
theorem OA4_boundary_decay {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    [Fact (1 ≤ p)] (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hb : StructureOn Q p ν Λ b)
    {c : Fin n → ℝ} {R : ℝ} (hcQ : {y | len (y - c) ≤ R} ⊆ (Q : Set (Fin n → ℝ)))
    {B : TopologicalSpace.Opens (Fin n → ℝ)}
    (hBc : (B : Set (Fin n → ℝ)) = (euclidBall c R : Set (Fin n → ℝ)))
    {ψ : (Fin n → ℝ) → ℝ} {K : NNReal} (hψ : LipschitzWith K ψ)
    {w : zeroTraceSubspace B p}
    (hw0 : 0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(w : SobolevSpace B p).value)
    (hvi : ∀ z : zeroTraceSubspace B p,
      0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(z : SobolevSpace B p).value →
      0 ≤ ∫ x in (B : Set (Fin n → ℝ)), dot (b x ((fun i => lineDeriv ℝ ψ x (Pi.single i 1)) +
          (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
        ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x) -
          (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
    {x0 : Fin n → ℝ} (hx0 : len (x0 - c) = R) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᵐ y ∂(volume.restrict (euclidBall x0 ρ : Set (Fin n → ℝ))),
      y ∈ (B : Set (Fin n → ℝ)) → ψ y + (w : SobolevSpace B p).value y ≤ ψ x0 + ε := by
  have hBQ : (B : Set (Fin n → ℝ)) ⊆ Q := by
    rw [hBc]
    exact fun y hy => hcQ (show len (y - c) ≤ R from le_of_lt hy)
  have : IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ))) := by
    rw [hBc]
    exact isFiniteMeasure_restrict.2 ((measure_mono (OA4_euclidBall_subset_closedBall c R)).trans_lt
      measure_closedBall_lt_top).ne
  have hp2 : 2 ≤ p := hp.1.le
  set κ : ℝ := Λ / ν with hκdef
  have hκ : 1 ≤ κ := (one_le_div hνΛ.1).2 hνΛ.2
  have hS : StructureOn Q p ν (κ * ν) b := by
    rw [hκdef, div_mul_cancel₀ _ hνΛ.1.ne']
    exact hb
  obtain ⟨cc, hcc0, hcc1, hcc⟩ := PLaplace.wh_fraction n p κ hp hκ
  obtain ⟨C5, hC5, hU5⟩ := essSup_posPart_le_mean n p κ hp hκ
  have hx0Q : x0 ∈ (Q : Set (Fin n → ℝ)) := hcQ (show len (x0 - c) ≤ R from le_of_eq hx0)
  obtain ⟨δ, hδ, hδQ⟩ := Metric.isOpen_iff.1 Q.isOpen x0 hx0Q
  set r0 : ℝ := min (δ / 8) (ε / (16 * ((K : ℝ) + 1))) with hr0
  have hr0pos : 0 < r0 := lt_min (by positivity) (by positivity)
  set k : ℝ := ψ x0 + ε / 2 with hk
  have hlenQ : ∀ s : ℝ, s ≤ 4 * r0 → {y | len (y - x0) ≤ s} ⊆ (Q : Set (Fin n → ℝ)) := by
    intro s hs y hy
    refine hδQ ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 := (PLaplace.norm_le_len (y - x0)).trans hy
    have h2 : r0 ≤ δ / 8 := min_le_left _ _
    linarith
  set D : TopologicalSpace.Opens (Fin n → ℝ) := euclidBall x0 (4 * r0) with hDdef
  have hDQ : (D : Set (Fin n → ℝ)) ⊆ Q := fun y hy =>
    hlenQ (4 * r0) le_rfl (show len (y - x0) ≤ 4 * r0 from le_of_lt hy)
  have hψk : ∀ y ∈ (D : Set (Fin n → ℝ)), ψ y < k := by
    intro y hy
    have h1 : |ψ y - ψ x0| ≤ K * dist y x0 := by
      rw [← Real.dist_eq]
      exact hψ.dist_le_mul y x0
    have h2 : dist y x0 < 4 * r0 := by
      rw [dist_eq_norm]
      exact (PLaplace.norm_le_len _).trans_lt hy
    have h3 : r0 ≤ ε / (16 * ((K : ℝ) + 1)) := min_le_right _ _
    have h4 : (K : ℝ) * dist y x0 ≤ ((K : ℝ) + 1) * (4 * r0) :=
      mul_le_mul (by linarith) h2.le dist_nonneg (by positivity)
    have h5 : ((K : ℝ) + 1) * (4 * r0) ≤ ε / 4 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 16 * ((K : ℝ) + 1))
      rw [mul_div_cancel₀ _ (by positivity)] at this
      nlinarith
    have := (abs_lt.1 (lt_of_le_of_lt h1 (by linarith : (K : ℝ) * dist y x0 < ε / 2))).2
    rw [hk]
    linarith
  have hsub := PLaplace.isSubsolution_cut (Q := Q) (B := B) (D := D) hp2 hνΛ.1 (by linarith [hνΛ.1])
    hb hBQ hDQ hψ hw0 hvi hψk
  set v : (Fin n → ℝ) → ℝ := (B : Set (Fin n → ℝ)).indicator
    fun x => max ((w : SobolevSpace B p).value x - max (k - ψ x) 0) 0 with hvdef
  have hSD : StructureOn D p ν (κ * ν) b := PLaplace.structureOn_mono hS hDQ
  obtain ⟨hI5, hE5⟩ := hU5 D b ν hνΛ.1 hSD v _ hsub x0 r0 hr0pos (fun y hy =>
    show len (y - x0) < 4 * r0 from lt_of_le_of_lt hy (by linarith))
  set M0 : ℝ := C5 * ⨍ y in (euclidBall x0 (2 * r0) : Set (Fin n → ℝ)), max (v y) 0 with hM0
  have hM00 : 0 ≤ M0 := by
    rw [hM0, setAverage_eq, smul_eq_mul]
    exact mul_nonneg (by linarith) (mul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg fun y => le_max_right _ _))
  have hbd0 : ∀ᵐ y ∂(volume.restrict (euclidBall x0 r0 : Set (Fin n → ℝ))), v y ≤ M0 := by
    have hae := ae_le_essSup (μ := volume.restrict (euclidBall x0 r0 : Set (Fin n → ℝ)))
      (f := fun y => ((max (v y) 0 : ℝ) : EReal))
    filter_upwards [hae] with y hy
    exact (le_max_left _ _).trans (EReal.coe_le_coe_iff.1 (hy.trans hE5))
  have hiter : ∀ j : ℕ, ∀ᵐ y ∂(volume.restrict (euclidBall x0 (r0 / 2 ^ j) :
      Set (Fin n → ℝ))), v y ≤ (1 - cc) ^ j * M0 := by
    intro j
    induction j with
    | zero => simpa using hbd0
    | succ j ih =>
      have hρ : 0 < r0 / 2 ^ (j + 1) := by positivity
      have e : 2 * (r0 / 2 ^ (j + 1)) = r0 / 2 ^ j := by
        rw [pow_succ]
        field_simp
      have hle : r0 / 2 ^ j ≤ r0 := div_le_self hr0pos.le (one_le_pow₀ (by norm_num))
      have hQ' : euclidBall x0 (2 * (r0 / 2 ^ (j + 1))) ≤ D := fun y hy => by
        change len (y - x0) < 4 * r0
        have : len (y - x0) < 2 * (r0 / 2 ^ (j + 1)) := hy
        linarith
      have hM : ∀ᵐ y ∂(volume.restrict (euclidBall x0 (2 * (r0 / 2 ^ (j + 1))) :
          Set (Fin n → ℝ))), v y ≤ (1 - cc) ^ j * M0 := by
        rw [e]
        exact ih
      have hfrac : volume.real (euclidBall x0 (r0 / 2 ^ (j + 1)) : Set (Fin n → ℝ)) ≤
          2 * volume.real ({y | v y ≤ 0} ∩
            (euclidBall x0 (r0 / 2 ^ (j + 1)) : Set (Fin n → ℝ))) := by
        refine (OA4_half_outside hx0 _).trans (mul_le_mul_of_nonneg_left
          (measureReal_mono (fun y hy => ⟨?_, hy.1⟩) ?_) (by norm_num))
        · change v y ≤ 0
          have hyB : y ∉ (B : Set (Fin n → ℝ)) := by
            rw [hBc]
            exact hy.2
          rw [hvdef, Set.indicator_of_notMem hyB]
        · refine measure_ne_top_of_subset Set.inter_subset_right ?_
          refine ((measure_mono fun z hz => ?_).trans_lt
            (measure_closedBall_lt_top (x := x0) (r := r0 / 2 ^ (j + 1)))).ne
          rw [Metric.mem_closedBall, dist_eq_norm]
          exact (PLaplace.norm_le_len _).trans (le_of_lt hz)
      have h := PLaplace.sub_decay hcc hνΛ.1 hSD hsub hρ hQ'
        (mul_nonneg (pow_nonneg (by linarith) j) hM00) hM hfrac
      filter_upwards [h] with y hy
      rw [pow_succ]
      linarith
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (1 - cc) ^ j * M0 < ε / 2 := by
    have ht : Tendsto (fun j : ℕ => (1 - cc) ^ j * M0) atTop (𝓝 (0 * M0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).mul_const M0
    rw [zero_mul] at ht
    exact (ht.eventually (gt_mem_nhds (by linarith))).exists
  refine ⟨r0 / 2 ^ j, by positivity, ?_⟩
  filter_upwards [hiter j, ae_restrict_mem (euclidBall x0 (r0 / 2 ^ j)).isOpen.measurableSet]
    with y hy hyE hyB
  have hyD : y ∈ (D : Set (Fin n → ℝ)) := by
    change len (y - x0) < 4 * r0
    have h1 : len (y - x0) < r0 / 2 ^ j := hyE
    have h2 : r0 / 2 ^ j ≤ r0 := div_le_self hr0pos.le (one_le_pow₀ (by norm_num))
    linarith
  have hvy : v y = max ((w : SobolevSpace B p).value y - (k - ψ y)) 0 := by
    have hm : max (k - ψ y) 0 = k - ψ y := max_eq_left (by linarith [hψk y hyD])
    rw [hvdef, Set.indicator_of_mem hyB, hm]
  have := le_max_left ((w : SobolevSpace B p).value y - (k - ψ y)) 0
  rw [← hvy] at this
  rw [hk] at this
  linarith

/-! ### The continuous representative -/

/-- **A continuous representative from local bounds on a Euclidean ball** (adapted from the cube
version of the upper truncation theorem). -/
theorem OA4_continuous_rep {n : ℕ} {c : Fin n → ℝ} {R : ℝ} {h ψ : (Fin n → ℝ) → ℝ}
    {K : NNReal} (hψ : LipschitzWith K ψ)
    (hint : ∀ y ∈ (euclidBall c R : Set (Fin n → ℝ)), ∀ ε > 0, ∃ ρ L : ℝ, 0 < ρ ∧
      ∀ᵐ z ∂(volume.restrict (euclidBall y ρ : Set (Fin n → ℝ))), L ≤ h z ∧ h z ≤ L + ε)
    (hbdry : ∀ y, len (y - c) = R → ∀ ε > 0, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ᵐ z ∂(volume.restrict (euclidBall y ρ : Set (Fin n → ℝ))),
        z ∈ (euclidBall c R : Set (Fin n → ℝ)) → h z ≤ ψ y + ε)
    (hge : ∀ᵐ z ∂(volume.restrict (euclidBall c R : Set (Fin n → ℝ))), ψ z ≤ h z) :
    ∃ h' : (Fin n → ℝ) → ℝ, h' =ᵐ[volume.restrict (euclidBall c R : Set (Fin n → ℝ))] h ∧
      ContinuousOn h' {y | len (y - c) ≤ R} ∧
      (∀ y ∈ {y : Fin n → ℝ | len (y - c) ≤ R}, ψ y ≤ h' y) ∧
      ∀ y, len (y - c) = R → h' y ≤ ψ y := by
  classical
  set U : Set (Fin n → ℝ) := (euclidBall c R : Set (Fin n → ℝ)) with hUdef
  have hU : IsOpen U := (euclidBall c R).isOpen
  have hS : ∀ z ∈ U,
      BddAbove {L : ℝ | ∃ s > 0, ∀ᵐ x ∂(volume.restrict (euclidBall z s :
        Set (Fin n → ℝ))), L ≤ h x} ∧
      {L : ℝ | ∃ s > 0, ∀ᵐ x ∂(volume.restrict (euclidBall z s :
        Set (Fin n → ℝ))), L ≤ h x}.Nonempty := by
    intro z hz
    obtain ⟨ρ, L, hρ, hy⟩ := hint z hz 1 one_pos
    obtain ⟨hbdd, -, -⟩ := PLaplace.rep_bounds hρ hy (PLaplace.mem_euclidBall_self z (by
        positivity))
    exact ⟨hbdd, L, ρ, hρ, hy.mono fun x hx => hx.1⟩
  set h' : (Fin n → ℝ) → ℝ := fun z => if z ∈ U then PLaplace.essLow h z else ψ z with hh'
  have hsph : ∀ y, len (y - c) = R → y ∉ U := fun y hy hyb => by
    have : len (y - c) < R := hyb
    linarith
  have hge' : ∀ z ∈ U, ψ z ≤ PLaplace.essLow h z := fun z hz =>
    PLaplace.rep_ge hψ hU hge hz (hS z hz).1
  refine ⟨h', ?_, ?_, ?_, ?_⟩
  · rw [EventuallyEq, ae_restrict_iff' hU.measurableSet]
    filter_upwards [(ae_restrict_iff' hU.measurableSet).1 (PLaplace.rep_ae hU hint)] with z hz hzU
    rw [show h' z = PLaplace.essLow h z from ite_eq_left hzU]
    exact hz hzU
  · intro y hy
    rcases (le_iff_lt_or_eq.1 (show len (y - c) ≤ R from hy)) with hyb | hys
    · have hyB : y ∈ U := hyb
      have hcont : ContinuousAt (PLaplace.essLow h) y := by
        rw [Metric.continuousAt_iff']
        intro ε hε
        obtain ⟨ρ, L, hρ, hL⟩ := hint y hyB (ε / 2) (by positivity)
        filter_upwards [(euclidBall y (ρ / 2)).isOpen.mem_nhds
          (PLaplace.mem_euclidBall_self y (by positivity))] with z hz
        obtain ⟨-, h1, h2⟩ := PLaplace.rep_bounds hρ hL hz
        obtain ⟨-, h3, h4⟩ := PLaplace.rep_bounds hρ hL (PLaplace.mem_euclidBall_self y (by
            positivity))
        rw [Real.dist_eq, abs_lt]
        constructor <;> simp only [PLaplace.essLow] <;> linarith
      refine (hcont.congr ?_).continuousWithinAt
      filter_upwards [hU.mem_nhds hyB] with z hz
      exact (ite_eq_left hz).symm
    · have hy' : h' y = ψ y := ite_eq_right (hsph y hys)
      rw [ContinuousWithinAt, hy', Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨ρ, hρ, hbd⟩ := hbdry y hys (ε / 2) (by positivity)
      set t : ℝ := min (ρ / 2) (ε / (2 * ((K : ℝ) + 1))) with ht
      have htpos : 0 < t := lt_min (by positivity) (by positivity)
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      filter_upwards [(euclidBall y t).isOpen.mem_nhds (PLaplace.mem_euclidBall_self y htpos)]
        with z hz
      have hψz : |ψ z - ψ y| < ε / 2 := by
        have h1 : |ψ z - ψ y| ≤ K * dist z y := by
          rw [← Real.dist_eq]
          exact hψ.dist_le_mul z y
        have h2 : dist z y < t := by
          rw [dist_eq_norm]
          exact (PLaplace.norm_le_len _).trans_lt hz
        have h3 : t ≤ ε / (2 * ((K : ℝ) + 1)) := min_le_right _ _
        have h4 : (K : ℝ) * dist z y < ε / 2 := by
          have h5 : ((K : ℝ) + 1) * t ≤ ε / 2 := by
            have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (K : ℝ) + 1)
            rw [show ((K : ℝ) + 1) * (ε / (2 * ((K : ℝ) + 1))) = ε / 2 by
              field_simp] at this
            exact this
          nlinarith [dist_nonneg (x := z) (y := y)]
        linarith
      rw [Real.dist_eq]
      by_cases hzB : z ∈ U
      · have hz2 : z ∈ (euclidBall y (ρ / 2) : Set (Fin n → ℝ)) :=
          show len (z - y) < ρ / 2 from lt_of_lt_of_le hz (min_le_left _ _)
        have hup := PLaplace.rep_le_bdry hU hbd hzB hz2 (hS z hzB).2
        have hlo := hge' z hzB
        rw [show h' z = PLaplace.essLow h z from ite_eq_left hzB, abs_lt]
        constructor <;> linarith [(abs_lt.1 hψz).1]
      · rw [show h' z = ψ z from ite_eq_right hzB]
        linarith
  · intro y hy
    by_cases hyB : y ∈ U
    · rw [show h' y = PLaplace.essLow h y from ite_eq_left hyB]
      exact hge' y hyB
    · rw [show h' y = ψ y from ite_eq_right hyB]
  · intro y hy
    rw [show h' y = ψ y from ite_eq_right (hsph y hy)]

/-! ### Comparison with a superharmonic function, solutions off the contact set -/

/-- **One obstacle solution, from the variational inequality** (adapted from the upper truncation
theorem to a general open
`B`): a supersolution, and a solution on every open set where it lies strictly above the
obstacle. -/
theorem OA4_solvable_of_VI_sol {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {B : TopologicalSpace.Opens (Fin n → ℝ)}
    {ψ : (Fin n → ℝ) → ℝ} {K : NNReal} (hK : LipschitzWith K ψ) {h : (Fin n → ℝ) → ℝ}
    {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hjet : MemSobolevLoc B p hp h H)
    (hcont : ContinuousOn h (B : Set (Fin n → ℝ)))
    (hge : ∀ y ∈ (B : Set (Fin n → ℝ)), ψ y ≤ h y)
    (hvi : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (B : Set (Fin n → ℝ)) → (∀ y ∈ (B : Set (Fin n → ℝ)), ψ y ≤ h y + φ y) →
      Integrable (fun y => dot (b y (H y)) (fun i => fderiv ℝ φ y (Pi.single i 1)))
          (volume.restrict (B : Set (Fin n → ℝ))) ∧
        0 ≤ ∫ y in (B : Set (Fin n → ℝ)),
          dot (b y (H y)) (fun i => fderiv ℝ φ y (Pi.single i 1))) :
    IsSupersolution B p b h H ∧
      ∀ U : TopologicalSpace.Opens (Fin n → ℝ), (U : Set (Fin n → ℝ)) ⊆ B →
        (∀ y ∈ (U : Set (Fin n → ℝ)), ψ y < h y) →
        ∃ H' : (Fin n → ℝ) → (Fin n → ℝ), IsSubsolution U p b h H' ∧
          IsSupersolution U p b h H' := by
  have hBm : MeasurableSet (B : Set (Fin n → ℝ)) := B.isOpen.measurableSet
  have hsupB : IsSupersolution B p b h H := ⟨hp, hjet, fun φ hφ hφc hφs hφ0 =>
    hvi φ hφ hφc hφs fun y hy => (hge y hy).trans (le_add_of_nonneg_right (hφ0 y))⟩
  refine ⟨hsupB, fun U hU hpos => ⟨H, ?_, ?_⟩⟩
  · obtain ⟨_, hjetU, -⟩ := PLaplace.isSupersolution_mono hsupB hU
    refine ⟨hp, hjetU, fun φ hφ hφc hφs hφ0 => ?_⟩
    have hφB : tsupport φ ⊆ (B : Set (Fin n → ℝ)) := hφs.trans hU
    have z : ∀ y ∈ (B : Set (Fin n → ℝ)) \ (U : Set (Fin n → ℝ)),
        dot (b y (H y)) (fun i => fderiv ℝ φ y (Pi.single i 1)) = 0 := fun y hy => by
      have h0 : (fun i => fderiv ℝ φ y (Pi.single i 1)) = 0 := by
        funext i
        rw [PLaplace.fderiv_eq_zero_of_notMem hφs hy.2]
        simp
      rw [h0, PLaplace.dot_zero]
    obtain ⟨i1, -⟩ := hvi φ hφ hφc hφB fun y hy =>
      (hge y hy).trans (le_add_of_nonneg_right (hφ0 y))
    refine ⟨IntegrableOn.mono_set i1 hU, ?_⟩
    rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hBm hU z]
    obtain ⟨δ, hδ, hgap⟩ : ∃ δ > 0, ∀ y ∈ tsupport φ, δ ≤ h y - ψ y := by
      rcases (tsupport φ).eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, fun y hy => by rw [he] at hy; exact hy.elim⟩
      · have hc : ContinuousOn (fun y => h y - ψ y) (tsupport φ) :=
          (hcont.mono hφB).sub hK.continuous.continuousOn
        obtain ⟨y0, hy0, hmin⟩ := hφc.isCompact.exists_isMinOn hne hc
        exact ⟨h y0 - ψ y0, sub_pos.2 (hpos y0 (hφs hy0)), fun y hy => isMinOn_iff.1 hmin y hy⟩
    obtain ⟨Mφ, hMφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
    set t : ℝ := δ / (|Mφ| + 1) with ht
    have htpos : 0 < t := div_pos hδ (by positivity)
    have hφt : ContDiff ℝ ∞ (fun y => -t * φ y) := contDiff_const.mul hφ
    have hd : ∀ y, (fun i => fderiv ℝ (fun y => -t * φ y) y (Pi.single i 1)) =
        (-t) • (fun i => fderiv ℝ φ y (Pi.single i 1)) := fun y => by
      funext i
      rw [fderiv_const_mul (hφ.differentiable (by simp) y)]
      simp
    have hadm : ∀ y ∈ (B : Set (Fin n → ℝ)), ψ y ≤ h y + -t * φ y := fun y hy => by
      by_cases hys : y ∈ tsupport φ
      · have h1 := hgap y hys
        have h2 : t * φ y ≤ δ := by
          have hφy : φ y ≤ |Mφ| := (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hMφ y).trans
            (le_abs_self _))
          calc t * φ y ≤ t * |Mφ| := mul_le_mul_of_nonneg_left hφy htpos.le
            _ ≤ t * (|Mφ| + 1) := mul_le_mul_of_nonneg_left (by linarith) htpos.le
            _ = δ := by rw [ht]; field_simp
        linarith
      · rw [image_eq_zero_of_notMem_tsupport hys, mul_zero, add_zero]
        exact hge y hy
    obtain ⟨-, i2⟩ := hvi _ hφt hφc.mul_left ((tsupport_mul_subset_right).trans hφB) hadm
    simp only [hd, PLaplace.dot_smul] at i2
    rw [integral_const_mul] at i2
    nlinarith
  · exact PLaplace.isSupersolution_mono hsupB hU

/-! ### Continuous supersolutions are superharmonic; the target form of the inequality -/

/-- **Comparison of a continuous subsolution with a continuous supersolution.** On an open `V`
with compact closure, for a structural strictly monotone field, a weak subsolution `g` and a weak
supersolution `v`, both continuous on `closure V`, with `g ≤ v` on `∂V`, satisfy `g ≤ v` in `V`:
the comparison core `PLaplace.le_of_comparison_eps` on the compact set `{g ≥ v + ε}`, and `ε → 0`.
-/
theorem OA4_le_of_sub_super {n : ℕ} (hn : 0 < n) {V : TopologicalSpace.Opens (Fin n → ℝ)}
    (hVc : IsCompact (closure (V : Set (Fin n → ℝ)))) {p ν Λ : ℝ} (hΛ : 0 ≤ Λ)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hb : StructureOn V p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (V : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {g v : (Fin n → ℝ) → ℝ} {G H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : ContinuousOn g (closure (V : Set (Fin n → ℝ))))
    (hv : ContinuousOn v (closure (V : Set (Fin n → ℝ))))
    (hsub : IsSubsolution V p b g G) (hsup : IsSupersolution V p b v H)
    (hbd : ∀ y ∈ frontier (V : Set (Fin n → ℝ)), g y ≤ v y) :
    ∀ y ∈ (V : Set (Fin n → ℝ)), g y ≤ v y := by
  have hε : ∀ ε : ℝ, 0 < ε → ∀ y ∈ (V : Set (Fin n → ℝ)), g y ≤ v y + ε := by
    intro ε hε
    set K : Set (Fin n → ℝ) := closure (V : Set (Fin n → ℝ)) ∩ (fun y => g y - v y) ⁻¹' Set.Ici ε
      with hKdef
    have hKc : IsClosed K := (hg.sub hv).preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
    have hK : IsCompact K := hVc.of_isClosed_subset hKc Set.inter_subset_left
    have hKV : K ⊆ (V : Set (Fin n → ℝ)) := by
      rintro y ⟨hy1, hy2⟩
      by_contra hyV
      have hyf : y ∈ frontier (V : Set (Fin n → ℝ)) := by
        rw [frontier, V.isOpen.interior_eq]
        exact ⟨hy1, hyV⟩
      have h1 := hbd y hyf
      have h2 : ε ≤ g y - v y := hy2
      linarith
    have hoff : ∀ᵐ y ∂(volume.restrict (V : Set (Fin n → ℝ))), y ∉ K → g y - ε ≤ v y := by
      filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with y hyV hyK
      by_contra hlt
      push Not at hlt
      exact hyK ⟨subset_closure hyV, show ε ≤ g y - v y by linarith⟩
    have hae := PLaplace.le_of_comparison_eps hn hΛ hb hm hsub hsup hK hKV hoff
    exact PLaplace.le_of_ae_le V.isOpen (hg.mono subset_closure)
      ((hv.mono subset_closure).add continuousOn_const) hae
  intro y hy
  exact le_of_forall_pos_le_add fun ε hε' => hε ε hε' y hy

/-- **The variational inequality in the target form.** From the obstacle solution `ψ + w` of
`PLaplace.exists_obstacle_VI` (`w ∈ W^{1,p}_0(B)`, `w ≥ 0`, tested against `z ≥ 0` in `W^{1,p}_0`)
and
a function `h = ψ + w` a.e. with `ψ ≤ h` on `B`: the Sobolev classes `wa` of `ψ` and
`wv = wa + w`, with `wv - wa ∈ W^{1,p}_0(B)`, and the inequality against every `w'` with
`w' - wa ∈ W^{1,p}_0(B)` and `w' ≥ ψ` (the competitor `z = w' - wa`). -/
theorem OA4_VI_target {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (hBb : Bornology.IsBounded (B : Set (Fin n → ℝ)))
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {ψ : (Fin n → ℝ) → ℝ} {K : NNReal}
    (hψ : LipschitzWith K ψ) {w : zeroTraceSubspace B p}
    (hvi : ∀ z : zeroTraceSubspace B p,
      0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(z : SobolevSpace B p).value →
      0 ≤ ∫ x in (B : Set (Fin n → ℝ)), dot (b x ((fun i => lineDeriv ℝ ψ x (Pi.single i 1)) +
          (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
        ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x) -
          (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
    {h : (Fin n → ℝ) → ℝ}
    (hh : h =ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
      (fun y => ψ y + (w : SobolevSpace B p).value y))
    (hge : ∀ y ∈ (B : Set (Fin n → ℝ)), ψ y ≤ h y) :
    ∃ wa wv : SobolevSpace B p,
      wa.value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ψ ∧
      wv.value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))] h ∧
      wv - wa ∈ zeroTraceSubspace B p ∧
      (∀ᵐ y ∂(volume.restrict (B : Set (Fin n → ℝ))), ψ y ≤ h y) ∧
      ∀ w' : SobolevSpace B p, w' - wa ∈ zeroTraceSubspace B p →
        (∀ᵐ y ∂(volume.restrict (B : Set (Fin n → ℝ))), ψ y ≤ w'.value y) →
        0 ≤ ∫ y in (B : Set (Fin n → ℝ)),
          dot (b y (WithLp.ofLp (wv.grad y)))
            (WithLp.ofLp (w'.grad y) - WithLp.ofLp (wv.grad y)) := by
  have hBm : MeasurableSet (B : Set (Fin n → ℝ)) := B.isOpen.measurableSet
  have : IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hBb.measure_lt_top.ne
  have hψm : MemLp ψ (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))) := by
    obtain ⟨C, hC⟩ := hBb.isCompact_closure.exists_bound_of_continuousOn
      hψ.continuous.continuousOn
    exact MemLp.of_bound hψ.continuous.aestronglyMeasurable C
      ((ae_restrict_iff' hBm).2 (ae_of_all _ fun y hy => hC y (subset_closure hy)))
  obtain ⟨wa, hwav, hwag, -⟩ := PLaplace.exists_sobolev_of_weakGradient_memLp (W := B) (p := p) hψm
    (PLaplace.memLp_lipschitzGrad hψ _) (PLaplace.hasWeakGradient_of_lipschitz (Ω := B) hψ)
  refine ⟨wa, wa + (w : SobolevSpace B p), hwav, ?_, ?_, ?_, ?_⟩
  · have e : (wa + (w : SobolevSpace B p)).value = wa.value + (w : SobolevSpace B p).value := rfl
    rw [e]
    filter_upwards [Lp.coeFn_add wa.value (w : SobolevSpace B p).value, hwav, hh] with y h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
  · rw [add_sub_cancel_left]
    exact w.2
  · exact (ae_restrict_iff' hBm).2 (ae_of_all _ hge)
  · intro w' hw' hψw'
    set z : zeroTraceSubspace B p := ⟨w' - wa, hw'⟩ with hz
    have ev : (z : SobolevSpace B p).value = w'.value - wa.value := rfl
    have eg : (z : SobolevSpace B p).grad = w'.grad - wa.grad := rfl
    have eg2 : (wa + (w : SobolevSpace B p)).grad = wa.grad + (w : SobolevSpace B p).grad := rfl
    have hz0 : 0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(z : SobolevSpace B p).value := by
      filter_upwards [Lp.coeFn_sub w'.value wa.value, hwav, hψw'] with y h1 h2 h3
      change (0 : ℝ) ≤ (z : SobolevSpace B p).value y
      rw [ev, h1, Pi.sub_apply, h2]
      linarith
    refine (hvi z hz0).trans_eq (integral_congr_ae ?_)
    filter_upwards [Lp.coeFn_sub w'.grad wa.grad,
      Lp.coeFn_add wa.grad (w : SobolevSpace B p).grad, hwag] with y h1 h2 h3
    have hF : (fun i => lineDeriv ℝ ψ y (Pi.single i 1)) = WithLp.ofLp (wa.grad y) := by
      funext i
      exact (h3 i).symm
    have hzg : (z : SobolevSpace B p).grad y = w'.grad y - wa.grad y := by
      rw [eg, h1, Pi.sub_apply]
    have hvg : (wa + (w : SobolevSpace B p)).grad y = wa.grad y + (w : SobolevSpace B p).grad y
        := by
      rw [eg2, h2, Pi.add_apply]
    change dot (b y ((fun i => lineDeriv ℝ ψ y (Pi.single i 1)) +
        WithLp.ofLp ((w : SobolevSpace B p).grad y)))
      (WithLp.ofLp ((z : SobolevSpace B p).grad y) - WithLp.ofLp ((w : SobolevSpace B p).grad y)) =
      dot (b y (WithLp.ofLp ((wa + (w : SobolevSpace B p)).grad y)))
        (WithLp.ofLp (w'.grad y) - WithLp.ofLp ((wa + (w : SobolevSpace B p)).grad y))
    rw [hzg, hvg, hF, WithLp.ofLp_add, WithLp.ofLp_sub]
    congr 1
    abel

/-! ### Steps 2–3: the obstacle solutions -/

/-- **Steps 2–3 (obstacle solutions).** For `2 < p < n`, a structural strictly monotone field on
`Q`, a superharmonic `u` on `Q`, a ball `D = B(a, s)` with closure in `Q`, and increasing globally
Lipschitz obstacles `ψ j ≤ u` on the closed ball, there are solutions `h j` of the obstacle
problems on `D` (the variational inequality with boundary values `ψ j`), continuous on `D`,
superharmonic on `D` and weak supersolutions there, with `ψ j ≤ h j ≤ u` and `h j ≤ h (j + 1)`
at every point of `D`. -/
theorem OA4_exists_obstacleSolutions {n : ℕ} (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p)
    (hpn : p < (n : ℝ)) (ν Λ : ℝ) (hν : 0 < ν) (hΛ : 0 < Λ)
    (Q : TopologicalSpace.Opens (Fin n → ℝ)) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : Positive.StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    (u : (Fin n → ℝ) → EReal) (hu : Positive.IsSuperharmonic Q p b u) (a : Fin n → ℝ) (s : ℝ)
    (hD : {y | len (y - a) ≤ s} ⊆ (Q : Set (Fin n → ℝ)))
    (ψ : ℕ → (Fin n → ℝ) → ℝ) (L : ℕ → NNReal) (hψL : ∀ j, LipschitzWith (L j) (ψ j))
    (hψmono : ∀ j y, ψ j y ≤ ψ (j + 1) y)
    (hψu : ∀ j, ∀ y ∈ {y : Fin n → ℝ | len (y - a) ≤ s}, (ψ j y : EReal) ≤ u y) :
    ∃ h : ℕ → (Fin n → ℝ) → ℝ, ∀ j,
      (∃ wa wv : SobolevSpace (euclidBall a s) p,
          wa.value =ᵐ[volume.restrict (euclidBall a s : Set (Fin n → ℝ))] ψ j ∧
          wv.value =ᵐ[volume.restrict (euclidBall a s : Set (Fin n → ℝ))] h j ∧
          wv - wa ∈ zeroTraceSubspace (euclidBall a s) p ∧
          (∀ᵐ y ∂(volume.restrict (euclidBall a s : Set (Fin n → ℝ))), ψ j y ≤ h j y) ∧
          ∀ w : SobolevSpace (euclidBall a s) p, w - wa ∈ zeroTraceSubspace (euclidBall a s) p →
            (∀ᵐ y ∂(volume.restrict (euclidBall a s : Set (Fin n → ℝ))), ψ j y ≤ w.value y) →
            0 ≤ ∫ y in (euclidBall a s : Set (Fin n → ℝ)),
              dot (b y (WithLp.ofLp (wv.grad y)))
                (WithLp.ofLp (w.grad y) - WithLp.ofLp (wv.grad y))) ∧
        ContinuousOn (h j) (euclidBall a s : Set (Fin n → ℝ)) ∧
        Positive.IsSuperharmonic (euclidBall a s) p b (fun y => (h j y : EReal)) ∧
        (∃ H : (Fin n → ℝ) → (Fin n → ℝ), Positive.IsSupersolution (euclidBall a s) p b (h j) H) ∧
        ∀ y ∈ (euclidBall a s : Set (Fin n → ℝ)),
          ψ j y ≤ h j y ∧ (h j y : EReal) ≤ u y ∧ h j y ≤ h (j + 1) y := by
  have hp1 : 1 < p := by linarith
  have hΛ0 : 0 ≤ Λ := hΛ.le
  have hn : 0 < n := by
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn.ne'
  have hνΛ : 0 < ν ∧ ν ≤ max ν Λ := ⟨hν, le_max_left _ _⟩
  have hb' : StructureOn Q p ν (max ν Λ) b :=
    ⟨hb.1, hb.2.1, hb.2.2.mono fun x hx ξ => ⟨(hx ξ).1, (hx ξ).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (PLaplace.len_nonneg _) _))⟩⟩
  have hBS : (euclidBall a s : Set (Fin n → ℝ)) ⊆ {y | len (y - a) ≤ s} :=
    fun y hy => show len (y - a) ≤ s from le_of_lt hy
  have hBQ : (euclidBall a s : Set (Fin n → ℝ)) ⊆ Q := hBS.trans hD
  have hBb : Bornology.IsBounded (euclidBall a s : Set (Fin n → ℝ)) :=
    Metric.isBounded_closedBall.subset (OA4_euclidBall_subset_closedBall a s)
  have : IsFiniteMeasure (volume.restrict (euclidBall a s : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hBb.measure_lt_top.ne
  have hbB : StructureOn (euclidBall a s) p ν Λ b := PLaplace.structureOn_mono hb hBQ
  have hmB := ae_restrict_of_ae_restrict_of_subset hBQ hm
  have hmono : ∀ᵐ x ∂(volume.restrict (euclidBall a s : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ,
      0 ≤ dot (b x ξ - b x η) (ξ - η) := by
    filter_upwards [hmB] with x hx ξ η
    by_cases h : ξ = η
    · subst h
      simp [dot]
    · exact (hx ξ η h).le
  -- the obstacle solutions `ψ j + w j` (a monotone operator argument)
  choose w hw0 hvi using fun j : ℕ => PLaplace.exists_obstacle_VI hn1 hp.le hBb hν hΛ0 hbB hmono
    (PLaplace.memLp_lipschitzGrad (hψL j) (μ := volume.restrict (euclidBall a s : Set (Fin n → ℝ)))
      (ENNReal.ofReal p))
  -- their representatives, continuous up to the sphere
  choose h hh hcont hge hbdry using fun j : ℕ => OA4_continuous_rep (c := a) (R := s)
    (h := fun y => ψ j y + ((w j : zeroTraceSubspace (euclidBall a s) p) :
      SobolevSpace (euclidBall a s) p).value y) (hψL j)
    (fun y hy ε hε => PLaplace.interior_decay ⟨hp, hpn⟩ hνΛ hb' hBQ (hψL j) (hw0 j) (hvi j) hy hε)
    (fun y hy ε hε => OA4_boundary_decay ⟨hp, hpn⟩ hνΛ hb' hD rfl (hψL j) (hw0 j) (hvi j) hy hε)
    (by
      filter_upwards [hw0 j] with z hz
      simp only [Pi.zero_apply] at hz
      linarith)
  -- supersolutions, and solutions off the contact set
  choose H hjet hvis using fun j : ℕ => PLaplace.obstacleVI_of_sol hp1 hΛ0 hb hBQ hBb (hψL j) (w j)
    (hvi j) (hh j)
  have hsol := fun j : ℕ => OA4_solvable_of_VI_sol (b := b) Fact.out (hψL j) (hjet j)
    ((hcont j).mono hBS) (fun y hy => hge j y (hBS hy)) (hvis j)
  -- the order `h j ≤ h (j + 1)`
  have hord : ∀ j, ∀ y ∈ (euclidBall a s : Set (Fin n → ℝ)), h j y ≤ h (j + 1) y := by
    intro j
    have hae := PLaplace.obstacle_VI_le hn1 hp1 hBb hΛ0 hbB hmB (hψL j) (hψL (j + 1)) (hψmono j)
      (hw0 j) (hw0 (j + 1)) (hvi j) (hvi (j + 1))
    refine PLaplace.le_of_ae_le (euclidBall a s).isOpen ((hcont j).mono hBS)
      ((hcont (j + 1)).mono hBS) ?_
    filter_upwards [hae, hh j, hh (j + 1)] with y h1 h2 h3
    rw [h2, h3]
    exact h1
  -- comparison with `u`
  have hcl : closure (euclidBall a s : Set (Fin n → ℝ)) ⊆ {y | len (y - a) ≤ s} :=
    closure_minimal hBS (isClosed_le (PLaplace.continuous_len.comp (continuous_id.sub
        continuous_const))
      continuous_const)
  have hclc : IsCompact (closure (euclidBall a s : Set (Fin n → ℝ))) :=
    (OA4_isCompact_closedEuclidBall a s).of_isClosed_subset isClosed_closure hcl
  have hfr : ∀ y ∈ frontier (euclidBall a s : Set (Fin n → ℝ)), len (y - a) = s := by
    intro y hy
    rw [frontier, (euclidBall a s).isOpen.interior_eq] at hy
    exact le_antisymm (hcl hy.1) (not_lt.1 (show ¬ len (y - a) < s from hy.2))
  have hle : ∀ j, ∀ y ∈ (euclidBall a s : Set (Fin n → ℝ)), (h j y : EReal) ≤ u y := fun j =>
    PLaplace.le_of_contact hu hclc (hcl.trans hD) ((hcont j).mono hcl)
      ((hψL j).continuous.continuousOn) (fun z hz => hψu j z (hcl hz))
      (fun z hz => hbdry j z (hfr z hz)) (fun U hU hpos => (hsol j).2 U hU hpos)
  -- each `h j` is superharmonic on the ball
  have hsh : ∀ j, IsSuperharmonic (euclidBall a s) p b (fun y => (h j y : EReal)) := by
    intro j
    refine ⟨⟨ν, Λ, hν, hΛ, hbB, hmB⟩, hp1, fun x _ => EReal.coe_ne_bot _,
      (continuous_coe_real_ereal.comp_continuousOn ((hcont j).mono hBS)).lowerSemicontinuousOn,
      fun x hx => ⟨x, mem_connectedComponentIn hx, EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, ?_⟩
    intro V hVc hVB g hg hsolV hgV y hy
    obtain ⟨G, hsub, -⟩ := hsolV
    have hVB' : (V : Set (Fin n → ℝ)) ⊆ euclidBall a s := subset_closure.trans hVB
    refine EReal.coe_le_coe_iff.2 (OA4_le_of_sub_super hn hVc hΛ0 (PLaplace.structureOn_mono hbB
        hVB')
      (ae_restrict_of_ae_restrict_of_subset hVB' hmB) hg ((hcont j).mono (hVB.trans hBS)) hsub
      (PLaplace.isSupersolution_mono (hsol j).1 hVB') (fun z hz => EReal.coe_le_coe_iff.1 (hgV z
          hz))
      y hy)
  refine ⟨h, fun j => ⟨OA4_VI_target hBb (hψL j) (hvi j) (hh j) (fun y hy => hge j y (hBS hy)),
    (hcont j).mono hBS, hsh j, ⟨H j, (hsol j).1⟩,
    fun y hy => ⟨hge j y (hBS hy), hle j y hy, hord j y hy⟩⟩⟩

end OA4_helpers

/-- For `2 < p < n`, a structural strictly monotone field on the open `Q`, a superharmonic `u` on
`Q` with Riesz measure `μ`, and a ball `D = B(a, s)`, `s > 0`, with closure in `Q`, there are
obstacles `ψ j`, Lipschitz on the closed ball and increasing to `u` there, and solutions `h j` of
the obstacle problems on `D`, continuous, superharmonic, weak supersolutions with Riesz measures
`m j`, increasing to `u` at every point of `D`, with `m j → μ ↾ D` vaguely on `D`; the `h j` are
nonnegative on `D` when `u ≥ 0` on the closed ball. -/
theorem exists_monotone_obstacleApprox {n : ℕ} (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p)
    (hpn : p < (n : ℝ)) (ν Λ : ℝ) (hν : 0 < ν) (hΛ : 0 < Λ)
    (Q : TopologicalSpace.Opens (Fin n → ℝ)) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : Positive.StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    (u : (Fin n → ℝ) → EReal) (μ : Measure Q) (hu : Positive.IsSuperharmonic Q p b u)
    (hμ : Positive.IsRieszMeasure Q b u μ) (a : Fin n → ℝ) (s : ℝ) (hs : 0 < s)
    (hD : {y | len (y - a) ≤ s} ⊆ (Q : Set (Fin n → ℝ))) :
    ∃ (ψ h : ℕ → (Fin n → ℝ) → ℝ) (m : ℕ → Measure (euclidBall a s)),
      (∀ y ∈ {y : Fin n → ℝ | len (y - a) ≤ s}, Monotone (fun j => ψ j y) ∧
        Tendsto (fun j => (ψ j y : EReal)) atTop (𝓝 (u y))) ∧
      (∀ j, ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ {y : Fin n → ℝ | len (y - a) ≤ s},
        ∀ y ∈ {y : Fin n → ℝ | len (y - a) ≤ s}, |ψ j x - ψ j y| ≤ L * len (x - y)) ∧
      (∀ j,
        (∃ wa wv : SobolevSpace (euclidBall a s) p,
          wa.value =ᵐ[volume.restrict (euclidBall a s : Set (Fin n → ℝ))] ψ j ∧
          wv.value =ᵐ[volume.restrict (euclidBall a s : Set (Fin n → ℝ))] h j ∧
          wv - wa ∈ zeroTraceSubspace (euclidBall a s) p ∧
          (∀ᵐ y ∂(volume.restrict (euclidBall a s : Set (Fin n → ℝ))), ψ j y ≤ h j y) ∧
          ∀ w : SobolevSpace (euclidBall a s) p, w - wa ∈ zeroTraceSubspace (euclidBall a s) p →
            (∀ᵐ y ∂(volume.restrict (euclidBall a s : Set (Fin n → ℝ))), ψ j y ≤ w.value y) →
            0 ≤ ∫ y in (euclidBall a s : Set (Fin n → ℝ)),
              dot (b y (WithLp.ofLp (wv.grad y)))
                (WithLp.ofLp (w.grad y) - WithLp.ofLp (wv.grad y))) ∧
        ContinuousOn (h j) (euclidBall a s : Set (Fin n → ℝ)) ∧
        Positive.IsSuperharmonic (euclidBall a s) p b (fun y => (h j y : EReal)) ∧
        (∃ H : (Fin n → ℝ) → (Fin n → ℝ), Positive.IsSupersolution (euclidBall a s) p b (h j) H) ∧
        Positive.IsRieszMeasure (euclidBall a s) b (fun y => (h j y : EReal)) (m j)) ∧
      (∀ y ∈ (euclidBall a s : Set (Fin n → ℝ)), Monotone (fun j => h j y) ∧
        Tendsto (fun j => (h j y : EReal)) atTop (𝓝 (u y))) ∧
      (∀ f : C_c(euclidBall a s, ℝ), Tendsto (fun j => ∫ y, f y ∂(m j)) atTop
        (𝓝 (∫ y, f y ∂(Measure.comap Subtype.val (μ.map Subtype.val))))) ∧
      ((∀ y ∈ {y : Fin n → ℝ | len (y - a) ≤ s}, 0 ≤ u y) →
        ∀ j, ∀ y ∈ (euclidBall a s : Set (Fin n → ℝ)), 0 ≤ h j y) := by
  -- step 1: the obstacles
  have haS : a ∈ {y : Fin n → ℝ | len (y - a) ≤ s} := by
    change len (a - a) ≤ s
    rw [sub_self]
    simp only [len, dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero, Real.sqrt_zero]
    exact hs.le
  obtain ⟨ψ, hψL, hψmono, hψu, hψlim, hψnn⟩ := OA4_obstacles (OA4_isCompact_closedEuclidBall a s)
    ⟨a, haS⟩ (fun y hy => hu.2.2.1 y (hD hy)) (hu.2.2.2.1.mono hD)
  -- steps 2–3: the obstacle solutions
  obtain ⟨h, hh⟩ := OA4_exists_obstacleSolutions p hp hpn ν Λ hν hΛ Q b hb hm u hu a s hD ψ
    (fun j => (j : NNReal)) hψL hψmono hψu
  have hBS : (euclidBall a s : Set (Fin n → ℝ)) ⊆ {y : Fin n → ℝ | len (y - a) ≤ s} :=
    fun y hy => show len (y - a) ≤ s from le_of_lt hy
  have hBQ : (euclidBall a s : Set (Fin n → ℝ)) ⊆ Q := hBS.trans hD
  have haB : a ∈ (euclidBall a s : Set (Fin n → ℝ)) := by
    change len (a - a) < s
    rw [sub_self]
    simp only [len, dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero, Real.sqrt_zero]
    exact hs
  -- the Riesz measures of the obstacle solutions
  have hbB : Positive.StructureOn (euclidBall a s) p ν Λ b := PLaplace.structureOn_mono hb hBQ
  have hbB' : Positive.StructureOn (euclidBall a s) p ν (max ν Λ) b :=
    ⟨hbB.1, hbB.2.1, hbB.2.2.mono fun x hx ξ => ⟨(hx ξ).1, (hx ξ).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (PLaplace.len_nonneg _) _))⟩⟩
  have hmB := ae_restrict_of_ae_restrict_of_subset hBQ hm
  choose m hmR using fun j => (Positive.existsUnique_rieszMeasure ⟨hp, hpn⟩
    ⟨hν, le_max_left ν Λ⟩ hbB' hmB (hh j).2.2.1).exists
  -- the pointwise limits on the ball
  have hmonoB : ∀ y ∈ (euclidBall a s : Set (Fin n → ℝ)), Monotone (fun j => h j y) :=
    fun y hy => monotone_nat_of_le_succ fun j => ((hh j).2.2.2.2 y hy).2.2
  have hlimB : ∀ y ∈ (euclidBall a s : Set (Fin n → ℝ)),
      Tendsto (fun j => (h j y : EReal)) atTop (𝓝 (u y)) := fun y hy =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le (hψlim y (hBS hy)) tendsto_const_nhds
      (fun j => EReal.coe_le_coe_iff.2 ((hh j).2.2.2.2 y hy).1)
      (fun j => ((hh j).2.2.2.2 y hy).2.1)
  -- step 4: `u` and `μ ↾ D` on the ball, and weak continuity of Riesz measures there
  have huB : Positive.IsSuperharmonic (euclidBall a s) p b u :=
    OA4_isSuperharmonic_restrict hu hBQ (OA4_isPreconnected_euclidBall a s)
      (OA4_exists_finite hμ.1 hBQ ⟨a, haB⟩)
  have hμB := OA4_isRieszMeasure_restrict hμ hBQ
  refine ⟨ψ, h, m, fun y hy => ⟨monotone_nat_of_le_succ fun j => hψmono j y, hψlim y hy⟩,
    fun j => ⟨j, Nat.cast_nonneg j, fun x _ y _ => ?_⟩,
    fun j => ⟨(hh j).1, (hh j).2.1, (hh j).2.2.1, (hh j).2.2.2.1, hmR j⟩,
    fun y hy => ⟨hmonoB y hy, hlimB y hy⟩, ?_, ?_⟩
  · -- the Lipschitz bound in the Euclidean length
    have h1 := (hψL j).dist_le_mul x y
    rw [Real.dist_eq, NNReal.coe_natCast, dist_eq_norm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (PLaplace.norm_le_len _) (Nat.cast_nonneg j))
  · exact tendsto_rieszMeasure_of_monotone p hp hpn ν Λ hν hΛ (euclidBall a s) b hbB hmB
      (fun j y => (h j y : EReal)) m u _ (fun j => (hh j).2.2.1) hmR huB hμB
      (fun y hy i j hij => EReal.coe_le_coe_iff.2 (hmonoB y hy hij)) hlimB
  · -- step 5: nonnegativity
    intro hnn j y hy
    exact (hψnn hnn j y).trans ((hh j).2.2.2.2 y hy).1

end PLaplace

end
