/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Measure.BallDifferentiation.Defs
public import LeanPool.SolaUnique.Library.Measure.BallDifferentiation.Metric
public import LeanPool.SolaUnique.Library.Measure.BallDifferentiation.GoodRadii
public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Sets.Opens
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-!
# Differentiation of measures on relative round balls

For an open `Q ⊆ ℝⁿ` and locally finite measures `m, ν` on `↥Q`, this file proves that the
relative closed-ball ratio `ν(B̄(x,r) ∩ Q) / m(B̄(x,r) ∩ Q)` converges `m`-a.e. as good radii
`r ↓ 0`: to `0` when `ν ⟂ m` (`ratio_zero_of_singular`), and to a Borel density `f` of `ν` with
`0 ≤ f ≤ C` when `ν ≤ C • m` (`exists_density_ratio_of_le`).

The mechanism (`L3_ae_tendsto_rnDeriv`): `↥Q` has a compact exhaustion `K j`. On each `K j` the
restrictions of `m, ν` are pushed forward to `EuclideanSpace ℝ (Fin n)` by `toLp 2 ∘ Subtype.val`,
a measurable embedding under which the relative `len`-balls are the preimages of metric closed
balls (`L3_preimage_closedBall`). Besicovitch differentiation  applies there; the
derivatives are identified with `ν.rnDeriv m` on `K j` by `MeasurableEmbedding.rnDeriv_map` and
`L3_rnDeriv_restrict_restrict`, and at an `x` with `K j ∈ 𝓝 x` the small relative balls lie in
`K j`, so the ratios agree for small radii. The real ratio is the `toReal` of the `ℝ≥0∞` ratio,
and the limit along `comap Subtype.val (𝓝[>] 0)` follows by composing with `tendsto_comap`.
-/

public section

section L3Helpers

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace PLaplace.Radon

/-- The Euclidean distance between `toLp 2` images is the frozen length of the difference. -/
theorem L3_dist_toLp_eq_len {n : ℕ} (a b : Fin n → ℝ) :
    dist (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 b) = len (a - b) := by
  rw [EuclideanSpace.dist_eq]
  unfold len dot
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.dist_eq, sq_abs, sq]
  simp

/-- `toLp 2 ∘ Subtype.val` embeds the open `↥Q` measurably into Euclidean space. -/
theorem L3_measurableEmbedding {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) :
    MeasurableEmbedding
      (fun y : Q => (WithLp.toLp 2 (y : Fin n → ℝ) : EuclideanSpace ℝ (Fin n))) :=
  (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding.comp
    (MeasurableEmbedding.subtypeVal Q.isOpen.measurableSet)

/-- The relative `len`-ball in `↥Q` is the preimage of the metric closed ball of Euclidean
space. -/
theorem L3_preimage_closedBall {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (x : Q)
    (r : ℝ) :
    (fun y : Q => (WithLp.toLp 2 (y : Fin n → ℝ) : EuclideanSpace ℝ (Fin n))) ⁻¹'
      Metric.closedBall (WithLp.toLp 2 (x : Fin n → ℝ)) r = closedBallIn Q x r := by
  ext y
  simp only [mem_preimage, Metric.mem_closedBall, L3_dist_toLp_eq_len]
  rfl

/-- A neighbourhood of `x` in `↥Q` contains all relative `len`-balls of small radius. -/
theorem L3_subset_of_mem_nhds {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) {x : Q}
    {K : Set Q} (hK : K ∈ 𝓝 x) : ∃ ε > 0, ∀ r < ε, closedBallIn Q x r ⊆ K := by
  obtain ⟨u, hu, huK⟩ := (mem_nhds_subtype (Q : Set (Fin n → ℝ)) x K).1 hK
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hu
  refine ⟨ε, hε, fun r hr y hy => huK (hball ?_)⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact (PLaplace.norm_le_len _).trans_lt (lt_of_le_of_lt hy hr)

/-- Restricting both measures to a measurable set does not change the Radon–Nikodym derivative
on that set. -/
theorem L3_rnDeriv_restrict_restrict {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [SigmaFinite μ] [SigmaFinite ν] {s : Set α} (hs : MeasurableSet s) :
    ν.rnDeriv μ =ᵐ[μ.restrict s] (ν.restrict s).rnDeriv (μ.restrict s) := by
  refine Measure.eq_rnDeriv (Measure.measurable_rnDeriv ν μ)
    (((ν.mutuallySingular_singularPart μ).restrict s).symm.restrict s).symm ?_
  rw [← restrict_withDensity hs, ← Measure.restrict_add, ← ν.haveLebesgueDecomposition_add μ]

/-- On a compact `K ⊆ ↥Q`, the `ℝ≥0∞` relative ball ratio tends to `ν.rnDeriv m` at `m`-a.e.
`x` of which `K` is a neighbourhood. -/
theorem L3_ae_tendsto_rnDeriv_of_isCompact {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (m ν : Measure Q) [IsLocallyFiniteMeasure m] [IsLocallyFiniteMeasure ν]
    (e : Q → EuclideanSpace ℝ (Fin n)) (he : MeasurableEmbedding e)
    (hpre : ∀ x r, e ⁻¹' Metric.closedBall (e x) r = closedBallIn Q x r)
    {K : Set Q} (hK : IsCompact K) :
    ∀ᵐ x ∂m, K ∈ 𝓝 x → Tendsto (fun r : ℝ => ν (closedBallIn Q x r) / m (closedBallIn Q x r))
      (𝓝[>] 0) (𝓝 (ν.rnDeriv m x)) := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have : IsFiniteMeasure (m.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have : IsFiniteMeasure (ν.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have h1 := metric_closedBall_ratio ((ν.restrict K).map e) ((m.restrict K).map e)
  rw [he.ae_map_iff] at h1
  have h3 := he.rnDeriv_map (ν.restrict K) (m.restrict K)
  have h4 := L3_rnDeriv_restrict_restrict m ν hKm
  have h5 : ∀ᵐ x ∂m.restrict K, K ∈ 𝓝 x →
      Tendsto (fun r : ℝ => ν (closedBallIn Q x r) / m (closedBallIn Q x r))
        (𝓝[>] 0) (𝓝 (ν.rnDeriv m x)) := by
    filter_upwards [h1, h3, h4] with x hx1 hx3 hx4 hKx
    obtain ⟨ε, hε, hsub⟩ := L3_subset_of_mem_nhds Q hKx
    rw [hx4, ← hx3]
    refine hx1.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hε)] with r hr
    rw [he.map_apply, he.map_apply, hpre, Measure.restrict_apply' hKm,
      Measure.restrict_apply' hKm, inter_eq_left.2 (hsub r hr)]
  exact ((ae_restrict_iff' hKm).1 h5).mono fun x hx hKx => hx (mem_of_mem_nhds hKx) hKx

/-- The `ℝ≥0∞` relative closed-ball ratio tends to `ν.rnDeriv m` `m`-a.e. as `r ↓ 0`. -/
theorem L3_ae_tendsto_rnDeriv {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (m ν : Measure Q) [IsLocallyFiniteMeasure m] [IsLocallyFiniteMeasure ν] :
    ∀ᵐ x ∂m, Tendsto (fun r : ℝ => ν (closedBallIn Q x r) / m (closedBallIn Q x r))
      (𝓝[>] 0) (𝓝 (ν.rnDeriv m x)) := by
  have : LocallyCompactSpace Q := Q.isOpen.locallyCompactSpace
  let K := CompactExhaustion.choice Q
  have hall : ∀ᵐ x ∂m, ∀ j, K j ∈ 𝓝 x →
      Tendsto (fun r : ℝ => ν (closedBallIn Q x r) / m (closedBallIn Q x r))
        (𝓝[>] 0) (𝓝 (ν.rnDeriv m x)) :=
    ae_all_iff.2 fun j => L3_ae_tendsto_rnDeriv_of_isCompact Q m ν
      (fun y : Q => (WithLp.toLp 2 (y : Fin n → ℝ) : EuclideanSpace ℝ (Fin n)))
      (L3_measurableEmbedding Q) (L3_preimage_closedBall Q) (K.isCompact j)
  filter_upwards [hall] with x hx
  obtain ⟨j, hj⟩ := K.exists_mem_nhds x
  exact hx j hj

/-- A finite limit of the `ℝ≥0∞` ratio gives the limit of the real ratio `closedBallRatio` along
the good radii. -/
theorem L3_tendsto_closedBallRatio {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (m ν : Measure Q) (x : Q) {L : ℝ≥0∞} (hL : L ≠ ∞)
    (h : Tendsto (fun r : ℝ => ν (closedBallIn Q x r) / m (closedBallIn Q x r))
      (𝓝[>] 0) (𝓝 L)) :
    Tendsto (closedBallRatio Q m ν x) (Filter.comap Subtype.val (𝓝[>] (0 : ℝ)))
      (𝓝 L.toReal) := by
  refine Tendsto.congr (fun r => ?_) ((ENNReal.tendsto_toReal hL).comp (h.comp tendsto_comap))
  simp only [Function.comp_apply, closedBallRatio, measureReal_def, ENNReal.toReal_div]

end PLaplace.Radon

end L3Helpers

open MeasureTheory Filter Topology Set

namespace PLaplace.Radon

/-- For locally finite `ν ⟂ m` on the open `Q`, the real closed-ball ratio `ν/m` tends to `0`
`m`-a.e. as good radii `r ↓ 0`. -/
theorem ratio_zero_of_singular {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (m ν : Measure Q) [IsLocallyFiniteMeasure m] [IsLocallyFiniteMeasure ν]
    (hs : ν ⟂ₘ m) :
    ∀ᵐ x ∂m, Tendsto (closedBallRatio Q m ν x) (Filter.comap Subtype.val (𝓝[>] (0 : ℝ)))
      (𝓝 0) := by
  filter_upwards [L3_ae_tendsto_rnDeriv Q m ν, hs.rnDeriv_ae_eq_zero] with x hx hx0
  rw [hx0, Pi.zero_apply] at hx
  simpa using L3_tendsto_closedBallRatio Q m ν x ENNReal.zero_ne_top hx

/-- Under `ν ≤ C m` with `C : ℝ≥0`, there is a Borel density `0 ≤ f ≤ C` everywhere on `Q` with
`ν = f m`, and the real closed-ball ratios `ν/m` tend to `f x` `m`-a.e. as good radii `r ↓ 0`. -/
theorem exists_density_ratio_of_le {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (m ν : Measure Q) [IsLocallyFiniteMeasure m] [IsLocallyFiniteMeasure ν]
    (C : NNReal) (hle : ν ≤ C • m) :
    ∃ f : Q → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ (C : ℝ)) ∧
      m.withDensity (fun x => ENNReal.ofReal (f x)) = ν ∧
      ∀ᵐ x ∂m, Tendsto (closedBallRatio Q m ν x) (Filter.comap Subtype.val (𝓝[>] (0 : ℝ)))
        (𝓝 (f x)) := by
  have hac : ν ≪ m := by
    intro s hs
    have h := Measure.le_iff'.1 hle s
    rw [smul_apply, hs, smul_zero] at h
    exact nonpos_iff_eq_zero.1 h
  have hbd : ∀ᵐ x ∂m, ν.rnDeriv m x ≤ (C : ENNReal) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (g := fun _ => (C : ENNReal))
      (Measure.measurable_rnDeriv ν m) fun s _ _ => ?_
    rw [Measure.setLIntegral_rnDeriv hac, setLIntegral_const]
    calc ν s ≤ (C • m) s := Measure.le_iff'.1 hle s
      _ = (C : ENNReal) * m s := by rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
  have hfin : ∀ᵐ x ∂m, ν.rnDeriv m x ≠ ⊤ :=
    hbd.mono fun x hx => ne_top_of_le_ne_top ENNReal.coe_ne_top hx
  have heq : ∀ᵐ x ∂m, min (C : ℝ) (ν.rnDeriv m x).toReal = (ν.rnDeriv m x).toReal :=
    hbd.mono fun x hx => min_eq_right (by
      simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hx)
  refine ⟨fun x => min (C : ℝ) (ν.rnDeriv m x).toReal,
    measurable_const.min (Measure.measurable_rnDeriv ν m).ennreal_toReal,
    fun x => ⟨le_min C.coe_nonneg ENNReal.toReal_nonneg, min_le_left _ _⟩, ?_, ?_⟩
  · refine (withDensity_congr_ae ?_).trans (Measure.withDensity_rnDeriv_eq ν m hac)
    filter_upwards [heq, hfin] with x hx hx'
    rw [hx, ENNReal.ofReal_toReal hx']
  · filter_upwards [L3_ae_tendsto_rnDeriv Q m ν, heq, hfin] with x hx hx1 hx2
    rw [hx1]
    exact L3_tendsto_closedBallRatio Q m ν x hx2 hx

end PLaplace.Radon

end
