/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Measure.LocalSigned.Defs
public import LeanPool.SolaUnique.Library.Measure.LocalSigned.Opens
public import LeanPool.SolaUnique.Library.Measure.HeightDifferentiation.Defs
public import LeanPool.SolaUnique.Library.Measure.HeightDifferentiation.Interval
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Sets.Opens
public import LeanPool.SolaUnique.Library.Common.Sobolev.MeasureBasics

/-!
# Common right limits of height quotients

For an open height set `I: Opens ℝ` and a countable family of local signed data `s i` on `↥I`
with chosen height densities `θ i`, `common_right_height_limits` finds one Borel set `Z ⊆ ↥I`,
null for `heightVol I`, such that off `Z` the right quotients
`(signed mass of (k, k + h)) / h` tend to `θ i k` as `h ↓ 0`, for every index `i`.

The proof extends each density to a function on `ℝ` (any extension agreeing with `θ i` on `I`),
applies the interval Lebesgue differentiation theorem on every compact interval `[a, b] ⊆ I` with
rational endpoints, intersects the countably many full-measure sets, and identifies the quotient
with the averaged integral through `height_interval_mass`.

Helpers: `J3_map_restrict` (pushing `heightVol I` restricted to the preimage of `S ⊆ I` forward
by the inclusion gives `volume.restrict S`), `isCompact_preimage_Icc_of_subset_opens`,
`J3_integrableOn_Icc`
(an ambient extension of a locally integrable density is integrable on `[a, b] ⊆ I`) and
`J3_setIntegral_band` (the integral over a band is the interval integral of the extension).
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Radon

section J3Helpers

/-- Pushing `heightVol I`, restricted to the preimage of a measurable `S ⊆ I`, forward by the
inclusion gives Lebesgue measure restricted to `S`. -/
theorem J3_map_restrict (I : TopologicalSpace.Opens ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (hSI : S ⊆ (I : Set ℝ)) :
    Measure.map (Subtype.val : I → ℝ) ((heightVol I).restrict ((Subtype.val : I → ℝ) ⁻¹' S)) =
      volume.restrict S := by
  have he : MeasurableEmbedding (Subtype.val : I → ℝ) :=
    MeasurableEmbedding.subtypeVal I.isOpen.measurableSet
  have hrange : S ⊆ Set.range (Subtype.val : I → ℝ) := fun x hx => ⟨⟨x, hSI hx⟩, rfl⟩
  rw [← he.restrict_map, heightVol, he.map_comap, Measure.restrict_restrict hS,
    Set.inter_eq_left.mpr hrange]

/-- A function on `ℝ` that agrees on `I` with a locally integrable density is integrable on every
`[a, b] ⊆ I`. -/
theorem J3_integrableOn_Icc {I : TopologicalSpace.Opens ℝ} {θ : I → ℝ}
    (hθ : LocallyIntegrable θ (heightVol I)) {g : ℝ → ℝ} (hg : ∀ t : I, g t = θ t) {a b : ℝ}
    (hI : Set.Icc a b ⊆ (I : Set ℝ)) :
    IntegrableOn g (Set.Icc a b) volume := by
  have he : MeasurableEmbedding (Subtype.val : I → ℝ) :=
    MeasurableEmbedding.subtypeVal I.isOpen.measurableSet
  rw [IntegrableOn, ← J3_map_restrict I measurableSet_Icc hI, he.integrable_map_iff]
  have hcomp : g ∘ (Subtype.val : I → ℝ) = θ := funext hg
  rw [hcomp]
  exact hθ.integrableOn_isCompact (isCompact_preimage_Icc_of_subset_opens hI)

/-- The integral of a density over the band `(c, d)` is the interval integral over `c..d` of any
function on `ℝ` that agrees with it on `I`, when `[c, d] ⊆ I`. -/
theorem J3_setIntegral_band {I : TopologicalSpace.Opens ℝ} (θ : I → ℝ) {g : ℝ → ℝ}
    (hg : ∀ t : I, g t = θ t) {c d : ℝ} (hcd : c ≤ d) (hI : Set.Icc c d ⊆ (I : Set ℝ)) :
    ∫ t in band I c d, θ t ∂heightVol I = ∫ t in c..d, g t := by
  have he : MeasurableEmbedding (Subtype.val : I → ℝ) :=
    MeasurableEmbedding.subtypeVal I.isOpen.measurableSet
  rw [intervalIntegral.integral_of_le hcd, integral_Ioc_eq_integral_Ioo,
    ← J3_map_restrict I measurableSet_Ioo (Set.Ioo_subset_Icc_self.trans hI), he.integral_map]
  simp_rw [hg]
  rfl

end J3Helpers

/-- For a countable family of local signed data with chosen height densities, one Borel
Lebesgue-null set of heights serves every index: off it, the right difference quotients
`(signed mass of (k, k + h)) / h` tend to the density at `k` as `h ↓ 0`. -/
theorem common_right_height_limits {I : TopologicalSpace.Opens ℝ} {ι : Type*} [Countable ι]
    (s : ι → LocalSigned I) (θ : ι → I → ℝ) (hθ : ∀ i, HasHeightDensity I (s i) (θ i)) :
    ∃ Z : Set I, MeasurableSet Z ∧ heightVol I Z = 0 ∧
      ∀ k : I, k ∉ Z → ∀ i,
        Tendsto (fun h : ℝ =>
            ((s i).pos.real (band I (k : ℝ) ((k : ℝ) + h)) -
              (s i).neg.real (band I (k : ℝ) ((k : ℝ) + h))) / h)
          (𝓝[>] 0) (𝓝 (θ i k)) := by
  -- Extend each density to a function on `ℝ`.
  obtain ⟨g, hg⟩ : ∃ g : ι → ℝ → ℝ, ∀ i (t : I), g i t = θ i t :=
    ⟨fun i => Function.extend Subtype.val (θ i) 0,
      fun i t => Subtype.val_injective.extend_apply (θ i) 0 t⟩
  have hint : ∀ i, ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ (I : Set ℝ) →
      IntervalIntegrable (g i) volume a b := fun i a b hab hI =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
      (J3_integrableOn_Icc (hθ i).2.1 (hg i) hI)
  -- Lebesgue differentiation on every rational interval inside `I`, for every index.
  have hgood : ∀ᵐ x ∂(volume : Measure ℝ), ∀ i, ∀ q : ℚ × ℚ, (q.1 : ℝ) < q.2 →
      Set.Icc (q.1 : ℝ) q.2 ⊆ (I : Set ℝ) → x ∈ Set.Ioo (q.1 : ℝ) q.2 →
        HasDerivAt (fun u => ∫ t in (q.1 : ℝ)..u, g i t) (g i x) x := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun q => ?_
    by_cases hq : (q.1 : ℝ) < q.2 ∧ Set.Icc (q.1 : ℝ) q.2 ⊆ (I : Set ℝ)
    · filter_upwards [(hint i _ _ hq.1.le hq.2).ae_hasDerivAt_integral] with x hx _ _ hxq
      have hxI : x ∈ Set.uIcc (q.1 : ℝ) q.2 := by
        rw [Set.uIcc_of_le hq.1.le]
        exact Set.Ioo_subset_Icc_self hxq
      exact hx hxI _ Set.left_mem_uIcc
    · exact Eventually.of_forall fun x h1 h2 _ => absurd ⟨h1, h2⟩ hq
  obtain ⟨N, hNsub, hNmeas, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  refine ⟨(Subtype.val : I → ℝ) ⁻¹' N, measurable_subtypeVal hNmeas, ?_, ?_⟩
  · have he : MeasurableEmbedding (Subtype.val : I → ℝ) :=
      MeasurableEmbedding.subtypeVal I.isOpen.measurableSet
    rw [heightVol, he.comap_apply]
    exact measure_mono_null (Set.image_preimage_subset _ _) hN0
  intro k hk i
  have hkgood : ∀ i, ∀ q : ℚ × ℚ, (q.1 : ℝ) < q.2 →
      Set.Icc (q.1 : ℝ) q.2 ⊆ (I : Set ℝ) → (k : ℝ) ∈ Set.Ioo (q.1 : ℝ) q.2 →
        HasDerivAt (fun u => ∫ t in (q.1 : ℝ)..u, g i t) (g i k) k := by
    by_contra hcon
    exact hk (hNsub hcon)
  -- A rational interval `[a, b] ⊆ I` with `k ∈ (a, b)`.
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp I.isOpen (k : ℝ) k.property
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show (k : ℝ) - ε / 2 < k by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show (k : ℝ) < k + ε / 2 by linarith)
  have hab : (a : ℝ) < b := ha2.trans hb1
  have hIcc : Set.Icc (a : ℝ) b ⊆ (I : Set ℝ) := fun x hx => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2])
  have hlim := (hkgood i (a, b) hab hIcc ⟨ha2, hb1⟩).tendsto_slope_zero_right
  dsimp only at hlim
  rw [hg] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < b - k by linarith)] with h hh
  have hh1 : 0 < h := hh.1
  have hh2 : (k : ℝ) + h < b := by linarith [hh.2]
  have hsub : Set.Icc (k : ℝ) (k + h) ⊆ (I : Set ℝ) := fun x hx =>
    hIcc ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hab' := hint i a b hab.le hIcc
  have h1 : IntervalIntegrable (g i) volume a (k + h) := hab'.mono_set (by
    rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc le_rfl hh2.le)
  have h2 : IntervalIntegrable (g i) volume a k := hab'.mono_set (by
    rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le ha2.le]
    exact Set.Icc_subset_Icc le_rfl hb1.le)
  rw [(height_interval_mass (s i) (hθ i) (by linarith) hsub).2.2.2,
    J3_setIntegral_band (θ i) (hg i) (by linarith) hsub]
  rw [intervalIntegral.integral_interval_sub_left h1 h2, smul_eq_mul, div_eq_inv_mul]

end PLaplace.Radon

end
