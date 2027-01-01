/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/

/- Lean Pool moved this file from lean-hadwiger and ported it to its pinned Mathlib. -/
module

public import LeanPool.Hadwiger.Geometry.Volume.FractionalCovering
public import LeanPool.Hadwiger.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Normed.Module.Normalize

/-!
# From fractional covers to fractional illuminations

The finite weighted cover from §3 can be converted to a fractional illumination by
normalizing the negatives of its centers. Centers with the same direction have their
weights added.
-/

open Set MeasureTheory ConvexGeom Filter
open scoped ENNReal NNReal Pointwise Topology

namespace Hadwiger

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A translate of a convex body. -/
@[expose]
def translateBody (z : E) (K : ConvexBody E) : ConvexBody E :=
  ⟨z +ᵥ (K : Set E), K.convex.vadd z, K.isCompact.vadd z, K.nonempty.vadd_set⟩

@[simp]
theorem coe_translateBody (z : E) (K : ConvexBody E) :
    (translateBody z K : Set E) = z +ᵥ (K : Set E) := rfl

/-- Translating the body and point preserves the illumination relation. -/
theorem illuminates_translate_iff (z : E) (K : ConvexBody E)
    (u : Metric.sphere (0 : E) 1) (x : E) :
    Illuminates (translateBody z K) u (z + x) ↔ Illuminates K u x := by
  simp only [Illuminates, coe_translateBody, interior_vadd, add_assoc]
  have h (t : ℝ) :
      z + (x + t • (u : E)) ∈ z +ᵥ interior (K : Set E) ↔
        x + t • (u : E) ∈ interior (K : Set E) :=
    Set.vadd_mem_vadd_set_iff
  simp only [h]

private theorem mem_frontier_translate_iff (z : E) (K : ConvexBody E) (x : E) :
    z + x ∈ frontier (translateBody z K : Set E) ↔ x ∈ frontier (K : Set E) := by
  rw [frontier, frontier, (translateBody z K).isClosed.closure_eq, K.isClosed.closure_eq]
  simp only [coe_translateBody, interior_vadd, Set.mem_sdiff]
  rw [show z + x = z +ᵥ x by rfl]
  simp only [Set.vadd_mem_vadd_set_iff]

/-- The fractional illumination number is invariant under translation. -/
theorem fractionalIlluminationNumber_translate (z : E) (K : ConvexBody E) :
    fractionalIlluminationNumber (translateBody z K) = fractionalIlluminationNumber K := by
  have he (S : Finset (Metric.sphere (0 : E) 1)) (w : Metric.sphere (0 : E) 1 → ℝ≥0) :
      IsFractionalIllumination (translateBody z K) S w ↔ IsFractionalIllumination K S w := by
    classical
    have hfilter (x : E) :
        S.filter (fun u => Illuminates (translateBody z K) u (z + x)) =
          S.filter (fun u => Illuminates K u x) := by
      ext u
      simp only [Finset.mem_filter, illuminates_translate_iff]
    unfold IsFractionalIllumination
    constructor
    · intro h x hx
      have hh := h (z + x) ((mem_frontier_translate_iff z K x).mpr hx)
      rwa [hfilter] at hh
    · intro h x hx
      obtain ⟨y, rfl⟩ : ∃ y, z + y = x := ⟨x - z, by abel⟩
      rw [hfilter]
      exact h y ((mem_frontier_translate_iff z K y).mp hx)
  simp only [fractionalIlluminationNumber, he]

open Classical in
/-- An illumination given by an indexed weighted family can merge repeated directions. -/
theorem fractionalIlluminationNumber_le_indexed {ι : Type*} (K : ConvexBody E)
    (S : Finset ι) (u : ι → Metric.sphere (0 : E) 1) (w : ι → ℝ≥0)
    (h : ∀ x ∈ frontier (K : Set E), 1 ≤ ∑ j ∈ S.filter (fun j => Illuminates K (u j) x), w j) :
    fractionalIlluminationNumber K ≤ ∑ j ∈ S, (w j : ℝ≥0∞) := by
  classical
  let W (v : Metric.sphere (0 : E) 1) := ∑ j ∈ S.filter (fun j => u j = v), w j
  have hw : IsFractionalIllumination K (S.image u) W := by
    intro x hx
    dsimp only [W]
    rw [Finset.sum_fiberwise_eq_sum_filter]
    refine (h x hx).trans ?_
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => zero_le)
    intro j hj
    obtain ⟨hjS, hjx⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hjS, Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem u hjS, hjx⟩⟩
  refine (fractionalIlluminationNumber_le hw).trans_eq ?_
  simp only [W, ENNReal.ofNNReal_finsetSum]
  exact Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image_of_mem u hj) _

/-- In a weighted translative cover, the centers of the translates that contain a point
carry weight at least one. -/
@[expose]
def IsWeightedTranslativeCover (A T : Set E) (S : Finset E) (w : E → ℝ≥0) : Prop := by
  classical
  exact ∀ x ∈ A, 1 ≤ ∑ z ∈ S.filter (fun z => x - z ∈ T), w z

/-- Centered proper dilates of a convex body lie in its interior. -/
theorem smul_body_subset_interior {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) : ρ • (K : Set E) ⊆ interior (K : Set E) := by
  rintro _ ⟨y, hy, rfl⟩
  simpa using K.convex.combo_interior_closure_mem_interior hK (subset_closure hy)
    (a := 1 - ρ) (b := ρ) (sub_pos.mpr hρ.2) hρ.1.le (by ring)

/-- The finite weighted cover in Lemma 1 gives an illumination of at most the same weight. -/
theorem fractionalIlluminationNumber_le_weightedCover [Nontrivial E]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) {S : Finset E} {w : E → ℝ≥0}
    (h : IsWeightedTranslativeCover (K : Set E) (ρ • (K : Set E)) S w) :
    fractionalIlluminationNumber K ≤ ∑ j ∈ S, (w j : ℝ≥0∞) := by
  classical
  obtain ⟨a, ha⟩ := exists_ne (0 : E)
  let unit (y : E) (hy : y ≠ 0) : Metric.sphere (0 : E) 1 :=
    ⟨NormedSpace.normalize y, by
      rw [Metric.mem_sphere, dist_zero_right]
      exact NormedSpace.norm_normalize hy⟩
  let u (z : E) := if hz : z = 0 then unit a ha else unit (-z) (neg_ne_zero.mpr hz)
  apply fractionalIlluminationNumber_le_indexed K S u w
  intro x hx
  have hxK : x ∈ (K : Set E) := by
    rw [← K.isClosed.closure_eq]
    exact frontier_subset_closure hx
  refine (h x hxK).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => zero_le))
  intro z hz
  obtain ⟨hzS, hxz⟩ := Finset.mem_filter.mp hz
  have hi := smul_body_subset_interior hK hρ hxz
  have hz0 : z ≠ 0 := by
    intro he
    exact hx.2 (by simpa [he] using hi)
  have htz : 0 < ‖-z‖ := norm_pos_iff.mpr (neg_ne_zero.mpr hz0)
  refine Finset.mem_filter.mpr ⟨hzS, ‖-z‖, htz, ?_⟩
  simpa [u, unit, hz0, ← sub_eq_add_neg] using hi

section Affine

variable [FiniteDimensional ℝ E]

private theorem fractionalIlluminationNumber_image_le {K L : ConvexBody E} (g : E ≃ᵃ[ℝ] E)
    (hImage : g '' (K : Set E) = (L : Set E)) :
    fractionalIlluminationNumber L ≤ fractionalIlluminationNumber K := by
  classical
  let f := (AffineEquiv.toContinuousAffineEquiv g).toHomeomorph
  have hfImage : f '' (K : Set E) = (L : Set E) := hImage
  have hInt : f '' interior (K : Set E) = interior (L : Set E) := by
    rw [f.image_interior, hfImage]
  have hFront : f '' frontier (K : Set E) = frontier (L : Set E) := by
    rw [f.image_frontier, hfImage]
  have hLin (v : Metric.sphere (0 : E) 1) : g.linear (v : E) ≠ 0 := by
    intro hz
    have hv : (v : E) = 0 := g.linear.injective (hz.trans (map_zero _).symm)
    have hs := v.property
    simp [hv] at hs
  let u (v : Metric.sphere (0 : E) 1) : Metric.sphere (0 : E) 1 :=
    ⟨NormedSpace.normalize (g.linear (v : E)), by
      rw [Metric.mem_sphere, dist_zero_right]
      exact NormedSpace.norm_normalize (hLin v)⟩
  have hIll {v : Metric.sphere (0 : E) 1} {x : E} (hx : Illuminates K v x) :
      Illuminates L (u v) (f x) := by
    obtain ⟨t, ht, htx⟩ := hx
    refine ⟨t * ‖g.linear (v : E)‖, mul_pos ht (norm_pos_iff.mpr (hLin v)), ?_⟩
    rw [show (u v : E) = NormedSpace.normalize (g.linear (v : E)) from rfl, mul_smul,
      NormedSpace.norm_smul_normalize]
    have he : f (x + t • (v : E)) = f x + t • g.linear (v : E) := by
      change g (x + t • (v : E)) = g x + t • g.linear (v : E)
      simpa only [vadd_eq_add, add_comm, map_smul] using g.map_vadd x (t • (v : E))
    rw [← he, ← hInt]
    exact mem_image_of_mem f htx
  apply le_sInf
  rintro m ⟨S, w, hWeight, rfl⟩
  apply fractionalIlluminationNumber_le_indexed L S u w
  intro y hy
  rw [← hFront] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  refine (hWeight x hx).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => zero_le))
  intro v hv
  obtain ⟨hvS, hvx⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨hvS, hIll hvx⟩

/-- An invertible affine map preserves fractional illumination. -/
theorem fractionalIlluminationNumber_affine {K L : ConvexBody E} (g : E ≃ᵃ[ℝ] E)
    (hImage : g '' (K : Set E) = (L : Set E)) :
    fractionalIlluminationNumber L = fractionalIlluminationNumber K := by
  refine le_antisymm (fractionalIlluminationNumber_image_le g hImage)
    (fractionalIlluminationNumber_image_le g.symm ?_)
  rw [← hImage, Set.image_image]
  simp

end Affine

variable [MeasurableSpace E]

/-- The Borel partition step of Lemma 1. The source measure is finite and carried by
a compact set, and the discrete cover has the same total mass. -/
@[expose]
def FractionalCoverDiscretization (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] : Prop :=
  ∀ (K : ConvexBody E), (0 : E) ∈ interior (K : Set E) →
    ∀ {r ρ : ℝ}, 0 < r → r < ρ → ρ < 1 →
      ∀ {ν : Measure E} [IsFiniteMeasure ν] {A : Set E}, IsCompact A → ν Aᶜ = 0 →
        IsFractionalTranslativeCover (K : Set E) (r • (K : Set E)) ν →
        ∃ (S : Finset E) (w : E → ℝ≥0),
          IsWeightedTranslativeCover (K : Set E) (ρ • (K : Set E)) S w ∧
          ∑ z ∈ S, (w z : ℝ≥0∞) = ν univ

variable [BorelSpace E]

omit [NormedSpace ℝ E] in
/-- A finite family of balls admits a measurable choice of a center covering each point
in their union. The additional default center is used off the union. -/
private theorem exists_measurable_ball_choice (S : Finset E) (r : ℝ) :
    ∃ (C : Finset E) (f : E → E), Measurable f ∧ (∀ y, f y ∈ C) ∧
      ∀ y, (∃ z ∈ S, dist y z < r) → dist y (f y) < r := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨{0}, fun _ => 0, measurable_const, by simp, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨C, f, hf, hRange, hDist⟩ := ih
    let g : E → E := (Metric.ball a r).piecewise (fun _ => a) f
    refine ⟨insert a C, g, measurable_const.piecewise Metric.isOpen_ball.measurableSet hf, ?_, ?_⟩
    · intro y
      by_cases hy : y ∈ Metric.ball a r
      · simp [g, Set.piecewise_eq_of_mem _ _ _ hy]
      · simp [g, Set.piecewise_eq_of_notMem _ _ _ hy, hRange]
    · intro y hy
      by_cases hya : y ∈ Metric.ball a r
      · simpa [g, Set.piecewise_eq_of_mem _ _ _ hya] using hya
      · rw [show g y = f y from Set.piecewise_eq_of_notMem _ _ _ hya]
        obtain ⟨z, hz, hzDist⟩ := hy
        obtain rfl | hz := Finset.mem_insert.mp hz
        · exact (hya hzDist).elim
        · exact hDist _ ⟨z, hz, hzDist⟩

/-- Lemma 1's measurable partition, realized as a pushforward with finite support. -/
theorem fractionalCoverDiscretization : FractionalCoverDiscretization E := by
  classical
  intro K hK r ρ hr hrρ hρ ν hν A hA hNull hCover
  obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hK
  let η := (ρ - r) * δ
  have hη : 0 < η := mul_pos (sub_pos.mpr hrρ) hδ
  have hAll : A ⊆ ⋃ x : E, Metric.ball x η := fun x _ =>
    mem_iUnion.mpr ⟨x, Metric.mem_ball_self hη⟩
  obtain ⟨D, hD⟩ := hA.elim_finite_subcover (fun x : E => Metric.ball x η)
    (fun _ => Metric.isOpen_ball) hAll
  obtain ⟨C, f, hf, hRange, hDist⟩ := exists_measurable_ball_choice D η
  let μ := Measure.map f ν
  let w (z : E) := (μ {z}).toNNReal
  have hSum (S : Finset E) : (↑(∑ z ∈ S, w z) : ℝ≥0∞) = μ (S : Set E) := by
    rw [ENNReal.ofNNReal_finsetSum, ← sum_measure_singleton]
    exact Finset.sum_congr rfl fun z _ => ENNReal.coe_toNNReal (measure_ne_top μ _)
  have hFit {x y : E} (hy : y ∈ A) (hx : x - y ∈ r • (K : Set E)) :
      x - f y ∈ ρ • (K : Set E) := by
    have hClose : dist y (f y) < η := by
      obtain ⟨z, hz, hzy⟩ := mem_iUnion₂.mp (hD hy)
      exact hDist y ⟨z, hz, hzy⟩
    have hρr : 0 < ρ - r := sub_pos.mpr hrρ
    have hym : (ρ - r)⁻¹ • (y - f y) ∈ Metric.ball (0 : E) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hρr), ← div_eq_inv_mul]
      rw [dist_eq_norm] at hClose
      exact (div_lt_iff₀ hρr).mpr (by simpa [η, mul_comm] using hClose)
    have hMove : y - f y ∈ (ρ - r) • (K : Set E) := by
      refine ⟨_, interior_subset (hBall hym), ?_⟩
      change (ρ - r) • ((ρ - r)⁻¹ • (y - f y)) = y - f y
      rw [smul_smul, mul_inv_cancel₀ hρr.ne', one_smul]
    have hAdd := Set.add_mem_add hx hMove
    rw [← K.convex.add_smul hr.le hρr.le, show r + (ρ - r) = ρ by ring] at hAdd
    convert hAdd using 1
    abel
  refine ⟨C, w, ?_, ?_⟩
  · intro x hx
    let S := C.filter (fun z => x - z ∈ ρ • (K : Set E))
    change 1 ≤ ∑ z ∈ S, w z
    apply ENNReal.coe_le_coe.mp
    rw [ENNReal.coe_one, hSum]
    change 1 ≤ Measure.map f ν (S : Set E)
    rw [Measure.map_apply hf S.finite_toSet.measurableSet]
    refine (hCover x hx).trans (measure_mono_ae ?_)
    filter_upwards [show ∀ᵐ y ∂ν, y ∈ A from ae_iff.mpr hNull] with y hy hxy
    exact Finset.mem_filter.mpr ⟨hRange y, hFit hy hxy⟩
  · rw [← ENNReal.ofNNReal_finsetSum, hSum]
    change Measure.map f ν (C : Set E) = ν univ
    rw [Measure.map_apply hf C.finite_toSet.measurableSet]
    congr 1
    exact Set.eq_univ_of_forall hRange

/-- Lemma 1, passing from a covering measure to an illumination by finite discretization. -/
theorem fractionalIlluminationNumber_le_coveringMeasure [Nontrivial E] {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) {r : ℝ} (hr : r ∈ Ioo 0 1)
    {ν : Measure E} [IsFiniteMeasure ν] {A : Set E} (hA : IsCompact A) (hν : ν Aᶜ = 0)
    (hCover : IsFractionalTranslativeCover (K : Set E) (r • (K : Set E)) ν) :
    fractionalIlluminationNumber K ≤ ν univ := by
  let ρ := (r + 1) / 2
  have hrρ : r < ρ := by dsimp [ρ]; linarith [hr.2]
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith [hr.2]
  obtain ⟨S, w, hWeighted, hMass⟩ := fractionalCoverDiscretization K hK hr.1 hrρ hρ1 hA hν hCover
  exact (fractionalIlluminationNumber_le_weightedCover hK
    ⟨hr.1.trans hrρ, hρ1⟩ hWeighted).trans_eq hMass

end

end Hadwiger
