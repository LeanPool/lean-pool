/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Smooth.Calculus
public import LeanPool.FPPFluctuations.Curvature.Brownian.Smooth.GridMaximum
public import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Cov.Defs
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Cov.Argmax
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Cov.Envelope
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Cov.Ties
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Law
import Mathlib.MeasureTheory.Function.L2Space

/-! The second tilt derivative is the expected maximizing slope times the normal score. -/

@[expose] public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

theorem smooth_largestArgmax_congr (s : Finset ℝ) {a b : ℝ → ℝ}
    (h : ∀ y ∈ s, a y = b y) : largestArgmax s a = largestArgmax s b := by
  unfold largestArgmax
  congr 1
  ext y
  constructor <;> rintro ⟨hy, hmax⟩ <;> refine ⟨hy, fun z hz => ?_⟩
  · rw [← h z hz, ← h y hy]
    exact hmax z hz
  · rw [h z hz, h y hy]
    exact hmax z hz

theorem smooth_measurable_largestArgmax {Ω : Type*} [MeasurableSpace Ω]
    (s : Finset ℝ) (hs : s.Nonempty) (φ : Ω → ℝ → ℝ)
    (hm : ∀ y ∈ s, Measurable fun ω => φ ω y) :
    Measurable fun ω => largestArgmax s (φ ω) := by
  classical
  intro t ht
  have heq : (fun ω => largestArgmax s (φ ω)) ⁻¹' t =
      ⋃ y : s, {ω | (y : ℝ) ∈ t ∧ (∀ z : s, φ ω z ≤ φ ω y) ∧
        ∀ z : s, (y : ℝ) < z → φ ω z < φ ω y} := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_ofPred_eq]
    obtain ⟨hy, hmax⟩ := largestArgmax_mem s hs (φ ω)
    have hb : BddAbove {y | y ∈ s ∧ ∀ z ∈ s, φ ω z ≤ φ ω y} :=
      (s.finite_toSet.subset (t := {y | y ∈ s ∧ ∀ z ∈ s, φ ω z ≤ φ ω y})
        fun _ h => h.1).bddAbove
    constructor
    · intro h
      refine ⟨⟨_, hy⟩, h, fun z => hmax z z.property, ?_⟩
      intro z hz
      apply lt_of_le_of_ne (hmax z z.property)
      intro he
      exact hz.not_ge (le_csSup hb ⟨z.property, fun w hw => he ▸ hmax w hw⟩)
    · rintro ⟨y, hyt, hymax, hgt⟩
      have hle : (y : ℝ) ≤ largestArgmax s (φ ω) :=
        le_csSup hb ⟨y.property, fun z hz => hymax ⟨z, hz⟩⟩
      have he : largestArgmax s (φ ω) = y := by
        apply le_antisymm _ hle
        by_contra! h
        exact (hgt ⟨_, hy⟩ h).not_ge (hmax y y.property)
      rwa [he]
  rw [heq]
  refine MeasurableSet.iUnion fun y => ?_
  have hall : MeasurableSet (⋂ z : s, {ω | φ ω z ≤ φ ω y}) :=
    MeasurableSet.iInter fun z => measurableSet_le (hm z z.property) (hm y y.property)
  have hgt : MeasurableSet (⋂ z : s, {ω | (y : ℝ) < z → φ ω z < φ ω y}) := by
    apply MeasurableSet.iInter
    intro z
    by_cases h : (y : ℝ) < z
    · simpa only [h, true_implies] using measurableSet_lt (hm z z.property) (hm y y.property)
    · simp [h]
  convert (MeasurableSet.const ((y : ℝ) ∈ t)).inter (hall.inter hgt) using 1
  ext ω
  simp

/-- The maximizing scaled site with ties resolved in favor of the largest site. -/
noncomputable def smoothGridArgmax {α : Type*} {K : ℕ} (W R : ℝ)
    (f : α → ℤ → ℝ) (x : ℝ) (z : α × (GridEdge K → ℝ)) : ℝ :=
  largestArgmax (smoothGridSites W R) (fun y =>
    x * y + (f z.1 (round (y * W)) + gridWalk z.2 (round (y * W))))

theorem smooth_measurable_gridArgmax {α : Type*} [MeasurableSpace α] {K : ℕ}
    {W R : ℝ} (hR : 0 ≤ R) (hW : 0 < W) (f : α → ℤ → ℝ)
    (hf : ∀ i, Measurable fun ω => f ω i) (x : ℝ) :
    Measurable (smoothGridArgmax (K := K) W R f x) := by
  exact smooth_measurable_largestArgmax _ (smooth_gridSites_nonempty (mul_nonneg hR hW.le)) _
    (fun y _ => measurable_const.add (((hf _).comp measurable_fst).add
      ((measurable_gridWalk _).comp measurable_snd)))

theorem smooth_abs_gridArgmax_le {α : Type*} {K : ℕ} {W R : ℝ}
    (hR : 0 ≤ R) (hW : 0 < W) (f : α → ℤ → ℝ) (x : ℝ) (z : α × (GridEdge K → ℝ)) :
    |smoothGridArgmax W R f x z| ≤ R :=
  smooth_abs_gridSite_le hW
    (largestArgmax_mem _ (smooth_gridSites_nonempty (mul_nonneg hR hW.le)) _).1

private theorem smooth_gridArgmax_shift {α : Type*} {K : ℕ} {W R : ℝ}
    (hW : 0 < W) (hK : R * W ≤ K) (f : α → ℤ → ℝ)
    (x b : ℝ) (z : α × (GridEdge K → ℝ)) :
    smoothGridArgmax W R f (x + b) z = smoothGridArgmax W R f x (z.1, z.2 + fun _ => b / W) := by
  apply smooth_largestArgmax_congr
  intro y hy
  obtain ⟨hi, he⟩ := smooth_gridSite_index hW hy
  have hb : (b / W) * (round (y * W) : ℤ) = b * y := by
    calc
      _ = b * ((round (y * W) : ℤ) / W) := by ring
      _ = _ := congrArg (b * ·) he
  dsimp only
  rw [gridWalk_add_const z.2 (b / W) _ (smooth_gridIndices_le_window hK hi), hb]
  ring

theorem smooth_iteratedDeriv_two_gridMaximum {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {K : ℕ} (hK₀ : 0 < K)
    {W R : ℝ} (hW : 0 < W) (hR : 0 ≤ R) (hK : R * W ≤ K) {v : ℝ≥0} (hv : v ≠ 0)
    (f : α → ℤ → ℝ) (hf : ∀ i, Measurable fun ω => f ω i)
    (hi : ∀ i, Integrable (fun ω => f ω i) P) (x : ℝ) :
    let hs := smooth_gridSites_nonempty (mul_nonneg hR hW.le)
    let G := P.prod (gaussIncrLaw (GridEdge K) v)
    iteratedDeriv 2 (fun b => ∫ z, smoothGridMaximum hs
        (fun i => f z.1 i + gridWalk z.2 i) b ∂G) x =
      ∫ z, smoothGridArgmax W R f x z * smoothGridScore W v z.2 ∂G := by
  dsimp only
  let s := smoothGridSites W R
  let hs := smooth_gridSites_nonempty (mul_nonneg hR hW.le)
  let G := P.prod (gaussIncrLaw (GridEdge K) v)
  let φ (z : α × (GridEdge K → ℝ)) (y : ℝ) :=
    f z.1 (round (y * W)) + gridWalk z.2 (round (y * W))
  have hφm (y : ℝ) : Measurable fun z => φ z y :=
    ((hf _).comp measurable_fst).add ((measurable_gridWalk _).comp measurable_snd)
  have hφi (y : ℝ) (hy : y ∈ s) : Integrable (fun z => φ z y) G := by
    have hj := smooth_gridIndices_le_window hK (smooth_gridSite_index hW hy).1
    have hLaw := hasLaw_gridWalk K v (round (y * W)) hj
    exact (measurePreserving_fst.hasLaw.integrable_comp (hi _)).add
      ((hLaw.comp measurePreserving_snd.hasLaw).integrable
        ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl))
  have hder : deriv (fun b => ∫ z, smoothGridMaximum hs
      (fun i => f z.1 i + gridWalk z.2 i) b ∂G) =
      fun b => ∫ z, smoothGridArgmax W R f b z ∂G := by
    funext b
    have huniq := ae_unique_max_prod_gaussIncrLaw P K v hv 1 one_ne_zero
      (fun ω i => b * ((i : ℝ) / W) + f ω i)
      (fun i => measurable_const.add (hf i)) (smoothGridIndices (R * W))
      (fun _ => smooth_gridIndices_le_window hK)
    have huniq' : ∀ᵐ z ∂G, ∀ y ∈ s, ∀ y' ∈ s,
        (∀ l ∈ s, b * l + φ z l ≤ b * y + φ z y) →
        (∀ l ∈ s, b * l + φ z l ≤ b * y' + φ z y') → y = y' := by
      filter_upwards [huniq] with z hz
      intro y hy y' hy' hmax hmax'
      obtain ⟨hi, he⟩ := smooth_gridSite_index hW hy
      obtain ⟨hi', he'⟩ := smooth_gridSite_index hW hy'
      have hobj (i : ℤ) :
          b * ((i : ℝ) / W) + f z.1 i + 1 * gridWalk z.2 i =
            b * ((i : ℝ) / W) + φ z ((i : ℝ) / W) := by
        dsimp only [φ]
        rw [smooth_round_gridSite hW, one_mul, add_assoc]
      have hEq := hz _ hi _ hi' (fun l hl => by
        rw [hobj, hobj, he]
        exact hmax _ (Finset.mem_image.mpr ⟨l, hl, rfl⟩)) (fun l hl => by
        rw [hobj, hobj, he']
        exact hmax' _ (Finset.mem_image.mpr ⟨l, hl, rfl⟩))
      exact he.symm.trans (hEq ▸ he')
    exact (hasDerivAt_integral_sup'_mul_add G s hs φ (fun y _ => hφm y) hφi b huniq').deriv
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hder]
  apply smooth_deriv_gridExpectation P hK₀ hW hv _ (smooth_gridArgmax_shift hW hK f)
  refine (memLp_two_iff_integrable_sq
    (smooth_measurable_gridArgmax hR hW f hf x).aestronglyMeasurable).mpr ?_
  refine (integrable_const (R ^ 2)).mono'
    ((smooth_measurable_gridArgmax hR hW f hf x).pow_const _).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (smooth_abs_gridArgmax_le hR hW f x z) 2

end FPPCurvature
