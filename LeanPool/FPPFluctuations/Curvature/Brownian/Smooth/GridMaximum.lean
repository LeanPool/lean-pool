/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Defs
import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Crossing
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Law
import Mathlib.Algebra.Order.Round
import Mathlib.MeasureTheory.Order.Lattice

/-! A finite maximum over the real slopes represented by the grid sites of a truncated window. -/

@[expose] public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory
open CurvatureVariance FPPLattice
open scoped NNReal

/-- Integer sites whose scaled coordinates lie in the prescribed window. -/
noncomputable def smoothGridIndices (T : ℝ) : Finset ℤ :=
  (Finset.Icc (-⌈T⌉) ⌈T⌉).filter fun i => |(i : ℝ)| ≤ T

theorem smooth_mem_gridIndices (T : ℝ) (i : ℤ) :
    i ∈ smoothGridIndices T ↔ |(i : ℝ)| ≤ T := by
  classical
  rw [smoothGridIndices, Finset.mem_filter, and_iff_right_iff_imp]
  intro hi
  rw [Finset.mem_Icc]
  have h := abs_le.mp (hi.trans (Int.le_ceil T))
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

/-- Scaled coordinates of the grid sites in `[-R,R]`. -/
noncomputable def smoothGridSites (W R : ℝ) : Finset ℝ :=
  (smoothGridIndices (R * W)).image fun i : ℤ => (i : ℝ) / W

theorem smooth_gridSites_nonempty {W R : ℝ} (hT : 0 ≤ R * W) :
    (smoothGridSites W R).Nonempty :=
  ⟨0, Finset.mem_image.mpr ⟨0, (smooth_mem_gridIndices _ _).mpr (by simpa using hT), by simp⟩⟩

theorem smooth_round_gridSite {W : ℝ} (hW : 0 < W) (i : ℤ) :
    round (((i : ℝ) / W) * W) = i := by
  rw [div_mul_cancel₀ _ hW.ne', round_intCast]

theorem smooth_gridSite_index {W R y : ℝ} (hW : 0 < W) (hy : y ∈ smoothGridSites W R) :
    round (y * W) ∈ smoothGridIndices (R * W) ∧ (round (y * W) : ℤ) / W = y := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  rw [smooth_round_gridSite hW]
  exact ⟨hi, rfl⟩

theorem smooth_abs_gridSite_le {W R y : ℝ} (hW : 0 < W) (hy : y ∈ smoothGridSites W R) :
    |y| ≤ R := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  rw [abs_div, abs_of_pos hW, div_le_iff₀ hW]
  exact (smooth_mem_gridIndices _ _).mp hi

theorem smooth_gridIndices_le_window {W R : ℝ} {M : ℕ} (hM : R * W ≤ M)
    {i : ℤ} (hi : i ∈ smoothGridIndices (R * W)) : |i| ≤ (M : ℤ) := by
  have h := ((smooth_mem_gridIndices _ _).mp hi).trans hM
  exact_mod_cast h

/-- The maximum with a linear tilt `x` over the window of scaled grid sites. -/
noncomputable def smoothGridMaximum {W R : ℝ} (hs : (smoothGridSites W R).Nonempty)
    (f : ℤ → ℝ) (x : ℝ) : ℝ :=
  (smoothGridSites W R).sup' hs fun y => x * y + f (round (y * W))

theorem smooth_measurable_gridMaximum {Ω : Type*} [MeasurableSpace Ω] {W R : ℝ}
    (hs : (smoothGridSites W R).Nonempty) (f : Ω → ℤ → ℝ)
    (hf : ∀ i, Measurable fun ω => f ω i) (x : ℝ) :
    Measurable fun ω => smoothGridMaximum hs (f ω) x := by
  have h := Finset.measurable_sup' hs
    (f := fun y ω => x * y + f ω (round (y * W)))
    (fun y _ => measurable_const.add (hf (round (y * W))))
  convert h using 1
  funext ω
  exact (Finset.sup'_apply (C := fun _ : Ω => ℝ) hs
    (fun y ω => x * y + f ω (round (y * W))) ω).symm

theorem smooth_gridMaximum_eq_neg_iInf {W R : ℝ} (hW : 0 < W)
    (hs : (smoothGridSites W R).Nonempty) (f : ℤ → ℝ) (x : ℝ) :
    smoothGridMaximum hs f x = -⨅ i : {i : ℤ // |(i : ℝ)| ≤ R * W},
      (-f i - x * ((i : ℝ) / W)) := by
  let I := {i : ℤ // |(i : ℝ)| ≤ R * W}
  let l : I → ℝ := fun i => -f i - x * ((i : ℤ) / W)
  let e (i : I) : ↥(smoothGridIndices (R * W)) :=
    ⟨i, (smooth_mem_gridIndices _ _).mpr i.property⟩
  let _ : Finite I := Finite.of_injective e fun a b h => Subtype.ext (congrArg (fun i :
    ↥(smoothGridIndices (R * W)) => i.val) h)
  obtain ⟨y, hy, he⟩ := Finset.exists_mem_eq_sup' hs
    (fun y => x * y + f (round (y * W)))
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  change smoothGridMaximum hs f x = -iInf l
  apply le_antisymm
  · rw [smoothGridMaximum, he, smooth_round_gridSite hW]
    have h := ciInf_le (Finite.bddBelow_range l)
      (⟨i, (smooth_mem_gridIndices _ _).mp hi⟩ : I)
    dsimp [l] at h
    linarith only [h]
  · have hI : Nonempty I := ⟨⟨i, (smooth_mem_gridIndices _ _).mp hi⟩⟩
    rw [neg_le]
    apply le_ciInf
    intro j
    have hj : (j : ℤ) / W ∈ smoothGridSites W R := Finset.mem_image.mpr
      ⟨j, (e j).property, rfl⟩
    have h := Finset.le_sup' (fun y => x * y + f (round (y * W))) hj
    rw [smooth_round_gridSite hW] at h
    change x * ((j : ℤ) / W) + f j ≤ smoothGridMaximum hs f x at h
    dsimp [l]
    linarith only [h]

theorem smooth_gridMaximum_add_const {α : Type*} {K : ℕ} {W R : ℝ} (hW : 0 < W)
    (hK : R * W ≤ K) (hs : (smoothGridSites W R).Nonempty)
    (f : α → ℤ → ℝ) (a : α) (ξ : GridEdge K → ℝ) (x b : ℝ) :
    smoothGridMaximum hs (fun i => f a i + gridWalk (ξ + fun _ => b / W) i) x =
      smoothGridMaximum hs (fun i => f a i + gridWalk ξ i) (x + b) := by
  unfold smoothGridMaximum
  apply Finset.sup'_congr hs rfl
  intro y hy
  obtain ⟨hi, he⟩ := smooth_gridSite_index hW hy
  have hb : (b / W) * (round (y * W) : ℤ) = b * y := by
    calc
      _ = b * ((round (y * W) : ℤ) / W) := by ring
      _ = _ := congrArg (b * ·) he
  dsimp only
  rw [gridWalk_add_const ξ (b / W) _ (smooth_gridIndices_le_window hK hi), hb]
  ring

theorem smooth_jGauss_eq_integral_max (μ : PtNorm 1) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (n : ℕ)
    (t σ R : ℝ) (hW : 0 < scaleW μ n t) (hR : 0 ≤ R) (x : ℝ) :
    let W := scaleW μ n t
    let hs := smooth_gridSites_nonempty (mul_nonneg hR hW.le)
    jGauss μ P n t σ R x =
      ∫ z, smoothGridMaximum hs (fun i => -costField μ n t z.1 i + gridWalk z.2 i) x
        ∂(P.prod (gaussIncrLaw (GridEdge ⌈R * W⌉₊) (Real.toNNReal (σ ^ 2 / W)))) := by
  dsimp only
  unfold jGauss jValue
  let W := scaleW μ n t
  let K := ⌈R * W⌉₊
  let v := Real.toNNReal (σ ^ 2 / W)
  let G := gaussIncrLaw (GridEdge K) v
  let hs := smooth_gridSites_nonempty (mul_nonneg hR hW.le)
  change -(∫ z, _ ∂(P.prod G)) = ∫ z, _ ∂(P.prod G)
  rw [← integral_neg]
  have hneg : MeasurePreserving (fun ξ : GridEdge K → ℝ => (-1 : ℝ) • ξ) G G := by
    refine ⟨by fun_prop, ?_⟩
    dsimp only [G]
    rw [gaussIncrLaw_map_smul]
    norm_num
  have hmeas : AEStronglyMeasurable
      (fun z : Config 1 × (GridEdge K → ℝ) =>
        smoothGridMaximum hs (fun i => -costField μ n t z.1 i + gridWalk z.2 i) x)
      (P.prod G) :=
    (smooth_measurable_gridMaximum hs _ (fun i =>
      ((loc_measurable_costField μ n t i).comp measurable_fst).neg.add
        ((measurable_gridWalk i).comp measurable_snd)) x).aestronglyMeasurable
  have hp := (MeasurePreserving.id P).prod hneg
  rw [← hp.map_eq] at hmeas
  conv_rhs => rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hmeas]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only [Prod.map, id_eq]
  rw [smooth_gridMaximum_eq_neg_iInf hW]
  congr 1
  congr 1
  funext i
  rw [gridWalk_smul, neg_add, neg_neg]
  ring

end FPPCurvature
