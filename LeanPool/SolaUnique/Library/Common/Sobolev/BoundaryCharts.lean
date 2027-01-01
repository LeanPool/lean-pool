/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Geometry.ChartPullback.Integral
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import LeanPool.SolaUnique.Library.Sobolev.Trace.Defs
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Cubes, integration in charts, and surface measure
-/

public section

namespace PLaplace

section

open MeasureTheory
open scoped ContDiff NNReal
open Set Filter Topology
open scoped ENNReal

/-- The face `(-1, 1)^k`. -/
abbrev cubeFace (k : ℕ) : TopologicalSpace.Opens (Fin k → ℝ) :=
  openBox (fun _ => -1) (fun _ => 1)

/-- Inserting a zero last coordinate commutes with subtraction. -/
theorem insertLast_zero_sub {k : ℕ} (a b : Fin k → ℝ) :
    (Fin.insertNth (Fin.last k) (0 : ℝ) a : Fin (k + 1) → ℝ) -
        (Fin.insertNth (Fin.last k) 0 b : Fin (k + 1) → ℝ) =
      (Fin.insertNth (Fin.last k) 0 (a - b) : Fin (k + 1) → ℝ) := by
  have h : ∀ i, ((Fin.insertNth (Fin.last k) (0 : ℝ) a : Fin (k + 1) → ℝ) -
      (Fin.insertNth (Fin.last k) 0 b : Fin (k + 1) → ℝ)) i =
      (Fin.insertNth (Fin.last k) 0 (a - b) : Fin (k + 1) → ℝ) i := by
    refine (Fin.forall_iff_succAbove (Fin.last k)).2 ⟨?_, fun j => ?_⟩
    · simp only [Pi.sub_apply, Fin.insertNth_apply_same, sub_zero]
    · simp only [Pi.sub_apply, Fin.insertNth_apply_succAbove]
  exact funext h

end

section

open MeasureTheory
open scoped ContDiff NNReal
open Set Filter Topology Metric
open scoped ENNReal

/-- Membership of `(y, t)` in a box with the last coordinate split off. -/
theorem insertLast_mem_openBox {k : ℕ} (t α β : ℝ) (y a b : Fin k → ℝ) :
    Fin.insertNth (Fin.last k) t y ∈
        (openBox (Fin.insertNth (Fin.last k) α a) (Fin.insertNth (Fin.last k) β b) :
          Set (Fin (k + 1) → ℝ)) ↔
      t ∈ Ioo α β ∧ y ∈ (openBox a b : Set (Fin k → ℝ)) := by
  simp only [openBox, TopologicalSpace.Opens.coe_mk, Set.mem_pi, Set.mem_univ, true_imp_iff,
    Fin.forall_iff_succAbove (Fin.last k), Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove]

/-- Fubini on a box with the last coordinate split off. -/
theorem lintegral_openBox_insertLast {k : ℕ} {α β : ℝ} {a b : Fin k → ℝ} {H : (Fin (k + 1) → ℝ)
    → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ y in (openBox a b : Set (Fin k → ℝ)), ∫⁻ t in Ioo α β, H (Fin.insertNth (Fin.last k) t y)
      = ∫⁻ x in (openBox (Fin.insertNth (Fin.last k) α a) (Fin.insertNth (Fin.last k) β b) :
          Set (Fin (k + 1) → ℝ)), H x := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)
  have hmp : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
  have hpre : e ⁻¹' (Ioo α β ×ˢ (openBox a b : Set (Fin k → ℝ))) =
      (openBox (Fin.insertNth (Fin.last k) α a) (Fin.insertNth (Fin.last k) β b) :
        Set (Fin (k + 1) → ℝ)) := by
    ext x
    have := insertLast_mem_openBox (x (Fin.last k)) α β (Fin.removeNth (Fin.last k) x) a b
    rw [Fin.insertNth_self_removeNth] at this
    rw [this]
    rfl
  have hmp' := hmp.restrict_preimage (s := Ioo α β ×ˢ (openBox a b : Set (Fin k → ℝ)))
    (measurableSet_Ioo.prod (openBox a b).isOpen.measurableSet)
  rw [hpre, Measure.volume_eq_prod, ← Measure.prod_restrict] at hmp'
  have h1 := hmp'.lintegral_comp_emb e.measurableEmbedding (fun p => H (e.symm p))
  simp only [MeasurableEquiv.symm_apply_apply] at h1
  rw [h1, lintegral_prod_symm (fun p => H (e.symm p))
    ((hH.comp e.symm.measurable).aemeasurable)]
  rfl

end

section

open MeasureTheory Filter Topology
open Set Metric
open scoped ENNReal NNReal

/-- The Lipschitz image bound for the normalized Hausdorff measure. -/
theorem hausdorffMeasure_image_le_mul {X Y : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X]
    [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} {K : ℝ≥0} {S : Set X}
    (hf : LipschitzOnWith K f S) (d : ℕ) :
    (μHE[d] : Measure Y) (f '' S) ≤ (K : ℝ≥0∞) ^ d * (μHE[d] : Measure X) S := by
  rw [Measure.euclideanHausdorffMeasure_def, Measure.euclideanHausdorffMeasure_def,
    smul_apply, smul_apply, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, mul_comm ((K : ℝ≥0∞) ^ d), mul_assoc]
  gcongr
  simpa using hf.hausdorffMeasure_image_le (d := (d : ℝ)) (Nat.cast_nonneg d)

end

section

open MeasureTheory
open scoped ContDiff NNReal
open Set Filter Topology
open scoped ENNReal

/-- Membership of `(y, t)` in the cube `(-1, 1)^(k+1)`. -/
theorem insertLast_mem_openCube {k : ℕ} (t : ℝ) (y : Fin k → ℝ) :
    (Fin.insertNth (Fin.last k) t y : Fin (k + 1) → ℝ) ∈
        (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)) ↔
      t ∈ Ioo (-1 : ℝ) 1 ∧ y ∈ (cubeFace k : Set (Fin k → ℝ)) := by
  simp only [cubeFace, openBox, TopologicalSpace.Opens.coe_mk, Set.mem_pi, Set.mem_univ,
    true_imp_iff, Fin.forall_iff_succAbove (Fin.last k), Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove]

/-- Inserting a zero last coordinate preserves Euclidean length. -/
theorem len_insertLast_zero {k : ℕ} (y : Fin k → ℝ) :
    len (Fin.insertNth (Fin.last k) (0 : ℝ) y : Fin (k + 1) → ℝ) = len y := by
  unfold len dot
  rw [Fin.sum_univ_succAbove _ (Fin.last k)]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_zero, zero_add]

end

section

open MeasureTheory Filter Topology
open Set Metric
open scoped ENNReal NNReal

/-- Lebesgue measure on `Fin k → ℝ` is the Euclidean Hausdorff measure of the image. -/
theorem hausdorffMeasure_toLp_image {k : ℕ} (X : Set (Fin k → ℝ)) :
    (μHE[k] : Measure (EuclideanSpace ℝ (Fin k))) (WithLp.toLp 2 '' X) = volume X := by
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  change volume ((MeasurableEquiv.toLp 2 (Fin k → ℝ)) '' X) = _
  rw [MeasurableEquiv.image_eq_preimage_symm]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin k)).measure_preimage_equiv _

/-- On the part of the frontier covered by a boundary chart, the surface measure is at most
`A^k` times the chart image of Lebesgue measure on the face. -/
theorem surfaceMeasure_restrict_le_map {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)) (A : ℝ≥0)
    (hsrc : Ψ.source =
      (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)))
    (hlip : LipPair Ψ A A)
    (hface : ⇑Ψ '' ((openBox (n := k + 1) (fun _ => -1) (fun _ => 1) :
        Set (Fin (k + 1) → ℝ)) ∩ {y | y (Fin.last k) = 0}) =
      Ψ.target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ))) :
    ∃ g' : (Fin k → ℝ) → (Fin (k + 1) → ℝ), Measurable g' ∧
      (∀ y ∈ (cubeFace k : Set (Fin k → ℝ)), g' y = Ψ (Fin.insertNth (Fin.last k) 0 y)) ∧
      (surfaceMeasure Ω).restrict Ψ.target ≤
        ((A : ℝ≥0∞) ^ k) • (volume.restrict (cubeFace k : Set (Fin k → ℝ))).map g' := by
  classical
  set D : Set (Fin k → ℝ) := (cubeFace k : Set (Fin k → ℝ)) with hD
  have hDm : MeasurableSet D := (cubeFace k).isOpen.measurableSet
  set ι : (Fin k → ℝ) → (Fin (k + 1) → ℝ) := fun y => Fin.insertNth (Fin.last k) 0 y with hι
  have hιc : Continuous ι := Continuous.finInsertNth (Fin.last k) continuous_const continuous_id
  have hιD : ∀ y ∈ D, ι y ∈ Ψ.source := fun y hy => by
    rw [hsrc]; exact (insertLast_mem_openCube 0 y).2 ⟨⟨by norm_num, by norm_num⟩, hy⟩
  set g : (Fin k → ℝ) → (Fin (k + 1) → ℝ) := fun y => Ψ (ι y) with hg
  have hgc : ContinuousOn g D := Ψ.continuousOn.comp hιc.continuousOn hιD
  set g' : (Fin k → ℝ) → (Fin (k + 1) → ℝ) := D.piecewise g fun _ => 0 with hg'
  have hg'm : Measurable g' := hgc.measurable_piecewise continuousOn_const hDm
  have hgg' : ∀ y ∈ D, g' y = g y := fun y hy => by simp [hg', hy]
  refine ⟨g', hg'm, hgg', ?_⟩
  have hF : Ψ.target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ)) ⊆ g '' D := by
    rw [← hface]
    rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩
    have hx' : (Fin.insertNth (Fin.last k) (x (Fin.last k)) (Fin.removeNth (Fin.last k) x) :
        Fin (k + 1) → ℝ) ∈ (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) :
          Set (Fin (k + 1) → ℝ)) := by
      rwa [Fin.insertNth_self_removeNth]
    refine ⟨Fin.removeNth (Fin.last k) x, ((insertLast_mem_openCube _ _).1 hx').2, ?_⟩
    change Ψ (Fin.insertNth (Fin.last k) 0 (Fin.removeNth (Fin.last k) x)) = Ψ x
    rw [show (0 : ℝ) = x (Fin.last k) from hx0.symm, Fin.insertNth_self_removeNth]
  set G : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin (k + 1)) :=
    fun z => WithLp.toLp 2 (g (WithLp.ofLp z)) with hG
  have hGlip : LipschitzOnWith A G (WithLp.toLp 2 '' D) := by
    refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => ?_
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨y', hy', rfl⟩ := hz'
    rw [dist_eq_norm, dist_eq_norm, hG]
    simp only [← WithLp.toLp_sub, ← PLaplace.len_eq_euclideanNorm]
    calc len (g y - g y') ≤ A * len (ι y - ι y') := hlip.1 _ (hιD y hy) _ (hιD y' hy')
      _ = A * len (y - y') := by rw [hι, insertLast_zero_sub, len_insertLast_zero]
  rw [Measure.le_iff]
  intro E hE
  rw [Measure.restrict_apply hE, smul_apply, Measure.map_apply hg'm hE,
    Measure.restrict_apply' hDm, smul_eq_mul, surfaceMeasure,
    Measure.restrict_apply (hE.inter Ψ.open_target.measurableSet),
    Measure.map_apply (PiLp.continuous_ofLp 2 _).measurable
      ((hE.inter Ψ.open_target.measurableSet).inter isClosed_frontier.measurableSet)]
  simp only [Nat.add_sub_cancel]
  have hsub : WithLp.ofLp ⁻¹' (E ∩ Ψ.target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ))) ⊆
      G '' (WithLp.toLp 2 '' (g' ⁻¹' E ∩ D)) := by
    intro x hx
    obtain ⟨⟨hxE, hxt⟩, hxf⟩ := hx
    obtain ⟨y, hy, hyx⟩ := hF ⟨hxt, hxf⟩
    refine ⟨WithLp.toLp 2 y, ⟨y, ⟨?_, hy⟩, rfl⟩, ?_⟩
    · change g' y ∈ E
      rw [hgg' y hy, hyx]; exact hxE
    · rw [hG]
      simp only [hyx, WithLp.toLp_ofLp]
  calc (μHE[k] : Measure (EuclideanSpace ℝ (Fin (k + 1))))
        (WithLp.ofLp ⁻¹' (E ∩ Ψ.target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ))))
      ≤ (μHE[k] : Measure (EuclideanSpace ℝ (Fin (k + 1))))
          (G '' (WithLp.toLp 2 '' (g' ⁻¹' E ∩ D))) := measure_mono hsub
    _ ≤ (A : ℝ≥0∞) ^ k * (μHE[k] : Measure (EuclideanSpace ℝ (Fin k)))
          (WithLp.toLp 2 '' (g' ⁻¹' E ∩ D)) :=
        hausdorffMeasure_image_le_mul (hGlip.mono (Set.image_mono Set.inter_subset_right)) k
    _ = (A : ℝ≥0∞) ^ k * volume (g' ⁻¹' E ∩ D) := by rw [hausdorffMeasure_toLp_image]

end

section

open MeasureTheory
open scoped ContDiff NNReal
open Set Filter Topology
open scoped ENNReal

/-- On the part of the frontier covered by a boundary chart, the surface measure is at most
`A^k` times the chart image of Lebesgue measure on the face. -/
theorem surfaceMeasure_lintegral_le {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)) (A : ℝ≥0)
    (hsrc : Ψ.source =
      (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)))
    (hlip : LipPair Ψ A A)
    (hface : ⇑Ψ '' ((openBox (n := k + 1) (fun _ => -1) (fun _ => 1) :
        Set (Fin (k + 1) → ℝ)) ∩ {y | y (Fin.last k) = 0}) =
      Ψ.target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ)))
    (h : (Fin (k + 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ x in Ψ.target, h x ∂surfaceMeasure Ω ≤
      (A : ℝ≥0∞) ^ k * ∫⁻ y in (cubeFace k : Set (Fin k → ℝ)),
        h (Ψ (Fin.insertNth (Fin.last k) 0 y)) := by
  obtain ⟨g, hg, hEq, hle⟩ := surfaceMeasure_restrict_le_map Ω Ψ A hsrc hlip hface
  let D := (cubeFace k : Set (Fin k → ℝ))
  calc ∫⁻ x in Ψ.target, h x ∂surfaceMeasure Ω
      ≤ ∫⁻ x, h x ∂(((A : ℝ≥0∞) ^ k) • (volume.restrict D).map g) :=
        lintegral_mono' hle le_rfl
    _ = (A : ℝ≥0∞) ^ k * ∫⁻ x, h x ∂((volume.restrict D).map g) := lintegral_smul_measure _ _
    _ ≤ (A : ℝ≥0∞) ^ k * ∫⁻ y in D, h (g y) := by
        gcongr
        exact lintegral_map_le h hg.aemeasurable
    _ = (A : ℝ≥0∞) ^ k * ∫⁻ y in D, h (Ψ (Fin.insertNth (Fin.last k) 0 y)) := by
        congr 1
        exact setLIntegral_congr_fun (cubeFace k).isOpen.measurableSet
          fun y hy => congrArg h (hEq y hy)

end

end PLaplace

end
