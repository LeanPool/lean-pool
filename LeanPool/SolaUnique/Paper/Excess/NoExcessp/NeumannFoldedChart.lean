/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.NoExcessp.NeumannInterior
import all LeanPool.SolaUnique.Paper.Excess.NoExcessp.NeumannInterior
import all LeanPool.SolaUnique.Paper.Excess.NoExcessp.FoldedTruncationRepresentative
public import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.NullPreimage
public import LeanPool.SolaUnique.Library.Geometry.ChartPullback.Sobolev
import all LeanPool.SolaUnique.Paper.Excess.NoExcessp.Step2
import all LeanPool.SolaUnique.Paper.Excess.NoExcessp.DirichletBallEstimate
public import LeanPool.SolaUnique.Paper.Excess.NoExcessp.FoldedTruncationRepresentative
public import LeanPool.SolaUnique.Paper.Prelim.CapEquiv.PolarMaps
public import LeanPool.SolaUnique.Paper.Pure.Foldlem
public import LeanPool.SolaUnique.Library.Common.Potential.SobolevPairing
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
import all LeanPool.SolaUnique.Paper.Pure.BPsi

/-! # No Excessp: Neumann Folded Chart -/

public section

open MeasureTheory Filter Topology
open scoped ContDiff NNReal

namespace PLaplace.Paper.no_excessp

variable {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
  {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
  {p : ℝ} [Fact (1 ≤ p)] {hp : 2 < p} {hpn : p < ((k + 1 : ℕ) : ℝ)}
  {ν Λ : ℝ} {hν : 0 < ν} {hνΛ : ν < Λ}

private def cube (k : ℕ) : TopologicalSpace.Opens (Fin (k + 1) → ℝ) :=
  openBox (fun _ => -1) (fun _ => 1)

private def patch (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)) :=
  Ψ.target ∩ closure (Ω : Set (Fin (k + 1) → ℝ))

private def patchOpen (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)) :
    TopologicalSpace.Opens (Fin (k + 1) → ℝ) :=
  ⟨Ψ.target ∩ (Ω : Set (Fin (k + 1) → ℝ)), Ψ.open_target.inter Ω.isOpen⟩

private theorem patch_open_eq :
    (patchOpen Ω Ψ : Set (Fin (k + 1) → ℝ)) = patch Ω Ψ ∩ (Ω : Set (Fin (k + 1) → ℝ)) :=
  Set.Subset.antisymm (fun _ h => ⟨⟨h.1, subset_closure h.2⟩, h.2⟩) (fun _ h => ⟨h.1.1, h.2⟩)

private theorem full_patch (hΨ : IsBoundaryChart Ω Ψ) : IsFoldPatch Ω Ψ (patch Ω Ψ) :=
  ⟨hΨ, Set.Subset.rfl, Ψ.target, Ψ.open_target, rfl⟩

private theorem cube_bounded (k : ℕ) : Bornology.IsBounded (cube k : Set (Fin (k + 1) → ℝ)) := by
  refine (Metric.isBounded_ball (x := (0 : Fin (k + 1) → ℝ)) (r := 1)).subset ?_
  intro y hy
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
  intro i
  rw [Real.norm_eq_abs, abs_lt]
  exact hy i (Set.mem_univ _)

private theorem fold_cube (hΨ : IsBoundaryChart Ω Ψ) :
    (cube k : Set (Fin (k + 1) → ℝ)) = foldedPatch Ω Ψ (patch Ω Ψ) (full_patch hΨ) := by
  have hs : Ψ.source = (cube k : Set (Fin (k + 1) → ℝ)) := hΨ.1
  have hr : reflectLast ⁻¹' (cube k : Set (Fin (k + 1) → ℝ)) = cube k := X8_reflect_box
  have hr' (y) (hy : y ∈ (cube k : Set (Fin (k + 1) → ℝ))) :
      reflectLast y ∈ (cube k : Set (Fin (k + 1) → ℝ)) :=
    show y ∈ reflectLast ⁻¹' (cube k : Set (Fin (k + 1) → ℝ)) from hr.symm ▸ hy
  ext y
  rw [mem_foldedPatch_iff]
  constructor
  · intro hy
    have hu : foldUpper y ∈ Ψ.source := by
      rw [hs]
      unfold foldUpper
      split_ifs
      exacts [hy, hr' _ hy]
    exact ⟨Ψ (foldUpper y), ⟨Ψ.map_source hu, (chart_mem_closure_iff hΨ hu).mpr
      (foldUpper_nonneg _)⟩, Ψ.left_inv hu⟩
  · rintro ⟨x, hx, h⟩
    have hu : foldUpper y ∈ (cube k : Set (Fin (k + 1) → ℝ)) := by
      rw [← h, ← hs]
      exact Ψ.map_target hx.1
    unfold foldUpper at hu
    split_ifs at hu
    · exact hu
    · simpa only [X4_reflectLast_reflectLast] using hr' _ hu

private def window (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)) :
    Set ↥(closure (Ω : Set (Fin (k + 1) → ℝ))) := Subtype.val ⁻¹' Ψ.target

private theorem window_eq : window Ω Ψ = Subtype.val ⁻¹' patch Ω Ψ :=
  Set.Subset.antisymm (fun x hx => ⟨hx, x.property⟩) fun _ hx => hx.1

private noncomputable def lowerMap (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (μ : Measure ↥(closure (Ω : Set (Fin (k + 1) → ℝ)))) : Measure (Fin (k + 1) → ℝ) :=
  (μ.restrict (window Ω Ψ)).map (foldInverse Ω Ψ (patch Ω Ψ))

private noncomputable def folded (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (μ : Measure ↥(closure (Ω : Set (Fin (k + 1) → ℝ)))) : Measure (Fin (k + 1) → ℝ) :=
  lowerMap Ω Ψ μ + (lowerMap Ω Ψ μ).map reflectLast

private instance lowerMap_fin (μ : Measure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))))
    [IsFiniteMeasure μ] : IsFiniteMeasure (lowerMap Ω Ψ μ) := by
  unfold lowerMap
  infer_instance

private instance folded_fin (μ : Measure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))))
    [IsFiniteMeasure μ] : IsFiniteMeasure (folded Ω Ψ μ) := by
  unfold folded
  infer_instance

private theorem lower_apply (hΨ : IsBoundaryChart Ω Ψ)
    (μ : Measure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))))
    {E : Set (Fin (k + 1) → ℝ)} (hE : MeasurableSet E) :
    lowerMap Ω Ψ μ E = μ (Subtype.val ⁻¹' (Ψ.target ∩ Ψ.symm ⁻¹' E)) := by
  have hf := measurable_foldInverse (full_patch hΨ)
  rw [lowerMap, Measure.map_apply hf hE, Measure.restrict_apply (hf hE)]
  congr 1
  ext x
  constructor
  · rintro ⟨he, hx⟩
    have h : (x : Fin (k + 1) → ℝ) ∈ patch Ω Ψ := ⟨hx, x.property⟩
    exact ⟨hx, by simpa only [Set.mem_preimage, foldInverse, ite_eq_left h] using he⟩
  · rintro ⟨hx, he⟩
    have h : (x : Fin (k + 1) → ℝ) ∈ patch Ω Ψ := ⟨hx, x.property⟩
    exact ⟨by simpa only [Set.mem_preimage, foldInverse, ite_eq_left h] using he, hx⟩

private theorem folded_mono (hΨ : IsBoundaryChart Ω Ψ)
    {μ ν : Measure ↥(closure (Ω : Set (Fin (k + 1) → ℝ)))} (h : μ ≤ ν) :
    folded Ω Ψ μ ≤ folded Ω Ψ ν := by
  have he : lowerMap Ω Ψ μ ≤ lowerMap Ω Ψ ν :=
    map_le (Measure.restrict_mono Set.Subset.rfl h) (measurable_foldInverse (full_patch hΨ))
  exact add_le_add he (map_le he X4_continuous_reflectLast.measurable)

-- Each sheet sees a relatively open preimage. This gives the open-set
-- inequality even when the limiting measure charges the reflecting face.
private theorem folded_open (hΨ : IsBoundaryChart Ω Ψ)
    {b : ℕ → FiniteMeasure ↥(closure (Ω : Set (Fin (k + 1) → ℝ)))}
    {B : FiniteMeasure ↥(closure (Ω : Set (Fin (k + 1) → ℝ)))}
    (hb : Tendsto b atTop (𝓝 B)) (E : Set (Fin (k + 1) → ℝ)) (hE : IsOpen E) :
    folded Ω Ψ B E ≤ atTop.liminf (fun j => folded Ω Ψ (b j) E) := by
  have h (A : Set (Fin (k + 1) → ℝ)) (ha : IsOpen A) :
      lowerMap Ω Ψ B A ≤ atTop.liminf (fun j => lowerMap Ω Ψ (b j) A) := by
    simp only [lower_apply hΨ _ ha.measurableSet]
    exact open_mass isClosed_closure hb
      ((Ψ.isOpen_inter_preimage_symm ha).preimage continuous_subtype_val)
  simp only [folded, add_apply,
    Measure.map_apply X4_continuous_reflectLast.measurable hE.measurableSet]
  refine (add_le_add (h E hE) (h _ (hE.preimage X4_continuous_reflectLast))).trans ?_
  simp only [liminf_eq_iSup_iInf_of_nat]
  rw [ENNReal.iSup_add]
  refine iSup_le fun i => ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun j => le_iSup_of_le (max i j) (le_iInf₂ fun m hm => ?_)
  exact add_le_add (iInf₂_le m ((le_max_left _ _).trans hm))
    (iInf₂_le m ((le_max_right _ _).trans hm))

private theorem signed_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : Measurable f) (μ : Measure X) [IsFiniteMeasure μ] :
    μ.toSignedMeasure.map f = (μ.map f).toSignedMeasure := by
  refine VectorMeasure.ext fun E hE => ?_
  rw [VectorMeasure.map_apply _ hf hE, Measure.toSignedMeasure_apply_measurable (hf hE),
    Measure.toSignedMeasure_apply_measurable hE, measureReal_def, measureReal_def,
        Measure.map_apply hf hE]

private theorem signed_map_sub {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : Measurable f) (μ ν : SignedMeasure X) :
    (μ - ν).map f = μ.map f - ν.map f := by
  refine VectorMeasure.ext fun E hE => ?_
  simp only [FunLike.coe_sub, Pi.sub_apply, VectorMeasure.map_apply _ hf hE]

private theorem signed_fold (hΨ : IsBoundaryChart Ω Ψ)
    (μ : Measure ↥(closure (Ω : Set (Fin (k + 1) → ℝ)))) [IsFiniteMeasure μ] :
    foldMeasure Ω Ψ (patch Ω Ψ) (full_patch hΨ) μ.toSignedMeasure =
      (folded Ω Ψ μ).toSignedMeasure := by
  have hm : MeasurableSet (Subtype.val ⁻¹' patch Ω Ψ : Set ↥(closure (Ω : Set (Fin (k + 1) →
      ℝ)))) := (foldPatch_measurableSet (full_patch hΨ)).preimage measurable_subtype_coe
  unfold folded
  rw [Measure.toSignedMeasure_add]
  unfold foldMeasure lowerMap
  simp only [window_eq, VectorMeasure.restrict_toSignedMeasure hm]
  have h := signed_map (measurable_foldInverse (full_patch hΨ))
    (μ.restrict (Subtype.val ⁻¹' patch Ω Ψ))
  unfold foldInverse at *
  rw [h, signed_map X4_continuous_reflectLast.measurable]

private theorem signed_fold_sub (hΨ : IsBoundaryChart Ω Ψ)
    (μ ν : Measure ↥(closure (Ω : Set (Fin (k + 1) → ℝ)))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    foldMeasure Ω Ψ (patch Ω Ψ) (full_patch hΨ) (μ.toSignedMeasure - ν.toSignedMeasure) =
      (folded Ω Ψ μ).toSignedMeasure - (folded Ω Ψ ν).toSignedMeasure := by
  rw [← signed_fold hΨ μ, ← signed_fold hΨ ν]
  have h := measurable_foldInverse (full_patch hΨ)
  unfold foldInverse at h
  simp only [foldMeasure, VectorMeasure.restrict_sub, signed_map_sub h,
    signed_map_sub X4_continuous_reflectLast.measurable]
  abel

private theorem folded_diffuse (d : TData .neumann Ω p hp hpn ν Λ hν hνΛ)
    (hΨ : IsBoundaryChart Ω Ψ)
    {μ : Measure ↥(closure (Ω : Set (Fin (k + 1) → ℝ)))} [IsFiniteMeasure μ]
    (hd : NoCharge p μ) : diffuse p (folded Ω Ψ μ) := by
  have H := (foldlem.capacity Ω d.hΩb d.hΩL p hp hpn Ψ (patch Ω Ψ) (full_patch hΨ)
    (cube k) (fold_cube hΨ)).2.1 μ.toSignedMeasure
  rw [signed_fold hΨ, SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure,
    SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure] at H
  exact H (fun E hE he => measure_mono_null Set.inter_subset_left (hd E hE he))

private theorem folded_pull (hp : 2 < p) (hpn : p < ((k + 1 : ℕ) : ℝ))
    (hΨ : IsBoundaryChart Ω Ψ)
    {μ ν : Measure ↥(closure (Ω : Set (Fin (k + 1) → ℝ)))}
    (h : LocalConclusion (cube k) p (folded Ω Ψ μ) (folded Ω Ψ ν)) :
    PatchConclusion p μ ν (window Ω Ψ) := by
  have hf := measurable_foldInverse (full_patch hΨ)
  have he (x : ↥(closure (Ω : Set (Fin (k + 1) → ℝ)))) (hx : x ∈ window Ω Ψ) :
      foldInverse Ω Ψ (patch Ω Ψ) x = Ψ.symm x :=
    ite_eq_left (show (x : Fin (k + 1) → ℝ) ∈ patch Ω Ψ from ⟨hx, x.property⟩)
  have hl (ρ : Measure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))))
      (E : Set (Fin (k + 1) → ℝ)) (hE : MeasurableSet E) (hz : folded Ω Ψ ρ E = 0) :
      ρ (window Ω Ψ ∩ foldInverse Ω Ψ (patch Ω Ψ) ⁻¹' E) = 0 := by
    have hu : lowerMap Ω Ψ ρ E = 0 :=
      nonpos_iff_eq_zero.mp ((show lowerMap Ω Ψ ρ E ≤ folded Ω Ψ ρ E from le_self_add).trans_eq hz)
    rwa [lowerMap, Measure.map_apply hf hE, Measure.restrict_apply (hf hE), Set.inter_comm] at hu
  refine pull_local h (Ψ.open_target.measurableSet.preimage measurable_subtype_coe)
    (foldInverse Ω Ψ (patch Ω Ψ)) hf ?_ ?_ (hl μ) (hl ν)
  · intro x hx
    rw [he x hx, ← (show Ψ.source = (cube k : Set (Fin (k + 1) → ℝ)) from hΨ.1)]
    exact Ψ.map_target hx
  · intro N _ hN
    obtain ⟨L, M, hL⟩ := hΨ.2.1
    have hpN := ((lem_cap_equiv.polar_maps.{0} hp hpn).2.2.2 Ψ L M hL).2
      (N ∩ Ψ.source) Set.inter_subset_right (isPolar_mono Set.inter_subset_left hN)
    refine isPolar_mono ?_ hpN
    rintro _ ⟨x, ⟨hx, hy⟩, rfl⟩
    exact ⟨Ψ.symm x, ⟨he x hx ▸ (show foldInverse Ω Ψ (patch Ω Ψ) x ∈ N from hy),
      Ψ.map_target hx⟩, Ψ.right_inv hx⟩

private theorem folded_mass (hΨ : IsBoundaryChart Ω Ψ)
    {μ : Measure ↥(closure (Ω : Set (Fin (k + 1) → ℝ)))} {M : ℝ}
    (h : μ Set.univ ≤ ENNReal.ofReal (2 * M)) :
    folded Ω Ψ μ Set.univ ≤ ENNReal.ofReal (4 * M) := by
  have he : lowerMap Ω Ψ μ Set.univ ≤ ENNReal.ofReal (2 * M) := by
    rw [lower_apply hΨ _ MeasurableSet.univ]
    exact (measure_mono (Set.subset_univ _)).trans h
  rw [folded, add_apply, Measure.map_apply X4_continuous_reflectLast.measurable
    MeasurableSet.univ, Set.preimage_univ]
  refine (add_le_add he he).trans_eq ?_
  rcases le_total M 0 with hM | hM
  · rw [ENNReal.ofReal_of_nonpos (by linarith : 2 * M ≤ 0),
      ENNReal.ofReal_of_nonpos (by linarith : 4 * M ≤ 0), zero_add]
  · rw [← ENNReal.ofReal_add (by linarith) (by linarith), show 2 * M + 2 * M = 4 * M by ring]

private theorem folded_null (hΨ : IsBoundaryChart Ω Ψ)
    {μ : Measure ↥(closure (Ω : Set (Fin (k + 1) → ℝ)))}
    {A : Set (Fin (k + 1) → ℝ)} (ha : MeasurableSet A) (hz : μ (Subtype.val ⁻¹' A) = 0) :
    folded Ω Ψ μ ((cube k : Set (Fin (k + 1) → ℝ)) ∩ {y | Ψ (foldUpper y) ∈ A}) = 0 := by
  let E := (cube k : Set (Fin (k + 1) → ℝ)) ∩ {y | Ψ (foldUpper y) ∈ A}
  have hm : MeasurableSet E := by
    have hc : Continuous (fun x : ↥(cube k : Set (Fin (k + 1) → ℝ)) => Ψ (foldUpper x)) := by
      apply Ψ.continuousOn.comp_continuous (continuous_foldUpper.comp continuous_subtype_val)
      intro x
      obtain ⟨z, hz', he⟩ := (mem_foldedPatch_iff (full_patch hΨ) x).mp
        (fold_cube hΨ ▸ x.property)
      rw [Function.comp_apply, ← he]
      exact Ψ.map_target hz'.1
    have he := (MeasurableEmbedding.subtype_coe (cube k).isOpen.measurableSet).measurableSet_image'
      (hc.measurable ha)
    convert he using 1
    ext x
    exact ⟨fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact ⟨y.property, hy⟩⟩
  have H (x : ↥(closure (Ω : Set (Fin (k + 1) → ℝ)))) (hx : (x : Fin (k + 1) → ℝ) ∈ Ψ.target) :
      Ψ (foldUpper (Ψ.symm x)) = x := by
    have hp := chart_inv_nonneg (full_patch hΨ)
      (Set.mem_image_of_mem Ψ.symm (show (x : Fin (k + 1) → ℝ) ∈ patch Ω Ψ from ⟨hx, x.property⟩))
    rw [foldUpper, ite_eq_left hp, Ψ.right_inv hx]
  change folded Ω Ψ μ E = 0
  rw [folded, add_apply, Measure.map_apply X4_continuous_reflectLast.measurable hm,
    lower_apply hΨ _ hm, lower_apply hΨ _ (X4_continuous_reflectLast.measurable hm)]
  refine add_eq_zero.mpr ⟨measure_mono_null ?_ hz, measure_mono_null ?_ hz⟩
  · intro x hx
    have h : Ψ (foldUpper (Ψ.symm x)) ∈ A := hx.2.2
    rwa [H x hx.1] at h
  · intro x hx
    have h : Ψ (foldUpper (reflectLast (Ψ.symm x))) ∈ A := hx.2.2
    rwa [foldUpper_reflect, H x hx.1] at h

private theorem folded_sink (d : TData .neumann Ω p hp hpn ν Λ hν hνΛ)
    (hΨ : IsBoundaryChart Ω Ψ)
    {μ : Measure ↥(closure (Ω : Set (Fin (k + 1) → ℝ)))} [IsFiniteMeasure μ]
    {M : ℝ} (hb : μ Set.univ ≤ ENNReal.ofReal (2 * M)) (hd : NoCharge p μ)
    {wt : (Fin (k + 1) → ℝ) → ℝ}
    (he : QuasiEverywhereOn p (cube k : Set (Fin (k + 1) → ℝ))
      (fun y => wt y = foldFunction Ω Ψ (patch Ω Ψ) (full_patch hΨ) d.ut y))
    {A : Set ℝ} (ha : MeasurableSet A)
    (hz : μ {x | d.ut (x : Fin (k + 1) → ℝ) ∈ A} = 0) :
    SinkOn (cube k) p (4 * M) {y | wt y ∈ A} (folded Ω Ψ μ) := by
  have hf := folded_diffuse d hΨ hd
  refine ⟨folded_mass hΨ hb, hf, ?_⟩
  obtain ⟨N, hN, hm, hpN⟩ := Capacity.exists_polar_borel_superset (one_lt_two.trans hp) he
  refine measure_mono_null ?_ (measure_union_null (hf N hm hpN)
    (folded_null hΨ (d.hutm ha) hz))
  intro y hy
  by_cases hn : y ∈ N
  · exact .inl hn
  have hu : wt y = foldFunction Ω Ψ (patch Ω Ψ) (full_patch hΨ) d.ut y :=
    by_contra fun h => hn (hN ⟨hy.1, h⟩)
  have heq : wt y = d.ut (Ψ (foldUpper y)) := by
    rw [hu, foldFunction, ite_eq_left (show y ∈ foldedPatch Ω Ψ (patch Ω Ψ) (full_patch hΨ)
      from (fold_cube hΨ) ▸ hy.1)]
    unfold foldUpper
    split_ifs <;> rfl
  refine .inr ⟨hy.1, ?_⟩
  change d.ut (Ψ (foldUpper y)) ∈ A
  rw [← heq]
  exact hy.2

-- Build the energy pairing on the entire Neumann space, then identify it
-- on smooth tests by first cutting them off outside the closure.
private theorem flux_dual {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℝ)}
    (hp1 : 1 < p) {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : MemLp F (ENNReal.ofReal (p / (p - 1))) (volume.restrict (U : Set (Fin n → ℝ)))) :
    ∃ L : StrongDual ℝ (SobolevSpace U p), ∀ z : SobolevSpace U p,
      Integrable (fun x => dot (F x) (WithLp.ofLp (z.grad x)))
        (volume.restrict (U : Set (Fin n → ℝ))) ∧
      ∫ x in (U : Set (Fin n → ℝ)), dot (F x) (WithLp.ofLp (z.grad x)) = L z := by
  have : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal (p / (p - 1))) 1 :=
    (Real.HolderConjugate.conjExponent hp1).ennrealOfReal
  have hi (i : Fin n) : MemLp (fun x => F x i) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (U : Set (Fin n → ℝ))) :=
    hF.norm.mono' ((continuous_apply i).comp_aestronglyMeasurable hF.aestronglyMeasurable)
      (ae_of_all _ fun x => norm_le_pi_norm (F x) i)
  choose L hL using fun i => exists_grad_functional (W := U) hp1 i (hi i)
  refine ⟨∑ i, L i, fun z => ?_⟩
  have hint (i : Fin n) : Integrable (fun x => z.grad x i * F x i)
      (volume.restrict (U : Set (Fin n → ℝ))) :=
    memLp_one_iff_integrable.mp (MemLp.of_bilin (fun a c : ℝ => a * c) 1
      (memLp_gradCoord z i) (hi i) continuous_mul
      (.of_forall fun x => by rw [nnNorm_mul, one_mul]))
  have he : (fun x => dot (F x) (WithLp.ofLp (z.grad x))) =
      fun x => ∑ i, z.grad x i * F x i := by
    funext x
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [he, integral_finsetSum _ (fun i _ => hint i), sum_apply]
  exact ⟨integrable_finsetSum _ (fun i _ => hint i), Finset.sum_congr rfl fun i _ => (hL i z).symm⟩

private theorem signed_difference {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : X → ℝ} (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    (μ.toSignedMeasure - ν.toSignedMeasure).Integrable f ∧
      (∫ᵛ x, f x ∂<•(μ.toSignedMeasure - ν.toSignedMeasure)) =
        (∫ x, f x ∂μ) - ∫ x, f x ∂ν := by
  obtain ⟨C, hC⟩ := hb
  have h (s : SignedMeasure X) : s.Integrable f := by
    rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
    exact Integrable.of_bound hf.aestronglyMeasurable C (.of_forall hC)
  refine ⟨h _, ?_⟩
  rw [VectorMeasure.integral_sub_vectorMeasure (h _) (h _),
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]

private theorem smooth_pairing {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℝ)}
    (hb : Bornology.IsBounded (U : Set (Fin n → ℝ))) (hd : IsLipschitzDomain (U : Set (Fin n → ℝ)))
    (μ ν : Measure ↥(Problem.neumann.carrier U)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (F : (Fin n → ℝ) → (Fin n → ℝ))
    (L : StrongDual ℝ (SobolevSpace U p))
    (hL : ∀ v : SobolevSpace U p, ∫ x in (U : Set (Fin n → ℝ)), dot (F x) (WithLp.ofLp (v.grad
        x)) = L v)
    (h : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x in (U : Set (Fin n → ℝ)), dot (F x) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
        (∫ x, φ (x : Fin n → ℝ) ∂μ) - ∫ x, φ (x : Fin n → ℝ) ∂ν) :
    IsEnergyPairing .neumann U hb hd p (μ.toSignedMeasure - ν.toSignedMeasure)
      (L.comp (Problem.neumann.testSubmodule U p).subtypeL) := by
    intro φ hφ
    change ContDiff ℝ ∞ φ at hφ
    obtain ⟨χ, hχ, hc, -, -, V, -, hV, -, h1⟩ :=
      exists_smooth_cutoff_eq_one isOpen_univ hb.isCompact_closure (Set.subset_univ _)
    let ψ := fun x => χ x * φ x
    have hψ : ContDiff ℝ ∞ ψ := hχ.mul hφ
    have hcψ : HasCompactSupport ψ := hc.mul_right
    have he (x) (hx : x ∈ closure (U : Set (Fin n → ℝ))) : ψ x = φ x := by
      rw [show ψ x = χ x * φ x from rfl, h1 x (hV hx), one_mul]
    obtain ⟨v, hv, hg⟩ := exists_sobolev_of_smooth_compactSupport (Ω := U) (r := p) hψ hcψ
    let w : ↥(Problem.neumann.testSubmodule U p) := ⟨v, Submodule.mem_top⟩
    refine ⟨w, hv.trans ((ae_restrict_mem U.isOpen.measurableSet).mono
      fun x hx => he x (subset_closure hx)), ?_⟩
    have he' : (fun x : ↥(Problem.neumann.carrier U) => φ (x : Fin n → ℝ)) =
        fun x : ↥(Problem.neumann.carrier U) => ψ (x : Fin n → ℝ) := funext fun x => (he x
            x.property).symm
    rw [he']
    obtain ⟨M, hM⟩ := hψ.continuous.bounded_above_of_compact_support hcψ
    obtain ⟨hi, hI⟩ := signed_difference μ ν
      (f := fun x : ↥(Problem.neumann.carrier U) => ψ (x : Fin n → ℝ))
          (hψ.continuous.measurable.comp (measurable_subtype_coe (p := fun x => x ∈
          Problem.neumann.carrier U)))
      ⟨M, fun x => hM x⟩
    refine ⟨hi, ?_⟩
    change L v = _
    refine (hL v).symm.trans (Eq.trans ?_ ((h ψ hψ hcψ).trans hI.symm))
    exact integral_congr_ae (hg.mono fun x hx => congrArg (dot (F x)) hx)

private theorem measure_of_pairing {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℝ)}
    {hb : Bornology.IsBounded (U : Set (Fin n → ℝ))} {hd : IsLipschitzDomain (U : Set (Fin n → ℝ))}
    {α : SignedMeasure ↥(Problem.neumann.carrier U)}
    {L : ↥(Problem.neumann.testSubmodule U p) →L[ℝ] ℝ}
    (h : IsEnergyPairing .neumann U hb hd p α L) : IsEnergyMeasure .neumann U hb p α := by
  let V := Problem.neumann.testSubmodule U p
  let iS : NormedSpace ℝ ↥V := inferInstance
  refine ⟨‖L‖, fun φ hφ => ?_⟩
  obtain ⟨v, hv, hi, he⟩ := h φ hφ
  refine ⟨v, hv, hi, ?_⟩
  rw [← he, ← Real.norm_eq_abs]
  exact @ContinuousLinearMap.le_opNorm ℝ ℝ ↥V ℝ _ _ _ _ iS _ _ _ L v

private theorem source_energy (d : TData .neumann Ω p hp hpn ν Λ hν hνΛ)
    {ℓ : ℕ} {t : ℝ} {ς : Measure ↥(Problem.neumann.carrier Ω)} (z : Sources d ℓ t ς)
    [IsFiniteMeasure z.pos] [IsFiniteMeasure z.neg] :
    let α := z.pos.toSignedMeasure - z.neg.toSignedMeasure
    IsEnergyMeasure .neumann Ω d.hΩb p α ∧
    SatisfiesEnergyEquation .neumann Ω d.hΩb d.hΩL p d.a α 0 z.Y := by
  intro α
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin (k + 1) → ℝ))) :=
    isFiniteMeasure_restrict.mpr d.hΩb.measure_lt_top.ne
  let Y : SobolevSpace Ω p := z.Y
  let F := fun x => d.a x (WithLp.ofLp (Y.grad x))
  have hF : MemLp F (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin (k + 1) → ℝ))) := by
    have H := memLp_flux (one_lt_two.trans hp) d.ha.1 d.ha.2 (memLp_const (1 : ℝ))
      (d.hgrowth.mono fun _ hx w => (hx w 0 0).1) (Lp.memLp Y.grad)
    exact (EuclideanSpace.equiv (Fin (k + 1)) ℝ).toContinuousLinearMap.comp_memLp' H
  obtain ⟨L, hL⟩ := flux_dual (one_lt_two.trans hp) hF
  let L' := L.comp (Problem.neumann.testSubmodule Ω p).subtypeL
  have hpair := smooth_pairing d.hΩb d.hΩL z.pos z.neg F L (fun v => (hL v).2)
    (fun φ hφ hc => (z.eqn φ hφ hc).2)
  refine ⟨measure_of_pairing hpair, L', hpair, fun v => ⟨(hL v).1, ?_⟩⟩
  exact (hL v).2.trans (add_zero (L' v)).symm

private theorem folded_equation (d : TData .neumann Ω p hp hpn ν Λ hν hνΛ)
    (hΨ : IsBoundaryChart Ω Ψ) {ℓ : ℕ} {t : ℝ} {ς : Measure ↥(Problem.neumann.carrier Ω)}
    (z : Sources d ℓ t ς) {g : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)}
    (hg : HasWeakGradient (cube k)
      (foldFunction Ω Ψ (patch Ω Ψ) (full_patch hΨ) ⇑(z.Y : SobolevSpace Ω p).value) g)
    (φ : (Fin (k + 1) → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (cube k : Set (Fin (k + 1) → ℝ))) :
    Integrable (fun y => dot (foldField Ω Ψ hΨ d.a y (g y))
      (fun i => fderiv ℝ φ y (Pi.single i 1))) (volume.restrict (cube k : Set (Fin (k + 1) → ℝ))) ∧
    ∫ y in (cube k : Set (Fin (k + 1) → ℝ)), dot (foldField Ω Ψ hΨ d.a y (g y))
        (fun i => fderiv ℝ φ y (Pi.single i 1)) =
      (∫ y, φ y ∂(folded Ω Ψ z.pos)) - ∫ y, φ y ∂(folded Ω Ψ z.neg) := by
  have := z.posfin
  have := z.negfin
  obtain ⟨hm, he⟩ := source_energy d z
  have hf := (foldlem Ω d.hΩb d.hΩc d.hΩL p hp hpn Ψ (patch Ω Ψ) (full_patch hΨ)
    (patchOpen Ω Ψ) patch_open_eq (cube k) (fold_cube hΨ)).2.2.2.2.2.2.1
  obtain ⟨hi, hI⟩ := (hf d.a Λ d.ha (d.hgrowth.mono fun _ hx w => (hx w 0 0).1)
    _ hm _ he).2 g hg φ hφ hc hs
  let μ : Measure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))) := z.pos
  let σ : Measure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))) := z.neg
  have hmμ : IsFiniteMeasure μ := z.posfin
  have hmσ : IsFiniteMeasure σ := z.negfin
  erw [signed_fold_sub hΨ μ σ] at hI
  refine ⟨hi, hI.trans ?_⟩
  exact (signed_difference (folded Ω Ψ μ) (folded Ω Ψ σ) hφ.continuous.measurable
    (hφ.continuous.bounded_above_of_compact_support hc)).2

private theorem common_lip (hΨ : IsBoundaryChart Ω Ψ) : ∃ L : ℝ≥0, LipPair Ψ L L := by
  obtain ⟨L, M, h, h'⟩ := hΨ.2.1
  refine ⟨max L M, fun x hx y hy => (h x hx y hy).trans ?_,
    fun x hx y hy => (h' x hx y hy).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left _ _)) (len_nonneg _)
  · exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_right _ _)) (len_nonneg _)

private theorem centered_fold (d : TData .neumann Ω p hp hpn ν Λ hν hνΛ)
    (hΨ : IsBoundaryChart Ω Ψ) {L : ℝ≥0} (hL : LipPair Ψ L L) (v M : ℝ) :
    ∃ v' M' : ℝ, ∀ b : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ),
      SatisfiesCenteredStructure Ω p hp hpn v M b →
      SatisfiesCenteredStructure (cube k) p hp hpn v' M' (foldField Ω Ψ hΨ b) := by
  obtain ⟨v', M', h⟩ := (foldlem Ω d.hΩb d.hΩc d.hΩL p hp hpn Ψ (patch Ω Ψ) (full_patch hΨ)
    (patchOpen Ω Ψ) patch_open_eq (cube k) (fold_cube hΨ)).2.2.2.1 v M L
  exact ⟨v', M', h Ω Ψ hΨ hL⟩

private theorem jet_fold (d : TData .neumann Ω p hp hpn ν Λ hν hνΛ)
    (hΨ : IsBoundaryChart Ω Ψ) {r : ℝ} {hr : 1 ≤ r}
    {f : (Fin (k + 1) → ℝ) → ℝ} {g : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)}
    (h : MemSobolev Ω r hr f g) : ∃ G, MemSobolev (cube k) r hr
      (foldFunction Ω Ψ (patch Ω Ψ) (full_patch hΨ) f) G := by
  obtain ⟨_, H⟩ := (foldlem Ω d.hΩb d.hΩc d.hΩL p hp hpn Ψ (patch Ω Ψ) (full_patch hΨ)
    (patchOpen Ω Ψ) patch_open_eq (cube k) (fold_cube hΨ)).1 r hr
  obtain ⟨G, hG, -⟩ := H _ (full_patch hΨ) _ _ patch_open_eq (fold_cube hΨ) f g
    (jet_restrict Set.inter_subset_right h)
  exact ⟨G, hG⟩

private theorem centered_pair {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℝ)}
    {p v M : ℝ} {hp : 2 < p} {hpn : p < n}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : SatisfiesCenteredStructure U p hp hpn v M b) :
    ∀ᵐ x ∂volume.restrict (U : Set (Fin n → ℝ)), ∀ z,
      v * len z ^ p ≤ dot (b x z) z ∧ |dot (b x z) z| ≤ M * len z ^ p := by
  filter_upwards [hb.2.2.2.2] with x hx z
  have hz := (hx 0 0 0).1
  rw [len_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0), mul_zero] at hz
  have h0 := norm_le_zero_iff.mp ((norm_le_len _).trans hz)
  refine ⟨by simpa only [h0, sub_zero] using (hx 0 z 0).2, ?_⟩
  refine ((abs_dot_le _ _).trans
    (mul_le_mul_of_nonneg_right (hx z z z).1 (len_nonneg _))).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add_one' (len_nonneg z) (by linarith : p - 1 + 1 ≠ 0),
    sub_add_cancel]

private theorem centered_integrable {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℝ)}
    {p v M : ℝ} [Fact (1 ≤ p)] {hp : 2 < p} {hpn : p < n}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : SatisfiesCenteredStructure U p hp hpn v M b) (w : SobolevSpace U p) :
    let g := fun x => WithLp.ofLp (w.grad x)
    Integrable (fun x => dot (b x (g x)) (g x)) (volume.restrict (U : Set (Fin n → ℝ))) := by
  intro g
  have hm := (memSobolev_of_sobolevSpace w).2.1.aestronglyMeasurable
  refine ((integrable_norm_rpow w.grad).const_mul M).mono'
    (continuous_dot.comp_aestronglyMeasurable
      ((aestronglyMeasurable_caratheodory_comp hb.1 hm).prodMk hm)) ?_
  filter_upwards [centered_pair hb] with x hx
  rw [Real.norm_eq_abs, norm_ofLp_eq_len]
  exact (hx _).2

-- Test (fo3) with the same truncation in both slots. Coercivity on the
-- cube and growth on Ω give a bound for the gradient alone.
private theorem folded_energy (d : TData .neumann Ω p hp hpn ν Λ hν hνΛ)
    (hΨ : IsBoundaryChart Ω Ψ) {v M v' M' : ℝ}
    {b : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)}
    (hb : SatisfiesCenteredStructure Ω p hp hpn v M b)
    (hb' : SatisfiesCenteredStructure (cube k) p hp hpn v' M' (foldField Ω Ψ hΨ b))
    (w : SobolevSpace Ω p) {G : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)}
    (hg : HasWeakGradient (cube k)
      (foldFunction Ω Ψ (patch Ω Ψ) (full_patch hΨ) ⇑w.value) G) :
    v' * ∫ y in (cube k : Set (Fin (k + 1) → ℝ)), len (G y) ^ p ≤
      2 * (M * ∫ x in (Ω : Set (Fin (k + 1) → ℝ)), ‖w.grad x‖ ^ p) := by
  let g := fun x => WithLp.ofLp (w.grad x)
  let U := (patchOpen Ω Ψ : Set (Fin (k + 1) → ℝ))
  have hu : U ⊆ (Ω : Set (Fin (k + 1) → ℝ)) := Set.inter_subset_right
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin (k + 1) → ℝ))) :=
    isFiniteMeasure_restrict.mpr d.hΩb.measure_lt_top.ne
  have h := memSobolev_of_sobolevSpace w
  have hr : ENNReal.ofReal 1 ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal Fact.out
  have hj : MemSobolev (patchOpen Ω Ψ) 1 le_rfl ⇑w.value g :=
    jet_restrict hu ⟨h.1.mono_exponent hr, h.2.1.mono_exponent hr, h.2.2⟩
  have hf := (foldlem Ω d.hΩb d.hΩc d.hΩL p hp hpn Ψ (patch Ω Ψ) (full_patch hΨ)
    (patchOpen Ω Ψ) patch_open_eq (cube k) (fold_cube hΨ)).2.2.2.2.2.1
  have HI := (centered_integrable hb w).mono_measure (Measure.restrict_mono hu le_rfl)
  obtain ⟨hi, -, he⟩ := (hf b _ _ _ _ hj hj G G hg hg).2.2 (fun _ => 1)
    aemeasurable_const (.inr (by simpa only [one_mul] using HI))
  simp only [one_mul] at he
  rw [← integral_const_mul]
  refine (integral_mono_of_nonneg (ae_of_all _ fun y =>
    mul_nonneg hb'.2.1.le (Real.rpow_nonneg (len_nonneg _) _)) hi ?_).trans (he.le.trans ?_)
  · filter_upwards [centered_pair hb', ae_restrict_mem (cube k).isOpen.measurableSet] with y hy hq
    have H := (fold_cube hΨ) ▸ hq
    simpa only [foldFunction, ite_eq_left H, ite_self, one_mul] using (hy (G y)).1
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [← integral_const_mul]
    have hj' := (integrable_norm_rpow w.grad).const_mul M
    have hpos : 0 ≤ M := zero_le_one.trans hb.2.2.2.1
    refine (integral_mono_ae HI (hj'.mono_measure (Measure.restrict_mono hu le_rfl)) ?_).trans
      (setIntegral_mono_set hj' (ae_of_all _ fun x => mul_nonneg hpos
        (Real.rpow_nonneg (norm_nonneg _) _)) (ae_of_all _ fun _ hx => hu hx))
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hu (centered_pair hb)] with x hx
    rw [norm_ofLp_eq_len]
    exact (le_abs_self _).trans (hx _).2

private theorem folded_bounds (d : TData .neumann Ω p hp hpn ν Λ hν hνΛ)
    (hΨ : IsBoundaryChart Ω Ψ) :
    TruncBounds (cube k) p (foldFunction Ω Ψ (patch Ω Ψ) (full_patch hΨ) d.u) := by
  obtain ⟨he, g, hg, -⟩ := lem_trunc .neumann Ω d.hΩb d.hΩc d.hΩL p hp hpn ν Λ hν hνΛ
    d.a d.ha d.hgrowth d.ha0 d.u d.hu d.M₀ d.hT d.m d.hm
  constructor
  · have hs : 1 < sStar (k + 1) p hp hpn := by
      unfold sStar
      rw [lt_div_iff₀ (by linarith : 0 < ((k + 1 : ℕ) : ℝ) - 1)]
      nlinarith
    obtain ⟨_, h⟩ := jet_fold d hΨ (hg 1 le_rfl hs)
    simpa only [ENNReal.ofReal_one, memLp_one_iff_integrable] using h.1
  obtain ⟨v, M, _, -, -, -, -, h⟩ := centered_split p hp ν Λ hν hνΛ
  obtain ⟨b, _, hb, -⟩ := h hpn Ω d.hΩb d.hΩc d.hΩL d.a d.ha d.hgrowth d.ha0
  obtain ⟨L, hL⟩ := common_lip hΨ
  obtain ⟨v', _, H⟩ := centered_fold d hΨ hL v M
  have hb' := H b hb
  refine ⟨2 * (M * (d.M₀ / ν)) / v', ?_⟩
  intro j hj
  obtain ⟨w, hw, -⟩ := d.hT _ hj
  obtain ⟨G, hG⟩ := jet_fold d hΨ (memSobolev_of_sobolevSpace (w : SobolevSpace Ω p))
  refine ⟨G, jet_congr hG ?_ EventuallyEq.rfl, ?_⟩
  · rw [← fold_trunc]
    exact ae_restrict_of_ae (fold_congr _ _ _ _ hw)
  · rw [div_mul_eq_mul_div, le_div_iff₀ hb'.2.1, mul_comm _ v', mul_assoc, mul_assoc M]
    refine (folded_energy d hΨ hb hb' _ hG.2.2).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
        (zero_le_one.trans hb.2.2.2.1)) (by norm_num))
    rw [div_mul_eq_mul_div, le_div_iff₀ hν, mul_comm _ ν, mul_comm d.M₀]
    exact he _ hj _ hw

private theorem folded_rep (d : TData .neumann Ω p hp hpn ν Λ hν hνΛ)
    (hΨ : IsBoundaryChart Ω Ψ) :
    let w := foldFunction Ω Ψ (patch Ω Ψ) (full_patch hΨ) d.u
    ∃ wt, LocalRep (cube k) p w wt ∧
      QuasiEverywhereOn p (cube k : Set (Fin (k + 1) → ℝ))
        (fun y => wt y = foldFunction Ω Ψ (patch Ω Ψ) (full_patch hΨ) d.ut y) := by
  intro w
  obtain ⟨wt, hwt⟩ := local_rep hp hpn (cube_bounded k) (folded_bounds d hΨ)
  refine ⟨wt, hwt, folded_truncation_representative Ω d.hΩb d.hΩL p hp hpn Ψ _
    (full_patch hΨ) _ (fold_cube hΨ) d.u d.ut wt ?_ hwt⟩
  intro j hj
  obtain ⟨v, hv, -⟩ := d.hT _ hj
  exact ⟨v, hv, d.hut _ hj _ hv⟩

private theorem folded_sign (d : TData .neumann Ω p hp hpn ν Λ hν hνΛ)
    (hΨ : IsBoundaryChart Ω Ψ) {ℓ : ℕ} {t : ℝ} {ς : Measure ↥(Problem.neumann.carrier Ω)}
    (z : Sources d ℓ t ς) :
    let Y := foldFunction Ω Ψ (patch Ω Ψ) (full_patch hΨ) ⇑(z.Y : SobolevSpace Ω p).value
    let w := foldFunction Ω Ψ (patch Ω Ψ) (full_patch hΨ) d.u
    ∀ᵐ y ∂volume.restrict (cube k : Set (Fin (k + 1) → ℝ)),
      0 ≤ Y y ∧ (y ∉ {x | (ℓ : ℝ) < w x} → Y y = 0) := by
  intro Y w
  filter_upwards [ae_restrict_of_ae (fold_congr Ω Ψ _ (full_patch hΨ) z.value),
    ae_restrict_mem (cube k).isOpen.measurableSet] with y hy hq
  have hu : y ∈ foldedPatch Ω Ψ (patch Ω Ψ) (full_patch hΨ) := (fold_cube hΨ) ▸ hq
  have he : Y y = max (min (w y) t - ℓ) 0 := by
    unfold Y w
    rw [hy]
    simp only [foldFunction, ite_eq_left hu]
    split_ifs <;> rfl
  rw [he]
  exact ⟨le_max_right _ _, fun hn => max_eq_right (sub_nonpos.mpr
    ((min_le_left _ _).trans (le_of_not_gt hn)))⟩

-- Local coordinate tests recover each component of the folded flux.
private theorem flux_measurable {n : ℕ} (U : TopologicalSpace.Opens (Fin n → ℝ))
    (F : (Fin n → ℝ) → (Fin n → ℝ))
    (h : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (U : Set (Fin n → ℝ)) →
      Integrable (fun x => dot (F x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
        (volume.restrict (U : Set (Fin n → ℝ)))) :
    AEStronglyMeasurable F (volume.restrict (U : Set (Fin n → ℝ))) := by
  obtain ⟨K, hc, hK, -, hcov⟩ := W2_exists_exhaustion U
  have he : (U : Set (Fin n → ℝ)) = ⋃ i, K i :=
    Set.Subset.antisymm (fun x hx => Set.mem_iUnion.mpr (hcov x hx)) (Set.iUnion_subset hK)
  rw [he, aestronglyMeasurable_iUnion_iff]
  intro j
  obtain ⟨χ, hχ, hχc, hχs, -, V, hv, hkv, -, h1⟩ :=
    exists_smooth_cutoff_eq_one U.isOpen (hc j) (hK j)
  refine AEMeasurable.aestronglyMeasurable (aemeasurable_pi_iff.mpr fun i => ?_)
  let e := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
  let φ := fun x => χ x * e x
  have hi := h φ (hχ.mul e.contDiff) hχc.mul_right
    ((tsupport_mul_subset_left (f := χ) (g := e)).trans hχs)
  refine (hi.aestronglyMeasurable.aemeasurable.mono_measure
    (Measure.restrict_mono (hK j) le_rfl)).congr ?_
  filter_upwards [ae_restrict_mem (hc j).measurableSet] with x hx
  have he' : φ =ᶠ[𝓝 x] e := by
    filter_upwards [hv.mem_nhds (hkv hx)] with y hy
    exact show χ y * e y = e y by rw [h1 y hy, one_mul]
  have hg : (fun r => fderiv ℝ φ x (Pi.single r 1)) = Pi.single i (1 : ℝ) := by
    rw [he'.fderiv_eq, e.hasFDerivAt.fderiv]
    funext r
    by_cases hr : r = i
    · subst r
      simp [e]
    · simp [e, Pi.single_eq_of_ne hr, Pi.single_eq_of_ne (Ne.symm hr)]
  rw [hg, dot_single_right, mul_one]

private theorem reflect_len (x : Fin (k + 1) → ℝ) : len (reflectLast x) = len x := by
  unfold len dot
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sq, ← sq, ← sq_abs, X8_abs_reflectLast, sq_abs]

private theorem reflect_add (x y : Fin (k + 1) → ℝ) :
    reflectLast (x + y) = reflectLast x + reflectLast y := by
  funext i
  simp only [X4_reflectLast_apply, Pi.add_apply]
  split_ifs <;> simp [add_comm]

private theorem reflect_zero : reflectLast (0 : Fin (k + 1) → ℝ) = 0 :=
  X4_reflectLast_of_last_eq_zero rfl

private noncomputable def chartBound (k : ℕ) (L : ℝ≥0) (D : ℝ) : ℝ :=
  max 1 (((k + 1).factorial : ℝ) * (L : ℝ) ^ (k + 1) * ((L : ℝ) * D))

private noncomputable def upperField
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (a : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ))
    (y z : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ :=
  |(chartJacobian Ψ y).det| • (chartJacobian Ψ y)⁻¹.mulVec
    (a (Ψ y) ((Matrix.transpose (chartJacobian Ψ y)⁻¹).mulVec z))

private theorem upper_split (hΨ : IsBoundaryChart Ω Ψ) {L : ℝ≥0} (hL : LipPair Ψ L L)
    {a b R : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)}
    {D : ℝ} (he : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin (k + 1) → ℝ)),
      (∀ z, a x z = b x z + R x z ∧ len (R x z) ≤ D) ∧ R x 0 = 0) :
    ∀ᵐ y ∂volume, y ∈ (cube k : Set (Fin (k + 1) → ℝ)) → 0 < y (Fin.last k) →
      (∀ z, upperField Ψ a y z = upperField Ψ b y z + upperField Ψ R y z ∧
        len (upperField Ψ R y z) ≤ chartBound k L D) ∧ upperField Ψ R y 0 = 0 := by
  have h := X8_ae_comp (s := Ψ.source) (g := Ψ) (fun _ hN => X8_null_fwd hL hN)
    ((ae_restrict_iff' Ω.isOpen.measurableSet).mp he)
  have hj := (ae_restrict_iff' Ψ.open_source.measurableSet).mp (jacobian_inverse_ae hL).2.2.2
  filter_upwards [h, hj] with y hy hJ hq hu
  have hys : y ∈ Ψ.source := by rw [hΨ.1]; exact hq
  have hyo : Ψ y ∈ Ψ.target ∩ (Ω : Set (Fin (k + 1) → ℝ)) := by
    rw [← hΨ.2.2.1]
    exact ⟨y, ⟨hq, hu⟩, rfl⟩
  obtain ⟨ha, h0⟩ := hy hys hyo.2
  obtain ⟨-, -, hleft, -, hJ1, hJ2⟩ := hJ hys
  have hInv : (chartJacobian Ψ y)⁻¹ = chartJacobian Ψ.symm (Ψ y) := Matrix.inv_eq_left_inv hleft
  refine ⟨fun z => ⟨?_, ?_⟩, ?_⟩
  · unfold upperField
    rw [(ha _).1, Matrix.mulVec_add, smul_add]
  · unfold upperField
    rw [len_smul_of_nonneg (abs_nonneg _), hInv]
    refine le_trans ?_ (le_max_right _ _)
    exact mul_le_mul (X3_abs_det_le hJ1)
      ((hJ2 _).trans (mul_le_mul_of_nonneg_left (ha _).2 L.coe_nonneg))
      (len_nonneg _) (by positivity)
  · simp only [upperField, Matrix.mulVec_zero, h0, smul_zero]

private theorem folded_split (hΨ : IsBoundaryChart Ω Ψ) {L : ℝ≥0} (hL : LipPair Ψ L L)
    {a b R : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)}
    {D : ℝ} (he : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin (k + 1) → ℝ)),
      (∀ z, a x z = b x z + R x z ∧ len (R x z) ≤ D) ∧ R x 0 = 0) :
    ∀ᵐ y ∂volume.restrict (cube k : Set (Fin (k + 1) → ℝ)),
      (∀ z, foldField Ω Ψ hΨ a y z = foldField Ω Ψ hΨ b y z + foldField Ω Ψ hΨ R y z ∧
        len (foldField Ω Ψ hΨ R y z) ≤ chartBound k L D) ∧ foldField Ω Ψ hΨ R y 0 = 0 := by
  have h := upper_split hΨ hL he
  have hr := X8_ae_comp (s := Set.univ) (g := reflectLast)
    (fun _ hN => measure_mono_null Set.inter_subset_right (X8_reflect_null hN)) h
  filter_upwards [ae_restrict_of_ae h, ae_restrict_of_ae hr,
    ae_restrict_mem (cube k).isOpen.measurableSet] with y hy hyr hq
  by_cases hu : 0 < y (Fin.last k)
  · simp only [foldField, ite_eq_left hu]
    exact hy hq hu
  simp only [foldField, ite_eq_right hu]
  by_cases hl : y (Fin.last k) < 0
  · simp only [ite_eq_left hl, reflect_zero]
    have hq' : reflectLast y ∈ (cube k : Set (Fin (k + 1) → ℝ)) :=
      show y ∈ reflectLast ⁻¹' (cube k : Set (Fin (k + 1) → ℝ)) from X8_reflect_box.symm ▸ hq
    obtain ⟨h1, h0⟩ := hyr (Set.mem_univ _) hq' (by rw [X8_reflectLast_last]; exact neg_pos.mpr hl)
    unfold upperField at h1 h0
    refine ⟨fun z => ⟨?_, ?_⟩, ?_⟩
    · rw [(h1 _).1, reflect_add]
    · rw [reflect_len]
      exact (h1 _).2
    · rw [h0, reflect_zero]
  · simp only [ite_eq_right hl, zero_add, len_zero, true_and, and_true]
    exact fun _ => (zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _)

private def FoldCenter (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)) (hΨ : IsBoundaryChart Ω Ψ)
    (p : ℝ) (hp : 2 < p) (hpn : p < ((k + 1 : ℕ) : ℝ)) (v M v' M' : ℝ) : Prop :=
  ∀ b : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ),
    SatisfiesCenteredStructure Ω p hp hpn v M b →
    SatisfiesCenteredStructure (cube k) p hp hpn v' M' (foldField Ω Ψ hΨ b)

private noncomputable def TData.seq (d : TData .neumann Ω p hp hpn ν Λ hν hνΛ)
    (t : ℝ) : FiniteMeasure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))) := d.beta t

-- The difference between the two measurable fluxes realizes the
-- transformed bounded remainder almost everywhere.
private theorem folded_input (d : TData .neumann Ω p hp hpn ν Λ hν hνΛ)
    (hΨ : IsBoundaryChart Ω Ψ) {L : ℝ≥0} (hL : LipPair Ψ L L)
    {v M D v' M' : ℝ} (hs : SplitBound p hp ν Λ hν hνΛ v M D)
    (hc : FoldCenter Ω Ψ hΨ p hp hpn v M v' M')
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ς : Measure ↥(Problem.neumann.carrier Ω)} [IsFiniteMeasure ς]
    (hς : d.Level ℓ ς) {t : ℝ} (ht : (ℓ : ℝ) < t) :
    Nonempty (BallInput (cube k) p hp hpn v' M' (chartBound k L D)
      {y | (ℓ : ℝ) < foldFunction Ω Ψ (patch Ω Ψ) (full_patch hΨ) d.u y}
      (folded Ω Ψ (d.seq t)) (folded Ω Ψ (d.sink ℓ ς))) := by
  obtain ⟨z⟩ := d.sources hℓ hς ht
  obtain ⟨b, R, hb, -, he⟩ := hs hpn Ω d.hΩb d.hΩc d.hΩL d.a d.ha d.hgrowth d.ha0
  obtain ⟨G, hG⟩ := jet_fold d hΨ (memSobolev_of_sobolevSpace (z.Y : SobolevSpace Ω p))
  let μ : Measure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))) := z.pos
  let σ : Measure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))) := z.neg
  have hmμ : IsFiniteMeasure μ := z.posfin
  have hmσ : IsFiniteMeasure σ := z.negfin
  let A := fun y => foldField Ω Ψ hΨ d.a y (G y)
  let B := fun y => foldField Ω Ψ hΨ b y (G y)
  have heq := folded_equation d hΨ z hG.2.2
  have hA := flux_measurable (cube k) A (fun φ hφ hc hs => (heq φ hφ hc hs).1)
  have hB := aestronglyMeasurable_caratheodory_comp (hc b hb).1 hG.2.1.aestronglyMeasurable
  have hz := folded_sign d hΨ z
  refine ⟨⟨_, G, A - B, foldField Ω Ψ hΨ b, folded Ω Ψ μ, folded Ω Ψ σ,
    inferInstance, inferInstance, folded_diffuse d hΨ (μ := μ) z.posdiff,
    folded_diffuse d hΨ (μ := σ) z.negdiff,
    folded_mono hΨ z.source, folded_mono hΨ z.sink, hG, hz, hc b hb, hA.sub hB, ?_, ?_⟩⟩
  · have hl : MemSobolevLoc (cube k) p Fact.out
        (foldFunction Ω Ψ (patch Ω Ψ) (full_patch hΨ) ⇑(z.Y : SobolevSpace Ω p).value) G :=
      ⟨fun _ _ hV => hG.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
        fun _ _ hV => hG.2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
        hG.2.2⟩
    have hg := grad_zero_on_null_preimage Fact.out hl (measure_singleton (μ := volume) (0 : ℝ))
    filter_upwards [folded_split hΨ hL he, hz, hg] with y hy hzy hgy
    simp only [Pi.sub_apply, A, B, (hy.1 (G y)).1, add_sub_cancel_left]
    exact ⟨(hy.1 _).2, fun hn => by rw [hgy (hzy.2 hn), hy.2]⟩
  · intro φ hφ hφc hφs
    simp only [Pi.sub_apply, B, add_sub_cancel]
    exact heq φ hφ hφc hφs

private theorem folded_estimate (d : TData .neumann Ω p hp hpn ν Λ hν hνΛ)
    (hΨ : IsBoundaryChart Ω Ψ) {L : ℝ≥0} (hL : LipPair Ψ L L)
    {v M D v' M' c C : ℝ} (hs : SplitBound p hp ν Λ hν hνΛ v M D)
    (hc : FoldCenter Ω Ψ hΨ p hp hpn v M v' M')
    (h : BallBound (k + 1) p hp hpn v' M' (chartBound k L D) c C)
    (ks : ℕ → ℝ) (hks : Tendsto ks atTop atTop)
    (B : FiniteMeasure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))))
    (hb : Tendsto (fun j => d.seq (ks j)) atTop (𝓝 B))
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ς : Measure ↥(Problem.neumann.carrier Ω)} [IsFiniteMeasure ς]
    (hς : d.Level ℓ ς) :
    Estimate (cube k) p hp hpn c C
      {y | (ℓ : ℝ) < foldFunction Ω Ψ (patch Ω Ψ) (full_patch hΨ) d.u y}
      (folded Ω Ψ B) (folded Ω Ψ (d.sink ℓ ς)) := by
  have hf : IsFiniteMeasure (d.sink ℓ ς) := by unfold TData.sink; infer_instance
  have hfin := @folded_fin k Ω Ψ (d.sink ℓ ς) hf
  refine estimate_limit (b := fun j => folded Ω Ψ (d.seq (ks j))) (folded_open hΨ hb) ?_
  filter_upwards [hks.eventually (eventually_gt_atTop (ℓ : ℝ))] with j hj
  obtain ⟨I⟩ := folded_input d hΨ hL hs hc hℓ hς hj
  exact h _ _ _ _ hfin I

private theorem seq_conv (d : TData .neumann Ω p hp hpn ν Λ hν hνΛ)
    {ks : ℕ → ℝ} {B : FiniteMeasure ↥(closure (Ω : Set (Fin (k + 1) → ℝ)))}
    (hb : Tendsto (fun j => (d.beta (ks j)).map (Set.inclusion
      (Set.Subset.refl (closure (Ω : Set (Fin (k + 1) → ℝ)))))) atTop (𝓝 B)) :
    Tendsto (fun j => d.seq (ks j)) atTop (𝓝 B) := by
  refine hb.congr (fun j => FiniteMeasure.toMeasure_injective ?_)
  rw [FiniteMeasure.toMeasure_map]
  exact Measure.map_id

private theorem folded_both (d : TData .neumann Ω p hp hpn ν Λ hν hνΛ)
    (hΨ : IsBoundaryChart Ω Ψ) (ks : ℕ → ℝ) (hks : Tendsto ks atTop atTop)
    (B D : FiniteMeasure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))))
    (hb : Tendsto (fun j => d.seq (ks j)) atTop (𝓝 B))
    (hd : Tendsto (fun j => d.neg.seq (ks j)) atTop (𝓝 D))
    {wt : (Fin (k + 1) → ℝ) → ℝ}
    (he : QuasiEverywhereOn p (cube k : Set (Fin (k + 1) → ℝ))
      (fun y => wt y = foldFunction Ω Ψ (patch Ω Ψ) (full_patch hΨ) d.ut y))
    {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, Both (cube k) p hp hpn c C (4 * d.M₀)
      (foldFunction Ω Ψ (patch Ω Ψ) (full_patch hΨ) d.u) wt (folded Ω Ψ B) (folded Ω Ψ D) := by
  obtain ⟨v, M, T, -, -, -, -, h⟩ := centered_split p hp ν Λ hν hνΛ
  obtain ⟨L, hL⟩ := common_lip hΨ
  obtain ⟨v', M', H⟩ := centered_fold d hΨ hL v M
  obtain ⟨C, -, hC⟩ := exists_ball_bound p hp hpn v' M' (chartBound k L T) c (le_max_left _ _) hc
  refine ⟨C, ?_⟩
  intro ℓ hℓ
  obtain ⟨ς, fς, hς⟩ := d.levels ℓ hℓ
  obtain ⟨τ, fτ, hτ⟩ := d.neg.levels ℓ hℓ
  obtain ⟨⟨hs, ht⟩, ⟨hs', ht'⟩, ⟨hs'', ht''⟩, -⟩ := d.sinks hℓ hς hτ
  let s : Measure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))) := d.sink ℓ ς
  let t : Measure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))) := d.neg.sink ℓ τ
  have fs : IsFiniteMeasure s := ⟨hs.trans_lt ENNReal.ofReal_lt_top⟩
  have ft : IsFiniteMeasure t := ⟨ht.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨folded Ω Ψ s, folded Ω Ψ t,
    folded_sink d hΨ (μ := s) hs hs' he (measurableSet_Iio (a := (ℓ : ℝ))) hs'',
    folded_sink d hΨ (μ := t) ht ht' he (measurableSet_Ioi (a := -(ℓ : ℝ))) ht'',
    folded_estimate d hΨ hL h H hC ks hks B hb hℓ hς, ?_⟩
  have hn := folded_estimate d.neg hΨ hL h H hC ks hks D hd hℓ hτ
  have heq : foldFunction Ω Ψ (patch Ω Ψ) (full_patch hΨ) d.neg.u =
      fun y => -foldFunction Ω Ψ (patch Ω Ψ) (full_patch hΨ) d.u y := by
    funext y
    unfold foldFunction
    split_ifs <;> first | rfl | exact neg_zero.symm
  simpa only [heq, lt_neg] using hn

private theorem chart_claim (d : TData .neumann Ω p hp hpn ν Λ hν hνΛ)
    (hΨ : IsBoundaryChart Ω Ψ) (ks : ℕ → ℝ) (hks : Tendsto ks atTop atTop)
    (B D : FiniteMeasure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))))
    (hb : Tendsto (fun j => d.seq (ks j)) atTop (𝓝 B))
    (hd : Tendsto (fun j => d.neg.seq (ks j)) atTop (𝓝 D)) :
    PatchConclusion p (B : Measure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))))
      (D : Measure ↥(closure (Ω : Set (Fin (k + 1) → ℝ)))) (window Ω Ψ) := by
  obtain ⟨wt, hwt, he⟩ := folded_rep d hΨ
  obtain ⟨C, hC⟩ := folded_both d hΨ ks hks B D hb hd he (circ_pos (k + 1))
  exact folded_pull hp hpn hΨ (apply_local (cube_bounded k) (folded_bounds d hΨ) hwt
    (circ_pos (k + 1)) le_rfl hC).1

/-- `no-excessp#neumann-folded-chart`. In each boundary chart
the two restricted limits are carried by a polar Borel subset of the patch and
admit disjoint Borel sign carriers there. -/
theorem neumann_folded_chart {l : ℕ} (Ω : TopologicalSpace.Opens (Fin (l + 1) → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin (l + 1) → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin (l + 1) → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin (l + 1) → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < ((l + 1 : ℕ) : ℝ))
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin (l + 1) → ℝ) → (Fin (l + 1) → ℝ) → (Fin (l + 1) → ℝ))
    (_ha : IsCaratheodory Ω a) (_hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (_ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin (l + 1) → ℝ)), a x 0 = 0)
    -- Assumption (T), with its constant `M₀`
    (u : (Fin (l + 1) → ℝ) → ℝ) (_hu : Integrable u (volume.restrict (Ω : Set (Fin (l + 1) → ℝ))))
    (M₀ : ℝ)
    (_hT : ∀ (k : ℝ) (hk : 0 < k), ∃ w : ↥(Problem.neumann.testSubmodule Ω p),
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin (l + 1) → ℝ))]
        (fun x => trunc k hk (u x)) ∧
      ∀ φ : (Fin (l + 1) → ℝ) → ℝ, Problem.neumann.IsSmoothTest Ω φ →
        Integrable (fun x => dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))) (volume.restrict (Ω : Set (Fin (l + 1) → ℝ))) ∧
        |∫ x in (Ω : Set (Fin (l + 1) → ℝ)), dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
          M₀ * (⨆ x : ↥(Ω : Set (Fin (l + 1) → ℝ)), |φ x|))
    -- the measures `m_k`
    (m : ℝ → SignedMeasure ↥(Problem.neumann.carrier Ω))
    (_hm : ∀ (k : ℝ) (hk : 0 < k) (φ : (Fin (l + 1) → ℝ) → ℝ), Problem.neumann.IsSmoothTest Ω φ →
      (m k).Integrable (fun x => φ (x : Fin (l + 1) → ℝ)) ∧
      ∀ w : SobolevSpace Ω p,
        w.value =ᵐ[volume.restrict (Ω : Set (Fin (l + 1) → ℝ))] (fun x => trunc k hk (u x)) →
        ∫ x in (Ω : Set (Fin (l + 1) → ℝ)), dot (a x (WithLp.ofLp (w.grad x)))
            (fun i => fderiv ℝ φ x (Pi.single i 1)) =
          ∫ᵛ x, φ (x : Fin (l + 1) → ℝ) ∂<•(m k))
    -- `ū̃`
    (ut : (Fin (l + 1) → ℝ) → ℝ) (_hutm : Measurable ut)
    (_hut : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin (l + 1) → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p Problem.neumann Ω hΩb hΩL w (fun x => trunc k hk (ut x)))
    -- `Dū` (lem:trunc, (ts1))
    (G : (Fin (l + 1) → ℝ) → (Fin (l + 1) → ℝ))
    (_hG : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin (l + 1) → ℝ))] (fun x => trunc k hk (u x)) →
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin (l + 1) → ℝ))]
        fun x => if |u x| < k then G x else 0)
    -- `m_*` (lem:trunc, (ts2))
    (mstar : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (_hmstar : ∀ k : ℝ, 0 < k →
      (m k).restrict {x | |ut (x : Fin (l + 1) → ℝ)| < k} =
        mstar.restrict {x | |ut (x : Fin (l + 1) → ℝ)| < k}) :
    let P := Problem.neumann
    let i : P.carrier Ω ⊆ closure (Ω : Set (Fin (l + 1) → ℝ)) := Set.Subset.rfl
    let b : ℝ → FiniteMeasure ↥(P.carrier Ω) := fun k =>
      ⟨SignedMeasure.totalVariation ((m k).restrict {x | k ≤ ut (x : Fin (l + 1) → ℝ)}),
          inferInstance⟩
    let c : ℝ → FiniteMeasure ↥(P.carrier Ω) := fun k =>
      ⟨SignedMeasure.totalVariation (-(m k).restrict {x | ut (x : Fin (l + 1) → ℝ) ≤ -k}),
          inferInstance⟩
    ∀ ks : ℕ → ℝ, Tendsto ks atTop atTop →
      ∀ B C : FiniteMeasure ↥(closure (Ω : Set (Fin (l + 1) → ℝ))),
      Tendsto (fun j => (b (ks j)).map (Set.inclusion i)) atTop (𝓝 B) →
      Tendsto (fun j => (c (ks j)).map (Set.inclusion i)) atTop (𝓝 C) →
      ∀ Ψ : OpenPartialHomeomorph (Fin (l + 1) → ℝ) (Fin (l + 1) → ℝ), IsBoundaryChart Ω Ψ →
      let U : Set ↥(closure (Ω : Set (Fin (l + 1) → ℝ))) := Subtype.val ⁻¹' Ψ.target
      (∃ N ⊆ U, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
        (B : Measure ↥(closure (Ω : Set (Fin (l + 1) → ℝ)))) (U \ N) = 0 ∧
        (C : Measure ↥(closure (Ω : Set (Fin (l + 1) → ℝ)))) (U \ N) = 0) ∧
      (B : Measure ↥(closure (Ω : Set (Fin (l + 1) → ℝ)))).restrict U ⟂ₘ
        (C : Measure ↥(closure (Ω : Set (Fin (l + 1) → ℝ)))).restrict U := by
  intro P i b c ks hks B C hb hc Ψ hΨ
  let d : TData P Ω p hp hpn ν Λ hν hνΛ :=
    ⟨hΩb, _hΩc, hΩL, a, _ha, _hgrowth, _ha0, u, _hu, M₀, _hT, m, _hm, ut, _hutm, _hut,
      G, _hG, mstar, _hmstar⟩
  have hn : Tendsto (fun j => (d.neg.beta (ks j)).map (Set.inclusion i)) atTop (𝓝 C) := by
    simp only [TData.beta_neg]
    exact hc
  exact chart_claim d hΨ ks hks B C (seq_conv d hb) (seq_conv d.neg hn)

end PLaplace.Paper.no_excessp

end
