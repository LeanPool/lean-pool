/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: SimplexVolume, DihedralSymmetry, GammaXBounds
module

public import LeanPool.Kepler.Geom.LuneVolume
public import LeanPool.Kepler.Geom.WedgeVolume
public import LeanPool.Kepler.Text.Fan.Polytope
public import LeanPool.Kepler.Text.Packing.MarchalCells.CellCovering
public import LeanPool.Kepler.Text.Packing.MarchalCells.CellRigidity
public import LeanPool.Kepler.Text.Packing.MarchalCells.Mcell2RogersCover
public import LeanPool.Kepler.Text.Packing.MarchalCells.Measurability
public import LeanPool.Kepler.Text.Packing.MarchalCells.NullBoundary
public import LeanPool.Kepler.Text.Packing.MarchalCells.RadialAnnotations
public import LeanPool.Kepler.Text.Packing.MarchalCells.SmallestAngle
public import LeanPool.Kepler.Text.Packing.PackDefs.Defs
public import LeanPool.Kepler.Text.Packing.Rogers.PermutationInvariance
public import LeanPool.Kepler.Text.Packing.Rogers.VoronoiAffDim
public import LeanPool.Kepler.Text.Packing.Voronoi.OmegaList
public import LeanPool.Kepler.Text.Trig.SphereKit
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.Order.Filter.Basic

/-! ### Section: `SimplexVolume` -/

@[expose] public section

section
namespace Kepler.Geom

open MeasureTheory Measure Set
open scoped Pointwise InnerProductSpace

/-! ## Shared Helpers -/

/-- Half-and-formula of the built-in (the actual form of a polarized constant equation). -/
private theorem inner_eq_halfof (x y : V3) :
    ⟪x, y⟫_ℝ = (‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖x - y‖ ^ 2) / 2 := by
  rw [norm_sub_sq_real]
  ring

/-- The distance shape of the differential size model. -/
private theorem norm_sub_eq_dist (p q : V3) : ‖p - q‖ = dist q p := by
  rw [dist_eq_norm, norm_sub_rev]

/--
`ofLp` AND `Finset.sum` IN EXACT.
-/
private theorem ofLp_sum {ι : Type*} (s : Finset ι) (g : ι → V3) :
    (WithLp.ofLp (∑ i ∈ s, g i)) = ∑ i ∈ s, WithLp.ofLp (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [ha, ih, WithLp.ofLp_add]

/--
The `MeasurableEquiv.toLp` function corresponds to `WithLp.toLp 2`.
-/
private theorem toLp_eq (x : Fin 3 → ℝ) :
    (WithLp.toLp 2 x : V3) = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) x := rfl

/-! ## V3: Gram Algebra — `deltaX` (Six Squared Edge Lengths) = 4 × Gram Determinant -/

/--
Pure algebra: `Kepler.Text.deltaX` at a distance of six y1..y6 (PA20 engagement)
Semi-Synthetic Gram matrix (reverse `y_i²`, non-reverse semi-and `(y_i² + y_j² - y_k²)/2`) in one
row
Flyspeck references: `ring`.
-/
theorem deltaX_eq_four_mul_det_gram (y1 y2 y3 y4 y5 y6 : ℝ) :
    Kepler.Text.deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) / 4
      = Matrix.det (Matrix.of
          ![![y1 * y1, (y1 * y1 + y2 * y2 - y6 * y6) / 2, (y1 * y1 + y3 * y3 - y5 * y5) / 2],
            ![(y1 * y1 + y2 * y2 - y6 * y6) / 2, y2 * y2, (y2 * y2 + y3 * y3 - y4 * y4) / 2],
            ![(y1 * y1 + y3 * y3 - y5 * y5) / 2, (y2 * y2 + y3 * y3 - y4 * y4) / 2, y3 * y3]]) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val]
  unfold Kepler.Text.deltaX
  field_simp
  ring

/--
Maps the standard base to a linear device (`Basis.constr`) of a given three-way.
-/
noncomputable def tetraMap (v1 v2 v3 : V3) : V3 →ₗ[ℝ] V3 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.constr ℝ ![v1, v2, v3]

/--
`tetraMap` at the standard logarithmic.
-/
theorem tetraMap_basis (v1 v2 v3 : V3) (i : Fin 3) :
    tetraMap v1 v2 v3 ((EuclideanSpace.basisFun (Fin 3) ℝ) i) = ![v1, v2, v3] i :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.constr_basis ℝ ![v1, v2, v3] i

/--
The Gram matrix (`Matrix.gram` entry = built-in) is a visible matrix under the standard base
coordinates.
-/
theorem gram_tetra_eq (v1 v2 v3 : V3) :
    (Matrix.gram ℝ fun i : Fin 3 => tetraMap v1 v2 v3 ((EuclideanSpace.basisFun (Fin 3) ℝ) i))
      = Matrix.of ![![⟪v1, v1⟫_ℝ, ⟪v1, v2⟫_ℝ, ⟪v1, v3⟫_ℝ],
                    ![⟪v2, v1⟫_ℝ, ⟪v2, v2⟫_ℝ, ⟪v2, v3⟫_ℝ],
                    ![⟪v3, v1⟫_ℝ, ⟪v3, v2⟫_ℝ, ⟪v3, v3⟫_ℝ]] := by
  have hb := tetraMap_basis v1 v2 v3
  ext i j
  simp only [Matrix.gram, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp only [hb] <;> rfl

/--
Flyspeck references: `tetraMap v1 v2 v3`, `det`, `deltaX`.
where y1.y6 is agreed to read by PA20 at two or two lengths of the map.
-/
theorem det_sq_eq_deltaX_div_four (v1 v2 v3 : V3)
    (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1 : ‖v1‖ = y1) (h2 : ‖v2‖ = y2) (h3 : ‖v3‖ = y3)
    (h4 : ‖v2 - v3‖ = y4) (h5 : ‖v1 - v3‖ = y5) (h6 : ‖v1 - v2‖ = y6) :
    (LinearMap.det (tetraMap v1 v2 v3)) ^ 2
      = Kepler.Text.deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) / 4 := by
  have hgram : (Matrix.gram ℝ
        fun i : Fin 3 => tetraMap v1 v2 v3 ((EuclideanSpace.basisFun (Fin 3) ℝ) i))
      = Matrix.of
          ![![y1 * y1, (y1 * y1 + y2 * y2 - y6 * y6) / 2, (y1 * y1 + y3 * y3 - y5 * y5) / 2],
            ![(y1 * y1 + y2 * y2 - y6 * y6) / 2, y2 * y2, (y2 * y2 + y3 * y3 - y4 * y4) / 2],
            ![(y1 * y1 + y3 * y3 - y5 * y5) / 2, (y2 * y2 + y3 * y3 - y4 * y4) / 2, y3 * y3]] := by
    have h4' : ‖v3 - v2‖ = y4 := by rwa [norm_sub_rev]
    have h5' : ‖v3 - v1‖ = y5 := by rwa [norm_sub_rev]
    have h6' : ‖v2 - v1‖ = y6 := by rwa [norm_sub_rev]
    rw [gram_tetra_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [inner_eq_halfof, h1, h2, h3, h4, h5, h6, h4', h5', h6'] <;>
      ring
  have hsq := LinearMap.normDet_sq_eq_det_gram (tetraMap v1 v2 v3)
    (EuclideanSpace.basisFun (Fin 3) ℝ)
  have hsq' : (LinearMap.det (tetraMap v1 v2 v3)) ^ 2 =
      (Matrix.gram ℝ fun i : Fin 3 =>
        tetraMap v1 v2 v3 ((EuclideanSpace.basisFun (Fin 3) ℝ) i)).det := by
    simpa [LinearMap.normDet_eq_norm_det, sq_abs] using hsq
  rw [hsq', hgram, deltaX_eq_four_mul_det_gram]

/-! ## V1: Measure of the Standard Simplex on `Fin n → ℝ` (Fubini Slicing) -/

/--
Standard Monoform `{x | ∀ i, 0 ≤ x i ∧ ∑ i, x i ≤ 1}` (`Fin n → ℝ`).
-/
def piSimplex (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 ≤ x i ∧ ∑ i, x i ≤ 1}

theorem measurableSet_piSimplex (n : ℕ) : MeasurableSet (piSimplex n) := by
  have heq : piSimplex n =
      (⋂ i : Fin n, (fun x : Fin n → ℝ => x i) ⁻¹' Ici 0) ∩
      ((fun x : Fin n → ℝ => ∑ i, x i) ⁻¹' Iic 1) := by
    ext x
    simp only [piSimplex, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
    constructor
    · intro h
      refine ⟨fun i => (h i).1, ?_⟩
      rcases isEmpty_or_nonempty (Fin n) with hempty | ⟨⟨i⟩⟩
      · simp [Finset.sum_eq_zero fun i _ => isEmptyElim i]
      · exact (h i).2
    · exact fun ⟨h1, h2⟩ i => ⟨h1 i, h2⟩
  rw [heq]
  exact (MeasurableSet.iInter fun i => measurableSet_Ici.preimage (measurable_pi_apply i)).inter
    (measurableSet_Iic.preimage
      (continuous_finsetSum Finset.univ fun i _ => continuous_apply i).measurable)

/--
Flyspeck references: `{f | f ≥ 0, ∑ f ≤ c} = c • standard simplex`, `0 ≤ c`.
-/
theorem smul_piSimplex_slice (n : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    {f : Fin n → ℝ | (∀ j, 0 ≤ f j) ∧ ∑ j, f j ≤ c} = c • (piSimplex n) := by
  ext f
  simp only [Set.mem_ofPred_eq, mem_smul_set, piSimplex]
  constructor
  · rintro ⟨hf0, hfsum⟩
    by_cases hcz : c = 0
    · refine ⟨0, fun j => ⟨le_rfl, by simp⟩, ?_⟩
      ext j
      rw [hcz] at hfsum
      have hz : ∑ i, f i = 0 := le_antisymm hfsum (Finset.sum_nonneg fun i _ => hf0 i)
      simp [(Finset.sum_eq_zero_iff_of_nonneg fun i _ => hf0 i).mp hz j (Finset.mem_univ j)]
    · refine ⟨c⁻¹ • f, fun j => ⟨mul_nonneg (inv_nonneg.mpr hc) (hf0 j), ?_⟩,
        by rw [smul_smul, mul_inv_cancel₀ hcz, one_smul]⟩
      calc ∑ j, c⁻¹ * f j = c⁻¹ * ∑ j, f j := (Finset.mul_sum _ _ _).symm
        _ ≤ c⁻¹ * c := mul_le_mul_of_nonneg_left hfsum (inv_nonneg.mpr hc)
        _ = 1 := inv_mul_cancel₀ hcz
  · rintro ⟨g, hgp, rfl⟩
    refine ⟨fun j => mul_nonneg hc (hgp j).1, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rcases isEmpty_or_nonempty (Fin n) with hempty | ⟨⟨j0⟩⟩
    · simp [Finset.sum_eq_zero fun i _ => isEmptyElim i, hc]
    · exact mul_le_of_le_one_right hc (hgp j0).2

/--
Scale of scaling slices (V1 spare parts): volume factor `c^n`.
-/
theorem measure_pi_slice (n : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    (Measure.pi fun _ : Fin n => (volume : Measure ℝ))
        {f : Fin n → ℝ | (∀ j, 0 ≤ f j) ∧ ∑ j, f j ≤ c}
      = ENNReal.ofReal (c ^ n) *
        (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) (piSimplex n) := by
  rw [smul_piSimplex_slice n c hc, Measure.addHaar_smul,
    abs_of_nonneg (pow_nonneg hc _), Module.finrank_fin_fun ℝ]

theorem measure_piSimplex_zero :
    (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) (piSimplex 0) = 1 := by
  have h : piSimplex 0 = Set.univ := by ext x; simp [piSimplex]
  rw [h]
  exact Measure.pi_empty_univ _

/--
**V1 Core (slice-steps)**: `(n+1)`-D = `1/(n+1)` × `n`-D uniformity.
Keeps the equivalent of + `Measure.prod_apply` cross section + scale factor of `(1-t)^n` as measured
by `piFinSuccAbove`.
-/
theorem measure_piSimplex_succ (n : ℕ) :
    (Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ)) (piSimplex (n + 1))
      = ENNReal.ofReal (1 / ((n : ℝ) + 1)) *
        (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) (piSimplex n) := by
  set v := (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) (piSimplex n)
  set e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (0 : Fin (n + 1))
  have hmp : MeasurePreserving e
      (Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))
      (volume.prod (Measure.pi fun _ : Fin n => (volume : Measure ℝ))) :=
    MeasureTheory.measurePreserving_piFinSuccAbove _ _
  have himgm : MeasurableSet (e '' piSimplex (n + 1)) := by
    rw [MeasurableEquiv.image_eq_preimage_symm]
    exact (measurableSet_piSimplex (n + 1)).preimage e.symm.measurable
  have h0 : (Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ)) (piSimplex (n + 1))
      = (volume.prod (Measure.pi fun _ : Fin n => (volume : Measure ℝ)))
          (e '' piSimplex (n + 1)) := by
    rw [← hmp.map_eq, Measure.map_apply hmp.measurable himgm, Set.preimage_image_eq _ e.injective]
  rw [h0, Measure.prod_apply himgm]
  have hexiff : ∀ x : Fin (n + 1) → ℝ, x ∈ piSimplex (n + 1) ↔
      0 ≤ x 0 ∧ (∀ j, 0 ≤ x (Fin.succAbove 0 j)) ∧
        ∑ j, x (Fin.succAbove 0 j) ≤ 1 - x 0 := by
    intro x
    simp only [piSimplex, Set.mem_ofPred_eq]
    constructor
    · intro hmem
      have hall : ∀ j, 0 ≤ x (Fin.succAbove 0 j) := fun j => (hmem _).1
      have hsum1 := (hmem 0).2
      rw [Fin.sum_univ_succAbove x 0] at hsum1
      exact ⟨(hmem 0).1, hall, by linarith⟩
    · intro ⟨hx0, hj, hsum⟩
      have hall : ∀ i, 0 ≤ x i := (Fin.forall_iff_succAbove 0).mpr ⟨hx0, hj⟩
      refine fun i => ⟨hall i, ?_⟩
      rw [Fin.sum_univ_succAbove x 0]
      linarith
  have himgsec : ∀ t : ℝ, Prod.mk t ⁻¹' (e '' piSimplex (n + 1))
      = {f : Fin n → ℝ | 0 ≤ t ∧ (∀ j, 0 ≤ f j) ∧ ∑ j, f j ≤ 1 - t} := by
    intro t
    ext f
    rw [Set.mem_preimage, MeasurableEquiv.image_eq_preimage_symm, Set.mem_preimage,
      hexiff (e.symm (t, f))]
    simp [e]
  have hsec : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ))
          {f : Fin n → ℝ | 0 ≤ t ∧ (∀ j, 0 ≤ f j) ∧ ∑ j, f j ≤ 1 - t}
        = ENNReal.ofReal ((1 - t) ^ n) * v := by
    intro t ht1 ht2
    have hs : {f : Fin n → ℝ | 0 ≤ t ∧ (∀ j, 0 ≤ f j) ∧ ∑ j, f j ≤ 1 - t}
        = {f : Fin n → ℝ | (∀ j, 0 ≤ f j) ∧ ∑ j, f j ≤ 1 - t} := by
      ext f
      simp only [Set.mem_ofPred_eq]
      exact and_iff_right ht1
    rw [hs, measure_pi_slice n (1 - t) (by linarith)]
  have hmeas : Measurable (fun t : ℝ => ENNReal.ofReal ((1 - t) ^ n)) := by fun_prop
  have hintegr : MeasureTheory.Integrable (fun t : ℝ => (1 - t) ^ n)
      ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) :=
    ((continuous_const.sub continuous_id).pow n).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)] fun t : ℝ => (1 - t) ^ n := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    exact pow_nonneg (sub_nonneg.mpr ht.2) n
  have hint : ∫ t in Set.Ioc (0 : ℝ) 1, (1 - t) ^ n ∂(volume : Measure ℝ)
      = 1 / ((n : ℝ) + 1) := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ n) 1, integral_pow]
    norm_num
  have hIoc : ∀ᵐ t : ℝ,
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ))
          (Prod.mk t ⁻¹' (e '' piSimplex (n + 1)))
        = (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => ENNReal.ofReal ((1 - t) ^ n) * v) t := by
    rw [MeasureTheory.ae_iff]
    refine measure_mono_null (fun t ht => ?_) (Real.volume_singleton (a := 0))
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at ht ⊢
    by_contra ht0
    apply ht
    by_cases htI : t ∈ Set.Ioc (0 : ℝ) 1
    · rw [himgsec t, Set.indicator_of_mem htI]
      exact hsec t htI.1.le htI.2
    · rw [himgsec t, Set.indicator_of_notMem htI]
      have hempty : {f : Fin n → ℝ | 0 ≤ t ∧ (∀ j, 0 ≤ f j) ∧ ∑ j, f j ≤ 1 - t} = ∅ := by
        ext f
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨ht_nn, hall, hsum⟩
        have ht_pos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm ht0)
        have ht_gt : 1 < t := lt_of_not_ge fun hle => htI ⟨ht_pos, hle⟩
        have hsum0 : 0 ≤ ∑ j, f j := Finset.sum_nonneg fun j _ => hall j
        linarith
      simp [hempty]
  rw [lintegral_congr_ae hIoc, lintegral_indicator measurableSet_Ioc, lintegral_mul_const v hmeas,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hintegr hnn, hint]

/--
**V1 Main theorem**: standard single-shaped measure on `Fin n → ℝ` = `1/n!`
-/
theorem measure_piSimplex (n : ℕ) :
    (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) (piSimplex n)
      = ENNReal.ofReal (1 / (n.factorial : ℝ)) := by
  induction n with
  | zero => simp [measure_piSimplex_zero]
  | succ n ih =>
    rw [measure_piSimplex_succ, ih, mul_comm, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    push_cast [Nat.factorial_succ]
    ring

/-! ## V1': Standard Tetrahedron in `V3` Has Volume `1/6` -/

/--
Standard tetrahedron: 0 with a convex of three unit coordinates.
-/
noncomputable def stdTetra : Set V3 :=
  convexHull ℝ (insert (0 : V3)
    {PiLp.single 2 (0 : Fin 3) (1 : ℝ), PiLp.single 2 1 (1 : ℝ), PiLp.single 2 2 (1 : ℝ)})

/--
The fact of the coordinates of the generator point: the coordinates are not negative, the
coordinates and the thorium 1.
-/
private theorem pt_facts (u : V3) (hu : u = 0 ∨ u = PiLp.single 2 (0 : Fin 3) (1 : ℝ) ∨
    u = PiLp.single 2 1 (1 : ℝ) ∨ u = PiLp.single 2 2 (1 : ℝ)) :
    (∀ j, 0 ≤ (WithLp.ofLp u) j) ∧ ∑ j, (WithLp.ofLp u) j ≤ 1 := by
  rcases hu with rfl | rfl | rfl | rfl <;> refine ⟨fun j => ?_, ?_⟩
  all_goals simp only [Fin.isValue, PiLp.single_apply, WithLp.ofLp_zero, Pi.zero_apply]
  all_goals try split_ifs
  all_goals norm_num [Finset.sum_ite_eq']

/--
Standard Quadrons = the image of `piSimplex 3` passing `WithLp.toLp 2`.
-/
theorem stdTetra_eq_image :
    stdTetra = (WithLp.toLp 2 : (Fin 3 → ℝ) → V3) '' (piSimplex 3) := by
  ext x
  change x ∈ stdTetra ↔ x ∈ (WithLp.toLp 2 : (Fin 3 → ℝ) → V3) '' (piSimplex 3)
  constructor
  · intro hx
    obtain ⟨ι, _, w, z, hw0, hw1, hz, hxz⟩ := mem_convexHull_iff_exists_fintype.mp hx
    have hzf : ∀ i : ι, z i = 0 ∨ z i = PiLp.single 2 (0 : Fin 3) (1 : ℝ) ∨
        z i = PiLp.single 2 1 (1 : ℝ) ∨ z i = PiLp.single 2 2 (1 : ℝ) := fun i => hz i
    refine ⟨WithLp.ofLp x, fun j => ⟨?_, ?_⟩, WithLp.toLp_ofLp 2 x⟩
    · have hentry : (WithLp.ofLp x) j = ∑ i, w i * (WithLp.ofLp (z i)) j := by
        rw [← hxz, ofLp_sum, Finset.sum_apply]
        simp
      rw [hentry]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) ((pt_facts _ (hzf i)).1 j)
    · have hentry : ∑ j, (WithLp.ofLp x) j = ∑ j, ∑ i, w i * (WithLp.ofLp (z i)) j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hxz, ofLp_sum, Finset.sum_apply]
        simp
      rw [hentry, Finset.sum_comm]
      calc ∑ i, ∑ j, w i * (WithLp.ofLp (z i)) j
          = ∑ i, w i * ∑ j, (WithLp.ofLp (z i)) j :=
            Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ i, w i * 1 :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pt_facts _ (hzf i)).2 (hw0 i)
        _ = 1 := by simp [hw1]
  · rintro ⟨f, hf, rfl⟩
    have hf0 : ∀ j, 0 ≤ f j := fun j => (hf j).1
    have hf1 : ∑ j, f j ≤ 1 := (hf 0).2
    refine mem_convexHull_of_exists_fintype
      (![1 - ∑ j, f j, f 0, f 1, f 2] : Fin 4 → ℝ)
      (![0, PiLp.single 2 (0 : Fin 3) (1 : ℝ), PiLp.single 2 1 (1 : ℝ),
          PiLp.single 2 2 (1 : ℝ)] : Fin 4 → V3)
      ?_ ?_ ?_ ?_
    · intro i; fin_cases i
      · exact sub_nonneg.mpr hf1
      · exact hf0 0
      · exact hf0 1
      · exact hf0 2
    · simp [Fin.sum_univ_four, Fin.sum_univ_three]
      ring
    · intro i; fin_cases i <;> simp
    · have hent : ∀ j, (WithLp.ofLp (∑ i : Fin 4,
            (![1 - ∑ j, f j, f 0, f 1, f 2] : Fin 4 → ℝ) i •
              (![0, PiLp.single 2 (0 : Fin 3) (1 : ℝ), PiLp.single 2 1 (1 : ℝ),
                  PiLp.single 2 2 (1 : ℝ)] : Fin 4 → V3) i)) j = f j := by
        intro j
        rw [ofLp_sum, Fin.sum_univ_four]
        fin_cases j <;> simp
      have h1 := congrArg (WithLp.toLp 2) (funext hent)
      rwa [WithLp.toLp_ofLp] at h1

theorem measurableSet_stdTetra : MeasurableSet stdTetra := by
  have hset : (WithLp.toLp 2 : (Fin 3 → ℝ) → V3) = MeasurableEquiv.toLp 2 (Fin 3 → ℝ) := rfl
  rw [stdTetra_eq_image, hset, MeasurableEquiv.image_eq_preimage_symm]
  exact (measurableSet_piSimplex 3).preimage (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable

/--
**V1 Main Theorem (V3 shape)**: Standard Quadrilateral Volume = 1/6.
-/
theorem volume_real_stdTetra : volume.real stdTetra = 1 / 6 := by
  have hT := PiLp.volume_preserving_toLp (Fin 3)
  have hmeas : MeasurableSet ((WithLp.toLp 2 : (Fin 3 → ℝ) → V3) '' piSimplex 3) := by
    change MeasurableSet ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) '' piSimplex 3)
    exact (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableSet_image.mpr (measurableSet_piSimplex 3)
  have himg : (volume : Measure V3)
      ((WithLp.toLp 2 : (Fin 3 → ℝ) → V3) '' (piSimplex 3))
      = (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)) (piSimplex 3) := by
    rw [← hT.map_eq, Measure.map_apply hT.measurable hmeas,
      Set.preimage_image_eq _ (fun _ _ h => congrArg WithLp.ofLp h), volume_pi]
  rw [stdTetra_eq_image, Measure.real_def, himg, measure_piSimplex]
  norm_num [Nat.factorial]

/-! ## V2: Translation and Linear `|det|` Transport -/

/--
Flyspeck references: `q ↦ p + q`.
-/
def transMap (p : V3) : V3 →ᵃ[ℝ] V3 where
  toFun q := p + q
  linear := LinearMap.id
  map_vadd' x y := by simp; abel

/--
**V2 (linear migration)**: real measurement of linear images = `|det|` x original
(`addHaar_image_linearMap`, PA15:2069-2071 field template).
-/
theorem volume_real_linearMap_image (f : V3 →ₗ[ℝ] V3) (s : Set V3) :
    volume.real (f '' s) = |LinearMap.det f| * volume.real s := by
  rw [Measure.real_def, Measure.real_def, Measure.addHaar_image_linearMap,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

/--
**V2 (Change unchanged)**: no change in the real measure (repeated as `volume_real_add_left`).
-/
theorem volume_real_transMap_image (p : V3) (s : Set V3) :
    volume.real ((transMap p : V3 → V3) '' s) = volume.real s :=
  volume_real_add_left p s

/-! ## V4: Assembly — Convex Hull Volume of a Tetrahedron = `volY` -/

/--
Flyspeck references: `√(deltaX six distances²)/12`, `volY`.
Six Distances (`volY y1..y6 = volXf (y1²)…(y6²) = √(deltaX (y1²)…)/12`, PackingAuto20.lean:99-104,
Y1.y6 The ranking agreement is consistent with PA20 `gammaX_gamm4fgcy` (: 1473-1475):
y1 = dist p0 p1, y2 = dist p0 p2, y3 = dist p0 p3,
y4 = distp2 p3, y5 = distp1 p3, y6 = distp1. No degradability assumption.
-/
theorem volume_real_convexHull_tetra (p0 p1 p2 p3 : V3) :
    volume.real (convexHull ℝ {p0, p1, p2, p3})
      = Real.sqrt (Kepler.Text.deltaX ((dist p0 p1) ^ 2) ((dist p0 p2) ^ 2) ((dist p0 p3) ^ 2)
          ((dist p2 p3) ^ 2) ((dist p1 p3) ^ 2) ((dist p1 p2) ^ 2)) / 12 := by
  set f := tetraMap (p1 - p0) (p2 - p0) (p3 - p0)
  have hkey := det_sq_eq_deltaX_div_four (p1 - p0) (p2 - p0) (p3 - p0)
    (dist p0 p1) (dist p0 p2) (dist p0 p3) (dist p2 p3) (dist p1 p3) (dist p1 p2)
    (norm_sub_eq_dist _ _) (norm_sub_eq_dist _ _) (norm_sub_eq_dist _ _)
    (by rw [sub_sub_sub_cancel_right, norm_sub_eq_dist, dist_comm])
    (by rw [sub_sub_sub_cancel_right, norm_sub_eq_dist, dist_comm])
    (by rw [sub_sub_sub_cancel_right, norm_sub_eq_dist, dist_comm])
  simp only [← pow_two] at hkey
  set A : V3 →ᵃ[ℝ] V3 := (transMap p0).comp f.toAffineMap
  have hAapp : ∀ q : V3, A q = p0 + f q := fun _ => rfl
  have hcase0 : A 0 = p0 := by simp [hAapp]
  have hcase : ∀ i : Fin 3, A (PiLp.single 2 i (1 : ℝ)) = ![p1, p2, p3] i := by
    intro i
    have hsingle : PiLp.single 2 i (1 : ℝ) = (EuclideanSpace.basisFun (Fin 3) ℝ) i :=
      (EuclideanSpace.basisFun_apply (Fin 3) ℝ i).symm
    rw [hsingle, hAapp, tetraMap_basis]
    fin_cases i <;> simp
  have himgset : (A : V3 → V3) '' stdTetra = convexHull ℝ {p0, p1, p2, p3} := by
    unfold stdTetra
    rw [AffineMap.image_convexHull]
    congr 1
    ext q
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, rfl | rfl | rfl | rfl, rfl⟩
      · simp [hcase0]
      · simp [hcase 0]
      · simp [hcase 1]
      · simp [hcase 2]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by simp, hcase0⟩
      · exact ⟨PiLp.single 2 (0 : Fin 3) 1, by simp, hcase 0⟩
      · exact ⟨PiLp.single 2 1 1, by simp, hcase 1⟩
      · exact ⟨PiLp.single 2 2 1, by simp, hcase 2⟩
  have hcomp : ((A : V3 → V3) '' stdTetra)
      = ((fun q : V3 => p0 + q) '' ((f : V3 → V3) '' stdTetra)) := by
    ext z
    simp only [Set.mem_image]
    exact ⟨fun ⟨q, hq, hqz⟩ => ⟨f q, ⟨q, hq, rfl⟩, hqz⟩,
      fun ⟨_, ⟨q, hq, rfl⟩, hqz⟩ => ⟨q, hq, hqz⟩⟩
  rw [← himgset, hcomp, volume_real_add_left p0, volume_real_linearMap_image, volume_real_stdTetra]
  have hdX0 : 0 ≤ Kepler.Text.deltaX ((dist p0 p1) ^ 2) ((dist p0 p2) ^ 2) ((dist p0 p3) ^ 2)
      ((dist p2 p3) ^ 2) ((dist p1 p3) ^ 2) ((dist p1 p2) ^ 2) := by
    linarith [hkey, sq_nonneg (LinearMap.det f)]
  have habs : |LinearMap.det f|
      = Real.sqrt (Kepler.Text.deltaX ((dist p0 p1) ^ 2) ((dist p0 p2) ^ 2) ((dist p0 p3) ^ 2)
          ((dist p2 p3) ^ 2) ((dist p1 p3) ^ 2) ((dist p1 p2) ^ 2)) / 2 := by
    rw [← Real.sqrt_sq_eq_abs, hkey, Real.sqrt_div hdX0, show Real.sqrt 4 = 2 by norm_num]
  rw [habs]
  ring

end Kepler.Geom
end

/-! ### Section: `DihedralSymmetry` -/
section
/-!
# Marchal Cells: Pattern-Pair Calculus, Left Actions, and Dihedral Symmetry

Flyspeck source: `packing/marchal3.hl` (lines 3608–5832).
-/

namespace Kepler.Text

open Kepler.Geom Set MeasureTheory

/-! ## Pattern-lambda calculus and `dihX` range bounds -/

/-- marchal3.hl:3635 `BETA_PAIR_THM`. -/
theorem BETA_PAIR_THM {β : Type*} [Nonempty β] (g : V3 → V3 → β) (u' v' : V3)
    (h : ∀ u v : V3, g u v = g v u) : patternPair g {u', v'} = g u' v' := by
  obtain ⟨u, v, he, hg⟩ := Classical.epsilon_spec
    (p := fun x : β => ∃ a b : V3, {u', v'} = ({a, b} : Set V3) ∧ g a b = x)
    ⟨g u' v', u', v', rfl, rfl⟩
  rcases Set.pair_eq_pair_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hg.symm
  · exact hg.symm.trans (h _ _)

/-- marchal3.hl:3608 `pre_beta`. -/
theorem pre_beta {β : Type*} [Nonempty β] (g : V3 → V3 → β) (u' v' : V3)
    (h : ∃ f : Set V3 → β, ∀ u v : V3, f {u, v} = g u v) :
    patternPair g {u', v'} = g u' v' := by
  obtain ⟨f, hf⟩ := h
  exact BETA_PAIR_THM g u' v' fun u v => by rw [← hf u v, ← hf v u, Set.pair_comm]

/-- marchal3.hl:3615 `WELLDEFINED_FUNCTION_2`. -/
theorem WELLDEFINED_FUNCTION_2 {A B C D : Type*} [Nonempty D] (s : A → B → C)
    (t : A → B → D) :
    (∃ f : C → D, ∀ x y, f (s x y) = t x y) ↔
      ∀ x x' y y', s x y = s x' y' → t x y = t x' y' := by
  refine ⟨fun ⟨f, hf⟩ x x' y y' hxy => by rw [← hf, ← hf, hxy], fun h =>
    ⟨fun z => Classical.epsilon fun d : D => ∃ p q, s p q = z ∧ t p q = d, fun x y => ?_⟩⟩
  obtain ⟨p0, q0, hp0, ht0⟩ := Classical.epsilon_spec
    (p := fun d : D => ∃ p q, s p q = s x y ∧ t p q = d) ⟨t x y, x, y, rfl, rfl⟩
  exact ht0.symm.trans (h p0 x q0 y hp0)

/-- marchal3.hl:3625 `well_defined_unordered_pair`. -/
theorem well_defined_unordered_pair {β : Type*} [Nonempty β] (g : V3 → V3 → β) :
    (∃ f : Set V3 → β, ∀ u v : V3, f {u, v} = g u v) ↔ ∀ u v : V3, g u v = g v u :=
  ⟨fun ⟨f, hf⟩ u v => by rw [← hf u v, ← hf v u, Set.pair_comm],
   fun hsym => ⟨patternPair g, fun u v => BETA_PAIR_THM g u v hsym⟩⟩

/-- marchal3.hl:3646 `DIHX_RANGE`. -/
theorem DIHX_RANGE (V : Set V3) (X : Set V3) (u v : V3) :
    0 ≤ dihX V X (u, v) ∧ dihX V X (u, v) ≤ Real.pi := by
  simp only [dihX]
  split_ifs
  · exact ⟨le_rfl, Real.pi_pos.le⟩
  · exact p15_dihV_range _ _ _ _
  · exact p15_dihV_range _ _ _ _
  · exact p15_dihV_range _ _ _ _
  · exact ⟨le_rfl, Real.pi_pos.le⟩

/-- marchal3.hl:3659 `DIHX_LE_PI`. -/
theorem DIHX_LE_PI (V : Set V3) (X : Set V3) (u v : V3) : dihX V X (u, v) ≤ Real.pi :=
  (DIHX_RANGE V X u v).2

/-! ## Permutation realization on short lists -/

private theorem p15_natPerm_symm_apply_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (p15NatPerm σ).symm (i : ℕ) = (σ.symm i : ℕ) := by
  have h1 : p15NatPerm σ ((σ.symm i : Fin n) : ℕ) = (i : ℕ) := by
    rw [p15_natPerm_apply_lt, Equiv.apply_symm_apply]
  simpa using (congrArg (p15NatPerm σ).symm h1).symm

private theorem p15_card4_distinct {α : Type*} {a b c d : α}
    (h4 : Nat.card ({a, b, c, d} : Set α) = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have hle3 : ∀ (q r s : α), Nat.card ({q, r, s} : Set α) ≤ 3 := fun q r s => by
    have := Set.ncard_insert_le q ({r, s} : Set α)
    have := Set.ncard_insert_le r ({s} : Set α)
    have := Set.ncard_singleton s
    change ({q, r, s} : Set α).ncard ≤ 3; omega
  have hne : ∀ (p q r s : α), ({a, b, c, d} : Set α) = {p, q, r, s} → p ≠ q := by
    intro p q r s heq hcon
    have hset : ({a, b, c, d} : Set α) = {q, r, s} := by
      rw [heq, hcon]; ext t; simp
    have := hle3 q r s; rw [← hset, h4] at this; omega
  exact ⟨hne a b c d rfl, hne a c b d (by ext; simp; tauto), hne a d b c (by ext; simp; tauto),
    hne b c a d (by ext; simp; tauto), hne b d a c (by ext; simp; tauto),
    hne c d a b (by ext; simp; tauto)⟩

private theorem p15_permutes_swap {s : Set ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s) :
    permutes (Equiv.swap a b) s := by
  intro x
  by_cases hxa : x = a
  · subst hxa; simp [ha, hb]
  · by_cases hxb : x = b
    · subst hxb; simp [ha, hb]
    · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb]

private theorem p15_permutes_mul {s : Set ℕ} {p q : Equiv.Perm ℕ}
    (hp : permutes p s) (hq : permutes q s) : permutes (p * q) s := fun x =>
  (hq x).trans (hp (q x))

private theorem p15_leftActionList_getD {α : Type*} [Inhabited α] (p : Equiv.Perm ℕ)
    (ul : List α) {i : ℕ} (hi : i < ul.length) :
    (leftActionList p ul).getD i default = ul.getD (p.symm i) default := by
  rw [List.getD_eq_getElem (leftActionList p ul) default (by simpa [leftActionList] using hi)]
  simp [leftActionList]

open Classical in
private theorem p15_leftActionList_of_nodup {α : Type*} [Inhabited α] {ul vl : List α}
    (hul : ul.Nodup) (hlen : vl.length = ul.length)
    (hset : (vl.toFinset : Set α) = (ul.toFinset : Set α)) :
    ∃ p : Equiv.Perm ℕ, (∀ j : ℕ, ul.length ≤ j → p j = j) ∧
      permutes p {j : ℕ | j < ul.length} ∧ vl = leftActionList p ul := by
  have hex : ∀ i : Fin ul.length, ∃ j : Fin ul.length, vl[j.val]'(by omega) = ul[i.val] := by
    intro i
    have hmem : ul[i.val] ∈ vl := by
      have : ul[i.val] ∈ (vl.toFinset : Set α) :=
        hset ▸ Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.getElem_mem i.isLt))
      simpa using this
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
    exact ⟨⟨j.val, by omega⟩, hj⟩
  choose g hg using hex
  have hg_inj : Function.Injective g := fun i j hij =>
    Fin.ext <| hul.getElem_inj_iff.mp <| (hg i).symm.trans <| by rw [hij]; exact hg j
  let σ : Equiv.Perm (Fin ul.length) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp
    hg_inj)
  let p : Equiv.Perm ℕ := p15NatPerm σ
  refine ⟨p, fun j hj => p15_natPerm_apply_ge σ hj, p15_natPerm_permutes σ, ?_⟩
  refine List.ext_getElem (by simp [leftActionList, hlen]) fun n hnv hnl => ?_
  have hnu : n < ul.length := hlen ▸ hnv
  rw [← List.getD_eq_getElem (leftActionList p ul) default hnl, p15_leftActionList_getD p ul hnu,
    p15_natPerm_symm_apply_lt σ ⟨n, hnu⟩,
    List.getD_eq_getElem ul default (σ.symm ⟨n, hnu⟩).isLt, ← hg (σ.symm ⟨n, hnu⟩)]
  congr 1
  exact congrArg Fin.val (Equiv.apply_symm_apply σ ⟨n, hnu⟩).symm

private theorem p15_leftActionList_append {α : Type*} [Inhabited α] (p : Equiv.Perm ℕ)
    (ul : List α) (d : α) (hfix : ∀ j : ℕ, ul.length ≤ j → p j = j) :
    leftActionList p (ul ++ [d]) = leftActionList p ul ++ [d] := by
  have hsymm : ∀ j, ul.length ≤ j → p.symm j = j := fun j hj => by
    conv_lhs => rw [← hfix j hj]
    exact Equiv.symm_apply_apply p j
  refine List.ext_getElem (by simp [leftActionList]) fun n h1 h2 => ?_
  have hnu : n < (ul ++ [d]).length := by simpa [leftActionList] using h1
  rw [← List.getD_eq_getElem (leftActionList p (ul ++ [d])) default h1,
    p15_leftActionList_getD p (ul ++ [d]) hnu,
    ← List.getD_eq_getElem (leftActionList p ul ++ [d]) default h2]
  by_cases hn : n < ul.length
  · have hps : p.symm n < ul.length := by
      by_contra hcon
      have := hfix _ (Nat.le_of_not_lt hcon)
      rw [Equiv.apply_symm_apply] at this; omega
    rw [List.getD_append ul [d] default _ hps,
      List.getD_append (leftActionList p ul) [d] default _ (by simpa [leftActionList] using hn),
      p15_leftActionList_getD p ul hn]
  · have hne : n = ul.length := by simp at hnu; omega
    subst hne
    rw [hsymm _ le_rfl, List.getD_append_right ul [d] default _ le_rfl,
      List.getD_append_right (leftActionList p ul) [d] default _ (by simp [leftActionList])]
    simp [leftActionList]

/-- marchal3.hl:3670 `LEFT_ACTION_LIST_2_EXISTS`. -/
theorem LEFT_ACTION_LIST_2_EXISTS {α : Type*} [Inhabited α] (u0 u1 u2 d x y z : α)
    (hcard : Nat.card ({u0, u1, u2, d} : Set α) = 4) (hset : ({x, y, z} : Set α) = {u0, u1, u2}) :
    ∃ p : Equiv.Perm ℕ, permutes p (Set.Iic 2) ∧
      [x, y, z, d] = leftActionList p [u0, u1, u2, d] := by
  classical
  obtain ⟨h01, h02, _, h12, _, _⟩ := p15_card4_distinct hcard
  have hnodu : ([u0, u1, u2] : List α).Nodup := by simp [h01, h02, h12]
  have hsetL : ([x, y, z].toFinset : Set α) = ([u0, u1, u2].toFinset : Set α) := by
    have : ∀ (a b c : α), ([a, b, c].toFinset : Set α) = ({a, b, c} : Set α) := fun a b c => by
      ext w; simp
    rw [this, this, hset]
  obtain ⟨p, hpfix, hpperm, hpeq⟩ :=
    p15_leftActionList_of_nodup (ul := [u0, u1, u2]) (vl := [x, y, z]) hnodu rfl hsetL
  refine ⟨p, ?_, ?_⟩
  · convert hpperm using 1; ext j; simp; omega
  · calc [x, y, z, d] = [x, y, z] ++ [d] := rfl
      _ = leftActionList p [u0, u1, u2] ++ [d] := by rw [hpeq]
      _ = leftActionList p [u0, u1, u2, d] := (p15_leftActionList_append p [u0, u1, u2] d
        hpfix).symm

/-- marchal3.hl:3838 `LEFT_ACTION_LIST_3_EXISTS`. -/
theorem LEFT_ACTION_LIST_3_EXISTS {α : Type*} [Inhabited α] (u0 u1 u2 u3 x y z t : α)
    (hcard : Nat.card ({u0, u1, u2, u3} : Set α) = 4)
    (hset : ({x, y, z, t} : Set α) = {u0, u1, u2, u3}) :
    ∃ p : Equiv.Perm ℕ, permutes p (Set.Iic 3) ∧
      [x, y, z, t] = leftActionList p [u0, u1, u2, u3] := by
  classical
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := p15_card4_distinct hcard
  have hnodu : ([u0, u1, u2, u3] : List α).Nodup := by simp [h01, h02, h03, h12, h13, h23]
  have hsetL : ([x, y, z, t].toFinset : Set α) = ([u0, u1, u2, u3].toFinset : Set α) := by
    have : ∀ (a b c d : α), ([a, b, c, d].toFinset : Set α) = ({a, b, c, d} : Set α) := fun a b c d
      => by
      ext w; simp
    rw [this, this, hset]
  obtain ⟨p, _, hpperm, hpeq⟩ :=
    p15_leftActionList_of_nodup (ul := [u0, u1, u2, u3]) (vl := [x, y, z, t]) hnodu rfl hsetL
  exact ⟨p, by convert hpperm using 1; ext j; simp; omega, hpeq⟩

/-! ## `lmfun` bounds -/

/-- marchal3.hl:4135 `lmfun_bounded`. -/
theorem lmfun_bounded {h : ℝ} (hh : 0 ≤ h) : lmfun h ≤ h0 / (h0 - 1) := by
  unfold lmfun
  split_ifs
  · exact div_le_div_of_nonneg_right (by linarith) (by norm_num [h0])
  · exact div_nonneg (by norm_num [h0]) (by norm_num [h0])

/-- marchal3.hl:4148 `lmfun_pos_le`. -/
theorem lmfun_pos_le (h : ℝ) : 0 ≤ lmfun h := by
  unfold lmfun
  split_ifs
  · exact div_nonneg (by linarith) (by norm_num [h0])
  · exact le_rfl

/-! ## Dihedral symmetry (`DIHX_SYM`) -/

private theorem p15_perm_two {k iu iv : ℕ} (hiu : iu < k) (hiv : iv < k) (hne : iu ≠ iv) :
    ∃ p : Equiv.Perm ℕ, p.symm 0 = iu ∧ p.symm 1 = iv ∧
      permutes p (Set.Icc 0 (k - 1)) ∧ ∀ j : ℕ, k ≤ j → p j = j := by
  have hmem : ∀ z : ℕ, z < k → z ∈ Set.Icc 0 (k - 1) := fun z hz => by simp; omega
  have hfix : ∀ a b : ℕ, a < k → b < k → ∀ j : ℕ, k ≤ j → Equiv.swap a b j = j :=
    fun a b ha hb j hj => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  let s1 := Equiv.swap 0 iu
  let iv' := s1 iv
  have hiv'_lt : iv' < k := by
    dsimp [iv', s1]; rw [Equiv.swap_apply_def]; split_ifs <;> omega
  have hiv'_ne0 : iv' ≠ 0 := fun h0 => hne (s1.injective (by simp [s1, iv', h0]))
  let p := Equiv.swap 1 iv' * s1
  have hp0 : p iu = 0 := by
    simp only [p, Equiv.Perm.mul_apply, s1, Equiv.swap_apply_right]
    exact Equiv.swap_apply_of_ne_of_ne (by omega) hiv'_ne0.symm
  have hp1 : p iv = 1 := by simp [p, iv']
  refine ⟨p, by rw [← hp0, Equiv.symm_apply_apply], by rw [← hp1, Equiv.symm_apply_apply],
    p15_permutes_mul (p15_permutes_swap (hmem 1 (by omega)) (hmem iv' hiv'_lt))
      (p15_permutes_swap (hmem 0 (by omega)) (hmem iu hiu)), fun j hj => by
      simp only [p, Equiv.Perm.mul_apply, s1]
      rw [hfix 0 iu (by omega) hiu j hj, hfix 1 iv' (by omega) hiv'_lt j hj]⟩

private theorem p15_init_eq_uv {u v : V3} {ul : List V3}
    (hinit : initialSublist [u, v] ul) (hlen : ul.length = 4) :
    ul = [u, v, elV ul 2, elV ul 3] := by
  obtain ⟨yl, rfl⟩ := hinit
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp (by simp at hlen; omega)
  rfl

private theorem p15_elV_ne_of_barV {V : Set V3} {ul : List V3} (hp : Packing V)
    (hbar : barV V 3 ul) {i j : ℕ} (hi : i < ul.length) (hj : j < ul.length)
    (hij : i ≠ j) : elV ul i ≠ elV ul j :=
  CARD_SET_OF_LIST_EQ_LENGTH_IMP_ALL_DISTINCT ul
    ((BARV_IMP_LENGTH_EQ_CARD V ul 3 hp hbar).2.trans hbar.1.symm) i j hi hj hij

private theorem p15_leftActionList_initialSublist (p : Equiv.Perm ℕ) (ul : List V3)
    {u v : V3} {iu iv : ℕ} (hlen : ul.length = 4)
    (h0 : p.symm 0 = iu) (h1 : p.symm 1 = iv)
    (hu : elV ul iu = u) (hv : elV ul iv = v) :
    initialSublist [u, v] (leftActionList p ul) := by
  have hlenlap : (leftActionList p ul).length = 4 := by rw [LENGTH_LEFT_ACTION_LIST]; exact hlen
  have get_eq : ∀ i (hi : i < 4), (leftActionList p ul)[i]'(by omega) = elV ul (p.symm i) := by
    intro i hi
    rw [← List.getD_eq_getElem (leftActionList p ul) default (by omega),
      p15_leftActionList_getD p ul (by omega)]
    rfl
  rcases h : leftActionList p ul with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;>
    simp [h] at hlenlap
  have ha : a = u := by
    have := get_eq 0 (by omega); simp only [h, h0, hu] at this; exact this
  have hb : b = v := by
    have := get_eq 1 (by omega); simp only [h, h1, hv] at this; exact this
  exact ⟨[c, d], by rw [ha, hb]; rfl⟩

private theorem p15_mcell4_verts_eq (V : Set V3) (ul vl : List V3)
    (hp : Packing V) (hs : saturated V) (hul : barV V 3 ul) (hvl : barV V 3 vl)
    (hcell : mcell 4 V ul = mcell 4 V vl) (hnull : ¬nullSet (mcell 4 V ul)) :
    (ul.toFinset : Set V3) = (vl.toFinset : Set V3) := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hul
  obtain ⟨v0, v1, v2, v3, rfl⟩ := BARV_3_EXPLICIT V vl hvl
  have hltu' : hl [u0, u1, u2, u3] < Real.sqrt 2 := by
    by_contra hc
    apply hnull
    have : mcell 4 V [u0, u1, u2, u3] = ∅ := by
      rw [(MCELL_EXPLICIT 4 V [u0, u1, u2, u3]).2.2.2.2 le_rfl, mcell4]
      simp [hc]
    rw [this]; exact measure_empty
  obtain ⟨p, q, hperm_p, _, hperm_q, _, hbar_p, hbar_q, hrog, hdim⟩ :=
    p15_rogers_common V 4 [u0, u1, u2, u3] [v0, v1, v2, v3] hp hs hul hvl hcell hnull (by simp)
  rw [p15_Icc_eq_Iio 4 (by norm_num)] at hperm_p hperm_q
  have hsetp := SET_OF_LIST_LEFT_ACTION_LIST [u0, u1, u2, u3] p hperm_p
  have hsetq := SET_OF_LIST_LEFT_ACTION_LIST [v0, v1, v2, v3] q hperm_q
  have htrp := TRUNCATE_SIMPLEX_REFL 3 (leftActionList p [u0, u1, u2, u3])
    (by rw [LENGTH_LEFT_ACTION_LIST]; exact hul.1)
  have htrq := TRUNCATE_SIMPLEX_REFL 3 (leftActionList q [v0, v1, v2, v3])
    (by rw [LENGTH_LEFT_ACTION_LIST]; exact hvl.1)
  have htr := TEZFFSK V (leftActionList p [u0, u1, u2, u3])
    (leftActionList q [v0, v1, v2, v3]) 3 hs hp hbar_p hbar_q hrog hdim (by norm_num)
    (by rw [htrp]; change radV ((leftActionList p [u0, u1, u2, u3]).toFinset : Set V3) < _; rw
      [hsetp]; exact hltu')
  have hsetpq := congrArg (fun l : List V3 => (l.toFinset : Set V3)) htr
  rw [htrp, htrq] at hsetpq
  rw [← hsetp, hsetpq, hsetq]

theorem p15_cellParams_exists_of_mcellSet (V X : Set V3) (hm : X ∈ mcellSet V) :
    (cellParams V X).1 ≤ 4 ∧ barV V 3 (cellParams V X).2 ∧
      X = mcell (cellParams V X).1 V (cellParams V X).2 := by
  refine Classical.epsilon_spec (p := fun q : ℕ × List V3 =>
    q.1 ≤ 4 ∧ barV V 3 q.2 ∧ X = mcell q.1 V q.2) ?_
  obtain ⟨i, ul, rfl, hbar⟩ := hm
  refine ⟨(min i 4, ul), min_le_right i 4, hbar, ?_⟩
  rcases Nat.lt_or_ge i 4 with hlt | hle
  · rw [min_eq_left hlt.le]
  · rw [min_eq_right hle, (MCELL_EXPLICIT i V ul).2.2.2.2 hle,
      (MCELL_EXPLICIT 4 V ul).2.2.2.2 le_rfl]

private theorem p15_cellParamsD_exists_of_VX (V X : Set V3) (u v : V3)
    (hp : Packing V) (hs : saturated V) (hm : X ∈ mcellSet V)
    (hn : ¬ nullSet X) (hu : u ∈ VX V X) (hv : v ∈ VX V X) (huv : u ≠ v) :
    ∃ q : ℕ × List V3, q.1 ≤ 4 ∧ barV V 3 q.2 ∧ X = mcell q.1 V q.2 ∧
      initialSublist [u, v] q.2 := by
  have hcp := p15_cellParams_exists_of_mcellSet V X hm
  set k := (cellParams V X).1
  set ul := (cellParams V X).2
  have hk0 : k ≠ 0 := fun h0 => by
    unfold VX at hu; simp only [hn, ite_false] at hu; exact absurd h0 (by simp [k] at *; grind)
  have hu' : u ∈ truncateSimplex (k - 1) ul := by
    unfold VX at hu; simp only [hn, ite_false] at hu
    change u ∈ if k = 0 then ∅ else ((truncateSimplex (k - 1) ul).toFinset : Set V3) at hu
    simpa [hk0] using hu
  have hv' : v ∈ truncateSimplex (k - 1) ul := by
    unfold VX at hv; simp only [hn, ite_false] at hv
    change v ∈ if k = 0 then ∅ else ((truncateSimplex (k - 1) ul).toFinset : Set V3) at hv
    simpa [hk0] using hv
  have htrlen : (truncateSimplex (k - 1) ul).length = k := by
    have := LENGTH_TRUNCATE_SIMPLEX (k - 1) ul (by have := hcp.1; have := hcp.2.1.1; omega)
    omega
  have hk1 : k ≠ 1 := fun h1 => by
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hu'
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hv'
    have hij : i = j := Fin.ext (by omega)
    exact huv (hi.symm.trans (hij ▸ hj))
  have get_idx : ∀ w ∈ truncateSimplex (k - 1) ul, ∃ i < k, elV ul i = w := fun w hw => by
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hw
    refine ⟨i.val, by have := i.isLt; omega, ?_⟩
    rw [← EL_TRUNCATE_SIMPLEX ul (k - 1) i.val (by have := hcp.1; have := hcp.2.1.1; omega)
      (by have := i.isLt; omega)]
    rw [elV, List.getD_eq_get (truncateSimplex (k - 1) ul) (0 : V3) i, hi]
  obtain ⟨iu, hiu_lt, hiu_eq⟩ := get_idx u hu'
  obtain ⟨iv, hiv_lt, hiv_eq⟩ := get_idx v hv'
  have hiuv : iu ≠ iv := fun h => huv (hiu_eq.symm.trans (h ▸ hiv_eq))
  obtain ⟨p, hp0, hp1, hpperm, hpfix⟩ := p15_perm_two hiu_lt hiv_lt hiuv
  have hkmem : k ∈ ({0, 1, 2, 3, 4} : Set ℕ) := by have := hcp.1; simp; omega
  have hne : mcell k V ul ≠ ∅ := fun hc => hn (by rw [hcp.2.2, hc]; exact measure_empty)
  exact ⟨(k, leftActionList p ul), hcp.1,
    QZKSYKG1 hs hp hcp.2.1 hkmem hne hpperm hpfix rfl,
    hcp.2.2.trans (RVFXZBU_p14 hkmem hs hp hcp.2.1 hpperm hpfix).symm,
    p15_leftActionList_initialSublist p ul hcp.2.1.1 hp0 hp1 hiu_eq hiv_eq⟩

/-- marchal3.hl:4942 `DIHX_SYM`. -/
theorem DIHX_SYM (V : Set V3) (X : Set V3) (u v : V3) (hp : Packing V) (hs : saturated V)
    (hm : X ∈ mcellSet V) (he : {u, v} ∈ edgeX V X) :
    dihX V X (u, v) = dihX V X (v, u) := by
  by_cases hn : nullSet X
  · simp [dihX, hn]
  obtain ⟨huVX, hvVX, huv⟩ : u ∈ VX V X ∧ v ∈ VX V X ∧ u ≠ v := by
    obtain ⟨a, b, hab_eq, ha, hb, hab⟩ := he
    rcases Set.pair_eq_pair_iff.mp hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, hab⟩
    · exact ⟨hb, ha, hab.symm⟩
  set q1 := cellParamsD V X [u, v]
  set q2 := cellParamsD V X [v, u]
  have hq1 : q1.1 ≤ 4 ∧ barV V 3 q1.2 ∧ X = mcell q1.1 V q1.2 ∧ initialSublist [u, v] q1.2 :=
    Classical.epsilon_spec (p := fun q : ℕ × List V3 =>
      q.1 ≤ 4 ∧ barV V 3 q.2 ∧ X = mcell q.1 V q.2 ∧ initialSublist [u, v] q.2)
      (p15_cellParamsD_exists_of_VX V X u v hp hs hm hn huVX hvVX huv)
  have hq2 : q2.1 ≤ 4 ∧ barV V 3 q2.2 ∧ X = mcell q2.1 V q2.2 ∧ initialSublist [v, u] q2.2 :=
    Classical.epsilon_spec (p := fun q : ℕ × List V3 =>
      q.1 ≤ 4 ∧ barV V 3 q.2 ∧ X = mcell q.1 V q.2 ∧ initialSublist [v, u] q.2)
      (p15_cellParamsD_exists_of_VX V X v u hp hs hm hn hvVX huVX huv.symm)
  have hcp := p15_cellParams_exists_of_mcellSet V X hm
  set k := (cellParams V X).1
  have hmem4 : ∀ n, n ≤ 4 → n ∈ ({0, 1, 2, 3, 4} : Set ℕ) := fun n hn => by simp; omega
  have hvol1 : ¬nullSet (mcell q1.1 V q1.2 ∩ mcell k V (cellParams V X).2) := by
    rw [← hq1.2.2.1, ← hcp.2.2, Set.inter_self]; exact hn
  have hvol2 : ¬nullSet (mcell q2.1 V q2.2 ∩ mcell k V (cellParams V X).2) := by
    rw [← hq2.2.2.1, ← hcp.2.2, Set.inter_self]; exact hn
  have hq1eq : q1.1 = k := (AJRIPQN V q1.2 (cellParams V X).2 q1.1 k hs hp hq1.2.1 hcp.2.1
    (hmem4 _ hq1.1) (hmem4 _ hcp.1) hvol1).1
  have hq2eq : q2.1 = k := (AJRIPQN V q2.2 (cellParams V X).2 q2.1 k hs hp hq2.2.1 hcp.2.1
    (hmem4 _ hq2.1) (hmem4 _ hcp.1) hvol2).1
  have heq12 : mcell k V q1.2 = mcell k V q2.2 := by
    rw [← hq1eq, ← hq1.2.2.1, hq2.2.2.1, hq2eq, hq1eq]
  have hnel : ¬nullSet (mcell k V q1.2) := by rwa [← hq1eq, ← hq1.2.2.1]
  have hel1 : elV q1.2 0 = u ∧ elV q1.2 1 = v := by
    obtain ⟨yl, hyl⟩ := hq1.2.2.2; rw [hyl]; exact ⟨rfl, rfl⟩
  have hel2 : elV q2.2 0 = v ∧ elV q2.2 1 = u := by
    obtain ⟨yl, hyl⟩ := hq2.2.2.2; rw [hyl]; exact ⟨rfl, rfl⟩
  have hne_el : ∀ {ul : List V3}, barV V 3 ul → ∀ {i j}, i < 4 → j < 4 → i ≠ j →
      elV ul i ≠ elV ul j := fun {_} hbar {_ _} hi hj hij =>
    p15_elV_ne_of_barV hp hbar (by rw [hbar.1]; exact hi) (by rw [hbar.1]; exact hj) hij
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by have := hcp.1; omega
  have hdih : ∀ a b, dihX V X (a, b) =
      if (cellParamsD V X [a, b]).1 = 2 then dihu2 V (cellParamsD V X [a, b]).2
      else if (cellParamsD V X [a, b]).1 = 3 then dihu3 V (cellParamsD V X [a, b]).2
      else if (cellParamsD V X [a, b]).1 = 4 then dihu4 (cellParamsD V X [a, b]).2
      else 0 := fun a b => by simp [dihX, hn]
  rw [hdih u v, hdih v u]
  change (if q1.1 = 2 then dihu2 V q1.2 else if q1.1 = 3 then dihu3 V q1.2
    else if q1.1 = 4 then dihu4 q1.2 else 0) =
    (if q2.1 = 2 then dihu2 V q2.2 else if q2.1 = 3 then dihu3 V q2.2
    else if q2.1 = 4 then dihu4 q2.2 else 0)
  rw [hq1eq, hq2eq]
  rcases hk_cases with hk | hk | hk | hk | hk <;> rw [hk]
  · simp
  · simp
  · simp only [ite_true, dihu2, hel1.1, hel1.2, hel2.1, hel2.2]
    rw [hk] at heq12 hnel
    rw [MCELL_ID_MXI_2 V 2 2 q1.2 q2.2 hp hs hq1.2.1 hq2.2.1 heq12 hnel (by simp) (by simp),
      (MCELL_ID_OMEGA_LIST_N V 2 2 q1.2 q2.2 hp hs hq1.2.1 hq2.2.1 heq12 hnel
        (by simp) (by simp)).2 3 ⟨by norm_num, by norm_num⟩]
    exact DIHV_SYM u v _ _
  · simp only [Nat.reduceEqDiff, ite_false, ite_true, dihu3, hel1.1, hel1.2, hel2.1, hel2.2]
    rw [hk] at heq12 hnel
    have hmxi := MCELL_ID_MXI_2 V 3 3 q1.2 q2.2 hp hs hq1.2.1 hq2.2.1 heq12 hnel (by simp) (by simp)
    have htrunc := p15w1_trunc_set_eq V 3 q1.2 q2.2 hp hs hq1.2.1 hq2.2.1 heq12 hnel (by simp)
    have hset1 : ((truncateSimplex 2 q1.2).toFinset : Set V3) = ({u, v, elV q1.2 2} : Set V3) := by
      conv_lhs => rw [p15_init_eq_uv hq1.2.2.2 hq1.2.1.1]
      rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 _ _ _ _).2]; ext x; simp
    have hset2 : ((truncateSimplex 2 q2.2).toFinset : Set V3) = ({v, u, elV q2.2 2} : Set V3) := by
      conv_lhs => rw [p15_init_eq_uv hq2.2.2.2 hq2.2.1.1]
      rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 _ _ _ _).2]; ext x; simp
    have hbu : elV q2.2 2 ≠ u := hel2.2 ▸ hne_el hq2.2.1 (by omega) (by omega) (by omega)
    have hbv : elV q2.2 2 ≠ v := hel2.1 ▸ hne_el hq2.2.1 (by omega) (by omega) (by omega)
    have hmem : elV q2.2 2 ∈ ({u, v, elV q1.2 2} : Set V3) := by
      rw [← hset1, htrunc, hset2]; simp
    have haeq : elV q1.2 2 = elV q2.2 2 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      grind
    rw [haeq, hmxi]
    exact DIHV_SYM u v _ _
  · simp only [Nat.reduceEqDiff, ite_false, ite_true, dihu4, hel1.1, hel1.2, hel2.1, hel2.2]
    rw [hk] at heq12 hnel
    have hverts := p15_mcell4_verts_eq V q1.2 q2.2 hp hs hq1.2.1 hq2.2.1 heq12 hnel
    have hset1 : (q1.2.toFinset : Set V3) = ({u, v, elV q1.2 2, elV q1.2 3} : Set V3) := by
      conv_lhs => rw [p15_init_eq_uv hq1.2.2.2 hq1.2.1.1]
      ext x; simp
    have hset2 : (q2.2.toFinset : Set V3) = ({v, u, elV q2.2 2, elV q2.2 3} : Set V3) := by
      conv_lhs => rw [p15_init_eq_uv hq2.2.2.2 hq2.2.1.1]
      ext x; simp
    have hfull : ({u, v, elV q1.2 2, elV q1.2 3} : Set V3) = {u, v, elV q2.2 2, elV q2.2 3} := by
      rw [← hset1, hverts, hset2, Set.insert_comm v u]
    have hau : elV q1.2 2 ≠ u := hel1.1 ▸ hne_el hq1.2.1 (by omega) (by omega) (by omega)
    have hav : elV q1.2 2 ≠ v := hel1.2 ▸ hne_el hq1.2.1 (by omega) (by omega) (by omega)
    have hbu : elV q1.2 3 ≠ u := hel1.1 ▸ hne_el hq1.2.1 (by omega) (by omega) (by omega)
    have hbv : elV q1.2 3 ≠ v := hel1.2 ▸ hne_el hq1.2.1 (by omega) (by omega) (by omega)
    have hcu : elV q2.2 2 ≠ u := hel2.2 ▸ hne_el hq2.2.1 (by omega) (by omega) (by omega)
    have hcv : elV q2.2 2 ≠ v := hel2.1 ▸ hne_el hq2.2.1 (by omega) (by omega) (by omega)
    have hdu : elV q2.2 3 ≠ u := hel2.2 ▸ hne_el hq2.2.1 (by omega) (by omega) (by omega)
    have hdv : elV q2.2 3 ≠ v := hel2.1 ▸ hne_el hq2.2.1 (by omega) (by omega) (by omega)
    have hpair : ({elV q1.2 2, elV q1.2 3} : Set V3) = {elV q2.2 2, elV q2.2 3} := by
      ext x
      have hx := Set.ext_iff.mp hfull x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      grind
    rw [DIHV_SYM u v]
    rcases Set.pair_eq_pair_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact DIHV_SYM_2 v u _ _

end Kepler.Text
end

/-! ### Section: `GammaXBounds` -/
section
/-!
# Marchal Cells: Cell Vertex Cardinality and `gammaX` Uniform Bounds (`marchal3.hl`)
-/

namespace Kepler.Text

open Kepler.Geom Set MeasureTheory

open Classical in
/-- Edge contribution to the Marchal cell score, weighted by its dihedral angle. -/
noncomputable def gammaY (V : Set V3) (X : Set V3) (f : ℝ → ℝ) : Set V3 → ℝ :=
  fun e => if e ∈ edgeX V X then
    dihX V X (pairOf e) * f (hl [(pairOf e).1, (pairOf e).2])
  else 0

theorem BETA_SET_2_THM {β : Type*} [Nonempty β] (g : Set V3 → β) (u0 v0 : V3) :
    patternPair (fun u v => g {u, v}) {u0, v0} = g {u0, v0} :=
  pre_beta _ _ _ ⟨g, fun _ _ => rfl⟩

theorem SUM_PAIR_2_SET (f : Set V3 → ℝ) (s : Set V3) (d : ℝ) (hs : s.Finite) :
    setSum {p : V3 × V3 | p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2 ∧ dist p.1 p.2 ≤ d}
        (fun p => f {p.1, p.2}) =
      2 * setSum {e : Set V3 | ∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ dist m n ≤ d ∧ e = {m, n}} f := by
  let O : Set (V3 × V3) := {p | p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2 ∧ dist p.1 p.2 ≤ d}
  let E : Set (Set V3) := {e | ∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ dist m n ≤ d ∧ e = {m, n}}
  let φ : V3 × V3 → Set V3 := fun p => {p.1, p.2}
  have hOfin : O.Finite := (hs.prod hs).subset fun p hp => ⟨hp.1, hp.2.1⟩
  have hEeq : E = φ '' O := by
    ext e; simp only [E, O, φ, Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun ⟨m, hm, n, hn, hne, hd, he⟩ => ⟨(m, n), ⟨hm, hn, hne, hd⟩, he.symm⟩,
           fun ⟨p, ⟨hm, hn, hne, hd⟩, he⟩ => ⟨p.1, hm, p.2, hn, hne, hd, he.symm⟩⟩
  have hEfin : E.Finite := hEeq ▸ hOfin.image φ
  have hEtf : hEfin.toFinset = hOfin.toFinset.image φ := by
    ext e; simp [hEeq]
  rw [setSum, dite_eq_left hOfin, setSum, dite_eq_left hEfin, hEtf,
      ← Finset.sum_fiberwise_of_maps_to (t := hOfin.toFinset.image φ)
          (fun p hp => Finset.mem_image_of_mem φ hp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp he
  have hp0O : p0 ∈ O := hOfin.mem_toFinset.mp hp0
  obtain ⟨hm, hn, hne, hdle⟩ := hp0O
  have hcomm : φ (p0.2, p0.1) = φ p0 := Set.pair_comm p0.2 p0.1
  have heqf : hOfin.toFinset.filter (fun p => φ p = φ p0) = {(p0.1, p0.2), (p0.2, p0.1)} := by
    ext p; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hpO, hpe⟩
      have h1 : p.1 ∈ φ p0 := hpe ▸ by simp [φ]
      have h2 : p.2 ∈ φ p0 := hpe ▸ by simp [φ]
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hpO.2.2.1
      · exact Or.inl (Prod.ext h1 h2)
      · exact Or.inr (Prod.ext h1 h2)
      · exact absurd (h1.trans h2.symm) hpO.2.2.1
    · rintro (rfl | rfl)
      · exact ⟨⟨hm, hn, hne, hdle⟩, rfl⟩
      · exact ⟨⟨hn, hm, hne.symm, dist_comm p0.1 p0.2 ▸ hdle⟩, hcomm⟩
  have hne' : (p0.1, p0.2) ≠ (p0.2, p0.1) := fun h => hne (Prod.mk.inj h).1
  rw [heqf, Finset.sum_pair hne']; simp only [φ, Set.pair_comm p0.2 p0.1]; ring

theorem H0_LT_SQRT2 : h0 < Real.sqrt 2 := by
  have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1.26 ^ 2) (by norm_num : (1.26 : ℝ) ^ 2 < 2)
  rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.26)] at h

theorem gamma_y_pos_le (V : Set V3) (X : Set V3) (e : Set V3) (_hp : Packing V)
    (_hs : saturated V) (_hm : X ∈ mcellSet V) (he : e ∈ edgeX V X) :
    0 ≤ gammaY V X lmfun e := by
  rw [gammaY, ite_eq_left he]
  exact mul_nonneg (DIHX_RANGE V X _ _).1 (lmfun_pos_le _)

theorem CARD_LIST_klemma {α : Type*} (s : Set α) (t : Set (List α)) (_hs : s.Finite)
    (_ht : t.Finite) :
    Nat.card {y : List α | ∃ u0 ∈ s, ∃ y1 ∈ t, y = u0 :: y1} = Nat.card s * Nat.card t := by
  have heq : {y : List α | ∃ u0 ∈ s, ∃ y1 ∈ t, y = u0 :: y1} =
      (fun p : α × List α => p.1 :: p.2) '' (s ×ˢ t) := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod]
    exact ⟨fun ⟨u0, hu0, y1, hy1, h⟩ => ⟨(u0, y1), ⟨hu0, hy1⟩, h.symm⟩,
           fun ⟨p, hp, h⟩ => ⟨p.1, hp.1, p.2, hp.2, h.symm⟩⟩
  rw [heq, p15_card_image _ _ (fun _ _ _ _ h => Prod.ext (List.cons.inj h).1 (List.cons.inj h).2),
      Nat.card_congr (Equiv.Set.prod s t), Nat.card_prod]

theorem CARD_LIST_klemma_2 {α : Type*} (s : Set α) (t : Set (List α)) (hs : s.Finite)
    (ht : t.Finite) :
    Nat.card {y : List α | ∃ u0 ∈ s, ∃ y1 ∈ t, y = u0 :: y1} = Nat.card s * Nat.card t :=
  CARD_LIST_klemma s t hs ht

theorem CARD_LIST_4_klemma {α : Type*} (s : Set α) (_hs : s.Finite) :
    Nat.card {y : List α | ∃ u0 ∈ s, ∃ u1 ∈ s, ∃ u2 ∈ s, ∃ u3 ∈ s, y = [u0, u1, u2, u3]}
      = Nat.card s * Nat.card s * Nat.card s * Nat.card s := by
  have heq : {y : List α | ∃ u0 ∈ s, ∃ u1 ∈ s, ∃ u2 ∈ s, ∃ u3 ∈ s, y = [u0, u1, u2, u3]} =
      (fun p : ((α × α) × α) × α => [p.1.1.1, p.1.1.2, p.1.2, p.2]) '' (((s ×ˢ s) ×ˢ s) ×ˢ s) := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod]
    exact ⟨fun ⟨u0, h0, u1, h1, u2, h2, u3, h3, h⟩ => ⟨(((u0, u1), u2), u3), ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩,
      h.symm⟩,
           fun ⟨p, hp, h⟩ => ⟨p.1.1.1, hp.1.1.1, p.1.1.2, hp.1.1.2, p.1.2, hp.1.2, p.2, hp.2,
             h.symm⟩⟩
  rw [heq, p15_card_image _ _ (fun p _ q _ h => by
        simp only [List.cons.injEq, and_true] at h
        exact Prod.ext (Prod.ext (Prod.ext h.1 h.2.1) h.2.2.1) h.2.2.2),
      Nat.card_congr (Equiv.Set.prod ((s ×ˢ s) ×ˢ s) s), Nat.card_prod,
      Nat.card_congr (Equiv.Set.prod (s ×ˢ s) s), Nat.card_prod,
      Nat.card_congr (Equiv.Set.prod s s), Nat.card_prod]

theorem BOUNDS_VGEN_klemma (u0 : V3) (V : Set V3) (r : ℝ) (hr : 0 ≤ r) (hp : Packing V) :
    ((Nat.card ↥(V ∩ Metric.ball u0 r) : ℕ) : ℝ) ≤ (r + 1) ^ 3 := by
  have key : ∀ T : Finset V3, (∀ v ∈ T, v ∈ V ∩ Metric.ball u0 r) → (T.card : ℝ) ≤ (r + 1) ^ 3 := by
    intro T hT
    have hdisj : (T : Set V3).PairwiseDisjoint (fun v => Metric.ball v 1) := fun u hu v hv hne =>
      Set.disjoint_left.2 fun w hwu hwv => by
        have := hp.dist_ge_two (hT u hu).1 (hT v hv).1 hne
        rw [Metric.mem_ball] at hwu hwv
        linarith [dist_triangle u w v, dist_comm u w ▸ hwu]
    have hsub : (⋃ v ∈ T, Metric.ball v 1) ⊆ Metric.ball u0 (r + 1) := by
      rintro w hw; simp only [mem_iUnion, exists_prop] at hw
      obtain ⟨v, hvT, hwv⟩ := hw
      have hvr : dist v u0 < r := Metric.mem_ball.mp (hT v hvT).2
      rw [Metric.mem_ball] at hwv ⊢; linarith [dist_triangle w v u0]
    have hle := measure_mono hsub (μ := volume)
    rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)] at hle
    simp only [EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul] at hle
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
    nlinarith [Real.pi_pos]
  have hfin : (V ∩ Metric.ball u0 r).Finite := by
    by_contra hinf
    obtain ⟨T, hTsub, hTcard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq (Nat.floor ((r + 1)
      ^ 3) + 1)
    have hb := key T fun v hv => hTsub (Finset.mem_coe.mpr hv)
    rw [hTcard] at hb; push_cast at hb
    linarith [Nat.lt_floor_add_one ((r + 1) ^ 3)]
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
  exact key hfin.toFinset fun v hv => hfin.mem_toFinset.mp hv

theorem BOUNDS_V4_klemma (u0 : V3) (V : Set V3) (hp : Packing V) :
    Nat.card ↥(V ∩ Metric.ball u0 4) ≤ 125 := by
  have h := BOUNDS_VGEN_klemma u0 V 4 (by norm_num) hp
  norm_num at h; exact_mod_cast h

theorem CARD_MCELL_CONTAINS_POINT_klemma :
    ∃ c : ℕ, ∀ (V : Set V3) (u0 : V3), saturated V → Packing V → u0 ∈ V →
      Nat.card {X : Set V3 | X ∈ mcellSet V ∧ u0 ∈ VX V X} ≤ c := by
  refine ⟨5 * 125 ^ 4, fun V u0 hs hp _ => ?_⟩
  let S : Set V3 := V ∩ Metric.ball u0 4
  have hSfin : S.Finite := (hp.finite_inter_ball (4 + ‖u0‖)).subset fun x ⟨hxV, hxb⟩ =>
    ⟨hxV, Metric.mem_ball.2 <| by
      have : dist x u0 < 4 := Metric.mem_ball.1 hxb
      linarith [dist_triangle x u0 0, show dist u0 0 = ‖u0‖ by rw [dist_eq_norm, sub_zero]]⟩
  let L : Set (List V3) := {y | ∃ u0 ∈ S, ∃ u1 ∈ S, ∃ u2 ∈ S, ∃ u3 ∈ S, y = [u0, u1, u2, u3]}
  have hLfin : L.Finite :=
    (((hSfin.prod (hSfin.prod (hSfin.prod hSfin))).image
      fun q : V3 × V3 × V3 × V3 => [q.1, q.2.1, q.2.2.1, q.2.2.2]).subset
      fun _ ⟨a, ha, b, hb, c, hc, d, hd, h⟩ => ⟨(a, b, c, d), ⟨ha, hb, hc, hd⟩, h.symm⟩)
  have hsub : {X : Set V3 | X ∈ mcellSet V ∧ u0 ∈ VX V X} ⊆
      (fun t : ℕ × List V3 => mcell t.1 V t.2) '' ((Set.Iic (4 : ℕ)) ×ˢ L) := by
    rintro X ⟨hm, hu0vx⟩
    obtain ⟨hk4, hbarp, hXp⟩ := p15_cellParams_exists_of_mcellSet V X hm
    by_cases hnull : nullSet X
    · rw [VX, ite_eq_left hnull] at hu0vx; exact hu0vx.elim
    by_cases hk0 : (cellParams V X).1 = 0
    · rw [VX, ite_eq_right hnull, ite_eq_left hk0] at hu0vx; exact hu0vx.elim
    have hu0tr : u0 ∈ ((truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2).toFinset : Set
      V3) := by
      rwa [VX, ite_eq_right hnull, ite_eq_right hk0] at hu0vx
    obtain ⟨⟨yl, hyl⟩, -⟩ := (TRUNCATE_SIMPLEX_INITIAL_SUBLIST ((cellParams V X).1 - 1)
      (truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2) (cellParams V X).2).1
      ⟨rfl, by have := hbarp.1; omega⟩
    have hu0list : u0 ∈ ((cellParams V X).2.toFinset : Set V3) :=
      Finset.mem_coe.mpr (List.mem_toFinset.mpr (hyl ▸ List.mem_append_left _ (List.mem_toFinset.mp
        hu0tr)))
    obtain ⟨a, b, c, d, hulp⟩ := BARV_3_EXPLICIT V (cellParams V X).2 hbarp
    have hpts : ∀ z ∈ ((cellParams V X).2.toFinset : Set V3), z ∈ S := fun z hz =>
      ⟨BARV_SUBSET V 3 _ hbarp hz, p15_barV3ImpFinite2 hp hs hbarp hu0list hz⟩
    exact ⟨((cellParams V X).1, (cellParams V X).2),
      ⟨hk4, a, hpts a (by simp [hulp]), b, hpts b (by simp [hulp]),
            c, hpts c (by simp [hulp]), d, hpts d (by simp [hulp]), hulp⟩, hXp.symm⟩
  have hdomfin : ((Set.Iic (4 : ℕ)) ×ˢ L).Finite := (Set.finite_Iic 4).prod hLfin
  have hS125 : Nat.card S ≤ 125 := BOUNDS_V4_klemma u0 V hp
  have h1 : Nat.card {X : Set V3 | X ∈ mcellSet V ∧ u0 ∈ VX V X} ≤ Nat.card ↥((Set.Iic (4 : ℕ)) ×ˢ
    L) := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard hsub (hdomfin.image _)).trans (Set.ncard_image_le hdomfin)
  rw [Nat.card_coe_set_eq ((Set.Iic (4 : ℕ)) ×ˢ L), Set.ncard_prod, Set.ncard_Iic_nat,
      ← Nat.card_coe_set_eq, CARD_LIST_4_klemma S hSfin] at h1
  have h2 := Nat.mul_le_mul hS125 hS125
  have h4 : Nat.card S * Nat.card S * Nat.card S * Nat.card S ≤ 125 ^ 4 := by
    calc _ = (Nat.card S * Nat.card S) * (Nat.card S * Nat.card S) := by ring
      _ ≤ (125 * 125) * (125 * 125) := Nat.mul_le_mul h2 h2
      _ = 125 ^ 4 := by norm_num
  exact h1.trans (Nat.mul_le_mul_left 5 h4)

theorem MCELL_SUBSET_BALL8_2 (V : Set V3) (X : Set V3) (v : V3) (hp : Packing V)
    (hs : saturated V) (hm : X ∈ mcellSet V) (hv : v ∈ X) : X ⊆ Metric.ball v 8 := by
  obtain ⟨i, ul, rfl, hb⟩ := hm
  exact MCELL_SUBSET_BALL8 v ul i V hp hs hb hv

theorem EDGEX_SUBSET_MCELL (V : Set V3) (X : Set V3) (e : Set V3) (hp : Packing V)
    (hs : saturated V) (hm : X ∈ mcellSet V) (he : e ∈ edgeX V X) : e ⊆ X := by
  obtain ⟨i, ul, rfl, hb⟩ := hm
  obtain ⟨u0, u1, rfl, hu0, hu1, _⟩ := he
  by_cases hnull : nullSet (mcell i V ul)
  · rw [VX, ite_eq_left hnull] at hu0; exact hu0.elim
  · have hVX := @HDTFNFZ V ul i u0 (mcell i V ul) hs hp hb rfl hnull
    rintro z (rfl | rfl)
    · exact (hVX ▸ hu0).2
    · exact (hVX ▸ hu1).2

theorem CRITICAL_EDGEX_SUBSET_MCELL (V : Set V3) (X : Set V3) (e : Set V3) (hp : Packing V)
    (hs : saturated V) (hm : X ∈ mcellSet V) (he : e ∈ criticalEdgeX V X) : e ⊆ X := by
  obtain ⟨u0, u1, rfl, hex, _, _⟩ := he
  exact EDGEX_SUBSET_MCELL V X {u0, u1} hp hs hm hex

private theorem finite_VX_raw (V X : Set V3) : (VX V X).Finite := by
  simp only [VX]; split_ifs
  · exact Set.finite_empty
  · exact Set.finite_empty
  · exact Finset.finite_toSet _

private theorem finite_edgeX_raw (V X : Set V3) : (edgeX V X).Finite :=
  (((finite_VX_raw V X).prod (finite_VX_raw V X)).image fun p : V3 × V3 => ({p.1, p.2} : Set
    V3)).subset
    fun _ ⟨u, v, h, hu, hv, _⟩ => ⟨(u, v), ⟨hu, hv⟩, h.symm⟩

theorem FINITE_VX (V : Set V3) (X : Set V3) (_hp : Packing V) (_hs : saturated V)
    (_hm : X ∈ mcellSet V) : (VX V X).Finite :=
  finite_VX_raw V X

theorem CARD_EDGEX_LE_16 (V : Set V3) (X : Set V3) (_hp : Packing V) (_hs : saturated V)
    (hm : X ∈ mcellSet V) : Nat.card (edgeX V X) ≤ 16 := by
  have hn : Nat.card (VX V X) ≤ 4 := by
    by_cases hnull : nullSet X
    · simp [VX, hnull]
    obtain ⟨hk, hbarq, _⟩ := p15_cellParams_exists_of_mcellSet V X hm
    by_cases hp0 : (cellParams V X).1 = 0
    · simp [VX, hnull, hp0]
    rw [VX, ite_eq_right hnull, ite_eq_right hp0]
    set tl := truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2
    have htsat : tl.length = (cellParams V X).1 - 1 + 1 :=
      (Classical.epsilon_spec (p := fun vl : List V3 => vl.length = (cellParams V X).1 - 1 + 1 ∧
        initialSublist vl (cellParams V X).2)
        ⟨(cellParams V X).2.take ((cellParams V X).1 - 1 + 1),
          List.length_take_of_le (by rw [hbarq.1]; omega),
          ⟨(cellParams V X).2.drop _, (List.take_append_drop _ _).symm⟩⟩).1
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    exact (List.toFinset_card_le tl).trans (by omega)
  have hfin := finite_VX_raw V X
  have hsub : edgeX V X ⊆ (fun p : V3 × V3 => ({p.1, p.2} : Set V3)) '' (VX V X ×ˢ VX V X) :=
    fun _ ⟨u, v, h, hu, hv, _⟩ => ⟨(u, v), ⟨hu, hv⟩, h.symm⟩
  have h1 : Nat.card (edgeX V X) ≤ Nat.card (VX V X ×ˢ VX V X) := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard hsub ((hfin.prod hfin).image _)).trans (Set.ncard_image_le (hfin.prod
      hfin))
  rw [Nat.card_congr (Equiv.Set.prod (VX V X) (VX V X)), Nat.card_prod] at h1
  exact h1.trans (by simpa using Nat.mul_le_mul hn hn)

theorem gamma_y_lmfun_bound2 :
    ∃ d : ℝ, ∀ (V : Set V3) (X : Set V3) (e : Set V3), Packing V → saturated V →
      X ∈ mcellSet V → e ∈ edgeX V X → gammaY V X lmfun e ≤ d := by
  refine ⟨Real.pi * (h0 / (h0 - 1)), fun V X e _ _ _ he => ?_⟩
  rw [gammaY, ite_eq_left he]
  exact mul_le_mul (DIHX_LE_PI V X _ _) (lmfun_bounded (by rw [HL_2]; positivity)) (lmfun_pos_le _)
    Real.pi_pos.le

private theorem sol0_bounds : Real.pi / 6 ≤ sol0 ∧ sol0 < Real.pi / 5 := by
  constructor
  · have hs0 : 0 ≤ Real.sin (Real.pi / 9) :=
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).le
    have hval : Real.sqrt 3 / 2 = 3 * Real.sin (Real.pi / 9) - 4 * Real.sin (Real.pi / 9) ^ 3 := by
      rw [← Real.sin_pi_div_three, show Real.pi / 3 = 3 * (Real.pi / 9) by ring, Real.sin_three_mul]
    have hsq3 : (23 : ℝ) / 27 < Real.sqrt 3 / 2 := by
      have h46 := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ ((46 : ℝ) / 27) ^ 2) (by norm_num :
        ((46 : ℝ) / 27) ^ 2 < 3)
      rw [Real.sqrt_sq (by norm_num)] at h46; linarith
    have hge : (1 : ℝ) / 3 ≤ Real.sin (Real.pi / 9) := by
      by_contra hc; push Not at hc
      have hsq : Real.sin (Real.pi / 9) ^ 2 < 1 / 9 := by nlinarith
      have hfac : 23 / 27 - (3 * Real.sin (Real.pi / 9) - 4 * Real.sin (Real.pi / 9) ^ 3) =
          (1 / 3 - Real.sin (Real.pi / 9)) * (3 - 4 * (Real.sin (Real.pi / 9) ^ 2 + Real.sin
            (Real.pi / 9) / 3 + 1 / 9)) := by ring
      have hpos : 0 < (1 / 3 - Real.sin (Real.pi / 9)) * (3 - 4 * (Real.sin (Real.pi / 9) ^ 2 +
        Real.sin (Real.pi / 9) / 3 + 1 / 9)) :=
        mul_pos (by linarith) (by linarith)
      linarith
    have hcos : (1 : ℝ) / 3 ≤ Real.cos (7 * Real.pi / 18) := by
      rw [show 7 * Real.pi / 18 = Real.pi / 2 - Real.pi / 9 by ring, Real.cos_pi_div_two_sub]; exact
        hge
    have hkey := Real.arccos_le_arccos hcos
    rw [Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at hkey
    unfold sol0; linarith
  · have hcos2 : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
      rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hsqrt5 : Real.sqrt 5 < 7 / 3 := by rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num
    have hkey : Real.arccos (1 / 3) < 2 * Real.pi / 5 := by
      have := Real.arccos_lt_arccos (Real.neg_one_le_cos _) (show Real.cos (2 * Real.pi / 5) < 1 / 3
        by linarith) (by norm_num)
      rwa [Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at this
    unfold sol0; linarith

theorem BOUND_GAMMA_X_lmfun :
    ∃ c : ℝ, ∀ (V : Set V3) (X : Set V3), Packing V → saturated V → X ∈ mcellSet V →
      gammaX V X lmfun ≤ c := by
  classical
  have ⟨hsol_lo, hsol_hi⟩ := sol0_bounds
  have htau : 0 < tau0 := by unfold tau0; linarith [Real.pi_pos]
  have hmm1 : 0 ≤ mm1 := div_nonneg (mul_nonneg (by linarith [Real.pi_pos]) (Real.sqrt_nonneg 8))
    htau.le
  have hmm2 : 0 ≤ mm2 := div_nonneg (mul_nonneg (by linarith [Real.pi_pos]) (Real.sqrt_nonneg 2))
    (by linarith)
  have hcoef2 : 0 ≤ 2 * mm1 / Real.pi := div_nonneg (by linarith) Real.pi_pos.le
  have hcoef8 : 0 ≤ 8 * mm2 / Real.pi := div_nonneg (by linarith) Real.pi_pos.le
  have h1 : (0 : ℝ) < h0 / (h0 - 1) := by norm_num [h0]
  refine ⟨4 / 3 * Real.pi * 8 ^ 3 + (8 * mm2 / Real.pi) * (16 * (Real.pi * (h0 / (h0 - 1)))),
    fun V X hp hs hm => ?_⟩
  rcases Set.eq_empty_or_nonempty X with rfl | ⟨p, hpX⟩
  · have hnull : nullSet (∅ : Set V3) := measure_empty
    have hvx0 : VX V ∅ = ∅ := by simp [VX, hnull]
    have hedg : edgeX V ∅ = ∅ := by ext; simp [edgeX, hvx0]
    have hzero : gammaX V ∅ lmfun = 0 := by
      simp [gammaX, totalSolid, hvx0, hedg, setSum, Measure.real_def]
    rw [hzero]; positivity
  · have hball : volume.real (Metric.ball p 8) = 4 / 3 * Real.pi * 8 ^ 3 := by
      rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
          ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by
            positivity)]; ring
    have hvol : volume.real X ≤ 4 / 3 * Real.pi * 8 ^ 3 :=
      hball ▸ measureReal_mono (MCELL_SUBSET_BALL8_2 V X p hp hs hm hpX) (by finiteness)
    have hts : 0 ≤ totalSolid V X := by
      rw [totalSolid, setSum, dite_eq_left (finite_VX_raw V X)]
      refine Finset.sum_nonneg fun x _ => ?_
      unfold sol; split
      · rename_i h
        exact div_nonneg (mul_nonneg (by norm_num) measureReal_nonneg) (pow_nonneg
          (Classical.choose_spec h).1.le 3)
      · exact le_rfl
    have hfinE := finite_edgeX_raw V X
    let gE : Set V3 → ℝ := fun e => if e ∈ edgeX V X then
      let q := Classical.epsilon fun r : V3 × V3 => e = {r.1, r.2}
      dihX V X (q.1, q.2) * lmfun (hl [q.1, q.2]) else 0
    have hsum : setSum (edgeX V X) gE ≤ 16 * (Real.pi * (h0 / (h0 - 1))) := by
      rw [setSum, dite_eq_left hfinE]
      have hle := Finset.sum_le_card_nsmul hfinE.toFinset gE (Real.pi * (h0 / (h0 - 1))) fun e _ =>
        by
        dsimp only [gE]
        split_ifs
        · refine mul_le_mul (DIHX_LE_PI V X _ _) (lmfun_bounded ?_) (lmfun_pos_le _) Real.pi_pos.le
          rw [HL_2]
          positivity
        · exact mul_nonneg Real.pi_pos.le h1.le
      rw [nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfinE, ← Nat.card_coe_set_eq] at hle
      have h16 : (Nat.card (edgeX V X) : ℝ) ≤ 16 := by exact_mod_cast CARD_EDGEX_LE_16 V X hp hs hm
      exact hle.trans (mul_le_mul_of_nonneg_right h16 (by positivity))
    change volume.real X - (2 * mm1 / Real.pi) * totalSolid V X + (8 * mm2 / Real.pi) * _ ≤ _
    nlinarith [mul_nonneg hcoef2 hts, mul_le_mul_of_nonneg_left hsum hcoef8]

end Kepler.Text
end
