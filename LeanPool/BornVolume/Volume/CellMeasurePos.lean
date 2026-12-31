/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.BornVolume.Volume.MomentDirichletN
public import LeanPool.BornVolume.Volume.VertexReplacement
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The Fubini–Study measure of a region of the simplex

From `map_ratioN_momentMap_fsMeasure`:

* `fs_volume_eq_dirichlet`: for a measurable `R ⊆ openSimplexFree`, the preimage of `R` under
  `ratioN ∘ momentMap` has Fubini–Study measure `M!` times the Lebesgue measure of `R`.
* `volume_openSimplexFree`: the open simplex has volume `(M!)⁻¹`, because `fsMeasure p₀` is a
  probability measure.
* `replaceMap_apply`, `apexLin_apply`, `apexLin_det`: coordinate formulas for the two kinds of
  cell map, and `det (apexLin b) = 1 − ∑ b`.
-/

@[expose] public section

open MeasureTheory Set Matrix Matrix.UnitaryGroup
open scoped ENNReal LinearAlgebra.Projectivization

namespace BornVolume

variable {M : ℕ}

/-- The free-coordinate moment map `p ↦ ratioN (momentMap p)` is measurable. -/
theorem measurable_ratio_momentMap :
    Measurable (fun p : CPN (M + 1) => ratioN (fun i => momentMap p i)) := by
  have hmoment : Measurable (fun p : CPN (M + 1) => fun i => momentMap p i) :=
    measurable_pi_iff.mpr (fun i => momentMap_measurable i)
  have hratio : Measurable (ratioN (M := M)) :=
    measurable_pi_iff.mpr (fun k => (measurable_pi_apply _).div
      (Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i)))
  exact hratio.comp hmoment

/-- **The volume law on `ℂℙ^M`.** For a measurable region `R` of the free moment
simplex with `R ⊆ openSimplexFree`, the Fubini–Study measure of its preimage under the moment
map equals `M!` times the Lebesgue measure of `R`. A restatement of
`map_ratioN_momentMap_fsMeasure`. -/
theorem fs_volume_eq_dirichlet (p₀ : CPN (M + 1)) {R : Set (Fin M → ℝ)}
    (hR : MeasurableSet R) (hRsub : R ⊆ openSimplexFree) :
    fsMeasure p₀ ((fun p => ratioN (fun i => momentMap p i)) ⁻¹' R)
      = (Nat.factorial M : ℝ≥0∞) * volume R := by
  rw [← Measure.map_apply measurable_ratio_momentMap hR, map_ratioN_momentMap_fsMeasure,
    smul_apply, Measure.restrict_apply hR, smul_eq_mul,
    Set.inter_eq_left.mpr hRsub]

/-- **The open simplex has volume `(M!)⁻¹`.** Forced by `μ_FS` being a
probability measure: pushing it forward gives `M! · vol|_{openSimplexFree}`, whose total
mass is `1`. -/
theorem volume_openSimplexFree :
    volume (openSimplexFree (M := M)) = (Nat.factorial M : ℝ≥0∞)⁻¹ := by
  set p₀ : CPN (M + 1) :=
    Projectivization.mk ℂ (EuclideanSpace.single (0 : Fin (M + 1)) (1 : ℂ))
      (by simp [EuclideanSpace.single]) with hp₀
  have hkey : (Nat.factorial M : ℝ≥0∞) * volume (openSimplexFree (M := M)) = 1 := by
    have h := congrArg (fun μ : Measure (Fin M → ℝ) => μ Set.univ)
      (map_ratioN_momentMap_fsMeasure p₀)
    simp only [Measure.map_apply measurable_ratio_momentMap MeasurableSet.univ,
      Set.preimage_univ, measure_univ, smul_apply,
      Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, smul_eq_mul] at h
    exact h.symm
  have hfac : (Nat.factorial M : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero M
  have hfac_top : (Nat.factorial M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc volume (openSimplexFree (M := M))
      = ((Nat.factorial M : ℝ≥0∞)⁻¹ * (Nat.factorial M : ℝ≥0∞)) *
          volume (openSimplexFree (M := M)) := by
        rw [ENNReal.inv_mul_cancel hfac hfac_top, one_mul]
    _ = (Nat.factorial M : ℝ≥0∞)⁻¹ *
        ((Nat.factorial M : ℝ≥0∞) * volume (openSimplexFree (M := M))) := by
        rw [mul_assoc]
    _ = (Nat.factorial M : ℝ≥0∞)⁻¹ := by rw [hkey, mul_one]

/-! ### Coordinate formulas for the cell maps -/

/-- Coordinate formula for the vertex-replacement map:
`(replaceMap b i t) k = b k · t i + (t k if k ≠ i else 0)`. -/
theorem replaceMap_apply {N : ℕ} (b : Fin N → ℝ) (i : Fin N) (t : Fin N → ℝ) (k : Fin N) :
    (replaceMap b i) t k = b k * t i + (if k = i then 0 else t k) := by
  classical
  rw [replaceMap, Matrix.toLin'_apply', Matrix.mulVecLin_apply]
  change (∑ j, ((1 : Matrix (Fin N) (Fin N) ℝ).updateCol i b) k j * t j) = _
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Matrix.updateCol_apply,
    ite_eq_left rfl]
  congr 1
  rw [Finset.sum_congr rfl (fun j hj => by
    rw [Matrix.updateCol_apply, ite_eq_right (Finset.ne_of_mem_erase hj), Matrix.one_apply, ite_mul,
      one_mul, zero_mul]),
    Finset.sum_ite_eq (Finset.univ.erase i) k t]
  by_cases hk : k = i <;> simp [Finset.mem_erase, hk]

/-- The open free simplex is an open set. -/
theorem isOpen_openSimplexFree {M : ℕ} : IsOpen (openSimplexFree (M := M)) := by
  rw [openSimplexFree, Set.ofPred_and]
  refine IsOpen.inter ?_ ?_
  · rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (continuous_apply k)
  · exact isOpen_lt (continuous_finsetSum _ fun k _ => continuous_apply k) continuous_const

/-! ### The cell opposite the origin `0` (the last outcome)

In free coordinates the last coordinate, index `M`, corresponds to the origin `0` of the simplex.
Its cell is the simplex with the origin `0` moved to `b`: the image under the **affine** map
`A(x) = L(x) + b` with linear part `L(x) = x − (∑x)•b`, and `det L = 1 − ∑b = b_M`. -/

-- `apexLin` is defined in `VertexReplacement.lean`, next to `replaceMap` (see there).

/-- Coordinate formula for the apex linear part: `(apexLin b x) k = x k − (∑ x)·b k`. -/
theorem apexLin_apply (b : Fin M → ℝ) (x : Fin M → ℝ) (k : Fin M) :
    (apexLin b) x k = x k - (∑ j, x j) * b k := by
  rw [apexLin, Matrix.toLin'_apply', Matrix.mulVecLin_apply]
  change ((1 - Matrix.of (fun (k : Fin M) (_ : Fin M) => b k)) *ᵥ x) k = _
  rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.one_mulVec]
  congr 1
  simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, ← Finset.mul_sum, mul_comm]

/-- `det (apexLin b) = 1 − ∑ b` (matrix determinant lemma via `det_one_sub_mul_comm`). -/
theorem apexLin_det (b : Fin M → ℝ) : LinearMap.det (apexLin b) = 1 - ∑ k, b k := by
  rw [apexLin, Matrix.toLin'_apply', Matrix.det_mulVecLin]
  rw [show (Matrix.of (fun (k : Fin M) (_ : Fin M) => b k))
        = (Matrix.of (fun (k : Fin M) (_ : Fin 1) => b k))
          * (Matrix.of (fun (_ : Fin 1) (_ : Fin M) => (1 : ℝ))) from by
      ext k j; simp [Matrix.mul_apply]]
  rw [Matrix.det_one_sub_mul_comm, Matrix.det_fin_one]
  simp [Matrix.mul_apply, Matrix.sub_apply]

end BornVolume
