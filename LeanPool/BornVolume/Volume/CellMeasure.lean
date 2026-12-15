/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.BornVolume.Volume.CellOpen

/-!
# Born weights are Fubini–Study volumes of cells, for every unit vector

For a unit `ψ ∈ ℂ^(M+1)`, let `b = ratioN (momentMap [ψ])`, a point of the closed simplex.
Coning the simplex from `b` cuts it into `M + 1` cells: the images of the open simplex
under the vertex-replacement maps `replaceMap b i` and under the affine map
`x ↦ apexLin b x + b`. These images agree with the closed cells up to Lebesgue-null sets.

* `fsMeasure_preimage_cell`: the preimage under `ratioN ∘ momentMap` of the cell for
  `i : Fin M` has Fubini–Study measure `‖⟨e_i, ψ⟩‖²`, the Born weight.
* `fsMeasure_preimage_apexCell`: the same for the last cell, with `‖⟨e_M, ψ⟩‖²`.

There is no hypothesis on the coordinates of `ψ`; some may vanish. Per cell:

* if `bᵢ > 0`, the vertex-replacement map has determinant `bᵢ ≠ 0`, the cell lies in the open
  simplex (`replaceMap_image_subset_of_closedSimplex`, under the closed-simplex bounds on `b`),
  and `fs_volume_eq_dirichlet` with `replaceMap_image_volume` gives the measure;
* if `bᵢ = 0`, the determinant is `0`, so the cell is Lebesgue-null
  (`Measure.addHaar_image_linearMap`), and `fs_volume_eq_dirichlet_inter` makes its preimage
  null too, which is the weight `0`;
* the apex cell is handled the same way, with `1 − ∑ b`.

A degenerate cell is not open, so measurability uses another route: the open simplex is
σ-compact, so its continuous images are σ-compact and hence Borel
(`image_openSimplexFree_measurableSet`).
-/

@[expose] public section

open MeasureTheory Set Matrix Matrix.UnitaryGroup
open scoped ENNReal LinearAlgebra.Projectivization

namespace BornVolume

variable {M : ℕ}

/-! ### Measurability of the cells, with no determinant hypothesis -/

/-- The open free simplex is σ-compact: it is an open subset of the locally
compact, second-countable `ℝ^M`, hence itself a locally compact second-countable
space, hence σ-compact (`sigmaCompactSpace_of_locallyCompact_secondCountable`). -/
theorem isSigmaCompact_openSimplexFree :
    IsSigmaCompact (openSimplexFree (M := M)) := by
  have : LocallyCompactSpace (openSimplexFree (M := M)) :=
    (isOpen_openSimplexFree (M := M)).locallyCompactSpace
  exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance

/-- **Det-free measurability of continuous images of the open simplex.** The
continuous image of a σ-compact set is σ-compact — a countable union of
compacts, each closed (T2) hence Borel. This works when `det = 0`, where the image is
not open. -/
theorem image_openSimplexFree_measurableSet {f : (Fin M → ℝ) → (Fin M → ℝ)}
    (hf : Continuous f) : MeasurableSet (f '' openSimplexFree) := by
  obtain ⟨K, hK, hKeq⟩ := isSigmaCompact_openSimplexFree.image hf
  rw [← hKeq]
  exact MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet

/-- The `i`-th cell is measurable, for **every** `b` (no
determinant hypothesis). -/
theorem replaceMap_image_measurableSet (b : Fin M → ℝ) (i : Fin M) :
    MeasurableSet ((replaceMap b i) '' openSimplexFree) :=
  image_openSimplexFree_measurableSet (replaceMap b i).continuous_of_finiteDimensional

/-- The cell opposite the origin `0` (the last outcome) is measurable, for **every** `b` (no
determinant hypothesis). -/
theorem apexMap_image_measurableSet (b : Fin M → ℝ) :
    MeasurableSet ((fun x => apexLin b x + b) '' openSimplexFree) :=
  image_openSimplexFree_measurableSet
    ((apexLin b).continuous_of_finiteDimensional.add continuous_const)

/-! ### The joint Dirichlet law without the subset hypothesis -/

/-- The volume law for an **arbitrary** measurable region `R` (no `R ⊆ openSimplexFree`):
the Fubini–Study measure of the preimage is `M!` times the Lebesgue measure of
`R ∩ openSimplexFree`. Used for the cells of measure zero. -/
theorem fs_volume_eq_dirichlet_inter (p₀ : CPN (M + 1)) {R : Set (Fin M → ℝ)}
    (hR : MeasurableSet R) :
    fsMeasure p₀ ((fun p => ratioN (fun i => momentMap p i)) ⁻¹' R)
      = (Nat.factorial M : ℝ≥0∞) * volume (R ∩ openSimplexFree) := by
  rw [← Measure.map_apply measurable_ratio_momentMap hR, map_ratioN_momentMap_fsMeasure,
    smul_apply, Measure.restrict_apply hR, smul_eq_mul]

/-! ### Subset lemmas under the closed-simplex bounds -/

/-- **The `i`-th cell lies in the open simplex**, assuming only `0 ≤ b`, `∑ b ≤ 1`, and
`0 < b i` (the only coordinate whose strict positivity the `k = i` coordinate of the image
needs). -/
theorem replaceMap_image_subset_of_closedSimplex (b : Fin M → ℝ) (i : Fin M)
    (hb0 : ∀ k, 0 ≤ b k) (hbsum : ∑ k, b k ≤ 1) (hbi : 0 < b i) :
    (replaceMap b i) '' openSimplexFree ⊆ openSimplexFree := by
  rintro _ ⟨t, ⟨htpos, htsum⟩, rfl⟩
  have hcompl : ∑ k, (if k = i then (0 : ℝ) else t k) = (∑ k, t k) - t i := by
    have h1 : ∑ k, ((if k = i then (0 : ℝ) else t k) + (if i = k then t k else 0)) = ∑ k, t k := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      by_cases hk : k = i
      · subst hk; simp
      · rw [ite_eq_right hk, ite_eq_right (Ne.symm hk), add_zero]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ i t,
      ite_eq_left (Finset.mem_univ i)] at h1
    linarith
  refine ⟨fun k => ?_, ?_⟩
  · rw [replaceMap_apply]
    by_cases hk : k = i
    · rw [ite_eq_left hk, add_zero, hk]
      exact mul_pos hbi (htpos i)
    · rw [ite_eq_right hk]
      have hbk := mul_nonneg (hb0 k) (le_of_lt (htpos i))
      linarith [htpos k]
  · rw [Finset.sum_congr rfl (fun k _ => replaceMap_apply b i t k), Finset.sum_add_distrib,
      ← Finset.sum_mul, hcompl]
    nlinarith [htsum, mul_nonneg (sub_nonneg.mpr hbsum) (le_of_lt (htpos i))]

/-- **The cell opposite the origin `0` (the last outcome) lies in the open simplex**, assuming
only `0 ≤ b` and `∑ b < 1` (its weight is `1 − ∑ b`). -/
theorem apexMap_image_subset_of_closedSimplex (b : Fin M → ℝ)
    (hb0 : ∀ k, 0 ≤ b k) (hbsum : ∑ k, b k < 1) :
    (fun x => apexLin b x + b) '' openSimplexFree ⊆ openSimplexFree := by
  rintro _ ⟨t, ⟨htpos, htsum⟩, rfl⟩
  have happ : ∀ k, (apexLin b t + b) k = t k + (1 - ∑ j, t j) * b k := by
    intro k; rw [Pi.add_apply, apexLin_apply]; ring
  refine ⟨fun k => ?_, ?_⟩
  · change (0 : ℝ) < (apexLin b t + b) k
    rw [happ]
    exact add_pos_of_pos_of_nonneg (htpos k)
      (mul_nonneg (sub_pos.mpr htsum).le (hb0 k))
  · change ∑ k, (apexLin b t + b) k < 1
    simp_rw [happ]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have bound := mul_lt_of_lt_one_right (sub_pos.mpr htsum) hbsum
    linarith

/-! ### Volume of the cell opposite the origin `0`, the last outcome (any `b` in the closed
simplex) -/

/-- The Lebesgue measure of the cell opposite the origin `0` (the last outcome) is `(1 − ∑ b)`
times the simplex volume, for any `b` with `∑ b ≤ 1`, including the degenerate `∑ b = 1`, where
the affine image is a translate of a `det = 0` linear image, hence null. (Translation
invariance + `Measure.addHaar_image_linearMap` + `apexLin_det`.) -/
theorem apexMap_image_volume (b : Fin M → ℝ) (hb : 0 ≤ 1 - ∑ k, b k) :
    volume ((fun x => apexLin b x + b) '' openSimplexFree)
      = ENNReal.ofReal (1 - ∑ k, b k) * volume (openSimplexFree (M := M)) := by
  have hregion : (fun x => apexLin b x + b) '' openSimplexFree
      = (fun y => y + b) '' (apexLin b '' openSimplexFree) :=
    (Set.image_image (fun y : Fin M → ℝ => y + b) (⇑(apexLin b)) openSimplexFree).symm
  have htrans : volume ((fun y : Fin M → ℝ => y + b) '' (apexLin b '' openSimplexFree))
      = volume (apexLin b '' openSimplexFree) := by
    rw [show (fun y : Fin M → ℝ => y + b) '' (apexLin b '' openSimplexFree)
          = (fun y => y + (-b)) ⁻¹' (apexLin b '' openSimplexFree) from by
        ext y; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx,
          fun hy => ⟨y + (-b), hy, by abel⟩⟩,
      measure_preimage_add_right]
  rw [hregion, htrans, Measure.addHaar_image_linearMap, apexLin_det, abs_of_nonneg hb]

/-! ### Born weights as Fubini–Study volumes -/

/-- **Born weights as Fubini–Study volumes, cell opposite vertex `i`.** For every unit `ψ`,
the states whose Born vector (in free coordinates) lies in the cell
`replaceMap b i '' openSimplexFree`, `b` the Born vector of `[ψ]`, have Fubini–Study measure
`‖⟨eᵢ, ψ⟩‖²`. Cells with `bᵢ > 0` by the subset lemma; cells with `bᵢ = 0` because the image has
determinant `0`, so it is Lebesgue-null, and `fs_volume_eq_dirichlet_inter` makes its preimage
null. -/
theorem fsMeasure_preimage_cell (p₀ : CPN (M + 1))
    (ψ : EuclideanSpace ℂ (Fin (M + 1))) (hψ0 : ψ ≠ 0) (hψ : ‖ψ‖ = 1) (i : Fin M) :
    fsMeasure p₀
        ((fun p => ratioN (fun j => momentMap p j))
          ⁻¹' (replaceMap (ratioN (fun j => momentMap (Projectivization.mk ℂ ψ hψ0) j)) i
            '' openSimplexFree))
      = ENNReal.ofReal (‖inner ℂ (EuclideanSpace.single (Fin.castSucc i) (1 : ℂ)) ψ‖ ^ 2) := by
  set b : Fin M → ℝ := ratioN (fun j => momentMap (Projectivization.mk ℂ ψ hψ0) j) with hb
  have hbi : b i = ‖inner ℂ (EuclideanSpace.single (Fin.castSucc i) (1 : ℂ)) ψ‖ ^ 2 := by
    rw [hb]; exact ratioN_momentMap_castSucc ψ hψ0 hψ i
  have hb0 : ∀ k, 0 ≤ b k := fun k => by
    rw [hb, ratioN_momentMap_castSucc ψ hψ0 hψ k]; positivity
  have hbsum : ∑ k, b k ≤ 1 := by
    have h := one_sub_sum_ratioN_momentMap ψ hψ0 hψ
    rw [← hb] at h
    linarith [sq_nonneg ‖inner ℂ (EuclideanSpace.single (Fin.last M) (1 : ℂ)) ψ‖]
  rcases (hb0 i).lt_or_eq with hbi_pos | hbi_zero
  · -- positive branch: det = b i ≠ 0, so the image is open and lies in the simplex.
    have hdet : LinearMap.det (replaceMap b i) ≠ 0 := by
      rw [replaceMap_det]; exact ne_of_gt hbi_pos
    rw [fs_volume_eq_dirichlet p₀ (replaceMap_image_isOpen b i hdet).measurableSet
        (replaceMap_image_subset_of_closedSimplex b i hb0 hbsum hbi_pos),
      replaceMap_image_volume b i (hb0 i), volume_openSimplexFree, hbi]
    have hfac : (Nat.factorial M : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero M
    have hfac_top : (Nat.factorial M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [← mul_assoc, mul_comm (Nat.factorial M : ℝ≥0∞)
        (ENNReal.ofReal (‖inner ℂ (EuclideanSpace.single (Fin.castSucc i) (1 : ℂ)) ψ‖ ^ 2)),
      mul_assoc, ENNReal.mul_inv_cancel hfac hfac_top, mul_one]
  · -- zero branch: det = 0 ⟹ the cell is Lebesgue-null ⟹ FS-null = Born weight.
    have hvol : volume ((replaceMap b i) '' openSimplexFree) = 0 := by
      rw [replaceMap_image_volume b i (hb0 i), ← hbi_zero, ENNReal.ofReal_zero, zero_mul]
    have hinter : volume ((replaceMap b i '' openSimplexFree) ∩ openSimplexFree) = 0 :=
      measure_mono_null Set.inter_subset_left hvol
    rw [fs_volume_eq_dirichlet_inter p₀ (replaceMap_image_measurableSet b i), hinter,
      mul_zero, ← hbi, ← hbi_zero, ENNReal.ofReal_zero]

/-- **Born weights as Fubini–Study volumes, cell opposite the origin `0` (the last outcome).**
The same for the last coordinate, with weight `1 − ∑ b = ‖⟨e_M, ψ⟩‖²`. -/
theorem fsMeasure_preimage_apexCell (p₀ : CPN (M + 1))
    (ψ : EuclideanSpace ℂ (Fin (M + 1))) (hψ0 : ψ ≠ 0) (hψ : ‖ψ‖ = 1) :
    fsMeasure p₀
        ((fun p => ratioN (fun j => momentMap p j))
          ⁻¹' ((fun x => apexLin (ratioN (fun j => momentMap (Projectivization.mk ℂ ψ hψ0) j)) x
              + ratioN (fun j => momentMap (Projectivization.mk ℂ ψ hψ0) j)) '' openSimplexFree))
      = ENNReal.ofReal (‖inner ℂ (EuclideanSpace.single (Fin.last M) (1 : ℂ)) ψ‖ ^ 2) := by
  set b : Fin M → ℝ := ratioN (fun j => momentMap (Projectivization.mk ℂ ψ hψ0) j) with hb
  have hlast : (1 : ℝ) - ∑ k, b k
      = ‖inner ℂ (EuclideanSpace.single (Fin.last M) (1 : ℂ)) ψ‖ ^ 2 := by
    have h := one_sub_sum_ratioN_momentMap ψ hψ0 hψ
    rw [← hb] at h
    exact h
  have hb0 : ∀ k, 0 ≤ b k := fun k => by
    rw [hb, ratioN_momentMap_castSucc ψ hψ0 hψ k]; positivity
  have hb_nonneg : 0 ≤ 1 - ∑ k, b k := by rw [hlast]; positivity
  rcases hb_nonneg.lt_or_eq with hpos | hzero
  · -- positive branch: apex weight 1 − ∑b > 0 (= the subset lemma's hypothesis).
    have hbsum : ∑ k, b k < 1 := by linarith
    have hdet : LinearMap.det (apexLin b) ≠ 0 := by
      rw [apexLin_det]; exact ne_of_gt hpos
    rw [fs_volume_eq_dirichlet p₀ (apexLin_image_isOpen b hdet).measurableSet
        (apexMap_image_subset_of_closedSimplex b hb0 hbsum),
      apexMap_image_volume b hb_nonneg, volume_openSimplexFree, hlast]
    have hfac : (Nat.factorial M : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero M
    have hfac_top : (Nat.factorial M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [← mul_assoc, mul_comm (Nat.factorial M : ℝ≥0∞)
        (ENNReal.ofReal (‖inner ℂ (EuclideanSpace.single (Fin.last M) (1 : ℂ)) ψ‖ ^ 2)),
      mul_assoc, ENNReal.mul_inv_cancel hfac hfac_top, mul_one]
  · -- zero branch: ∑b = 1 ⟹ det (apexLin b) = 0 ⟹ null cell = Born weight 0.
    have hvol : volume ((fun x => apexLin b x + b) '' openSimplexFree) = 0 := by
      rw [apexMap_image_volume b hb_nonneg, ← hzero, ENNReal.ofReal_zero, zero_mul]
    have hinter :
        volume (((fun x => apexLin b x + b) '' openSimplexFree) ∩ openSimplexFree) = 0 :=
      measure_mono_null Set.inter_subset_left hvol
    rw [fs_volume_eq_dirichlet_inter p₀ (apexMap_image_measurableSet b), hinter,
      mul_zero, ← hlast, ← hzero, ENNReal.ofReal_zero]

end BornVolume
