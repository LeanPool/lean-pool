/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccountingAuxEntryMeanBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLawTranslateAuxPeriod

/-!
# The corner gauges have the same law

Source: Part V, Section 7.2.

"The correction from the two exterior gauges to raw `Q_n` has conditional mean zero, since those two
integrable gauges
have the same marginal law." The world transformation (relabel the grid roads by `(Δ₁, Δ₂)`,
translate by
`Δ₁ nA + Δ₂ nB`) preserves the law (`worldTranslate_measurePreserving`, `worldLaw_map_restrict`),
carries the canonical crossing `(i, j)` to the canonical crossing
`(i - Δ₁, j - Δ₂)` with a shift of the occurrence index of the `A`-road, and carries the marked
gauge of the road at
level `m + Δ₁` to the marked gauge at level `m` (`markedGauge_translate` and the covariance of the
road). Hence the corner gauge
`cornerGauge π i j` is the corner gauge at `(i - Δ₁, j - Δ₂)` of the transformed world, and its mean
does not depend on
the corner.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

namespace AccountingAux

namespace EntryMean

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

open GridCornerPotentialMeanAux (labelShift labelShift_injective)

/-- The relabelling `labelShift` of the grid roads as an equivalence. -/
def labelShiftEquiv (Δ₁ Δ₂ : ℤ) : (Bool × ℤ) ≃ (Bool × ℤ) where
  toFun := labelShift Δ₁ Δ₂
  invFun := labelShift (-Δ₁) (-Δ₂)
  left_inv := by
    rintro ⟨b, k⟩
    cases b <;> simp [labelShift]
  right_inv := by
    rintro ⟨b, k⟩
    cases b <;> simp [labelShift]

/-! ### The index of the canonical crossing under the transformation -/

open Classical in
/-- The `A`-copy index of the canonical crossing is carried by the re-indexing. -/
theorem crossing_index_transfer {Λ : Type} (π : RoadPair P g n) (cA cB cA' cB' : RoadCopy Λ)
    (o o' : Plane) (x x' : World π.U Λ) (z : ℤ × ℤ) (kA kB mA mB : ℤ)
    (hAv : ∀ j : ℤ, (copyWalk π cA x).val.1 (j + kA) = (copyWalk π cA' x').val.1 j + z)
    (hAt : ∀ t : ℝ, (copyWalk π cA x).val.2 (t + kA) = (copyWalk π cA' x').val.2 t + mA)
    (hBv : ∀ j : ℤ, (copyWalk π cB x).val.1 (j + kB) = (copyWalk π cB' x').val.1 j + z)
    (hBt : ∀ t : ℝ, (copyWalk π cB x).val.2 (t + kB) = (copyWalk π cB' x').val.2 t + mB)
    (htA : copyParameterAt g n cA o = copyParameterAt g n cA' o' + mA)
    (htB : copyParameterAt g n cB o = copyParameterAt g n cB' o' + mB) :
    (crossingVertex π cA cB o x).map Prod.fst =
      ((crossingVertex π cA' cB' o' x').map Prod.fst).map (· + kA) := by
  have hA := GridCornerPotentialMeanAux.okA_shift π cA cB cA' cB' o o' x x' z kA kB mA mB hAv hAt
    hBv hBt
    htA htB
  rw [GridCornerPotentialMeanAux.crossingVertex_map_fst,
    GridCornerPotentialMeanAux.crossingVertex_map_fst]
  by_cases hex : ∃ j, GridCornerPotentialMeanAux.okA π cA' cB' o' x' j
  · have hex2 : ∃ k, GridCornerPotentialMeanAux.okA π cA cB o x k := by
      obtain ⟨j, hj⟩ := hex
      exact ⟨j + kA, (hA j).2 hj⟩
    have hfinite : Set.Finite {j | GridCornerPotentialMeanAux.okA π cA' cB' o' x' j} :=
      (CrossingVertexSpecAux.finite_window (copyWalk π cA' x') (copyParameterAt g n cA' o')
        (6 * ((g.s : ℝ) / 1000))).subset fun _ h => h.1
    have hb := hfinite.bddBelow
    rw [ite_eq_left hex2, ite_eq_left hex]
    simp only [Option.map_some]
    rw [GridCornerPotentialMeanAux.sInf_pred_shift kA hA hb hex]
  · have hex2 : ¬ ∃ k, GridCornerPotentialMeanAux.okA π cA cB o x k := by
      rintro ⟨k, hk⟩
      exact hex ⟨k - kA, (hA _).1 (by simpa using hk)⟩
    rw [ite_eq_right hex2, ite_eq_right hex]
    rfl

/-! ### The corner gauge in the transformed world -/

theorem ae_cornerGauge_transform
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (π : RoadPair P g n) {a b : ℤ × ℤ}
    (ha : toPlane a = (n : ℝ) • directionA g) (hb : toPlane b = (n : ℝ) • directionB g)
    (i j i' j' : ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
      cornerGauge π i j x = cornerGauge π i' j'
        (GridCornerPotentialMeanAux.worldTransform π.U (labelShift (i - i') (j - j'))
          ((i - i') • a + (j - j') • b) x) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hA := GridCornerPotentialMeanAux.ae_comparison F hPF p hp hMoment hAtom hμ π
    (labelShift (i - i') (j - j'))
    (gridRoad g n 0 (false, j)) (gridRoad g n 0 (false, j')) ((i - i') • a + (j - j') • b)
    ((i - i') • a) (i - i') (by simp [gridRoad]) (by simp [labelShift, gridRoad])
    (by
      rw [GridCornerPotentialMeanAux.gridRoad_false hb, GridCornerPotentialMeanAux.gridRoad_false
        hb]
      ext <;> simp <;> ring)
    (by
      rw [GridCornerPotentialMeanAux.gridRoad_false hb, GridCornerPotentialMeanAux.toPlane_zsmul,
        ha,
        smul_comm]
      rfl)
  have hB := GridCornerPotentialMeanAux.ae_comparison F hPF p hp hMoment hAtom hμ π
    (labelShift (i - i') (j - j'))
    (gridRoad g n 0 (true, i)) (gridRoad g n 0 (true, i')) ((i - i') • a + (j - j') • b)
    ((j - j') • b) (j - j') (by simp [gridRoad]) (by simp [labelShift, gridRoad])
    (by
      rw [GridCornerPotentialMeanAux.gridRoad_true ha, GridCornerPotentialMeanAux.gridRoad_true ha]
      ext <;> simp <;> ring)
    (by
      rw [GridCornerPotentialMeanAux.gridRoad_true ha, GridCornerPotentialMeanAux.toPlane_zsmul, hb,
        smul_comm]
      rfl)
  have hw : toPlane ((i - i') • a) =
      (n : ℝ) • (((i - i' : ℤ) : ℝ) • copyDirection g (gridRoad g n 0 (false, j))) := by
    rw [GridCornerPotentialMeanAux.gridRoad_false hb, GridCornerPotentialMeanAux.toPlane_zsmul, ha,
      smul_comm]
    rfl
  have hG := LinkLawTranslateAux.ae_markedGauge_period F hPF p hp hMoment hAtom hμ π
    (gridRoad g n 0 (false, j)) (i - i') ((i - i') • a) hw
  filter_upwards [hA, hB, hG] with x hxA hxB hxG
  obtain ⟨kA, hAv, hAt⟩ := hxA
  obtain ⟨kB, hBv, hBt⟩ := hxB
  set T := GridCornerPotentialMeanAux.worldTransform π.U (labelShift (i - i') (j - j'))
    ((i - i') • a + (j - j') • b) x with hT
  have hidx := crossing_index_transfer π (gridRoad g n 0 (false, j)) (gridRoad g n 0 (true, i))
    (gridRoad g n 0 (false, j')) (gridRoad g n 0 (true, i'))
    ((i : ℝ) • directionA g + (j : ℝ) • directionB g)
    ((i' : ℝ) • directionA g + (j' : ℝ) • directionB g) x T ((i - i') • a + (j - j') • b) kA kB
    (i - i') (j - j') hAv hAt hBv hBt
    (by
      rw [GridCornerPotentialMeanAux.copyParameterAt_gridRoad_false hb,
        GridCornerPotentialMeanAux.copyParameterAt_gridRoad_false hb]
      push_cast
      ring)
    (by
      rw [GridCornerPotentialMeanAux.copyParameterAt_gridRoad_true ha,
        GridCornerPotentialMeanAux.copyParameterAt_gridRoad_true ha]
      push_cast
      ring)
  -- the gauges correspond
  have hcopy : (gridRoad g n 0 (false, j)).translate ((i - i') • a) =
      (⟨(gridRoad g n 0 (false, j')).isB, (gridRoad g n 0 (false, j')).shift + ((i - i') • a + (j -
        j') • b),
        labelShiftEquiv (i - i') (j - j') (gridRoad g n 0 (false, j')).label⟩ : RoadCopy (Bool ×
          ℤ)) := by
    rw [GridCornerPotentialMeanAux.gridRoad_false hb, GridCornerPotentialMeanAux.gridRoad_false hb]
    change (⟨false, j • b + (i - i') • a, (false, j)⟩ : RoadCopy (Bool × ℤ)) =
      ⟨false, j' • b + ((i - i') • a + (j - j') • b), (false, j' + (j - j'))⟩
    congr 1
    · ext <;> simp <;> ring
    · simp
  have hgauge : ∀ m : ℤ, markedGauge π (gridRoad g n 0 (false, j)) x (m + (i - i')) =
      markedGauge π (gridRoad g n 0 (false, j')) T m := fun m => by
    have h1 := LinkLawTranslateAux.markedGauge_transform F hPF p hp hMoment hAtom hμ π
      ((i - i') • a + (j - j') • b) (labelShiftEquiv (i - i') (j - j')) (gridRoad g n 0 (false,
        j')) x m
    rw [← hcopy, hxG m] at h1
    exact h1.symm
  have hcorr : LinkLawTranslateAux.CopyCorr π (gridRoad g n 0 (false, j)) (gridRoad g n 0 (false,
    j')) x T
      kA (i - i') ((i - i') • a + (j - j') • b) :=
    { walk := ⟨hAv, hAt⟩
      weights := rfl
      gauge := hgauge }
  unfold cornerGauge
  rcases hx' : gridCrossing π i' j' T with _ | k'
  · have h0 : gridCrossing π i j x = none := by
      have := hidx
      change (gridCrossing π i j x).map Prod.fst = ((gridCrossing π i' j' T).map Prod.fst).map (· +
        kA) at this
      rw [hx'] at this
      simpa using this
    rw [h0]
  · have h1 : ∃ k, gridCrossing π i j x = some k ∧ k.1 = k'.1 + kA := by
      have := hidx
      change (gridCrossing π i j x).map Prod.fst = ((gridCrossing π i' j' T).map Prod.fst).map (· +
        kA) at this
      rw [hx'] at this
      simp only [Option.map_some] at this
      obtain ⟨k, hk, hk'⟩ := Option.map_eq_some_iff.1 this
      exact ⟨k, hk, hk'⟩
    obtain ⟨k, hk, hk1⟩ := h1
    rw [hk]
    simp only []
    rw [hk1]
    push_cast
    exact LinkLawTranslateAux.gaugeAt_corr hcorr (k'.1 : ℝ)

/-- The corner gauges at two corners have the same mean. -/
theorem integral_cornerGauge_eq
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (π : RoadPair P g n) {a b : ℤ × ℤ}
    (ha : toPlane a = (n : ℝ) • directionA g) (hb : toPlane b = (n : ℝ) • directionB g)
    (i j i' j' : ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∫ x, cornerGauge π i' j' x ∂(worldLaw P π.U (Bool × ℤ)) =
      ∫ x, cornerGauge π i j x ∂(worldLaw P π.U (Bool × ℤ)) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hΦ := GridCornerPotentialMeanAux.measurePreserving_worldTransform P F hPF π.U
    (labelShift_injective (i - i') (j - j')) ((i - i') • a + (j - j') • b)
  have hae := ae_cornerGauge_transform F hPF p hp hMoment hAtom hμ π ha hb i j i' j'
  have hmap := integral_map (μ := worldLaw P π.U (Bool × ℤ)) hΦ.measurable.aemeasurable
    (φ := GridCornerPotentialMeanAux.worldTransform π.U (labelShift (i - i') (j - j'))
      ((i - i') • a + (j - j') • b))
    (f := cornerGauge π i' j') (measurable_cornerGauge π i' j').aestronglyMeasurable
  rw [hΦ.map_eq] at hmap
  change ∫ x, cornerGauge π i' j' x ∂(worldLaw P π.U (Bool × ℤ)) =
    ∫ x, cornerGauge π i j x ∂(worldLaw P π.U (Bool × ℤ))
  rw [hmap]
  exact (integral_congr_ae hae).symm

end EntryMean

end AccountingAux

end AhlbergHoffman.Strict.Improvement
