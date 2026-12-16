/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.ConeGraph
public import LeanPool.OpaqueSets.Reduction

/-! The upper bound for actual cones, without an area-formula assumption. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory Set Metric
open scoped ENNReal BigOperators

/-- For an ellipsoidal cone the lateral surface and the open base are disjoint
subsets of its frontier. The open base has the same area as the closed base. -/
theorem stretchedCone_excess {k : ℕ} [Nontrivial (Space k)]
    (w : Fin k → ℝ) (hw : ∀ i, 0 < w i) (H : ℝ) (hH : 0 < H)
    (u : ℝ) (hu : 0 < u) (hmin : ∀ i, u ≤ w i) :
    let K := stretchedConeMap w hw H hH '' unitSolidCone (Space k)
    barrierInf K ≤ hmeasure k (frontier K) / 2 +
      ENNReal.ofReal (unitVolume k * (∏ i, w i) * ((1 + (H / u) ^ 2) ^ k - 1) / 2) := by
  classical
  let e := baseEquiv w hw
  let T := stretchedConeMap w hw H hH
  let K := T '' unitSolidCone (Space k)
  let D := e '' closedBall (0 : Space k) 1
  let wall := coneRoof w H '' D
  let floor := (fun x : Space k => joinHeight x 0) '' (e '' ball (0 : Space k) 1)
  let L : NNReal := ⟨1 + (H / u) ^ 2, by positivity⟩
  change barrierInf K ≤ hmeasure k (frontier K) / 2 + _
  have hlip : LipschitzWith L (coneRoof w H) := coneRoof_lipschitz w hH hu hmin
  have hD : IsCompact D := (isCompact_closedBall (0 : Space k) 1).image
    e.toContinuousLinearEquiv.continuous
  have hWall : IsCompact wall := hD.image hlip.continuous
  have hDfinite : volume D ≠ ∞ := hD.measure_ne_top
  have hcost : hmeasure k wall ≤ (L : ℝ≥0∞) ^ k * volume D := graph_measure_le hlip D
  have hfinite : hmeasure k wall ≠ ∞ := ne_top_of_le_ne_top (by finiteness) hcost
  have hDreal : volume.real D = unitVolume k * ∏ i, w i := by
    rw [Measure.real, show volume D = _ from baseEquiv_volume w hw (closedBall 0 1),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => (hw i).le)]
    exact mul_comm _ _
  have hwallEq : wall = T '' unitConeLateral (Space k) := roof_image_eq_lateral w hw H hH
  have hb : BlocksLines K wall := by
    rw [hwallEq]
    simpa [K] using affineConeLateral_blocksLines T (0 : Space (k + 1))
  have hInf : barrierInf K ≤ hmeasure k wall := by
    have hr : Rectifiable k wall := rectifiable_graph hlip hD
    simpa using barrierInf_le_measure (B := wall) (K := K) (by simpa using hr) hb
  have hfloor : hmeasure k floor = volume D := by
    change hmeasure k ((fun x : Space k => joinHeight x 0) '' (e '' ball 0 1)) = _
    rw [joinHeight_zero_isometry.euclideanHausdorffMeasure_image,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    change volume (baseEquiv w hw '' ball 0 1) = volume (baseEquiv w hw '' closedBall 0 1)
    rw [baseEquiv_volume, baseEquiv_volume, Measure.addHaar_closedBall_eq_addHaar_ball volume]
  have hdis : Disjoint floor wall := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ h
    rw [hwallEq] at h
    obtain ⟨⟨x, z⟩, ⟨_, he⟩, hj⟩ := h
    change joinHeight (diagonalMap w x) (H * z) = joinHeight (diagonalMap w p) 0 at hj
    have hlast := congrArg (fun q : Space (k + 1) => q (Fin.last k)) hj
    have hprod : H * z = 0 := by simpa using hlast
    have hz : z = 0 := (mul_eq_zero.mp hprod).resolve_left hH.ne'
    have hxp : x = p := by
      apply e.injective
      change diagonalMap w x = diagonalMap w p
      simpa only [horizontalPart_join] using congrArg horizontalPart hj
    have hp' : ‖p‖ < 1 := by simpa [mem_ball] using hp
    change ‖x‖ + z = 1 at he
    rw [hxp, hz, add_zero] at he
    linarith
  have hsub : floor ∪ wall ⊆ frontier K := by
    have hfr : T '' frontier (unitSolidCone (Space k)) = frontier K :=
      T.toContinuousLinearEquiv.toHomeomorph.image_frontier _
    rw [← hfr]
    apply Set.union_subset
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hx' : ‖x‖ < 1 := by simpa [mem_ball] using hx
      exact ⟨(x, 0), unitCone_boundary_points le_rfl (by linarith) (Or.inl rfl),
        by change joinHeight (diagonalMap w x) (H * 0) = joinHeight (diagonalMap w x) 0
           rw [mul_zero]⟩
    · rw [hwallEq]
      apply Set.image_mono
      rintro ⟨x, z⟩ ⟨hz, h⟩
      exact unitCone_boundary_points hz h.le (Or.inr h)
  by_cases hsurface : hmeasure k (frontier K) = ∞
  · rw [hsurface, ENNReal.top_div_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞), top_add]
    exact le_top
  have hs := measure_mono (μ := hmeasure k) hsub
  rw [measure_union hdis hWall.measurableSet, hfloor] at hs
  have hs' := ENNReal.toReal_mono hsurface hs
  rw [ENNReal.toReal_add hDfinite hfinite] at hs'
  have hc := ENNReal.toReal_mono (by finiteness) hcost
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal] at hc
  have hL : 1 ≤ (1 + (H / u) ^ 2) ^ k := one_le_pow₀ (by nlinarith [sq_nonneg (H / u)])
  have hnon : 0 ≤ unitVolume k * (∏ i, w i) * ((1 + (H / u) ^ 2) ^ k - 1) / 2 := by
    have hv := (unitVolume_pos k).le
    have hprod : 0 ≤ ∏ i, w i := Finset.prod_nonneg fun i _ => (hw i).le
    exact div_nonneg (mul_nonneg (mul_nonneg hv hprod) (sub_nonneg.mpr hL)) (by norm_num)
  apply hInf.trans
  have hhalf := ENNReal.div_ne_top hsurface (show (2 : ℝ≥0∞) ≠ 0 by norm_num)
  apply (ENNReal.toReal_le_toReal hfinite (ENNReal.add_ne_top.mpr ⟨hhalf,
    ENNReal.ofReal_ne_top⟩)).mp
  rw [ENNReal.toReal_add hhalf ENNReal.ofReal_ne_top, ENNReal.toReal_div,
    ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hnon, ← hDreal]
  change (hmeasure k wall).toReal ≤ _ + volume.real D * (((L : ℝ) ^ k) - 1) / 2
  change volume.real D + (hmeasure k wall).toReal ≤ _ at hs'
  change (hmeasure k wall).toReal ≤ (L : ℝ) ^ k * volume.real D at hc
  nlinarith only [hs', hc]

/-- Loss from a small squared slope is linear in that squared slope uniformly
on a fixed bounded interval. -/
theorem pow_one_add_excess (k : ℕ) {t M : ℝ} (ht : 0 ≤ t) (hM : t ≤ M) :
    (1 + t) ^ k - 1 ≤ (k : ℝ) * (1 + M) ^ k * t := by
  have h1 : 1 ≤ 1 + M := by linarith
  induction k with
  | zero => simp
  | succ k ih =>
    have hp := pow_le_pow_left₀ (show 0 ≤ 1 + t by linarith) (show 1 + t ≤ 1 + M by linarith) k
    calc
      (1 + t) ^ (k + 1) - 1 = ((1 + t) ^ k - 1) + (1 + t) ^ k * t := by rw [pow_succ]; ring
      _ ≤ (k : ℝ) * (1 + M) ^ k * t + (1 + M) ^ k * t := add_le_add ih (mul_le_mul_of_nonneg_right
        hp ht)
      _ = ((k + 1 : ℕ) : ℝ) * (1 + M) ^ k * t := by push_cast; ring
      _ ≤ ((k + 1 : ℕ) : ℝ) * (1 + M) ^ (k + 1) * t := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (Nat.le_succ k))
            (Nat.cast_nonneg _)) ht

end OpaqueSets
