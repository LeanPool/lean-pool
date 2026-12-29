/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHBridgeThreeCellJointLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHGaussianCorridorInterval
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHThreeCellCorridorParameters
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHUniformChordTube

/-! # CH three cell corridor mass -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set PathLaws.BrownianBridgeGibbs
open scoped ENNReal

namespace PathLaws.DL

private noncomputable abbrev bridgeLaw {a b : ℝ} (hab : a < b) (x y : ℝ) :
    Measure C(Icc a b, ℝ) :=
  brownianBridgeLaw hab x y standardWienerPathLaw

private noncomputable abbrev chord {a b : ℝ} (hab : a < b) (x y : ℝ) :
    C(Icc a b, ℝ) :=
  brownianBridgePath hab x y (ContinuousMap.const NNReal 0)

private theorem chord_apply {a b : ℝ} (hab : a < b) (x y : ℝ) (u : Icc a b) :
    chord hab x y u = x + (u.val - a) / (b - a) * (y - x) := by
  simp only [chord, brownianBridgePath, ContinuousMap.coe_mk, ContinuousMap.const,
    mul_zero, sub_zero, zero_add]

private theorem chord_zero {a b : ℝ} (hab : a < b) : chord hab 0 0 = 0 := by
  ext u
  simp [chord_apply]

private def restrictCell {a b T : ℝ} (ha : 0 ≤ a) (hb : b ≤ T)
    (p : C(Icc (0 : ℝ) T, ℝ)) : C(Icc a b, ℝ) :=
  p.comp (ContinuousMap.inclusion (Icc_subset_Icc ha hb))

private theorem measurable_cell_residual {a b T : ℝ} (hab : a < b)
    (ha : 0 ≤ a) (hb : b ≤ T) {x y : C(Icc (0 : ℝ) T, ℝ) → ℝ}
    (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun p => restrictCell ha hb p - chord hab (x p) (y p)) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  simp only [sub_apply, chord_apply]
  exact (ContinuousMap.measurable_eval ⟨u.val, ha.trans u.property.1, u.property.2.trans hb⟩).sub
    (hx.add (measurable_const.mul (hy.sub hx)))

-- The chord error is a convex combination of the two height errors.
private theorem cell_pointwise_bound {a b : ℝ} (hab : a < b) (p : C(Icc a b, ℝ))
    {x y l r : ℝ} (hx : |x - l| < 1 / 8) (hy : |y - r| < 1 / 8)
    (hp : ‖p - chord hab x y‖ < 1 / 4) (u : Icc a b) :
    |p u - chord hab l r u| < 1 / 2 := by
  let θ := (u.val - a) / (b - a)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr u.property.1) (sub_pos.mpr hab).le
  have hθ1 : θ ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right u.property.2 a)
  have hθ' : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have hchord : chord hab x y u - chord hab l r u = (1 - θ) * (x - l) + θ * (y - r) := by
    simp only [chord_apply, θ]
    ring
  have hchordBound : |chord hab x y u - chord hab l r u| < 1 / 8 := by
    rw [hchord]
    calc
      _ ≤ |(1 - θ) * (x - l)| + |θ * (y - r)| := abs_add_le _ _
      _ ≤ (1 - θ) * max |x - l| |y - r| + θ * max |x - l| |y - r| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hθ', abs_of_nonneg hθ0]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hθ')
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0)
      _ = max |x - l| |y - r| := by ring
      _ < 1 / 8 := max_lt hx hy
  have hresidual : |p u - chord hab x y u| < 1 / 4 := by
    simpa only [sub_apply, Real.norm_eq_abs] using
      (ContinuousMap.norm_coe_le_norm (p - chord hab x y) u).trans_lt hp
  calc
    _ = |(p u - chord hab x y u) + (chord hab x y u - chord hab l r u)| := by
      rw [sub_add_sub_cancel]
    _ ≤ |p u - chord hab x y u| + |chord hab x y u - chord hab l r u| := abs_add_le _ _
    _ < 1 / 2 := by linarith

-- Convert an innovation band into a band for the actual cut height.
private theorem cut_height_band {z m w : ℝ}
    (hz : z ∈ Ioo (w - m - 1 / 8) (w - m + 1 / 8)) : |m + z - w| < 1 / 8 := by
  exact abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- Bounded-duration, fixed-rank scalar corridor estimate for (47) of
Corwin–Hammond Lemma 5.13. The shared centers `chCorridorCenters` use
outer slopes of magnitude `K + n + 3/2` and connect the lowered endpoints.
The three-cell joint law at `1` and `T - 1` and the uniform chord-tube estimate
supply the bridge inputs cited through Lemmas 2.8 and 2.11. Lean integrates
the two Gaussian bands in cut order, centering the second band using the first
observed height. The chord comparison then turns the cell residual and cut
bounds into the strict uniform bound along the full center. -/
theorem ch_bridge_three_cell_corridor_mass_uniform (U K : ℝ) (n : ℕ) (hK : 0 ≤ K) :
    ∃ q : ℝ≥0∞, 0 < q ∧ q ≤ 1 ∧
      ∀ {T : ℝ} (hT : 3 ≤ T) (_hTU : T ≤ U) (lWall rWall : ℝ)
        (_hWall : |rWall - lWall| ≤ K * T) (i : Fin (n + 1)),
        q ≤ (brownianBridgeLaw (show (0 : ℝ) < T by linarith)
          (lWall - 1 / 2 - n + i.val) (rWall - 1 / 2 - n + i.val) standardWienerPathLaw :
          Measure C(Icc (0 : ℝ) T, ℝ))
          {p | ‖p - chCorridorCenters T n K lWall rWall i‖ < 1 / 2} := by
  -- Choose all five mass factors using only the duration, slope and rank bounds.
  let L : ℝ := 2 * (K + n + 3/2) + 2 * K + 1 / 8
  have hL : 0 ≤ L := by
    dsimp [L]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨qTube, hTubePos, hTubeLe, hTube⟩ :=
    ch_bridge_chord_tube_uniform_lower (max U 3) (1 / 4)
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) (le_max_right U 3)) (by norm_num)
  obtain ⟨qBand, hBandPos, hBandLe, hBand⟩ :=
    ch_gaussian_uniform_interval_lower L (1 / 8) (1 / 2) 1 hL (by norm_num)
      (by norm_num) (by norm_num)
  have hPairPos : 0 < qBand * qTube := ENNReal.mul_pos hBandPos.ne' hTubePos.ne'
  have hPairLe : qBand * qTube ≤ 1 := (mul_le_mul' hBandLe hTubeLe).trans (by simp)
  refine ⟨qTube * ((qBand * qTube) * (qBand * qTube)),
    ENNReal.mul_pos hTubePos.ne' (ENNReal.mul_pos hPairPos.ne' hPairPos.ne').ne',
    (mul_le_mul' hTubeLe (mul_le_mul' hPairLe hPairLe)).trans (by simp), ?_⟩
  intro T hT hTU lWall rWall hWall i
  let a : ℝ := lWall - 1 / 2 - n + i.val
  let b : ℝ := lWall + K + 1 + i.val
  let c : ℝ := rWall + K + 1 + i.val
  let d : ℝ := rWall - 1 / 2 - n + i.val
  let g := chCorridorCenters T n K lWall rWall i
  have hs : (0 : ℝ) < 1 := by norm_num
  have hst : (1 : ℝ) < T - 1 := by linarith
  have htT : T - 1 < T := by linarith
  let cs : Icc (0 : ℝ) T := ⟨1, hs.le, (hst.trans htT).le⟩
  let ct : Icc (0 : ℝ) T := ⟨T - 1, (hs.trans hst).le, htT.le⟩
  let m₁ := a + (1/T) * (d - a)
  let m₂ := fun z : ℝ => z + (T - 1 - 1)/(T - 1) * (d - z)
  let v₁ := Real.toNNReal (1 * (T - 1) / T)
  let v₂ := Real.toNNReal ((T - 1 - 1) * (T - (T - 1)) / (T - 1))
  let γ₁ := gaussianReal 0 v₁
  let γ₂ := gaussianReal 0 v₂
  let μ₁ := bridgeLaw hs 0 0
  let μ₂ := bridgeLaw hst 0 0
  let μ₃ := bridgeLaw htT 0 0
  let μ := bridgeLaw (hs.trans (hst.trans htT)) a d
  let F := fun p : C(Icc (0 : ℝ) T, ℝ) =>
    (restrictCell le_rfl (hst.trans htT).le p - chord hs a (p cs),
      (p cs - m₁, (restrictCell hs.le htT.le p - chord hst (p cs) (p ct),
        (p ct - m₂ (p cs), restrictCell (hs.trans hst).le le_rfl p - chord htT (p ct) d))))
  have hF : Measurable F := by
    have hz := ContinuousMap.measurable_eval (Y := ℝ) cs
    have hw := ContinuousMap.measurable_eval (Y := ℝ) ct
    have hm₂ : Measurable m₂ := by dsimp [m₂]; fun_prop
    exact (measurable_cell_residual hs _ _ measurable_const hz).prodMk
      ((hz.sub_const m₁).prodMk ((measurable_cell_residual hst _ _ hz hw).prodMk
        ((hw.sub (hm₂.comp hz)).prodMk (measurable_cell_residual htT _ _ hw measurable_const))))
  have hLaw : μ.map F = μ₁.prod (γ₁.prod (μ₂.prod (γ₂.prod μ₃))) :=
    ch_brownian_bridge_three_cell_joint_law hs hst htT a d
  -- The physical cuts give cell durations 1, T - 2 and 1.
  have hMiddle : T - 1 - 1 = T - 2 := by ring
  have hLast : T - (T - 1) = 1 := by ring
  obtain ⟨hDur₁, hDur₂, hDur₃⟩ :=
    ch_corridor_duration_upper hT (hTU.trans (le_max_left U 3))
  let B₁ : Set C(Icc (0 : ℝ) (1 : ℝ), ℝ) := {p | ‖p‖ < 1 / 4}
  let B₂ : Set C(Icc (1 : ℝ) (T - 1), ℝ) := {p | ‖p‖ < 1 / 4}
  let B₃ : Set C(Icc (T - 1) T, ℝ) := {p | ‖p‖ < 1 / 4}
  have hB₁ : MeasurableSet B₁ := measurableSet_lt (by fun_prop) measurable_const
  have hB₂ : MeasurableSet B₂ := measurableSet_lt (by fun_prop) measurable_const
  have hB₃ : MeasurableSet B₃ := measurableSet_lt (by fun_prop) measurable_const
  have hMass₁ : qTube ≤ μ₁ B₁ := by
    simpa only [chord_zero, sub_zero] using
      hTube hs (by simpa only [sub_zero] using hDur₁) 0 0
  have hMass₂ : qTube ≤ μ₂ B₂ := by
    simpa only [chord_zero, sub_zero] using hTube hst (hMiddle.symm ▸ hDur₂) 0 0
  have hMass₃ : qTube ≤ μ₃ B₃ := by
    simpa only [chord_zero, sub_zero] using hTube htT (hLast.symm ▸ hDur₃) 0 0
  -- Bound both Gaussian variances and use the actual conditional second mean.
  obtain ⟨_, _, _, _, _, _, _, _, hlo₁, hhi₁, hlo₂, hhi₂⟩ :=
    ch_corridor_numeric_parameters hT hK hWall i
  have hv₁ : (v₁ : ℝ) = (T - 1)/T := by
    change (Real.toNNReal (1 * (T - 1)/T) : ℝ) = _
    rw [one_mul]
    exact Real.coe_toNNReal _ (le_trans (by norm_num) hlo₁)
  have hv₂ : (v₂ : ℝ) = (T - 2)/(T - 1) := by
    change (Real.toNNReal ((T - 1 - 1) * (T - (T - 1))/(T - 1)) : ℝ) = _
    rw [hMiddle, hLast, mul_one]
    exact Real.coe_toNNReal _ (le_trans (by norm_num) hlo₂)
  let J₁ := Ioo (b - m₁ - 1 / 8) (b - m₁ + 1 / 8)
  let J₂ := fun z : ℝ => Ioo (c - m₂ z - 1 / 8) (c - m₂ z + 1 / 8)
  have hFirstOffset : |b - m₁| ≤ L := by
    change |b - (a + (1/T) * (d-a))| ≤ L
    rw [(ch_corridor_mean_offsets hT n K lWall rWall 0 i).1]
    exact (ch_corridor_mean_offset_bounds (n := n) hT hK hWall
      (show |(0 : ℝ)| < 1 / 8 by norm_num)).1
  have hSecondOffset (z : ℝ) (hz : |z - b| < 1 / 8) : |c - m₂ z| ≤ L := by
    have he : b + (z-b) = z := by ring
    change |c - (z + (T - 1 - 1)/(T - 1) * (d-z))| ≤ L
    rw [hMiddle, ← he, (ch_corridor_mean_offsets hT n K lWall rWall (z-b) i).2]
    exact (ch_corridor_mean_offset_bounds (n := n) hT hK hWall hz).2
  have hFirstBand : qBand ≤ γ₁ J₁ :=
    hBand 0 (b - m₁) v₁ (hv₁.symm ▸ (by linarith : (1:ℝ)/2 ≤ (T - 1)/T))
      (hv₁.symm ▸ hhi₁) (by simpa only [sub_zero] using hFirstOffset)
  have hSecondBand (u : ℝ) (hu : u ∈ J₁) : qBand ≤ γ₂ (J₂ (m₁ + u)) :=
    hBand 0 (c - m₂ (m₁ + u)) v₂ (hv₂.symm ▸ hlo₂) (hv₂.symm ▸ hhi₂)
      (by simpa only [sub_zero] using hSecondOffset (m₁ + u) (cut_height_band hu))
  -- Integrate the second band over first innovations in the first band.
  let S : Set (ℝ × (C(Icc (1 : ℝ) (T - 1), ℝ) × (ℝ × C(Icc (T - 1) T, ℝ)))) :=
    {u | u.1 ∈ J₁ ∧ u.2.1 ∈ B₂ ∧ u.2.2.1 ∈ J₂ (m₁ + u.1) ∧ u.2.2.2 ∈ B₃}
  have hS : MeasurableSet S := by
    have hJ₂ : MeasurableSet {u : ℝ × (C(Icc (1 : ℝ) (T - 1), ℝ) ×
        (ℝ × C(Icc (T - 1) T, ℝ))) | u.2.2.1 ∈ J₂ (m₁ + u.1)} := by
      dsimp only [J₂, m₂, mem_Ioo]
      exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
        (measurableSet_lt (by fun_prop) (by fun_prop))
    exact (measurableSet_Ioo.preimage measurable_fst).inter
      ((hB₂.preimage (measurable_fst.comp measurable_snd)).inter
        (hJ₂.inter (hB₃.preimage (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  let ν := μ₂.prod (γ₂.prod μ₃)
  have hSection (u : ℝ) (hu : u ∈ J₁) :
      qTube * (qBand * qTube) ≤ ν (Prod.mk u ⁻¹' S) := by
    have hSet : Prod.mk u ⁻¹' S = B₂ ×ˢ (J₂ (m₁ + u) ×ˢ B₃) := by
      ext v
      change (u ∈ J₁ ∧ v.1 ∈ B₂ ∧ v.2.1 ∈ J₂ (m₁ + u) ∧ v.2.2 ∈ B₃) ↔
        v.1 ∈ B₂ ∧ v.2.1 ∈ J₂ (m₁ + u) ∧ v.2.2 ∈ B₃
      rw [and_iff_right hu]
    rw [hSet, Measure.prod_prod, Measure.prod_prod]
    exact mul_le_mul' hMass₂ (mul_le_mul' (hSecondBand u hu) hMass₃)
  have hIntegratedMass : (qBand * qTube) * (qBand * qTube) ≤ (γ₁.prod ν) S := by
    rw [Measure.prod_apply hS]
    calc
      _ = (qTube * (qBand * qTube)) * qBand := by ac_rfl
      _ ≤ (qTube * (qBand * qTube)) * γ₁ J₁ := mul_le_mul' le_rfl hFirstBand
      _ = ∫⁻ _ in J₁, qTube * (qBand * qTube) ∂γ₁ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ u in J₁, ν (Prod.mk u ⁻¹' S) ∂γ₁ := setLIntegral_mono' measurableSet_Ioo hSection
      _ ≤ ∫⁻ u, ν (Prod.mk u ⁻¹' S) ∂γ₁ := setLIntegral_le_lintegral _ _
  have hMass : qTube * ((qBand * qTube) * (qBand * qTube)) ≤ μ (F ⁻¹' (B₁ ×ˢ S)) := by
    rw [← Measure.map_apply hF (hB₁.prod hS), hLaw, Measure.prod_prod]
    exact mul_le_mul' hMass₁ hIntegratedMass
  -- Cover the entire physical interval by its three closed cells.
  have hSubset : F ⁻¹' (B₁ ×ˢ S) ⊆ {p | ‖p - g‖ < 1 / 2} := by
    intro p hp
    have hp₁ : ‖restrictCell le_rfl (hst.trans htT).le p - chord hs a (p cs)‖ < 1 / 4 := hp.1
    have hzBand : p cs - m₁ ∈ J₁ := hp.2.1
    have hp₂ : ‖restrictCell hs.le htT.le p - chord hst (p cs) (p ct)‖ < 1 / 4 := hp.2.2.1
    have hwBand : p ct - m₂ (p cs) ∈ J₂ (m₁ + (p cs - m₁)) := hp.2.2.2.1
    have hp₃ : ‖restrictCell (hs.trans hst).le le_rfl p - chord htT (p ct) d‖ < 1 / 4 :=
      hp.2.2.2.2
    have hz : |p cs - b| < 1 / 8 := by
      simpa only [add_sub_cancel] using cut_height_band hzBand
    have hw : |p ct - c| < 1 / 8 := by
      rw [add_sub_cancel] at hwBand
      simpa only [add_sub_cancel] using cut_height_band hwBand
    change ‖p - g‖ < 1 / 2
    apply (ContinuousMap.norm_lt_iff _ (by norm_num)).mpr
    intro t
    change |p t - g t| < 1 / 2
    have hCenter := ch_corridor_three_chords hT n K lWall rWall i t
    -- Identify the prescribed chord on each cell, then use the two endpoint errors.
    rcases le_or_gt t.val 1 with hLeft | hLeft
    · let u : Icc (0 : ℝ) (1 : ℝ) := ⟨t.val, t.property.1, hLeft⟩
      have hg : g t = chord hs a b u := by
        rw [chord_apply, sub_zero, sub_zero, div_one]
        change g t = a + t.val * (b - a)
        rw [mul_comm t.val]
        exact hCenter.1 hLeft
      rw [hg]
      exact cell_pointwise_bound hs _ (show |a - a| < 1 / 8 by norm_num) hz hp₁ u
    rcases le_or_gt t.val (T - 1) with hRight | hRight
    · let u : Icc (1 : ℝ) (T - 1) := ⟨t.val, hLeft.le, hRight⟩
      have hg : g t = chord hst b c u := by
        rw [chord_apply, hMiddle]
        rw [hCenter.2.1 hLeft.le hRight]
        dsimp only [u, b, c]
        ring
      rw [hg]
      exact cell_pointwise_bound hst _ hz hw hp₂ u
    · let u : Icc (T - 1) T := ⟨t.val, hRight.le, t.property.2⟩
      have hg : g t = chord htT c d u := by
        rw [chord_apply, hLast, div_one]
        change g t = c + (t.val - (T - 1)) * (d - c)
        rw [mul_comm (t.val - (T - 1))]
        exact hCenter.2.2 hRight.le
      rw [hg]
      exact cell_pointwise_bound htT _ hw (show |d - d| < 1 / 8 by norm_num) hp₃ u
  exact hMass.trans (measure_mono hSubset)

end PathLaws.DL
