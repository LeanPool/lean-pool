/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.ZeroTemperature.CompactSimplex
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Compact laplace -/

@[expose] public section

/-!
# The uniform compact Laplace principle

R: `FE_blpp`, `low_B13`, and `comp_lap`. The lower bound integrates over
a fixed-radius ball about a maximizer; compactness makes its volume uniform.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal

namespace PathLaws.StationaryOCY

private theorem continuous_H_joint {n : ℕ} (B : Environment n) (k : Fin (n + 1)) :
    Continuous (fun p : ℝ × JumpTimes (n - k.val) => H B p.1 k p.2) := by
  have hj (j : Fin (n - k.val + 1)) :
      Continuous (fun p : ℝ × JumpTimes (n - k.val) => jump p.2 j) := by
    unfold jump
    split
    · exact continuous_const
    · exact (continuous_apply _).comp continuous_snd
  unfold H
  exact ((B _).continuous.comp (continuous_fst.add (hj _))).add
    (continuous_finsetSum _ fun j _ =>
      ((B _).continuous.comp (continuous_fst.add (hj _))).sub
        ((B _).continuous.comp (continuous_fst.add (hj _))))

namespace BF

open CompactLaplaceAux

/-- The logarithm of the exponential integral over a fixed compact simplex
converges uniformly to its maximum; R, `FE_blpp`, `low_B13`, `comp_lap`. -/
theorem compact_laplace (n : ℕ+) (α : ℝ)
    (M : R.Model α n.val) (J : Set ℝ) (hJ : IsCompact J)
    (R₀ : ℝ) (hR₀ : 0 < R₀) :
    let K : Set (JumpTimes n.val) :=
      {γ | γ ∈ closedSimplex n.val ∧ jump γ (Fin.last n.val) ≤ R₀}
    let h : ℝ → JumpTimes n.val → ℝ :=
      fun u γ => R.H α M.val u γ - jump γ (Fin.last n.val)
    let I : PositiveReal → ℝ → ℝ :=
      fun β u => ∫ γ in K ∩ simplex n.val, Real.exp (β.val * h u γ)
    let L₀ : ℝ → ℝ :=
      fun u => sSup (Set.range (fun γ : K => h u γ.val))
    (∀ β u,
      IntegrableOn (fun γ => Real.exp (β.val * h u γ)) (K ∩ simplex n.val) ∧
        0 < I β u) ∧
    Filter.Tendsto
      (fun β => StationaryOneLevel.compactError J
        (fun u => β.val⁻¹ * Real.log (I β u)) L₀)
      R.zeroTemperatureLimit (𝓝 0) := by
  classical
  intro K h I L₀
  let D := K ∩ simplex n.val
  have hK : IsCompact K := isCompact_truncatedSimplex n.val R₀
  have hDm : MeasurableSet D := hK.measurableSet.inter (isOpen_simplex _).measurableSet
  have hDfin : volume D ≠ ∞ := ne_of_lt
    (lt_of_le_of_lt (measure_mono inter_subset_left) hK.measure_lt_top)
  have hzj (j : Fin (n.val + 1)) : jump (0 : JumpTimes n.val) j = 0 := by
    unfold jump
    split <;> rfl
  have hz : (0 : JumpTimes n.val) ∈ K := by
    refine ⟨?_, ?_⟩
    · intro i j _
      rw [hzj, hzj]
    · rw [hzj]
      exact hR₀.le
  have hKne : K.Nonempty := ⟨0, hz⟩
  have hDpos : 0 < volume D :=
    (ball_inter_volume_pos n.val R₀ hR₀ 1 zero_lt_one ⟨0, hz⟩).trans_le
      (measure_mono inter_subset_right)
  have hVpos : 0 < volume.real D := ENNReal.toReal_pos hDpos.ne' hDfin

  -- Joint continuity gives both compact integrability and uniform continuity.
  have hh : Continuous (fun p : ℝ × JumpTimes n.val => h p.1 p.2) := by
    have hj : Continuous (fun p : ℝ × JumpTimes n.val => jump p.2 (Fin.last n.val)) := by
      unfold jump
      split
      · exact continuous_const
      · exact (continuous_apply _).comp continuous_snd
    exact (continuous_H_joint (R.terminalEnvironment α M.val) 0).sub hj
  have hhu (u : ℝ) : Continuous (h u) := hh.comp (continuous_const.prodMk continuous_id)
  have hInt (β : PositiveReal) (u : ℝ) :
      IntegrableOn (fun γ => Real.exp (β.val * h u γ)) D :=
    ((Real.continuous_exp.comp (continuous_const.mul (hhu u))).continuousOn.integrableOn_compact
      hK).mono_set
      inter_subset_left
  have hIpos (β : PositiveReal) (u : ℝ) : 0 < I β u := by
    have : NeZero (volume.restrict D) := ⟨mt Measure.restrict_eq_zero.mp hDpos.ne'⟩
    exact integral_exp_pos (hInt β u)
  refine ⟨fun β u => ⟨hInt β u, hIpos β u⟩, ?_⟩

  -- The continuous energy attains its supremum on the compact simplex.
  have hmax (u : ℝ) : ∃ γ : K, h u γ.val = L₀ u ∧ ∀ η ∈ K, h u η ≤ L₀ u := by
    obtain ⟨γ, hγ, hγmax⟩ := hK.exists_isMaxOn hKne (hhu u).continuousOn
    have he : L₀ u = h u γ := IsGreatest.csSup_eq
      ⟨⟨⟨γ, hγ⟩, rfl⟩, by rintro z ⟨η, rfl⟩; exact hγmax η.property⟩
    exact ⟨⟨γ, hγ⟩, he.symm, fun η hη => he ▸ hγmax hη⟩

  -- The upper half of `low_B13` uses the volume of the whole integration set.
  have hUpper (β : PositiveReal) (u : ℝ) :
      I β u ≤ volume.real D * Real.exp (β.val * L₀ u) := by
    obtain ⟨_, _, hbound⟩ := hmax u
    have hi := setIntegral_mono_on (hInt β u)
      (integrableOn_const hDfin) hDm (fun γ hγ =>
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hbound γ hγ.1) β.property.le))
    simpa only [setIntegral_const, smul_eq_mul] using hi

  have hUniform (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ β in R.zeroTemperatureLimit,
        ∀ u ∈ J, |β.val⁻¹ * Real.log (I β u) - L₀ u| ≤ ε := by
    -- Choose one continuity radius for every start in J and every path in K.
    obtain ⟨r, hr, hcont⟩ := Metric.uniformContinuousOn_iff.mp
      ((hJ.prod hK).uniformContinuousOn_of_continuous hh.continuousOn)
        (ε / 2) (half_pos hε)
    obtain ⟨c, hc, hvol⟩ := uniform_ball_volume n.val R₀ hR₀ r hr

    -- Integrating in the ball about a maximizer gives the lower half of `low_B13`.
    have hLower (β : PositiveReal) (u : ℝ) (hu : u ∈ J) :
        c * Real.exp (β.val * (L₀ u - ε / 2)) ≤ I β u := by
      obtain ⟨γ, hγmax, _⟩ := hmax u
      let S := ball γ.val r ∩ D
      have hSm : MeasurableSet S := isOpen_ball.measurableSet.inter hDm
      have hSfin : volume S ≠ ∞ := ne_of_lt
        (lt_of_le_of_lt (measure_mono inter_subset_right) (lt_top_iff_ne_top.mpr hDfin))
      have hSInt := (hInt β u).mono_set (show S ⊆ D from inter_subset_right)
      have hsmall (η : JumpTimes n.val) (hη : η ∈ S) :
          L₀ u - ε / 2 ≤ h u η := by
        have hd : dist (u, η) (u, γ.val) < r := by
          simpa only [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg : 0 ≤ dist η γ.val),
            mem_ball] using hη.1
        have hdiff := hcont (u, η) ⟨hu, hη.2.1⟩ (u, γ.val) ⟨hu, γ.property⟩ hd
        rw [Real.dist_eq, hγmax] at hdiff
        have hleft := (abs_lt.mp hdiff).1
        linarith only [hleft]
      calc
        c * Real.exp (β.val * (L₀ u - ε / 2)) ≤
            volume.real S * Real.exp (β.val * (L₀ u - ε / 2)) :=
          mul_le_mul_of_nonneg_right (hvol γ) (Real.exp_pos _).le
        _ ≤ ∫ η in S, Real.exp (β.val * h u η) := by
          simpa only [smul_eq_mul] using setIntegral_ge_of_const_le hSm hSfin
            (fun η hη => Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (hsmall η hη) β.property.le)) hSInt
        _ ≤ I β u := setIntegral_mono_set (hInt β u)
          (Eventually.of_forall fun _ => (Real.exp_pos _).le)
            (Eventually.of_forall fun _ => fun hη => hη.2)

    -- The two logarithmic volume corrections vanish as inverse temperature grows.
    have hβtop : Tendsto (fun β : PositiveReal => β.val) R.zeroTemperatureLimit atTop :=
      tendsto_comap
    have hclim : Tendsto (fun β : PositiveReal => Real.log c / β.val)
        R.zeroTemperatureLimit (𝓝 0) := tendsto_const_nhds.div_atTop hβtop
    have hVlim : Tendsto (fun β : PositiveReal => Real.log (volume.real D) / β.val)
        R.zeroTemperatureLimit (𝓝 0) := tendsto_const_nhds.div_atTop hβtop
    filter_upwards [hclim.eventually (lt_mem_nhds (neg_neg_of_pos (half_pos hε))),
      hVlim.eventually (gt_mem_nhds (half_pos hε))] with β hcsmall hVsmall
    intro u hu
    have hlo := Real.log_le_log (mul_pos hc (Real.exp_pos _)) (hLower β u hu)
    have hhi := Real.log_le_log (hIpos β u) (hUpper β u)
    rw [Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_exp] at hlo
    rw [Real.log_mul hVpos.ne' (Real.exp_ne_zero _), Real.log_exp] at hhi
    have hlo' := div_le_div_of_nonneg_right hlo β.property.le
    have hhi' := div_le_div_of_nonneg_right hhi β.property.le
    simp only [add_div, mul_div_cancel_left₀ _ β.property.ne'] at hlo' hhi'
    rw [inv_mul_eq_div]
    exact abs_le.mpr ⟨by linarith only [hlo', hcsmall], by linarith only [hhi', hVsmall, hε]⟩

  -- Translate the uniform real estimate into the approved extended-real error.
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  let e : ℝ := (min δ 1).toReal
  have hminpos : 0 < min δ 1 := lt_min hδ zero_lt_one
  have hminfin : min δ 1 ≠ ∞ := ne_of_lt ((min_le_right δ 1).trans_lt ENNReal.one_lt_top)
  have he : 0 < e := ENNReal.toReal_pos hminpos.ne' hminfin
  filter_upwards [hUniform e he] with β hβ
  apply iSup_le
  intro u
  exact (ENNReal.ofReal_le_ofReal (hβ u.val u.property)).trans
    (by rw [ENNReal.ofReal_toReal hminfin]; exact min_le_left _ _)

end BF

end PathLaws.StationaryOCY
