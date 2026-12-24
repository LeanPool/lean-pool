/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHThreeCellCorridorMass
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHMeasurableWallConditioning
public import Mathlib.Probability.ConditionalProbability

/-! # CH rising bridge no wall mass -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set PathLaws.BrownianBridgeGibbs
open scoped ENNReal

namespace PathLaws.DL

/-- Corwin–Hammond Lemma 5.13, Figure 6 and (47): independent physical
bridges retain a uniform positive mass in the ordered height event and, after
conditioning on strict order on the two closed strips, in the height event.
The scalar input is `ch_bridge_three_cell_corridor_mass_uniform` and the
inclusion is `ch_rising_bridge_corridors_explicit`. -/
theorem ch_rising_bridge_no_wall_mass (U K : ℝ) (n : ℕ) (hK : 0 ≤ K) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ {T : ℝ} (hT : 3 ≤ T) (_hTU : T ≤ U)
      (lWall rWall : ℝ) (_hWall : |rWall - lWall| ≤ K * T),
      let I := Icc (0 : ℝ) T
      let t₁ : I := ⟨1, by constructor <;> linarith⟩
      let t₂ : I := ⟨T-1, by constructor <;> linarith⟩
      let μ := Measure.pi (fun i : Fin (n+1) =>
        (brownianBridgeLaw (show (0 : ℝ) < T by linarith)
          (lWall - 1/2 - n + i.val) (rWall - 1/2 - n + i.val)
          standardWienerPathLaw : Measure C(I, ℝ)))
      let A := {P : Fin (n+1) → C(I, ℝ) | ∀ t, StrictMono (fun i => P i t)}
      let B := {P : Fin (n+1) → C(I, ℝ) |
        ∀ t, (t.val ≤ 1 ∨ T-1 ≤ t.val) → StrictMono (fun i => P i t)}
      let H := {P : Fin (n+1) → C(I, ℝ) |
        lWall + K < P 0 t₁ ∧ rWall + K < P 0 t₂}
      ε < μ (A ∩ H) ∧ IsProbabilityMeasure μ ∧
        IsProbabilityMeasure (ProbabilityTheory.cond μ B) ∧
        ε < ProbabilityTheory.cond μ B H := by
  classical
  obtain ⟨q, hq, hq1, hscalar⟩ := ch_bridge_three_cell_corridor_mass_uniform U K n hK
  have hp : 0 < q ^ (n+1) := ENNReal.pow_pos hq _
  have hp1 : q ^ (n+1) ≤ 1 := by simpa using pow_le_one₀ (zero_le) hq1
  refine ⟨(q ^ (n+1)) / 2, ENNReal.div_pos hp.ne' (by norm_num), ?_⟩
  intro T hT hTU lWall rWall hWall
  let I := Icc (0 : ℝ) T
  let t₁ : I := ⟨1, by constructor <;> linarith⟩
  let t₂ : I := ⟨T-1, by constructor <;> linarith⟩
  let ν (i : Fin (n+1)) : Measure C(I, ℝ) := brownianBridgeLaw
    (show (0 : ℝ) < T by linarith) (lWall - 1/2 - n + i.val)
    (rWall - 1/2 - n + i.val) standardWienerPathLaw
  let μ := Measure.pi ν
  let A : Set (Fin (n+1) → C(I, ℝ)) := {P | ∀ t, StrictMono (fun i => P i t)}
  let B : Set (Fin (n+1) → C(I, ℝ)) :=
    {P | ∀ t, (t.val ≤ 1 ∨ T-1 ≤ t.val) → StrictMono (fun i => P i t)}
  let H : Set (Fin (n+1) → C(I, ℝ)) :=
    {P | lWall + K < P 0 t₁ ∧ rWall + K < P 0 t₂}
  let R (i : Fin (n+1)) : Set C(I, ℝ) :=
    {p | ‖p - chCorridorCenters T n K lWall rWall i‖ < 1/2}
  let E := univ.pi R
  -- Each scalar norm tube is open, so their finite rectangle is measurable.
  have _hRect : MeasurableSet E :=
    MeasurableSet.pi countable_univ (fun i _ => measurableSet_lt (by fun_prop) measurable_const)
  -- Independence multiplies the uniform scalar corridor bounds.
  have hE : q ^ (n+1) ≤ μ E := by
    calc
      _ = ∏ _i : Fin (n+1), q := by simp
      _ ≤ ∏ i, ν i (R i) := Finset.prod_le_prod fun i _ => hscalar hT hTU lWall rWall hWall i
      _ = μ E := (Measure.pi_pi _ _).symm
  -- The accepted centers imply full order and both bottom-height tests.
  have hsub : E ⊆ A ∩ H := by
    intro P hP
    have hc := (ch_rising_bridge_corridors_explicit hT n K lWall rWall hK).2 P
    have hh := hc (fun i t => by
      have ht := (ContinuousMap.norm_coe_le_norm (P i - chCorridorCenters T n K lWall rWall i)
        t).trans_lt (hP i (mem_univ i))
      simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using ht)
    exact ⟨hh.1, hh.2⟩
  have hAB : A ⊆ B := by
    intro P hP t ht
    exact hP t
  have hmass : q ^ (n+1) ≤ μ (A ∩ H) := hE.trans (measure_mono hsub)
  have hBpos : 0 < μ B := hp.trans_le (hE.trans (measure_mono (hsub.trans (inter_subset_left.trans
    hAB))))
  have hB1 : μ B ≤ 1 := prob_le_one
  have hH : MeasurableSet H := by
    have heval (t : I) : Measurable (fun P : Fin (n+1) → C(I, ℝ) => P 0 t) :=
      (ContinuousMap.measurable_eval t).comp (measurable_pi_apply (0 : Fin (n+1)))
    exact (measurableSet_lt measurable_const (heval t₁)).inter
      (measurableSet_lt measurable_const (heval t₂))
  -- Conditioning divides by a positive mass at most one.
  have hcond : q ^ (n+1) ≤ ProbabilityTheory.cond μ B H := by
    rw [ProbabilityTheory.cond_apply' hH]
    have hnum : q ^ (n+1) ≤ μ (B ∩ H) := hmass.trans (measure_mono (inter_subset_inter_left H hAB))
    calc
      _ ≤ μ (B ∩ H) := hnum
      _ = 1 * μ (B ∩ H) := by simp
      _ ≤ (μ B)⁻¹ * μ (B ∩ H) := mul_le_mul' (ENNReal.one_le_inv.mpr hB1) le_rfl
  -- Halving the positive finite weak bound makes the conclusion strict.
  have hstrict : (q ^ (n+1)) / 2 < q ^ (n+1) := by
    exact ENNReal.half_lt_self hp.ne' (ne_of_lt (hp1.trans_lt ENNReal.one_lt_top))
  exact ⟨hstrict.trans_le hmass, inferInstance, ProbabilityTheory.cond_isProbabilityMeasure
    hBpos.ne', hstrict.trans_le hcond⟩

end PathLaws.DL
