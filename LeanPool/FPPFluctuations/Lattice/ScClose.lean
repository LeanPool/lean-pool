/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.ScTail.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.Curv
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.MeanBasic
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-!
# Bounded-parameter closure from the positive tail

The record trial bound controls the normalized tails in the final step of
`scales.tex`, lines 587–589. The positive-tail input and the lower bound on
the mean then exclude a sequence of bounded-parameter failures.
-/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

private theorem scClose_envelope_trial_le (μ : PtNorm 1) {ρ A s x v t : ℝ} (hρ : 0 < ρ)
    (hA : 0 < A) (hs : 1 ≤ s) (hx : 1 ≤ x) (hv : 1 ≤ v)
    (hQ : 0 ≤ envelopeB μ ρ (A * x) s t) :
    envelopeB μ ρ (A * v) s t ≤ v ^ 2 * envelopeB μ ρ (A * x) s t := by
  have hx₀ := zero_lt_one.trans_le hx
  have hv₀ := zero_lt_one.trans_le hv
  rcases le_total x v with hxv | hvx
  · have hratio : 1 ≤ v / x := (le_div_iff₀ hx₀).2 (by simpa only [one_mul] using hxv)
    have h := (envelopeB_amplitude μ hρ (mul_pos hA hx₀) hs hratio t).2
    rw [show v / x * (A * x) = A * v by field_simp] at h
    have hdiv : v / x ≤ v := div_le_self hv₀.le hx
    exact h.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg hv₀.le hx₀.le) hdiv 2) hQ)
  · refine (envelopeB_mono_amplitude μ hρ (mul_pos hA hv₀)
      (mul_le_mul_of_nonneg_left hvx hA.le) hs t).trans ?_
    exact le_mul_of_one_le_left hQ (by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hv 2)

/-- Layer cake transfers the uniform tail estimate to an integrable bound on positive tails. -/
private theorem scClose_tendsto_integral_posPart {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY : ∀ j, Integrable (Y j) P)
    (htail : ∀ j (v : ℝ), 1 ≤ v →
      P {ω | v ^ 2 < |Y j ω|} ≤ ENNReal.ofReal (Real.exp (-v)))
    (hpos : ∀ t : ℝ, 0 < t → Tendsto (fun j => P {ω | t < Y j ω}) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ ω, max (Y j ω) 0 ∂P) atTop (𝓝 0) := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let G := fun j (t : ℝ) => P.real {ω | t < Y j ω}
  let bound := fun t : ℝ => Real.exp 1 * Real.exp (-Real.sqrt t)
  have hbound_integrable : Integrable bound ν := by
    have h := integrableOn_rpow_mul_exp_neg_rpow (p := (1 / 2 : ℝ)) (s := 0)
      (by norm_num) (by norm_num)
    simp only [Real.rpow_zero, one_mul, ← Real.sqrt_eq_rpow] at h
    exact h.const_mul _
  have hG_meas (j : ℕ) : AEStronglyMeasurable (G j) ν := by
    have hm : Antitone (fun t : ℝ => P {ω | t < Y j ω}) :=
      fun _ _ hst => measure_mono (fun _ hw => hst.trans_lt hw)
    exact hm.measurable.ennreal_toReal.aestronglyMeasurable
  have hG_le (j : ℕ) : ∀ᵐ t ∂ν, ‖G j t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht₀ : 0 ≤ t := (show 0 < t from ht).le
    rw [Real.norm_of_nonneg (show 0 ≤ G j t from ENNReal.toReal_nonneg)]
    rcases le_total 1 t with ht₁ | ht₁
    · have hroot : 1 ≤ Real.sqrt t := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht₁
      have h := htail j (Real.sqrt t) hroot
      rw [Real.sq_sqrt ht₀] at h
      have hle : P {ω | t < Y j ω} ≤ ENNReal.ofReal (Real.exp (-Real.sqrt t)) :=
        (measure_mono (fun ω hω => (show t < Y j ω from hω).trans_le (le_abs_self _))).trans h
      exact ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) (Real.exp_pos _).le).mp
        hle).trans
        (le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp_iff.mpr zero_le_one))
    · have hroot : Real.sqrt t ≤ 1 := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht₁
      refine measureReal_le_one.trans ?_
      dsimp [bound]
      rw [← Real.exp_add]
      exact Real.one_le_exp_iff.mpr (sub_nonneg.mpr hroot)
  have hG_lim : ∀ᵐ t ∂ν, Tendsto (fun j => G j t) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    simpa only [G, measureReal_def, ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hpos t ht)
  have hlim := tendsto_integral_of_dominated_convergence (μ := ν) (f := fun _ => (0 : ℝ))
    bound hG_meas hbound_integrable hG_le hG_lim
  have heq (j : ℕ) : (∫ ω, max (Y j ω) 0 ∂P) = ∫ t, G j t ∂ν := by
    have hmax : Integrable (fun ω => max (Y j ω) 0) P := (hY j).sup (integrable_const 0)
    rw [hmax.integral_eq_integral_meas_lt
      (Eventually.of_forall fun _ => le_max_right _ _)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : ¬ t < 0 := not_lt_of_ge (le_of_lt (show 0 < t from ht))
    simp only [G, lt_max_iff, ht', or_false]
  simpa only [integral_zero, heq] using hlim

private theorem scClose_integral_abs_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : Integrable Y P) (hmean : 0 ≤ ∫ ω, Y ω ∂P) :
    (∫ ω, |Y ω| ∂P) ≤ 2 * ∫ ω, max (Y ω) 0 ∂P := by
  have heq (ω : Ω) : |Y ω| = 2 * max (Y ω) 0 - Y ω := by
    rcases le_total 0 (Y ω) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]
      ring
    · rw [abs_of_nonpos h, max_eq_right h, mul_zero, zero_sub]
  simp_rw [heq]
  have hmax : Integrable (fun ω => max (Y ω) 0) P := hY.sup (integrable_const 0)
  rw [integral_sub (hmax.const_mul 2) hY, integral_const_mul]
  exact sub_le_self _ hmean

/-- The positive-tail convergence supplied by SC-UPPER excludes arbitrarily large
record amplitudes witnessing a failure at a bounded tail parameter. -/
theorem sc_bounded_of_scUpper (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (_hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
    [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2)
    (hupper : ∀ (X₀ : ℝ) (n : ℕ → ℕ) (A x : ℕ → ℝ) (y : ℕ → ℤ),
      Tendsto A atTop atTop → (∀ j, 1 ≤ n j) → (∀ j, 1 ≤ x j ∧ x j ≤ X₀) →
      (∀ j, |(y j : ℝ)| ≤ 2 * n j) → (∀ j, ScRecordTail P μ ρ (n j) (A j)) →
      (∀ j, ENNReal.ofReal (Real.exp (-x j)) <
        P {ω | envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / 4 <
          |(passageTime ω 0 (vtx (n j) (y j)) : ℝ) - n j * slopeCost μ ((y j : ℝ) / n j)|}) →
      ∀ η : ℝ, 0 < η → Tendsto (fun j => P {ω | η * envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n
      j) <
          (passageTime ω 0 (vtx (n j) (y j)) : ℝ) - n j * slopeCost μ ((y j : ℝ) / n j)}) atTop (𝓝
          0))
    (X₀ : ℝ) (_hX₀ : 1 ≤ X₀) :
    ∃ A₂ : ℝ, 1 ≤ A₂ ∧ ∀ (n : ℕ) (A : ℝ), 1 ≤ n → A₂ ≤ A → ScRecordTail P μ ρ n A →
      ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ x : ℝ, 1 ≤ x → x ≤ X₀ →
        P {ω | envelopeB μ ρ (A * x) n ((y : ℝ) / n) / 4 <
            |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
          ENNReal.ofReal (Real.exp (-x)) := by
  classical
  by_contra! hbounded
  have hchoose (j : ℕ) : ∃ (n : ℕ) (A : ℝ), 1 ≤ n ∧ (j : ℝ) + 1 ≤ A ∧
      ScRecordTail P μ ρ n A ∧ ∃ (y : ℤ), |(y : ℝ)| ≤ 2 * n ∧
        ∃ x : ℝ, 1 ≤ x ∧ x ≤ X₀ ∧ ENNReal.ofReal (Real.exp (-x)) <
          P {ω | envelopeB μ ρ (A * x) n ((y : ℝ) / n) / 4 <
            |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} := by
    have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    exact hbounded _ hj
  choose n A hn hA hrecord y hy x hx hx₀ hfail using hchoose
  have hA₁ (j : ℕ) : 1 ≤ A j := (le_add_of_nonneg_left (Nat.cast_nonneg j)).trans (hA j)
  have hA_lim : Tendsto A atTop atTop :=
    tendsto_atTop_mono (fun j => (le_add_of_nonneg_right zero_le_one).trans (hA j))
      tendsto_natCast_atTop_atTop
  -- Normalize the signed costs at the scales of the chosen failures.
  let t (j : ℕ) : ℝ := (y j : ℝ) / n j
  let Q (j : ℕ) := envelopeB μ ρ (A j * x j) (n j) (t j)
  let cost (j : ℕ) := n j * slopeCost μ (t j)
  let D (j : ℕ) (ω : Config 1) := (passageTime ω 0 (vtx (n j) (y j)) : ℝ) - cost j
  let Y (j : ℕ) (ω : Config 1) := D j ω / Q j
  obtain ⟨c, C, hc, _hC, hbounds⟩ := envelopeB_bounds μ hρ hρ'.le
  have hnR (j : ℕ) : (1 : ℝ) ≤ n j := by exact_mod_cast hn j
  have hQ (j : ℕ) : 0 < Q j := by
    have hnr := zero_lt_one.trans_le (hnR j)
    have ht : |t j| ≤ 4 := by
      dsimp [t]
      rw [abs_div, abs_of_pos hnr, div_le_iff₀ hnr]
      exact (hy j).trans (mul_le_mul_of_nonneg_right (by norm_num) hnr.le)
    have hAx := one_le_mul_of_one_le_of_one_le (hA₁ j) (hx j)
    refine lt_of_lt_of_le ?_ (hbounds _ ht _ _ hAx (hnR j)).1
    exact mul_pos (mul_pos hc (pow_pos (zero_lt_one.trans_le hAx) _))
      (Real.rpow_pos_of_pos hnr _)
  have hpos (η : ℝ) (hη : 0 < η) :
      Tendsto (fun j => P {ω | η < Y j ω}) atTop (𝓝 0) := by
    have hu := hupper X₀ n A x y hA_lim hn (fun j => ⟨hx j, hx₀ j⟩) hy hrecord hfail η hη
    convert hu using 3
    ext ω
    exact lt_div_iff₀ (hQ _)
  have htail (j : ℕ) (v : ℝ) (hv : 1 ≤ v) :
      P {ω | v ^ 2 < |Y j ω|} ≤ ENNReal.ofReal (Real.exp (-v)) := by
    have hn₀ := (zero_lt_one.trans_le (hnR j)).ne'
    have hrec := hrecord j (n j) (hn j)
    rw [div_self hn₀, Real.one_rpow, max_self, mul_one] at hrec
    refine (measure_mono ?_).trans (hrec (y j) (hy j) v hv)
    intro ω hω
    change v ^ 2 < |D j ω / Q j| at hω
    rw [abs_div, abs_of_pos (hQ j), lt_div_iff₀ (hQ j)] at hω
    exact (scClose_envelope_trial_le μ hρ (zero_lt_one.trans_le (hA₁ j)) (hnR j) (hx j)
      hv (hQ j).le).trans_lt hω
  have hI := integrable_passageTime_of_exp F hexp P hP
  have hY (j : ℕ) : Integrable (Y j) P :=
    ((hI 0 (vtx (n j) (y j))).sub (integrable_const (cost j))).div_const (Q j)
  have hmean (j : ℕ) : 0 ≤ ∫ ω, Y j ω ∂P := by
    dsimp only [Y, D]
    rw [integral_div, integral_sub (hI _ _) (integrable_const _), integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    refine div_nonneg (sub_nonneg.mpr ?_) (hQ j).le
    change n j * slopeCost μ ((y j : ℝ) / n j) ≤ meanTime P (vtx (n j) (y j))
    rw [← norm_point_vtx_eq_mul_slopeCost μ _ (hn j)]
    exact le_meanTime (IsIIDWeights.measurePreserving_translate hP) hI hμ _
  have hlim := scClose_tendsto_integral_posPart P hY htail hpos
  -- The failures give a fixed lower bound on the absolute first moments.
  have hlower (j : ℕ) : Real.exp (-X₀) / 4 ≤ 2 * ∫ ω, max (Y j ω) 0 ∂P := by
    have hf : ENNReal.ofReal (Real.exp (-X₀)) < P {ω | (1 / 4 : ℝ) < |Y j ω|} := by
      refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (hx₀ j)))).trans_lt ?_
      have heq : {ω | (1 / 4 : ℝ) < |Y j ω|} = {ω | Q j / 4 < |D j ω|} := by
        ext ω
        change (1 / 4 : ℝ) < |D j ω / Q j| ↔ Q j / 4 < |D j ω|
        rw [abs_div, abs_of_pos (hQ j), lt_div_iff₀ (hQ j)]
        rw [show 1 / 4 * Q j = Q j / 4 by ring]
      rw [heq]
      exact hfail j
    have hf' := (ENNReal.ofReal_lt_iff_lt_toReal (Real.exp_pos _).le (measure_ne_top P _)).mp hf
    have hm := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω => abs_nonneg (Y j ω)) (hY j).abs (1 / 4)
    have hsub : {ω | (1 / 4 : ℝ) < |Y j ω|} ⊆ {ω | (1 / 4 : ℝ) ≤ |Y j ω|} :=
      fun ω hw => show (1 / 4 : ℝ) ≤ |Y j ω| from le_of_lt hw
    have hp : Real.exp (-X₀) ≤ P.real {ω | (1 / 4 : ℝ) ≤ |Y j ω|} :=
      hf'.le.trans (measureReal_mono hsub)
    refine le_trans ?_ (hm.trans (scClose_integral_abs_le P (hY j) (hmean j)))
    linarith only [hp]
  have hlim₂ : Tendsto (fun j => 2 * ∫ ω, max (Y j ω) 0 ∂P) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hlim
  exact (not_le_of_gt (div_pos (Real.exp_pos _) (by norm_num)))
    (ge_of_tendsto hlim₂ (Eventually.of_forall hlower))

end FPPLattice

end
