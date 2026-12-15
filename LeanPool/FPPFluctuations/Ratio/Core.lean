/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Ratio.Core.Cells
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Arr.Composable
import LeanPool.FPPFluctuations.Ratio.EfronStein

/-! The abstract variance estimate for the independent equal steps in (fixed). -/

public section

noncomputable section

open MeasureTheory ProbabilityTheory FPPFluctuations.Arr
open scoped ENNReal

namespace FPPFluctuations.Ratio

private theorem ratioValue_eq_unitPair {ζ : FieldArray} (hζ : IsComposable ζ) {n : ℕ}
    (hn : 0 < n) :
    ratioValue (fun i => ζ (stepPair n hn i)) = ζ unitPair (0, 0) := by
  cases n with
  | zero => omega
  | succ n =>
    let t : Fin (n + 2) → ℚ := fun i => (i.val : ℚ) / (n + 1)
    have hpos : (0 : ℚ) < n + 1 := by positivity
    have ht : StrictMono t := fun a b hab =>
      div_lt_div_of_pos_right (by exact_mod_cast hab) hpos
    have hunit : pair (t 0) (t (Fin.last (n + 1))) (ht Fin.last_pos) = unitPair := by
      apply Subtype.ext
      simp [pair, unitPair, t, Fin.val_last, Nat.cast_add, hpos.ne']
    have hstep (i : Fin (n + 1)) :
        pair (t i.castSucc) (t i.succ) (ht i.castSucc_lt_succ) = stepPair (n + 1) hn i := by
      apply Subtype.ext
      simp only [pair, stepPair, t, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    obtain ⟨hle, z, h₀, h₁, he⟩ := hζ.iter n t ht 0 0
    simp only [hunit, hstep] at hle he
    exact ratioValue_eq_of_min (fun u hu => hle u hu.1 hu.2) ⟨z, ⟨h₀, h₁⟩, he.symm⟩

/-- RATIO-1b, abstract core (ready now): l.332–344 for any probability measure on `FieldArray`
whose `n` steps are independent and composable and whose normalized cell suprema at width
`(B/n)^{1/2}` have a uniform exponential moment. `C` depends only on `θ₀, C₀`. -/
theorem variance_le_of_stepProps (θ₀ C₀ : ℝ) (hθ₀ : 0 < θ₀) : ∃ C : ℝ, 0 < C ∧
    ∀ (μ : Measure FieldArray) [IsProbabilityMeasure μ] (n : ℕ) (hn : 0 < n) (B : ℝ), 0 < B →
    iIndepFun (fun (i : Fin n) (ζ : FieldArray) => ζ (stepPair n hn i)) μ →
    (∀ᵐ ζ ∂μ, IsComposable ζ) →
    (∀ (i : Fin n) (j k : ℤ), ∫⁻ ζ, ENNReal.ofReal (Real.exp
      (θ₀ * cellSup ζ (stepPair n hn i) (Real.sqrt (B / n)) j k / B)) ∂μ ≤ ENNReal.ofReal C₀) →
    variance (fun ζ : FieldArray => ζ unitPair (0, 0)) μ ≤
      C * n * Real.log (2 + n) ^ 2 * B ^ 2 := by
  obtain ⟨C, hC, hprod⟩ := variance_ratioValue_le θ₀ C₀ hθ₀
  refine ⟨C, hC, ?_⟩
  intro μ _ n hn B hB hind hcomp hm
  let f (i : Fin n) (ζ : FieldArray) := ζ (stepPair n hn i)
  have hf (i : Fin n) : Measurable (f i) := measurable_pi_apply _
  have hvec : Measurable (fun ζ : FieldArray => fun i => f i ζ) := Measurable.of_eval hf
  let ν (i : Fin n) := μ.map (f i)
  have hmarg (i : Fin n) (j k : ℤ) :
      ∫⁻ a, ENNReal.ofReal (Real.exp
        (θ₀ * (ratioCellSup a (1 / (n : ℝ)) (Real.sqrt (B / n)) j k / B))) ∂ν i ≤
        ENNReal.ofReal C₀ := by
    have hh : Measurable (fun a : FieldMap => ENNReal.ofReal (Real.exp
        (θ₀ * (ratioCellSup a (1 / (n : ℝ)) (Real.sqrt (B / n)) j k / B)))) :=
      (((continuous_ratioCellSup _ _ _ _).div_const _).const_mul _).measurable.exp.ennreal_ofReal
    dsimp only [ν]
    rw [lintegral_map hh (hf i)]
    simpa only [f, cellSup, ratioCellSup, ratioCell, stepPair_dur hn, mul_div_assoc] using hm i j k
  have hmap : μ.map (fun ζ : FieldArray => fun i => f i ζ) = Measure.pi ν :=
    hind.map_fun_eq_pi_map (fun i => (hf i).aemeasurable)
  have hae : (fun ζ : FieldArray => ζ unitPair (0, 0)) =ᵐ[μ]
      (fun ζ => ratioValue (fun i => f i ζ)) :=
    hcomp.mono fun ζ hζ => (ratioValue_eq_unitPair hζ hn).symm
  calc
    _ = variance (fun ζ => ratioValue (fun i => f i ζ)) μ := variance_congr hae
    _ = variance ratioValue (μ.map (fun ζ i => f i ζ)) :=
      (variance_map measurable_ratioValue.aemeasurable hvec.aemeasurable).symm
    _ ≤ _ := hmap.symm ▸ hprod hn hB ν hmarg

end FPPFluctuations.Ratio
