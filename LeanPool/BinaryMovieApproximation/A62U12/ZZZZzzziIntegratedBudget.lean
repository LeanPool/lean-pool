/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.RAgeBudget
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzhEntropyInformation

/-! Supports the binary-movie formalization, beginning with `pastIntensity`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (b : X → Bool)
variable (g : X → X → ℝ) (hg : ∀ j i, g j i ∈ Icc 0 1)
local notation "P" => palmPass C b g hg
/-- Total entrance weight selected by the Palm crossing gate. -/
def pastIntensity := ∑ i,(palmPass C b g hg).a i
theorem potential_floor (t : ℝ) (ht : 0 ≤ t) : -1 ≤ potential C b g hg t := by
  have ss :=
    Finset.sum_le_sum (s := Finset.univ) fun (i : Inside b) _ =>
      A62U12.entropy_minorant_zero_ok (age_nonneg P t ht i) (C.positive i)
  simp only [Finset.sum_sub_distrib] at ss
  have nn : 0 ≤ ∑ j, if b j then 0 else C.π j :=
    Finset.sum_nonneg fun j _ => by
      split <;>
        first
        | exact le_rfl
        | exact (C.positive _).le
  have hw := Finset.sum_nonneg (s := Finset.univ) fun i _ => age_nonneg P t ht i
  change _ ≤ ∑ i : Inside b, A62U12.entropyTerm (ageRow P t i) (C.π i)
  linarith [C.norm, palette_sum b C.π]
theorem cash_floor (t : ℝ) (ht : 0 ≤ t) : -1≤cash C b g hg t := by
  have h : 0≤liveInfo P t := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (age_nonneg P t
    ht i)
  unfold cash;linarith [potential_floor C b g hg t ht]
theorem cash_initial {Λ : ℝ} (_hΛ : 0 < Λ) (peak : ∀ i, exits C i ≤ Λ) :
    cash C b g hg 0 ≤ pastIntensity C b g hg * Real.log Λ := by
  have h (i : Inside b) : (P).a i * Real.log ((P).a i / C.π i) ≤ (P).a i * Real.log Λ := by
    by_cases pos : 0 < (P).a i
    · apply mul_le_mul_of_nonneg_left _ pos.le
      exact
        Real.log_le_log (div_pos pos (C.positive i))
          ((div_le_iff₀ (C.positive i)).mpr
            ((entrance_le C b g hg i).trans
              (by simpa [mul_comm] using entering_cap C b Λ peak i)))
    · simp [(not_lt.mp pos).antisymm ((P).a0 i)]
  simpa [cash, liveInfo, clockTangent, potential, relLog, age_initial, pastIntensity,
    Finset.sum_mul] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
theorem allowance_cont (Λ : ℝ) : Continuous (allowance C b g hg Λ) := by
  have c (i : Inside b) : Continuous (fun t => ageRow P t
    i) := continuous_iff_continuousAt.mpr fun t => (age_forward P t i).continuousAt
  have cz : Continuous (successDensity P (fun _ _ =>
    1)) := continuous_iff_continuousAt.mpr fun t => (success_derivative P _ t).continuousAt
  unfold allowance
  exact (((continuous_finsetSum _ (fun i _ => (c i).mul continuous_const)).add
    (Real.continuous_exp.comp continuous_neg)).add
    (continuous_id.mul cz)).add (continuous_const.mul cz)
theorem allowance_budget {Λ T : ℝ} (hΛ : 1 ≤ Λ) (_peak : ∀ i, exits C i ≤ Λ) (ht : 0 ≤ T) :
    (∫ t in 0..T, allowance C b g hg Λ t) ≤
      dissipation C + 2 + (Real.log Λ + 2) * pastIntensity C b g hg := by
  let z := successDensity P (fun _ _ => 1)
  let r := fun t => ∑ i : Inside b, ageRow P t i * rowKL C i
  have cr : Continuous r :=
    continuous_finsetSum _ fun i _ =>
      (continuous_iff_continuousAt.mpr fun t => (age_forward P t i).continuousAt).mul
        continuous_const
  have cz : Continuous z :=
    continuous_iff_continuousAt.mpr fun t => (success_derivative P _ t).continuousAt
  have ce : Continuous (fun t : ℝ => Real.exp (-t)) := Real.continuous_exp.comp continuous_neg
  have ih :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T) (f := fun t : ℝ =>
      -Real.exp (-t)) (f' := fun t => Real.exp (-t))
      (fun t _ => by
        simpa [Pi.neg_def, Function.comp_def] using ((hasDerivAt_id t).neg.exp.neg))
      (ce.intervalIntegrable ..)
  simp only [neg_zero, Real.exp_zero] at ih
  have hz := finite_gate_budget P (fun _ _ => 1) (fun _ _ => ⟨zero_le_one, le_rfl⟩) T ht
  have hc : 0 ≤ Real.log Λ + 2 := by linarith [Real.log_nonneg hΛ]
  change (∫ t in 0..T, (r t + Real.exp (-t) + t * z t) + (Real.log Λ + 2) * z t) ≤ _
  have ctz : Continuous (fun t : ℝ => t * z t) := continuous_id.mul cz
  rw [intervalIntegral.integral_add (f := fun t => r t + Real.exp (-t) + t * z t) (g :=
      fun t => (Real.log Λ + 2) * z t) (((cr.add ce).add ctz).intervalIntegrable ..)
      (cz.intervalIntegrable .. |>.const_mul _),
    intervalIntegral.integral_add (f := fun t => r t + Real.exp (-t)) (g := fun t => t * z t)
      ((cr.add ce).intervalIntegrable ..) (ctz.intervalIntegrable ..),
    intervalIntegral.integral_add (cr.intervalIntegrable ..) (ce.intervalIntegrable ..),
    intervalIntegral.integral_const_mul]
  change (∫ t in 0..T, r t) + _ + (∫ t in 0..T, t * z t) + _ ≤ _
  change (∫ t in 0..T, z t) ≤ pastIntensity C b g hg at hz
  linarith only [total_reverse_budget C b g hg T ht, ih, (Real.exp_pos (-T)).le,
    exit_first_moment C b g hg T ht, mul_le_mul_of_nonneg_left hz hc]
end A62U12.Ideal
