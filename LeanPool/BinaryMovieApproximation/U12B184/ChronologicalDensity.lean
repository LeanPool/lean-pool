/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B184.StoppedStratum

/-! Write the actual stopped-stratum expectation as nested Lebesgue
densities in chronological order. This is the native rate/escape
density on positive gaps, before identifying the flattened CP38
state/time reference measure on the countable sigma of all lengths. -/

@[expose] public section
namespace U12B184
open A62U12.Ideal A62U12.Path U12B172 U12B176 U12B179 U12B182 MeasureTheory Set Filter
open scoped ENNReal Topology Function
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

open scoped Classical in
/-- Integrate a payoff on a held prefix and its remaining movie by iterating the native jump
densities. -/
def densityPay (C : Rival X) (P : Measure (RegularPath X)) :
    (n : ℕ) → X → (MarkedPrefix X n→ℝ≥0∞) → ℝ≥0∞
  | 0,x,F => ∫⁻ z,F (Fin.elim0,z) ∂pinnedFuture C P x
  | n+1,x,F => ∑ e,∫⁻ t in Ioi 0,ENNReal.ofReal (nativeRace C x e t)*
      densityPay C P n e (fun z=>F (consPrefix x (t,z)))

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

open scoped Classical in
include law in
theorem chronological_density (n : ℕ) (x : X) {F : MarkedPrefix X n → ℝ≥0∞}
    (mF : Measurable F) : iteratedPay C P n x F=densityPay C P n x F := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iteratedPay,densityPay]
    apply Finset.sum_congr rfl
    intro e _
    let V (p : ℝ×PositiveRay X) := F (consPrefix x (p.1,readPrefix n p.2))
    have mv : Measurable V := mF.comp ((consPrefix_meas x n).comp
      (measurable_fst.prodMk ((prefix_meas n).comp measurable_snd)))
    let _ : IsProbabilityMeasure (pinnedFuture C P e) := pinnedFuture_probability C P law e
    have em (t : ℝ) : Measurable (fun z : MarkedPrefix X n=>F (consPrefix x (t,z))) :=
      mF.comp ((consPrefix_meas x n).comp measurable_prodMk_left)
    have s : (fun t=>iteratedPay C P n e (fun z=>F (consPrefix x (t,z))))=
        (fun t=>∫⁻ z,V (t,z) ∂pinnedFuture C P e) := by
      funext t
      exact (native_prefix_law C P law n e (em t)).symm
    have ms : Measurable (fun t=>iteratedPay C P n e (fun z=>F (consPrefix x (t,z)))) := by
      rw [s]
      exact mv.lintegral_prod_right'
    rw [gapLaw,lintegral_withDensity_eq_lintegral_mul _
      (micro_race_cont C x e).measurable.ennreal_ofReal ms]
    exact lintegral_congr (fun t=>congrArg (fun r=>ENNReal.ofReal (nativeRace C x e t)*r) (ih e
      (em t)))

open scoped Classical in
include law in
/-- The actual centrally-sampled held-record stratum has the explicit
ordered product of native race densities on strictly positive gaps. -/
theorem original_chronological_density (seed : X) (d : X → Bool) (k n : ℕ)
    {A : Set (HeldPrefix X (n + 1))} (mA : MeasurableSet A) :
    (∫⁻ f,nativeCount (opp d) 0
      (pullMark (toOuter d (k-1)) (outerFutureMark (observedStop d k n A))) f ∂P)=
      ∑ e : Inside d,ENNReal.ofReal (entering C d e)*
        densityPay C P (n+1) e (stopPay d k n A) := by
  rw [original_held_stratum C P law seed d k n mA]
  simp_rw [chronological_density C P law _ _ (stopPay_meas d k n mA)]

open scoped Classical in
/-- A finite sequence of state–holding-time pairs together with the state reached after the last
hold. -/
abbrev TerminalPrefix (X : Type*) (n : ℕ) := HeldPrefix X n×X

open scoped Classical in
/-- Prepend a held state and duration without changing the terminal state. -/
def consTerminal {n : ℕ} (x : X) (t : ℝ) (p : TerminalPrefix X n) : TerminalPrefix X (n+1) :=
  (Fin.cons (x,t) p.1,p.2)

open scoped Classical in
/-- Integrate a payoff over successive positive holding times and destinations, retaining the
terminal state. -/
def ratePay (C : Rival X) :
    (n : ℕ) → X → (TerminalPrefix X n→ℝ≥0∞) → ℝ≥0∞
  | 0,x,F => F (Fin.elim0,x)
  | n+1,x,F => ∑ e,∫⁻ t in Ioi 0,ENNReal.ofReal (nativeRace C x e t)*
      ratePay C n e (fun z=>F (consTerminal x t z))

open scoped Classical in
include law in
omit [IsProbabilityMeasure P] in
/-- If the terminal test reads just the last arrival label, no
unknown conditional-path law remains in the density. -/
theorem densityPay_terminal (n : ℕ) (x : X) (F : TerminalPrefix X n → ℝ≥0∞) :
    densityPay C P n x (fun z=>F (z.1,stateZero z.2))=ratePay C n x F := by
  induction n generalizing x with
  | zero =>
    rw [densityPay,ratePay]
    let _ : IsProbabilityMeasure (pinnedFuture C P x) := pinnedFuture_probability C P law x
    calc
      _=(∫⁻ _ : PositiveRay X,F (Fin.elim0,x) ∂pinnedFuture C P x) := by
        exact lintegral_congr_ae ((pinned_start C P x).mono (fun _ h=>congrArg (fun e=>F
          (Fin.elim0,e)) h))
      _=_ := by simp
  | succ n ih =>
    rw [densityPay,ratePay]
    apply Finset.sum_congr rfl
    intro e _
    exact lintegral_congr (fun t=>congrArg (fun q=>ENNReal.ofReal (nativeRace C x e t)*q)
      (ih e (fun p=>F (consTerminal x t p))))

open scoped Classical in
/-- Indicator of accepted held records in the test set whose last state is inside and terminal
state outside. -/
def exitRecordPay (d : X → Bool) (k n : ℕ) (A : Set (HeldPrefix X (n + 1)))
    (z : TerminalPrefix X (n + 1)) : ℝ≥0∞ :=
  if z.1∈U12B169.accepted d k ∧ (d (z.1 (Fin.last n)).1=true ∧ d z.2=false) ∧ z.1∈A then 1 else 0

open scoped Classical in
omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem stopPay_terminal (d : X → Bool) (k n : ℕ) (A : Set (HeldPrefix X (n + 1))) :
    stopPay d k n A=(fun z=>exitRecordPay d k n A (z.1,stateZero z.2)) := by
  funext z
  by_cases h : z∈heldTest d k n A
  · rw [stopPay,Set.indicator_of_mem h,exitRecordPay]
    exact (ite_eq_left ⟨h.1.1,h.1.2,h.2⟩).symm
  · rw [stopPay,Set.indicator_of_notMem h,exitRecordPay]
    exact (ite_eq_right (fun p=>h ⟨⟨p.1,p.2.1⟩,p.2.2⟩)).symm

open scoped Classical in
include law in
/-- The literal stopped chronological stratum of the original
central Palm sample has a density in native positive gaps and labels
with no unresolved suffix distribution in the density formula. -/
theorem original_physical_rate_density (seed : X) (d : X → Bool) (k n : ℕ)
    {A : Set (HeldPrefix X (n + 1))} (mA : MeasurableSet A) :
    (∫⁻ f,nativeCount (opp d) 0
      (pullMark (toOuter d (k-1)) (outerFutureMark (observedStop d k n A))) f ∂P)=
      ∑ e : Inside d,ENNReal.ofReal (entering C d e)*
        ratePay C (n+1) e (exitRecordPay d k n A) := by
  rw [original_chronological_density C P law seed d k n mA]
  simp_rw [stopPay_terminal,densityPay_terminal C P law]

open scoped Classical in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
/-- Summing the exact final microscopic race over the opposite
successors gives CP38's full exit-rate factor, at the same last
state and the same final positive microscopic gap. -/
theorem final_rate_factor (C : Rival X) (d : X → Bool) (x : Inside d) (t : ℝ) :
    (∑ e : X,if d e then 0 else ENNReal.ofReal (nativeRace C x e t))=
      ENNReal.ofReal (Real.exp (-exits C x*t)*U12B161.totalExit C d x) := by
  rw [U12B161.totalExit,Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun e _=>
    mul_nonneg (Real.exp_pos _).le (by split <;> first | exact le_rfl | exact C.nonneg ..))]
  apply Finset.sum_congr rfl
  intro e _
  cases h : d e <;> simp [nativeRace]

end
end U12B184
