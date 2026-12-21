/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B172.NativeExit
public import LeanPool.BinaryMovieApproximation.U12B172.MicroRace

/-! Normalize the completed positive-gap visit construction in actual
stationary crossing-intensity units. Finite chains of such visits retain
each native exit mark before the next begins. -/

@[expose] public section
namespace U12B172
open Set MeasureTheory Filter A62U12.Ideal A62U12.Flow U12B164 U12B167
open A62U12.Path hiding flux
open scoped ENNReal
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable (C : Rival X) (d : X → Bool)

/-- Total mass of exit to a specified destination from the active color, zero outside that
color. -/
def chartTransition (x e : X) : ℝ≥0∞ :=
  if hx : d x=true then gapExit C d ⟨x,hx⟩ e univ else 0

theorem chart_transition_native (x e : X) :
    chartTransition C d x e=ENNReal.ofReal (jumpKernel C d x e) := by
  by_cases h : d x=true
  · simp [chartTransition,h,gap_exit_total_mark]
  · simp [chartTransition,jumpKernel,h]

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem transition_nonneg (x e : X) : 0≤jumpKernel C d x e := by
  by_cases h : d x=true
  · change 0≤jumpKernel C d (⟨x,h⟩ : Inside d) e
    rw [native_kernel_eq]
    exact setIntegral_nonneg measurableSet_Ioi (fun t ht=>escape_nn C d ht.le ⟨x,h⟩ e)
  · simp [jumpKernel,h]

omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem entry_nonneg (x : X) : 0≤entry C d x := by
  unfold entry
  split
  · exact U12B161.entering_nonneg C d _
  · exact le_rfl

/-- A complete *actual* microscopic gap chart, initialized by the
stationary directed entrance flux, gives exactly the opposite
stationary directed entrance flux. -/
theorem chart_cross_transport (e : X) :
    (∑ x,ENNReal.ofReal (entry C d x)*chartTransition C d x e)=
      ENNReal.ofReal (entry C (opp d) e) := by
  simp_rw [chart_transition_native C d,←ENNReal.ofReal_mul (entry_nonneg C d _)]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun x _=>mul_nonneg (entry_nonneg C d x)
    (transition_nonneg C d x e)),native_cross_transport]

/-- Weight of successive alternating color transitions, summing over all intermediate exit
states. -/
def chartBlock (C : Rival X) : (X→Bool)→ℕ→X→ℝ≥0∞
  | _,0,_ => 1
  | d,n+1,x => ∑ e,chartTransition C d x e*chartBlock C (opp d) n e

theorem compatible_complete_mass (n : ℕ) (x : X) (hx : isActive C d x) :
    chartBlock C d n x=1 := by
  induction n generalizing d x with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hd,hx⟩:=hx
    have eq (e : X) : chartTransition C d x e*chartBlock C (opp d) n e=chartTransition C d x e := by
      by_cases h : isActive C (opp d) e
      · rw [ih (opp d) e h,mul_one]
      · have w := kernel_support C d ⟨x,hd⟩ e h
        rw [chart_transition_native]
        change jumpKernel C d x e=0 at w
        simp [w]
    change ∑ e,chartTransition C d x e*chartBlock C (opp d) n e=1
    simp only [eq]
    have z (e : X) : chartTransition C d x e=gapExit C d ⟨x,hd⟩ e univ := by
      simp [chartTransition,hd]
    simp_rw [z]
    exact gap_exit_normalized C d ⟨x,hd⟩ hx

omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem positive_entry_active (x : X) (h : 0 < entry C d x) : isActive C d x := by
  by_cases dx : d x=true
  · have hh : 0<entering C d ⟨x,dx⟩ := by simpa [entry,dx] using h
    exact ⟨dx,.boundary _ ((U12B164.endpoint_support C d ⟨x,dx⟩).mp hh)⟩
  · simp [entry,dx] at h

/-- The integrated chronological positive-gap construction of any
finite number of complete visits (including 4k−1) has exactly the
stationary crossing intensity, without a truncated endpoint or
an independent-visit assumption. This is the sequential visit
chart, not an asserted two-sided Campbell representation. -/
theorem normalized_chart_block (n : ℕ) :
    (∑ x,ENNReal.ofReal (entry C d x)*chartBlock C d n x)=
      ENNReal.ofReal (∑ x : Inside d,entering C d x) := by
  have h (x : X) : ENNReal.ofReal (entry C d x)*chartBlock C d n x=ENNReal.ofReal (entry C d
    x) := by
    by_cases p : 0<entry C d x
    · rw [compatible_complete_mass C d n x (positive_entry_active C d x p),mul_one]
    · have w : entry C d x=0 := (le_of_not_gt p).antisymm (entry_nonneg C d x)
      simp [w]
  simp only [h]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun x _=>entry_nonneg C d x)]
  congr 1
  have z : (∑ x,if d x then 0 else entry C d x)=0 := by
    apply Finset.sum_eq_zero
    intro x _
    cases e : d x <;> simp [e,entry]
  rw [←palette_sum d (entry C d),z,add_zero]
  exact Finset.sum_congr rfl (fun x _=>by simp [entry,x.property])

end
end U12B172
