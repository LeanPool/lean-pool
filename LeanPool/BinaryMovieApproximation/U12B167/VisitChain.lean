/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B167.CompleteCount

/-! Iterate the genuine stopped successor kernels in chronological order.
A stage is not independent of its neighbors: the hidden successor, not
a fresh stationary point, is passed to the next complete visit. -/

@[expose] public section
namespace U12B167
open A62U12.Ideal A62U12.Flow MeasureTheory Set U12B164 U12B161
open A62U12.Path hiding flux
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (d : X → Bool)

/-- Extend the incoming stationary flux of true states by zero on false states. -/
def entry (i : X) : ℝ := if h : d i=true then entering C d ⟨i,h⟩ else 0

/-- Integrated exit kernel from inside the color region, extended by zero outside it. -/
def jumpKernel (i e : X) : ℝ :=
  if h : d i=true then ∫ t in Ioi (0:ℝ),escapeK C d t ⟨i,h⟩ e else 0

/-- The original state belongs to the active portion of the true-labeled region. -/
def isActive (i : X) : Prop := ∃ h : d i=true, Active C d ⟨i,h⟩

theorem native_kernel_eq (i : Inside d) (e : X) :
    jumpKernel C d i e=∫ t in Ioi (0:ℝ),escapeK C d t i e := by
  simp [jumpKernel,i.property]

theorem escape_integrable (i : Inside d) (e : X) :
    IntegrableOn (fun t=>escapeK C d t i e) (Ioi 0) := by
  have eq (t : ℝ) : successDensity (pointPass C d i) (fun _ j=>if j=e then 1 else 0) t=
      escapeK C d t i e := by
    rw [←exitD_point,escape_pay]
    simp [mul_ite]
  simp_rw [←eq]
  exact gate_integrable _ _ (fun _ _=>by split <;> norm_num)

theorem kernel_support (i : Inside d) (e : X) (h : ¬isActive C (opp d) e) :
    jumpKernel C d i e=0 := by
  rw [native_kernel_eq]
  have hz (t : ℝ) : escapeK C d t i e=0 := by
    by_cases er : d e=true
    · exact escape_same C d _ i e er
    have er' : opp d e=true := by cases q : d e <;> simp_all [opp]
    have he := inactive_exit C (opp d) (i:=⟨e,er'⟩) (fun hh=>h ⟨er',hh⟩)
    unfold escapeK
    apply Finset.sum_eq_zero
    intro j _
    have b : (opp d) j=false := by simp [opp,j.property]
    have le := Finset.single_le_sum (s:=Finset.univ)
      (f:=fun w=>if (opp d) w then 0 else C.rate e w)
      (fun w _=>by split <;> first | exact le_rfl | exact C.nonneg _ _) (Finset.mem_univ (j:X))
    have zz : C.rate e j≤totalExit C (opp d) ⟨e,er'⟩ := by
      simpa [b,totalExit] using le
    have z : C.rate e j≤0 := he ▸ zz
    have r : C.rate j e=0 := (le_of_not_gt (fun p=>not_lt_of_ge z
      (C.reciprocal _ _ p))).antisymm (C.nonneg ..)
    simp [r]
  simp [hz]

theorem native_kernel_active_mass (i : Inside d) (h : Active C d i) :
    (∑ e,jumpKernel C d i e)=1 := by
  simp_rw [native_kernel_eq]
  rw [←integral_finsetSum _ (fun e _=>escape_integrable C d i e),←active_exit_mass C d i h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  simpa only [mul_one] using (escape_pay C d (fun _=>1) t i).symm

theorem native_cross_transport (e : X) :
    (∑ i,entry C d i*jumpKernel C d i e)=entry C (opp d) e := by
  have splitEq : (∑ i,entry C d i*jumpKernel C d i e)=
      ∑ i : Inside d,entering C d i*(∫ t in Ioi (0:ℝ),escapeK C d t i e) := by
    have rest : (∑ i,if d i then 0 else entry C d i*jumpKernel C d i e)=0 := by
      apply Finset.sum_eq_zero
      intro i _
      cases h : d i <;> simp [h,entry]
    rw [←palette_sum d (fun i=>entry C d i*jumpKernel C d i e),rest,add_zero]
    apply Finset.sum_congr rfl
    intro i _
    simp [entry,native_kernel_eq,i.property]
  rw [splitEq]
  simp_rw [←integral_const_mul]
  rw [←integral_finsetSum _ (fun i _=>(escape_integrable C d i e).const_mul _)]
  simp_rw [←crossDensity_eq C d]
  cases h : d e
  · simpa [entry,opp,h] using full_marked_cross C d h
  · have z (t : ℝ) : crossDensity C d t e=0 := by
      rw [crossDensity_eq]
      simp [escape_same C d _ _ _ h]
    simp [entry,opp,h,z]

/-- Alternate the original Boolean coloring with its complement by stage. -/
def phase (d : X → Bool) : ℕ→X→Bool
  | 0=>d
  | n+1=>phase (opp d) n

/-- Propagate a terminal reward backwards across the specified number of alternating exits. -/
def successive (f : (X → Bool) → X → ℝ) : (X → Bool) → ℕ → X → ℝ
  | d, 0, i => f d i
  | d, n + 1, i => ∑ e, jumpKernel C d i e * successive f (opp d) n e

/-- Exact unnormalized entrance intensity at every subsequent visit
of the chronological native stopped-kernel block. -/
theorem each_visit_intensity (f : (X → Bool) → X → ℝ) (n : ℕ) :
    (∑ i, entry C d i * successive C f d n i) =
      ∑ i, entry C (phase d n) i * f (phase d n) i := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    simp only [successive, phase, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, native_cross_transport]
    exact ih (opp d)

/-- Every finite future suffix of true complete visits has unit
mass from an active seed; it does not bias the preceding visit count. -/
theorem complete_suffix (i : X) (h : isActive C d i) (n : ℕ) :
    successive C (fun _ _=>1) d n i=1 := by
  induction n generalizing d i with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hi,act⟩ := h
    change ∑ e,jumpKernel C d i e*successive C (fun _ _=>1) (opp d) n e=1
    have z (e : X) :
        jumpKernel C d i e*successive C (fun _ _=>1) (opp d) n e=jumpKernel C d i e := by
      by_cases he : isActive C (opp d) e
      · rw [ih (opp d) e he,mul_one]
      · rw [show jumpKernel C d i e=0 from kernel_support C d ⟨i,hi⟩ e he,zero_mul]
    simp only [z]
    exact native_kernel_active_mass C d ⟨i,hi⟩ act

end
end U12B167
