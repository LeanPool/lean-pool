/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B164.CrossLaw

/-! Resolving the actual last hidden microstate before a color jump.
This marks the edge of the pinned microscopic stopped race without
altering any holding factor or the exterior successor. -/

@[expose] public section
namespace U12B164
open A62U12.Ideal A62U12.Flow MeasureTheory Matrix Set
open A62U12.Path hiding flux
open scoped ENNReal
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (d : X → Bool)

/-- Stopped-route exit weight retained only if the last internal state is the specified source. -/
def stopEdgeRoute (i : Inside d) (e : X) (r : ℝ) (x : Inside d) (ls : List (ℝ × Inside d)) : ℝ :=
  if (ls.map Prod.snd).getLastD x=i then
    silentRoute C d (fun y=>if y=e then 1 else 0) r x ls else 0

/-- Exit-rate field nonzero only at the specified last internal state. -/
def lastEdgeField (i : Inside d) (e : X) (j : Inside d) : ℝ :=
  if j=i then crossRate C d i e else 0

theorem microscopic_last_edge (i : Inside d) (e : X) (r : ℝ) (x : Inside d)
    (ls : List (ℝ × Inside d)) :
    atState d x (lastEdgeField C d i e)
      (stratumM (frozen C d) (jumpTo C d) r ls)=stopEdgeRoute C d i e r x ls := by
  have hold (t : ℝ) (y : Inside d) (v : Inside d→ℝ) :
      testM (propM (frozen C d) t) v y=Real.exp (-exits C y*t)*v y := by
    simp [frozen_form,testM,diagonal_apply,ite_mul]
  have jump (x j : Inside d) (v : Inside d→ℝ) :
      testM (jumpTo C d j) v x=C.rate x j*v j := by simp [testM,jumpTo,ite_mul]
  change testM _ _ _=_
  induction ls generalizing x with
  | nil =>
    simp only [stratumM,hold,stopEdgeRoute,silentRoute,List.map_nil,List.getLastD_nil,lastEdgeField]
    split
    · rename_i h;subst x
      simp [outPay,mul_ite,crossRate]
    · simp
  | cons a ls ih =>
    rcases a with ⟨s,j⟩
    simp only [stratumM,test_mul,hold,jump,ih,stopEdgeRoute,List.map_cons,List.getLastD_cons,
      silentRoute,mul_ite,mul_zero,mul_assoc]

/-- Exact density of the exhausted microscopic stopped race with both
endpoints of the final color-changing edge retained. -/
theorem microscopic_edge_density (i : Inside d) (e : X) (x : Inside d) {t : ℝ} (ht : 0 ≤ t) :
    (⨆ n,positiveSimplex n t (fun ls r=>ENNReal.ofReal (stopEdgeRoute C d i e r x ls)))=
      ENNReal.ofReal (liveK C d t x i*crossRate C d i e) := by
  simp_rw [←microscopic_last_edge C d i e]
  rw [exhausted_positive_test,split_killed]
  · change ENNReal.ofReal (testM (propM (killedQ (priorPass C d)) t)
      (lastEdgeField C d i e) x)=_
    simp [testM,lastEdgeField,mul_ite,liveK]
  · exact ht
  · intro ls r
    rw [microscopic_last_edge C d]
    unfold stopEdgeRoute
    split
    · exact silentRoute_nonneg C d (by intro y;split <;> norm_num) r x ls
    · rfl

/-- Actual microscopic edge density under the stationary entrance
intensity, still before summing the pre-exit state. -/
theorem microscopic_edge_at_age (i : Inside d) (e : X) {t : ℝ} (ht : 0 ≤ t) :
    (∑ x : Inside d,ENNReal.ofReal (entering C d x)*
      (⨆ n,positiveSimplex n t (fun ls r=>ENNReal.ofReal (stopEdgeRoute C d i e r x ls))))=
      ENNReal.ofReal (ageRow (palm C d) t i*crossRate C d i e) := by
  have mk : killedQ (palm C d)=killedQ (priorPass C d) := by
    ext x y
    have h₁ : loss (palm C d) x=exits C x := color_loss C d _ _ x
    have h₂ : loss (priorPass C d) x=exits C x := color_loss C d _ _ x
    simp only [killedQ,h₁,h₂]
    rfl
  simp_rw [microscopic_edge_density C d i e _ ht,
    ←ENNReal.ofReal_mul (U12B161.entering_nonneg C d _)]
  rw [←ENNReal.ofReal_sum_of_nonneg]
  · simp only [ageRow,palm_initial,mk,liveK,Finset.sum_mul,mul_assoc]
  · intro x _
    exact mul_nonneg (U12B161.entering_nonneg C d x)
      (mul_nonneg (killed_kernel_nonneg (priorPass C d) ht x i) (crossRate_nonneg C d i e))

/-- Untruncated mass of the literal Palm-weighted microscopic stopped
race marked by an exact directed boundary edge. -/
theorem complete_microscopic_cross_mass (i : Inside d) (e : X) :
    (∫⁻ t in Ioi (0:ℝ),∑ x : Inside d,ENNReal.ofReal (entering C d x)*
      (⨆ n,positiveSimplex n t (fun ls r=>ENNReal.ofReal (stopEdgeRoute C d i e r x ls))))=
      ENNReal.ofReal (if d e then 0 else flux C i e) := by
  rw [←complete_cross_edge C d i e,ofReal_integral_eq_lintegral_ofReal
    ((palm_age_integrable C d i).mul_const _)]
  · exact setLIntegral_congr_fun measurableSet_Ioi fun _ ht=>microscopic_edge_at_age C d i e ht.le
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    exact mul_nonneg (age_nonneg _ _ ht.le i) (crossRate_nonneg C d i e)

end
end U12B164
