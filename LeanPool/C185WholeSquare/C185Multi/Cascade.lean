/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Multi.Step
public import LeanPool.C185WholeSquare.C185Multi.Stationary

/-!
# Cascade in multi
-/

@[expose] public section
noncomputable section
open MeasureTheory C185Collar C185Square C185Screen C185Fine
namespace C185Multi
variable {N : ℕ}
/-- Compose the center-letter repair kernels for a list of full windows. -/
def cascade (μ : Measure ℝ) (s : ℝ) : List (Cut N) → Field N → Field N → ℝ
  | [] => delta id
  | a::L => compK (step a μ s) (cascade μ s L)
theorem cascade_rows (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) (L : List (Cut N)) :
    Rows (cascade μ s L) := by
  induction L with
  | nil => exact delta_rows id
  | cons a L ih => exact compose_rows (step_rows a μ s) ih
theorem telescope (L : List (Cut N)) (ho : Ordered L)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {c r d t s : ℝ} (H : C185Physical.LinearTail μ c r) (K : C185Physical.LinearTail ν d t)
    (hs : 0 ≤ s) (h1 : s ≤ 1) (ht : s ≤ t) :
    C185Poisson.tv (fullMass N ν s) (runK (mass L ν s) (cascade μ s L)) ≤
      L.length * (err d s + 2*C185Poisson.tv (window ν s) (window μ s)) := by
  classical
  induction L with
  | nil =>
    have h : runK (mass ([] : List (Cut N)) ν s) (cascade μ s []) = fullMass N ν s := by
      funext w
      simp only [cascade,runK,delta,tsum_fintype,id_eq,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
        Finset.mem_univ,↓reduceIte]
      have hx : hidden ([] : List (Cut N)) = id := by funext u e; simp [hidden]
      simp [mass,hx,law,fullMass]
    simp [h,C185Poisson.tv]
  | cons a L ih =>
    let C := cascade μ s L
    have e := physical_step a L ho.1 H K hs h1 ht
    rw [window_stationary,window_stationary] at e
    have one := (contraction (cascade_rows μ s L) ((hasSum_fintype _).summable)
      ((hasSum_fintype _).summable)).trans e
    have two := ih ho.2
    have chain := (finite_triangle (fullMass N ν s) (runK (mass L ν s) C) _).trans (add_le_add
      two one)
    rw [cascade,compose_action (step_rows a μ s) ((hasSum_fintype _).summable)]
    simpa only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul] using chain
theorem information (L : List (Cut N)) (ho : Ordered L)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NullSingletonClass μ]
      [NullSingletonClass ν]
    {c r d t s : ℝ} (H : C185Physical.LinearTail μ c r) (K : C185Physical.LinearTail ν d t)
    (hs : 0 ≤ s) (h1 : s ≤ 1) (hr : s ≤ r) (ht : s ≤ t) :
    C185Poisson.tv (fullMass N μ s) (fullMass N ν s) ≤ C185Poisson.tv (mass L μ s) (mass L ν s) +
      L.length * (err c s + err d s + 2*C185Poisson.tv (window ν s) (window μ s)) := by
  let P := fullMass N μ s
  let Q := fullMass N ν s
  let p := runK (mass L μ s) (cascade μ s L)
  let q := runK (mass L ν s) (cascade μ s L)
  have hP := telescope L ho H H hs h1 hr
  have zero : C185Poisson.tv (window μ s) (window μ s)=0 := by simp [C185Poisson.tv]
  rw [zero,mul_zero,add_zero] at hP
  have hQ := telescope L ho H K hs h1 ht
  have sym : C185Poisson.tv q Q = C185Poisson.tv Q q := by
    unfold C185Poisson.tv; congr 1; exact tsum_congr fun _ => abs_sub_comm ..
  have m : C185Poisson.tv p q ≤ _ := contraction (cascade_rows μ s L) ((hasSum_fintype
    _).summable) ((hasSum_fintype _).summable)
  have t1 := finite_triangle P p Q
  have t2 := finite_triangle p q Q
  change C185Poisson.tv P p ≤ _ at hP
  change C185Poisson.tv Q q ≤ _ at hQ
  change C185Poisson.tv P Q ≤ _
  linarith only [t1,t2,m,hP,hQ,sym]
end C185Multi
