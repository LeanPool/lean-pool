/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B164.Occupation

/-! The active part of stationary occupation is identified, not assumed.
Single-color communicating classes receive zero Palm entrance weight. -/

@[expose] public section
namespace U12B164
open A62U12.Ideal Filter Set MeasureTheory
open A62U12.Path hiding flux
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (d : X → Bool)

/-- Interior states reachable by positive internal transitions from a state with a positive
outside exit. -/
inductive Active : Inside d → Prop
  | boundary (i : Inside d) : 0<U12B161.totalExit C d i → Active i
  | internal {i j : Inside d} : Active i → 0<C.rate i j → Active j

theorem active_residue_zero {i : Inside d} (h : Active C d i) : residue C d i=0 := by
  induction h with
  | boundary i p =>
    exact (mul_eq_zero.mp (residue_cross_zero C d i)).resolve_right p.ne'
  | @internal i j ai e z =>
    have hs := residue_killed C d i
    rw [z,zero_mul] at hs
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _=>mul_nonneg
      (residue_nonneg C d k) (C.nonneg _ _))).mp hs j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hj).resolve_right (C.reciprocal _ _ e).ne'

omit [DecidableEq X] in
theorem inactive_exit {i : Inside d} (h : ¬Active C d i) : U12B161.totalExit C d i=0 :=
  le_antisymm (le_of_not_gt (fun e=>h (.boundary i e))) (U12B161.totalExit_nonneg C d i)

omit [DecidableEq X] in
theorem inactive_entrance {i : Inside d} (h : ¬Active C d i) : entering C d i=0 := by
  unfold entering
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : d j=true
  · simp [hj]
  · rw [ite_eq_right hj]
    by_cases hr : 0<C.rate j i
    · have q := C.reciprocal _ _ hr
      have le : C.rate i j≤U12B161.totalExit C d i := by
        unfold U12B161.totalExit
        simpa [hj] using Finset.single_le_sum
          (f:=fun e=>if d e then 0 else C.rate i e)
          (fun e _=>by split <;> first | exact le_rfl | exact C.nonneg _ _) (Finset.mem_univ j)
      exact (h (.boundary i (q.trans_le le))).elim
    · simp [flux,(le_of_not_gt hr).antisymm (C.nonneg _ _)]

omit [DecidableEq X] in
theorem no_active_edge {i j : Inside d} (hi : Active C d i) (hj : ¬Active C d j) :
    C.rate i j=0 :=
  (le_of_not_gt (fun e=>hj (.internal hi e))).antisymm (C.nonneg _ _)

open scoped Classical in
/-- Exact conservation of the mass in permanently single-color classes;
the stationary Palm entrance row starts with zero such mass. -/
theorem inactive_age {i : Inside d} (h : ¬Active C d i) {t : ℝ} (ht : 0 ≤ t) :
    ageRow (palm C d) t i=0 := by
  classical
  let F := Finset.univ.filter (fun j : Inside d=>¬Active C d j)
  have use (j : Inside d) : j∈F ↔ ¬Active C d j := by simp [F]
  have cut (j : Inside d) (hj : j∈F) : (∑ k ∈ F,C.rate j k)=exits C j := by
    rw [←split_total_exit C d j,inactive_exit C d (use j |>.mp hj),add_zero]
    exact Finset.sum_subset (Finset.subset_univ _) (fun k _ hk=>by
      have ak : Active C d k := not_not.mp (mt (use k).mpr hk)
      by_contra a
      exact a ((le_of_not_gt (fun e=>(use j |>.mp hj) (.internal ak (C.reciprocal _ _ e)))).antisymm
        (C.nonneg _ _)))
  let mass (s : ℝ) := ∑ j ∈ F,ageRow (palm C d) s j
  have hd (s : ℝ) : HasDerivAt mass 0 s := by
    have ee (j : Inside d) : loss (palm C d) j=exits C j := color_loss C d _ _ j
    have q (k j : Inside d) : (palm C d).q k j=C.rate k j := rfl
    have dd := HasDerivAt.fun_sum (u:=F) fun j _=>age_forward (palm C d) s j
    simp only [ee,q] at dd
    have bal : (∑ j ∈ F,((∑ k : Inside d,ageRow (palm C d) s k*C.rate k j) -
        ageRow (palm C d) s j*exits C j))=0 := by
      rw [Finset.sum_sub_distrib,Finset.sum_comm]
      simp_rw [←Finset.mul_sum]
      apply sub_eq_zero.mpr
      rw [←Finset.sum_subset (s₁:=F) (Finset.subset_univ F)
        (f:=fun k=>ageRow (palm C d) s k*(∑ j∈F,C.rate k j))
        (fun k _ hk=>by
          have ak : Active C d k := not_not.mp (mt (use k).mpr hk)
          exact mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun j hj=>no_active_edge C d ak
            ((use j).mp hj))))]
      exact Finset.sum_congr rfl (fun j hj=>congrArg (ageRow (palm C d) s j * ·) (cut j hj))
    rw [bal] at dd
    exact dd
  have init : mass 0=0 :=
    Finset.sum_eq_zero (fun j hj=> (palm_age_initial C d j).trans
      (inactive_entrance C d ((use j).mp hj)))
  have const := is_const_of_deriv_eq_zero (fun s=>(hd s).differentiableAt) (fun s=>(hd s).deriv) t 0
  have non := Finset.single_le_sum (f:=fun j=>ageRow (palm C d) t j)
    (fun j _=>age_nonneg _ _ ht j) ((use i).mpr h)
  change ageRow (palm C d) t i≤mass t at non
  rw [const,init] at non
  exact non.antisymm (age_nonneg _ _ ht i)

open scoped Classical in
/-- The completed Palm occupation restores exactly the stationary
occupation on crossing-active classes and no occupation on other classes. -/
theorem complete_occupation (i : Inside d) :
    occ C d i=if Active C d i then C.π i else 0 := by
  classical
  split
  · rename_i p
    exact sub_eq_zero.mp (active_residue_zero C d p) |>.symm
  · rename_i p
    unfold occ
    calc
      _ = ∫ _t in Ioi (0:ℝ), (0:ℝ) :=
        setIntegral_congr_fun measurableSet_Ioi (fun _ ht=>inactive_age C d p ht.le)
      _ = 0 := integral_zero _ _

omit [DecidableEq X] in
theorem active_edge_iff {i j : Inside d} (h : 0 < C.rate i j) :
    Active C d i↔Active C d j :=
  ⟨fun ai=>.internal ai h,fun aj=>.internal aj (C.reciprocal _ _ h)⟩

end
end U12B164
