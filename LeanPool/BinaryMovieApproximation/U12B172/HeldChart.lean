/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B172.GapRoutes

/-! Apply the exact positive-time shear to the full CP38 held reference.
The last hidden state remains an explicit countable mark, not part of
the terminal wait or an assumed stationary draw. -/

@[expose] public section
namespace U12B172
open Set MeasureTheory U12B169
open scoped ENNReal
noncomputable section




variable {X : Type*} [MeasurableSpace X] [Fintype X] [MeasurableSingletonClass X] {n : ℕ}

open scoped Classical in
/-- Append a final state and its holding duration to the preceding trace coordinates. -/
def appendHold (v : Prior X n) (x : X) (r : ℝ) : Trace X n := Fin.snoc v (x,r)

open scoped Classical in
omit [Fintype X] [MeasurableSingletonClass X] in
theorem appendHold_measurable (x : X) :
    Measurable (fun p : Prior X n×ℝ=>appendHold p.1 x p.2) := by
  apply Measurable.of_eval
  intro i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simpa [appendHold] using (measurable_const.prodMk measurable_snd :
      Measurable (fun p : Prior X n×ℝ=>(x,p.2)))
  · simp only [appendHold,Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

open scoped Classical in
theorem split_held_ref {f : Trace X n → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ z,f z ∂ref n)=
      ∑ x : X,∫⁻ p,f (appendHold p.1 x p.2) ∂(priorRef n).prod positiveTime := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>X×ℝ) (Fin.last n)
  have hp : MeasurePreserving E (ref n) ((holdBase (X:=X)).prod (priorRef n)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>holdBase (X:=X)) (Fin.last n)
  have eq (p : (X×ℝ)×Prior X n) : E.symm p=appendHold p.2 p.1.1 p.1.2 := by
    rw [show E.symm p=Fin.snoc p.2 p.1 by simp [E,Fin.snocEquiv]]
    rfl
  have h : Measurable (fun p : (X×ℝ)×Prior X n=>f (E.symm p)) := mf.comp E.symm.measurable
  rw [hp.symm.lintegral_map_equiv f E.symm,lintegral_prod _ h.aemeasurable]
  simp_rw [eq]
  have ho : Measurable (fun p : X×ℝ=>∫⁻ z,f (appendHold z p.1 p.2) ∂priorRef n) := by
    have hm : Measurable (fun p : (X×ℝ)×Prior X n=>f (appendHold p.2 p.1.1 p.1.2)) := by
      simpa only [eq] using h
    exact hm.lintegral_prod_right' (ν:=priorRef n)
  unfold holdBase
  rw [lintegral_prod _ ho.aemeasurable,lintegral_count,tsum_fintype]
  apply Finset.sum_congr rfl
  intro x _
  have ha : Measurable (fun p : Prior X n×ℝ=>f (appendHold p.1 x p.2)) :=
    mf.comp (appendHold_measurable x)
  exact (lintegral_prod_symm' _ ha).symm

open scoped Classical in
/-- Exact complete chart of the CP38 held reference at every finite
microscopic length. No condition on the measurable path payoff is needed
beyond measurability, so duration and reflected-flank restrictions may
both be retained under this conversion. -/
theorem held_ref_duration_chart {f : Trace X n → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ z,f z ∂ref n)=
      ∑ x : X,∫⁻ t in Ioi (0:ℝ),∫⁻ v,
        if spent v<t then f (appendHold v x (t-spent v)) else 0 ∂priorRef n := by
  rw [split_held_ref mf]
  apply Finset.sum_congr rfl
  intro x _
  exact integrated_chart (priorRef n) spent_measurable (spent_nonnegative n)
    (fun p=>f (appendHold p.1 x p.2)) (mf.comp (appendHold_measurable x))

end
end U12B172
