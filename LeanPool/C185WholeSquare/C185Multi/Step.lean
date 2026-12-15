/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Multi.History
public import LeanPool.C185WholeSquare.C185Multi.Transport

/-!
# Step in multi
-/

@[expose] public section
noncomputable section
open MeasureTheory Set C185Collar C185Square C185Screen C185Fine
namespace C185Multi
variable {N : ℕ}
/-- Reference conditional law of a center letter given the two flanking buffers. -/
def refK (a : Cut N) (μ : Measure ℝ) (s : ℝ) :=
  kernel (grid N μ) (rawW (walk N 41 a) s) (fun x => rawEdge (walk N 41 a) s x 20) 0
/-- Fill the center edge using the reference conditional law evaluated at the observed buffers. -/
def step (a : Cut N) (μ : Measure ℝ) (s : ℝ) : Field N → Field N → ℝ :=
  draw (fun y : Field N × Fin 3 => write a y.1 y.2) (refK a μ s ∘ buffer a)
theorem step_rows (a : Cut N) (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    Rows (step a μ s) := by
  apply draw_rows
  intro w
  apply kernel_rows
  intro b
  have hm : Measurable (fun x : Site N → ℝ => rawEdge (walk N 41 a) s x 20) := by
    unfold rawEdge C185Square.code
    exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
      (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
        measurable_const)
  exact hm (measurableSet_singleton _)
/-- Mass of the square field with the listed center letters set to zero. -/
def mass (L : List (Cut N)) (ν : Measure ℝ) (s : ℝ) := law (grid N ν) (hidden L ∘ squareField N s)
private theorem measurable_field (s : ℝ) : Measurable (squareField N s) := by
  apply Measurable.of_eval; intro e
  unfold squareField C185Square.code
  exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
    (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
      measurable_const)
theorem physical_step (a : Cut N) (L : List (Cut N)) (hL : Clear a L)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {c r d t s : ℝ} (H : C185Physical.LinearTail μ c r) (K : C185Physical.LinearTail ν d t)
    (hs : 0 ≤ s) (h1 : s ≤ 1) (ht : s ≤ t) :
    C185Poisson.tv (mass L ν s) (runK (mass (a::L) ν s) (step a μ s)) ≤
      err d s + 2*C185Poisson.tv (windowLaw a ν s) (windowLaw a μ s) := by
  classical
  let G := squareField N s
  let Q := grid N ν
  let F := pack a ∘ G
  let Z := fun x => G x (center a)
  let J := fun x => (F x,Z x)
  let B := history a L
  let T := fun y : Obs a × Fin 3 => (B y.1,y.2)
  let D := fun y : Field N × Fin 3 => write a y.1 y.2
  let ker := refK a μ s ∘ buffer a
  have mf : Measurable F := (measurable_of_finite _).comp (measurable_field s)
  have mj : Measurable J := mf.prodMk ((measurable_pi_apply _).comp (measurable_field s))
  have q := physical_reverse (walk N 41 a) (outer a s) (measurable_outer_fiber a s)
    (outer_exterior a s) H K hs h1 ht
  have ef : F = keep (rawW (walk N 41 a) s) (outer a s) := funext fun x =>
    congrArg Prod.fst (readAll_physical a s x)
  have ez : Z = fun x => rawEdge (walk N 41 a) s x 20 := funext fun x => congrArg Prod.snd
    (readAll_physical a s x)
  have screen : C185Poisson.tv (law Q J) (lift (law Q F) (ker ∘ B)) ≤ err d s +
    2*C185Poisson.tv (windowLaw a ν s) (windowLaw a μ s) := by
    have ee : ker ∘ B = fun u : Obs a => refK a μ s u.1 := funext fun u => congrArg (refK a μ
      s) (history_buffer a L hL u)
    rw [ee]
    change C185Poisson.tv (law Q (fun x => (F x,Z x))) (fun y : Obs a × Fin 3 =>
      law Q F y.1 * refK a μ s y.1.1 y.2) ≤ _
    rw [ef,ez]
    exact q
  have hk : push B (law Q F) = mass (a::L) ν s := by
    rw [push_observe Q _ (fun x => mf (measurableSet_singleton x))]
    exact congrArg (law Q) (funext fun x => history_pack a L (G x))
  have hm : push D (push T (law Q J)) = mass L ν s := by
    rw [push_observe Q _ (fun x => mj (measurableSet_singleton x)),
      push_observe Q _ (fun x => ((measurable_of_finite T).comp mj) (measurableSet_singleton x))]
    apply congrArg (law Q)
    funext x
    change write a (history a L (pack a (G x))) (G x (center a)) = hidden L (G x)
    rw [history_pack,reveal_true a L hL]
  have ht' := push_after_lift B (law Q F) ker
  change push T _ = _ at ht'
  rw [hk] at ht'
  rw [← hm,step,draw_action,← ht']
  exact (push_contract D _ _).trans ((push_contract T _ _).trans screen)
end C185Multi
