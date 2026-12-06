/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185End.Mirror

/-!
# Mask in mix
-/

@[expose] public section
noncomputable section
open MeasureTheory Set C185Multi C185Screen C185Collar C185Square C185Fine
namespace C185Mix
variable {N : ℕ}
/-- Set the letters of the listed edges to zero and retain every other letter. -/
def blank (L : List (Edge N)) (w : Field N) (e : Edge N) := if e ∈ L then (0:Fin 3) else w e
/-- Mass of the square field after the listed edge letters are set to zero. -/
def masked (L : List (Edge N)) (μ : Measure ℝ) (s : ℝ) := law (grid N μ) (blank L ∘ squareField N s)
theorem no_deletions (μ : Measure ℝ) (s : ℝ) : masked ([] : List (Edge N)) μ s = fullMass N μ s
  := by
  have h : blank ([] : List (Edge N)) = id := by funext w e; simp [blank]
  rw [masked,h]; rfl
theorem field_measurable (N : ℕ) (s : ℝ) : Measurable (squareField N s) := by
  apply Measurable.of_eval; intro e; unfold squareField C185Square.code
  exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
    (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
      measurable_const)
theorem write_back (c : Edge N) (L : List (Edge N)) (hc : c ∉ L) (w : Field N) :
    Function.update (blank (c::L) w) c (w c) = blank L w := by
  funext e
  by_cases h : e=c
  · simp [h,blank,hc]
  · simp [blank,h]
/-- Transport the screened local experiment through the actual current mask, not
through an independence assumption on previously restored letters. U is the local
buffer plus exterior; B forgets precisely the still missing letters. -/
theorem transfer {U : Type} [Finite U] [MeasurableSpace U] [MeasurableSingletonClass U]
    (Q : Measure (Site N → ℝ)) [IsProbabilityMeasure Q] (G : (Site N → ℝ) → Field N) (mG :
      Measurable G)
    (F : Field N → U) (Z : Field N → Fin 3) (K : Field N → Fin 3 → ℝ)
    (B : U → Field N) (D : Field N × Fin 3 → Field N)
    (cur nxt : Field N → Field N) (hb : ∀ w, B (F w) = cur w)
    (hd : ∀ w, D (cur w, Z w) = nxt w) {E : ℝ}
    (bound : C185Poisson.tv (law Q (fun x => (F (G x), Z (G x))))
      (lift (law Q (F ∘ G)) (K ∘ B)) ≤ E) :
    C185Poisson.tv (law Q (nxt ∘ G)) (runK (law Q (cur ∘ G)) (draw D K)) ≤ E := by
  let J := fun x => (F (G x),Z (G x))
  let T := fun y : U × Fin 3 => (B y.1,y.2)
  have mf := (measurable_of_finite F).comp mG
  have mj : Measurable J := mf.prodMk ((measurable_of_finite Z).comp mG)
  have H : push B (law Q (F ∘ G)) = law Q (cur ∘ G) := by
    rw [push_observe Q _ (fun t => mf (measurableSet_singleton t))]
    exact congrArg (law Q) (funext fun x => hb (G x))
  have V : push D (push T (law Q J)) = law Q (nxt ∘ G) := by
    rw [push_observe Q _ (fun t => mj (measurableSet_singleton t)),
      push_observe Q _ (fun t => ((measurable_of_finite T).comp mj) (measurableSet_singleton t))]
    exact congrArg (law Q) (funext fun x => (congrArg (fun b => D (b,
      Z (G x))) (hb (G x))).trans (hd (G x)))
  have Y := push_after_lift B (law Q (F ∘ G)) K
  change push T _ = _ at Y
  rw [H] at Y
  rw [← V,draw_action,← Y]
  exact (push_contract D _ _).trans ((push_contract T _ _).trans bound)
end C185Mix
