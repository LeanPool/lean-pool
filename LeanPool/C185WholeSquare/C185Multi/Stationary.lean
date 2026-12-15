/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Multi.Alphabet

/-!
# Stationary in multi
-/

@[expose] public section
noncomputable section
open MeasureTheory Set C185Square C185Collar C185Screen
namespace C185Multi
/-- Joint mass of the two buffers and the center letter on an iid 42-site path. -/
def window (μ : Measure ℝ) (s : ℝ) : Wrd × Fin 3 → ℝ := law (oneBlock 41 μ)
  (fun x => (((fun b j => cell 41 s x (C185Screen.idx b j)),cell 41 s x 20) : Wrd × Fin 3))
theorem window_stationary {N : ℕ} (a : Cut N) (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    windowLaw a μ s = window μ s := by
  let A : (Fin 42 → ℝ) → Wrd × Fin 3 := fun x => ((fun b j => cell 41 s x (C185Screen.idx b j)),
    cell 41 s x 20)
  have hm : Measurable A := (Measurable.of_eval (fun b => Measurable.of_eval fun j =>
    (measurable_pi_apply _).comp (measurable_cell 41 s))).prodMk
    ((measurable_pi_apply _).comp (measurable_cell 41 s))
  have eq (x : Site N → ℝ) : keep (rawW (walk N 41 a) s) (fun y => rawEdge (walk N 41 a) s y 20) x =
      A (x ∘ walk N 41 a) := by
    have key := readAll_physical a s x
    have hr := read_eq_cell N 41 a s x
    calc
      _ = ((readAll a (squareField N s x)).1.1,(readAll a (squareField N s x)).2) :=
        (congrArg (fun z : Obs a × Fin 3 => (z.1.1,z.2)) key).symm
      _ = _ := by
        apply Prod.ext
        · funext b j; exact congrFun hr (C185Screen.idx b j)
        · exact congrFun hr 20
  funext y
  change (grid N μ).real (_ ⁻¹' {y}) = (oneBlock 41 μ).real (A ⁻¹' {y})
  rw [show (keep (rawW (walk N 41 a) s) (fun x => rawEdge (walk N 41 a) s x 20)) =
    A ∘ (fun x => x ∘ walk N 41 a) from funext eq]
  exact (translate_preserves N 41 a μ).measureReal_preimage (hm (measurableSet_singleton
    y)).nullMeasurableSet
end C185Multi
