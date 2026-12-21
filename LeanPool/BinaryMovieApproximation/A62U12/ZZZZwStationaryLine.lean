/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZvProjectiveHidden

/-! The signed-time family is translation invariant as a measure, not just
at a single origin. Its finite-window restrictions are all marginals of
one law on the true hidden microstates of the machine. -/

@[expose] public section
noncomputable section



namespace A62U12.Path
open MeasureTheory Set A62U12.Flow A62U12.Palm A62U12.Physical
open scoped ENNReal
/-- Translate the time argument of a path by the supplied offset. -/
def translatePath {S : Type*} (d : ℝ) (f : ℝ → S) (t : ℝ) := f (t+d)
theorem translate_meas {S : Type*} [MeasurableSpace S] (d : ℝ) : Measurable (translatePath
    (S:=S) d) :=
  Measurable.of_eval (fun t => measurable_pi_apply (t+d))
/-- Shift the time coordinate of an optional prior without changing its state. -/
def translatePrior {S : Type*} (d : ℝ) (p : Option (ℝ × S)) :=
  p.map (fun q => (q.1+d,q.2))
variable {W M L : Type*} [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M] [Fintype L]
  [DecidableEq L] {X : M → L → Type*} [∀ m l, Fintype (X m l)] [∀ m l, DecidableEq (X m l)]
  (A : Machine W M L X)
theorem physical_time_shift (d : ℝ) (p : Option (ℝ × Site A)) (t : ℝ) (y : Site A) :
    physicalStep A (translatePrior d p) (t+d) y=physicalStep A p t y := by
  cases p with
  | none => rfl
  | some q => rcases q with ⟨a,x⟩;simp [translatePrior,physicalStep]
theorem shift_weight (nm : (∑ x, rho A x) = 1) (d : ℝ) (p : Option (ℝ × Site A)) (F : ℝ → Set
    (Site A)) (l : List ℝ) :
    frameWeight (physicalSkeleton A nm) (fun t => F (t-d)) (translatePrior d p) (l.map (·+d)) =
      frameWeight (physicalSkeleton A nm) F p l := by
  induction l generalizing p with
  | nil => rfl
  | cons t l ih =>
    simp only [List.map_cons,frameWeight,add_sub_cancel_right]
    apply Finset.sum_congr rfl;intro y _
    rw [show (physicalSkeleton A nm).step (translatePrior d p)
      (t+d) y=(physicalSkeleton A nm).step p t y from physical_time_shift ..]
    rw [←ih (some (t,y)),show t+d-d=t by ring];rfl
variable [MeasurableSpace (Site A)] [MeasurableSingletonClass (Site A)]
theorem physical_global_stationary (nm : (∑ x, rho A x) = 1) :
    ∃ μ : Measure (ℝ→Site A),IsProbabilityMeasure μ ∧ hiddenLaw (physicalSkeleton A nm) μ ∧
      (∀ d,μ.map (translatePath d)=μ) ∧ ∀ ν,hiddenLaw (physicalSkeleton A nm) ν→ν=μ := by
  classical
  have ns : Nonempty (Site A) := by
    by_contra! he
    have e : IsEmpty (Site A) := not_nonempty_iff.mp (by simpa using he)
    simp at nm
  obtain ⟨μ,mass,law,unique⟩ := global_hidden_measure (physicalSkeleton A nm) ns.some
  refine ⟨μ,mass,law,?_,unique⟩
  intro d;apply unique;intro l hl F
  rw [Measure.map_apply (translate_meas d) (coordEvent_meas ..)]
  have e : translatePath d ⁻¹' coordEvent F l=coordEvent (fun t => F (t-d)) (l.map (·+d)) := by
    ext f;simp [coordEvent,translatePath]
  rw [e,law _ (hl.map (·+d) (fun a b h => by linarith)) _]
  exact shift_weight A nm d none F l
end A62U12.Path
