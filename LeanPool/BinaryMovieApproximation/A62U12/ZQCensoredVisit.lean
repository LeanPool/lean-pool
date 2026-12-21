/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZPExcursionLaw

/-! Full stopped-path records and the killed phase movie at a physical censor.
The terminal weight stays at the eventual exit even for an uncompleted visit. -/

@[expose] public section
noncomputable section
namespace A62U12.Stopped
open A62U12.Palm MeasureTheory Set
open scoped ENNReal
variable {X Y : Type*}
/-- A complete stopped record: jump count, starting state, visited states and holding times. -/
abbrev Tape (X : Type*) := Σ n : ℕ, X × (Fin n → X) × (Fin (n+1) → ℝ)
/-- Readout retaining the whole stopped path without clipping it. -/
def record : Readout X (Tape X) := fun n i v s => ⟨n,i,v,s⟩

theorem record_meas [MeasurableSpace X] (n : ℕ) (i : X) (v : Fin n → X) :
    Measurable (record n i v) := by
  have ins : Measurable (@Sigma.mk ℕ (fun n => X × (Fin n → X) × (Fin (n+1) → ℝ)) n) :=
    measurable_iff_le_map.mpr (iInf_le _ n)
  exact ins.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- On positive holding times a half-open visit contains its left end;
at its true exit and afterwards the movie returns the cemetery label. -/
def readAt (live : X → Y) (dead : Y) :
    (n : ℕ) → X → (Fin n → X) → ℝ → (Fin (n+1) → ℝ) → Y
  | 0, i, _, t, s => if t < s 0 then live i else dead
  | n+1, i, v, t, s => if t < s 0 then live i else
      readAt live dead n (v 0) (Fin.tail v) (t-s 0) (Fin.tail s)

theorem readAt_meas [MeasurableSpace Y] (live : X → Y) (dead : Y) (n : ℕ)
    (i : X) (v : Fin n → X) :
    Measurable (fun z : ℝ × (Fin (n+1) → ℝ) => readAt live dead n i v z.1 z.2) := by
  have cmp (k : ℕ) : MeasurableSet {z : ℝ × (Fin (k+1) → ℝ) | z.1 < z.2 0} :=
    measurableSet_lt measurable_fst ((measurable_pi_apply (0 : Fin (k+1))).comp measurable_snd)
  induction n generalizing i with
  | zero =>
    exact Measurable.ite (cmp 0) measurable_const measurable_const
  | succ n ih =>
    apply Measurable.ite (cmp (n+1)) measurable_const
    have ht : Measurable (fun x : ℝ × (Fin (n+2) → ℝ) => Fin.tail x.2) :=
      Measurable.of_eval fun k => (measurable_pi_apply k.succ).comp measurable_snd
    have hzero : Measurable (fun x : ℝ × (Fin (n+2) → ℝ) => x.2 0) :=
      (measurable_pi_apply _).comp measurable_snd
    have hsub : Measurable (fun x : ℝ × (Fin (n+2) → ℝ) => x.1-x.2 0) := measurable_fst.sub hzero
    have hp := hsub.prodMk ht
    exact (ih (v 0) (Fin.tail v)).comp hp

/-- Read a path on a fixed finite window, using `dead` after stopping. -/
def clip (W : ℝ) (live : X → Y) (dead : Y) : Readout X (Icc 0 W → Y) :=
  fun n i v s t => readAt live dead n i v t.val s

theorem clip_meas [MeasurableSpace Y] (W : ℝ) (live : X → Y) (dead : Y)
    (n : ℕ) (i : X) (v : Fin n → X) : Measurable (clip W live dead n i v) :=
  Measurable.of_eval (fun _ => (readAt_meas live dead n i v).comp
    (measurable_const.prodMk measurable_id))

variable [Fintype X] [DecidableEq X]

theorem complete_visit_law [MeasurableSpace X] (D : Branch X) :
    IsProbabilityMeasure (mixture (entrance D) (conditioned D record)) ∧
      ENNReal.ofReal (mass D) • mixture (entrance D) (conditioned D record) =
        mixture D.a (weighted D record) :=
  excursion_certificate D record record_meas

theorem censored_visit_law [MeasurableSpace Y] (D : Branch X) (W : ℝ) (live : X → Y) (dead : Y) :
    IsProbabilityMeasure (mixture (entrance D) (conditioned D (clip W live dead))) ∧
      ENNReal.ofReal (mass D) • mixture (entrance D) (conditioned D (clip W live dead)) =
        mixture D.a (weighted D (clip W live dead)) :=
  excursion_certificate D (clip W live dead) (clip_meas W live dead)

/-- The unweighted reference on the RHS really is a probability law when the
terminal score is one: no assumed normalization of an abstract path space. -/
def unitBranch (C : Clock X) : Branch X where
  toClock := C
  h := fun _ => 1
  b := fun _ => 1
  pos := fun _ => zero_lt_one
  exitNonneg := fun _ => zero_le_one
  harmonic := fun i => by simp [Clock.res,act,C.stochastic]

theorem original_probability [MeasurableSpace Y] (C : Clock X) (O : Readout X Y)
    (hO : ∀ n i v, Measurable (O n i v)) (i : X) :
    IsProbabilityMeasure (lawFrom C (jump C) (unitExit C) (fun _ => 1) O i) := by
  have h := from_change_of_law (unitBranch C) O i
  change ENNReal.ofReal 1 • conditioned (unitBranch C) O i =
    lawFrom C (jump C) (unitExit C) (fun _ => 1) O i at h
  rw [ENNReal.ofReal_one,one_smul] at h
  rw [←h]; exact conditioned_probability _ _ hO _
end A62U12.Stopped
