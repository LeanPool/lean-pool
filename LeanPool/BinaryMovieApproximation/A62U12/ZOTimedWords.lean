/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZNEmbedded
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! Timed path strata for exactly n genuine changes and a final kill.
A word retains its endpoint and every holding time, including the final wait. -/

@[expose] public section
noncomputable section
namespace A62U12.Stopped
open A62U12.Palm MeasureTheory Set
open scoped ENNReal
variable {X : Type*}

/-- Product of the transition weights along a finite path and its terminal exit weight. -/
def weight (K : X → X → ℝ) (e : X → ℝ) :
    (n : ℕ) → X → (Fin n → X) → ℝ
  | 0, i, _ => e i
  | n+1, i, v => K i (v 0) * weight K e n (v 0) (Fin.tail v)

/-- Final state of a fixed-length path, returning the input state for a path of length zero. -/
def endpoint : (n : ℕ) → X → (Fin n → X) → X
  | 0, i, _ => i
  | n+1, _, v => endpoint n (v 0) (Fin.tail v)

theorem terminal_weight (K : X → X → ℝ) (e b : X → ℝ) (n : ℕ) (i : X) (v : Fin n → X) :
    weight K (fun j => e j*b j) n i v =
      weight K e n i v * b (endpoint n i v) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [weight,endpoint,ih,mul_assoc]

theorem weight_nonneg (K : X → X → ℝ) (e : X → ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (he : ∀ i, 0 ≤ e i) (n : ℕ) (i : X) (v : Fin n → X) : 0 ≤ weight K e n i v := by
  induction n generalizing i with
  | zero => exact he i
  | succ n ih => exact mul_nonneg (hK i (v 0)) (ih _ _)

theorem word_sum [Fintype X] (K : X → X → ℝ) (e : X → ℝ) (n : ℕ) (i : X) :
    (∑ v : Fin n → X, weight K e n i v) = step K n e i := by
  classical
  induction n generalizing i with
  | zero => simp [weight,step]
  | succ n ih =>
    rw [←(Fin.consEquiv (fun _ : Fin (n+1) => X)).sum_comp,
      Fintype.sum_prod_type]
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,weight,Fin.cons_zero,Fin.tail_cons,
      ←Finset.mul_sum,ih,step,act]

variable [Fintype X] [DecidableEq X]
theorem word_doob (D : Branch X) (n : ℕ) (i : X) (v : Fin n → X) :
    D.h i * weight (nextJump D) (finish D) n i v =
      weight (jump D.toClock) (marked D) n i v := by
  induction n generalizing i with
  | zero =>
    simp only [weight,finish,marked,Branch.exit]; field_simp [(D.pos i).ne']
  | succ n ih =>
    simp only [weight,jump_tilt,tilt]
    rw [←ih (v 0)]
    field_simp [(D.pos i).ne']

/-- Actual Exp(a) clock on positive real durations, constructed from Lebesgue density. -/
def waitLaw (a : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0:ℝ))).withDensity (fun t => ENNReal.ofReal (a*Real.exp (-a*t)))

theorem wait_tail {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    waitLaw a (Ioi s) = ENNReal.ofReal (Real.exp (-a*s)) := by
  rw [waitLaw, withDensity_apply _ measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hs)]
  rw [←ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) s).const_mul a)
    (ae_of_all _ (fun t => mul_nonneg ha.le (Real.exp_pos _).le))]
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr ha)]
  field_simp [ha.ne']

theorem wait_probability {a : ℝ} (ha : 0 < a) : IsProbabilityMeasure (waitLaw a) := by
  constructor
  have hz : waitLaw a univ = waitLaw a (Ioi 0) := by
    simp [waitLaw,withDensity_apply,Measure.restrict_restrict,measurableSet_Ioi]
  rw [hz,wait_tail ha le_rfl]; simp

/-- Product law of the successive holding times along a fixed state sequence. -/
def clockTimes (C : Clock X) {n : ℕ} (i : X) (v : Fin n → X) : Measure (Fin (n+1) → ℝ) :=
  Measure.pi (fun k => waitLaw (hazard C (Fin.cons (α := fun _ => X) i v k)))

theorem clockTimes_probability (C : Clock X) {n : ℕ} (i : X) (v : Fin n → X) :
    IsProbabilityMeasure (clockTimes C i v) := by
  let (k : Fin (n + 1)) :
    IsProbabilityMeasure (waitLaw (hazard C (Fin.cons (α := fun _ => X) i v k))) :=
    wait_probability (hazard_pos _ _)
  unfold clockTimes; infer_instance
end A62U12.Stopped
