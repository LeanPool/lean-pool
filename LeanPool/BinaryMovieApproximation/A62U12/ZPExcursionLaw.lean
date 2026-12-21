/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZOTimedWords

/-! Countably additive law of the entire true-jump trajectory until a single
register exit; conditioning tilts the terminal state, not the censored endpoint. -/
@[expose] public section
noncomputable section
namespace A62U12.Stopped
open A62U12.Palm MeasureTheory Set
open scoped ENNReal
variable {X Y : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace Y]
/-- A readout of a finite stopped path from its states and all holding times. -/
abbrev Readout (X Y : Type*) := (n : ℕ) → X → (Fin n → X) → (Fin (n+1) → ℝ) → Y

/-- A timed path, with its initial state fixed, is emitted only when it ends in
a true exit. Exit score b is retained even if the readout hides the endpoint. -/
def lawFrom (C : Clock X) (K : X → X → ℝ) (e b : X → ℝ)
    (O : Readout X Y) (i : X) : Measure Y :=
  Measure.sum (fun n : ℕ => ∑ v : Fin n → X,
    ENNReal.ofReal (weight K e n i v * b (endpoint n i v)) •
      (clockTimes C i v).map (O n i v))

/-- Embedded probability that the unit-rate stop occurs next. -/
def unitExit (C : Clock X) (i : X) := 1/hazard C i
/-- Readout law of the original stopped clock weighted by the branch’s terminal mark. -/
def weighted (D : Branch X) (O : Readout X Y) (i : X) : Measure Y :=
  lawFrom D.toClock (jump D.toClock) (unitExit D.toClock) D.b O i
/-- Readout law obtained directly from the conditioned branch transitions and stopping rule. -/
def conditioned (D : Branch X) (O : Readout X Y) (i : X) : Measure Y :=
  lawFrom D.toClock (nextJump D) (finish D) (fun _ => 1) O i

theorem transformed_absorption (D : Branch X) (i : X) :
    HasSum (fun n => step (nextJump D) n (finish D) i) 1 := by
  have ident (n : ℕ) : step (nextJump D) n (finish D) i =
      step (jump D.toClock) n (marked D) i / D.h i := by
    rw [show nextJump D = tilt (jump D.toClock) D.h from funext (fun j => funext (jump_tilt D j))]
    have h : finish D = fun j => marked D j / D.h j := by
      funext j
      unfold finish marked Branch.exit
      ring
    rw [h,tilt_step _ _ _ (fun j => (D.pos j).ne')]
  simp only [ident]
  simpa [(D.pos i).ne'] using (absorption_sum D i).div_const (D.h i)

theorem conditioned_probability (D : Branch X) (O : Readout X Y)
    (hO : ∀ n i v, Measurable (O n i v)) (i : X) : IsProbabilityMeasure (conditioned D O i) := by
  have hK (j k : X) : 0 ≤ nextJump D j k := by
    rw [jump_tilt]; exact div_nonneg (mul_nonneg (jump_nonneg _ _ _) (D.pos k).le) (D.pos j).le
  have he (j : X) : 0 ≤ finish D j :=
    div_nonneg (div_nonneg (D.exitNonneg j) (D.pos j).le) (hazard_pos _ _).le
  have hmass (n : ℕ) (v : Fin n → X) : (clockTimes D.toClock i v).map (O n i v) univ = 1 := by
    let : IsProbabilityMeasure (clockTimes D.toClock i v) := clockTimes_probability _ _ _
    rw [Measure.map_apply (hO ..) MeasurableSet.univ,preimage_univ,measure_univ]
  constructor
  simp only [conditioned,lawFrom,Measure.sum_apply _ MeasurableSet.univ,sum_apply,
    smul_apply,smul_eq_mul,hmass,mul_one]
  have hs (n : ℕ) : (∑ v, ENNReal.ofReal (weight (nextJump D) (finish D) n i v)) =
      ENNReal.ofReal (step (nextJump D) n (finish D) i) := by
    rw [←word_sum,ENNReal.ofReal_sum_of_nonneg (fun v _ => weight_nonneg _ _ hK he _ _ v)]
  rw [show (1:ℝ≥0∞) = ENNReal.ofReal 1 by simp]
  simp only [hs]
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun n => step_nonneg _ _ hK he n i)
    (transformed_absorption D i).summable,(transformed_absorption D i).tsum_eq]

theorem from_change_of_law (D : Branch X) (O : Readout X Y) (i : X) :
    ENNReal.ofReal (D.h i) • conditioned D O i = weighted D O i := by
  have hterm (j : X) : marked D j = unitExit D.toClock j * D.b j := by unfold marked unitExit; ring
  have h (n : ℕ) (v : Fin n → X) :
      D.h i * weight (nextJump D) (finish D) n i v =
        weight (jump D.toClock) (unitExit D.toClock) n i v * D.b (endpoint n i v) := by
    rw [word_doob,funext hterm,terminal_weight]
  ext E hE
  simp only [weighted,conditioned,lawFrom,Measure.sum_apply _ hE,smul_apply,
    smul_eq_mul, sum_apply,←ENNReal.tsum_mul_left,Finset.mul_sum,mul_one]
  apply tsum_congr; intro n; apply Finset.sum_congr rfl; intro v _
  rw [←mul_assoc,←ENNReal.ofReal_mul (D.pos i).le,h]

/-- Total tilted entrance mass of the branch. -/
def mass (D : Branch X) := ∑ i, D.start i
/-- Tilted entrance law divided by its total mass. -/
def entrance (D : Branch X) (i : X) := D.start i / mass D
/-- Sum of state-indexed measures with the given real initial weights converted to extended
nonnegative reals. -/
def mixture (a : X → ℝ) (P : X → Measure Y) : Measure Y := ∑ i, ENNReal.ofReal (a i) • P i

omit [DecidableEq X] in
theorem mass_pos (D : Branch X) : 0 < mass D := by
  obtain ⟨i,hi⟩ : ∃ i, 0 < D.a i := by
    by_contra! h
    have z : ∀ i, D.a i = 0 := fun i => (h i).antisymm (D.startNonneg i)
    have e := D.unitStart; simp [z] at e
  exact Finset.sum_pos' (fun j _ => mul_nonneg (D.startNonneg j) (D.pos j).le)
    ⟨i,Finset.mem_univ _,mul_pos hi (D.pos i)⟩

theorem excursion_certificate (D : Branch X) (O : Readout X Y)
    (hO : ∀ n i v, Measurable (O n i v)) :
    IsProbabilityMeasure (mixture (entrance D) (conditioned D O)) ∧
      ENNReal.ofReal (mass D) • mixture (entrance D) (conditioned D O) =
        mixture D.a (weighted D O) := by
  have w := mass_pos D
  have en (i : X) : 0 ≤ entrance D i := div_nonneg (mul_nonneg (D.startNonneg i) (D.pos i).le) w.le
  have en1 : (∑ i, entrance D i) = 1 := by
    simp only [entrance, ← Finset.sum_div]
    exact div_self w.ne'
  constructor
  · constructor
    have hP (i : X) : conditioned D O i univ = 1 := (conditioned_probability D O hO i).measure_univ
    simp only [mixture,sum_apply,smul_apply,smul_eq_mul,hP,mul_one]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => en i),en1,ENNReal.ofReal_one]
  · simp only [mixture,Finset.smul_sum,←from_change_of_law D O,smul_smul]
    apply Finset.sum_congr rfl; intro i _
    rw [←ENNReal.ofReal_mul w.le,←ENNReal.ofReal_mul (D.startNonneg i)]
    congr 2; unfold entrance Branch.start; field_simp [w.ne']
end A62U12.Stopped
