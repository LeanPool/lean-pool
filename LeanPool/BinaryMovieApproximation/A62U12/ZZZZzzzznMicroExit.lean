/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzjSplitOrigin
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzuPositiveHorizon
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! Supports the binary-movie formalization, beginning with `frozen`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
open scoped ENNReal
variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (d : X → Bool)
/-- No-jump diagonal operator within the indicated color region. -/
def frozen : Mat (Inside d) := diagonal (fun i => -exits C i)
/-- Jump operator admitting only jumps to the specified internal state. -/
def jumpTo (j : Inside d) : Mat (Inside d) := fun x y => if y=j then C.rate x j else 0
theorem frozen_form (t : ℝ) : propM (frozen C d) t=diagonal (fun i : Inside d => Real.exp
    (-exits C i*t)) := by
  rw [propM, frozen, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ, Pi.smul_apply]
  congr 1
  exact mul_comm _ _
theorem split_killed : frozen C d+(∑ j,jumpTo C d j)=killedQ (priorPass C d) := by
  ext x y
  simp only [Matrix.add_apply,Matrix.sum_apply,jumpTo,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  change diagonal (fun i : Inside d => -exits C i) x y+C.rate x y=C.rate x y-(if x=y then loss
    (priorPass C d) x else 0)
  by_cases h : x=y
  · subst y;rw [diagonal_apply_eq,ite_eq_left rfl,priorPass,color_loss];ring
  · simp [h]
/-- Density of a microscopic route with every interim state in the original
color, followed by an actual color exit at t and its continuation gate. The
final gap r is a censored wait, *not* an assumed additional internal jump. -/
def silentRoute (w : X → ℝ) (r : ℝ) (x : Inside d) : List (ℝ×Inside d)→ℝ
  | [] => Real.exp (-exits C x*r)*outPay C d w x
  | (s,j)::ls => Real.exp (-exits C x*s)*C.rate x j*silentRoute w r j ls
/-- Continuous linear functional applying a matrix to a weight and evaluating at one state. -/
def atState (x : Inside d) (w : Inside d → ℝ) : Mat
    (Inside d)→L[ℝ]ℝ := LinearMap.toContinuousLinearMap
  {toFun:=fun M => testM M w x
   map_add':=by intro a b;simp [testM,add_mul,Finset.sum_add_distrib]
   map_smul':=by intro a M;simp [testM,Finset.mul_sum,mul_assoc]}
theorem silent_route (w : X → ℝ) (r : ℝ) (x : Inside d) (ls : List (ℝ × Inside d)) :
    atState d x (outPay C d w) (stratumM (frozen C d)
      (jumpTo C d) r ls)=silentRoute C d w r x ls := by
  have hold (t : ℝ) (y : Inside d) (v : Inside d→ℝ) :
      testM (propM (frozen C d) t) v y=Real.exp (-exits C y*t)*v y := by
    simp [frozen_form,testM,diagonal_apply,ite_mul]
  have jump (i j : Inside d) (v : Inside d→ℝ) : testM (jumpTo C d
    j) v i=C.rate i j*v j := by simp [testM,jumpTo,ite_mul]
  change testM _ _ _=_
  induction ls generalizing x with
  | nil => rw [stratumM,hold,silentRoute]
  | cons a ls ih =>
    rcases a with ⟨s,j⟩
    simp only [stratumM,test_mul,hold,jump,ih,silentRoute,mul_assoc]
omit [DecidableEq X] in
theorem silentRoute_nonneg {w : X → ℝ} (hw : ∀ x,
    0 ≤ w x) (r : ℝ) (x : Inside d) (ls : List (ℝ × Inside d)) :
    0≤silentRoute C d w r x ls := by
  induction ls generalizing x with
  | nil => exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ => mul_nonneg
    (by split <;> first | exact le_rfl | exact C.nonneg ..) (hw i))
  | cons a ls ih => exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (C.nonneg ..)) (ih _)
/-- The native first-exit density equals the exhaustive inter-jump race
sum, with no irreducibility, proper-exit or lower-survival condition. -/
theorem exitD_microscopic {w : X → ℝ} (hw : ∀ e, 0 ≤ w e) (x : Inside d) {t : ℝ} (ht : 0 ≤ t) :
    (⨆ n,positiveSimplex n t (fun ls r => ENNReal.ofReal
      (silentRoute C d w r x ls)))=ENNReal.ofReal (exitD C d w t x) := by
  have pos (ls : List (ℝ×Inside d)) (r : ℝ) := silentRoute_nonneg C d hw r x ls
  simp_rw [←silent_route] at pos ⊢
  rw [exhausted_positive_test _ _ t ht _ pos,split_killed,exitD_pay];rfl
omit [DecidableEq X] in
theorem silent_native_record (w : X → ℝ) (r : ℝ) (x : Inside d) (ls : List (ℝ × Inside d)) :
    silentRoute C d w r x ls =
      horizonD C 0 r x (ls.map (fun q => (q.1, (q.2 : X)))) *
        outPay C d w ((ls.map Prod.snd).getLastD x) := by
  induction ls generalizing x with
  | nil => simp [silentRoute, horizonD]
  | cons a ls ih =>
    rcases a with ⟨s, j⟩
    simp only [List.map_cons, List.getLastD_cons, silentRoute, horizonD, perturbed, zero_mul,
      mul_one, add_zero, ih, mul_assoc]
end A62U12.Ideal
