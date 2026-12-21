/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
import Mathlib.Algebra.BigOperators.Field
public import LeanPool.BinaryMovieApproximation.A62U12.ZMPalmLaw

/-! True-jump skeleton of a conditioned unit-kill clock. Diagonal uniformizing
ticks disappear; the transformed exponential holding rate is unchanged. -/

@[expose] public section
noncomputable section
namespace A62U12.Stopped
open A62U12.Palm Filter
open scoped Topology
variable {X : Type*} [Fintype X] [DecidableEq X]
/-- Off-diagonal clock transition rates with the diagonal set to zero. -/
def q (C : Clock X) (i j : X) := if j=i then 0 else C.rate*C.K i j
/-- Unit stopping rate plus total off-diagonal transition rate at a state. -/
def hazard (C : Clock X) (i : X) := 1+∑ j, q C i j
/-- Embedded jump probability from `i` to `j` before stopping. -/
def jump (C : Clock X) (i j : X) := q C i j / hazard C i
/-- Exit-source weight at `i` divided by the total holding rate. -/
def marked (D : Branch X) (i : X) := D.b i / hazard D.toClock i
/-- Conditioned off-diagonal jump weight normalized by the holding rate. -/
def nextJump (D : Branch X) (i j : X) :=
  (if j=i then 0 else D.inside i j) / hazard D.toClock i
/-- Conditioned stopping weight at the end of a holding time. -/
def finish (D : Branch X) (i : X) := D.exit i / hazard D.toClock i

theorem q_nonneg (C : Clock X) (i j : X) : 0 ≤ q C i j := by
  unfold q; split <;> first | positivity | exact mul_nonneg C.rateNonneg (C.nonneg i j)
theorem hazard_bounds (C : Clock X) (i : X) :
    1 ≤ hazard C i ∧ hazard C i ≤ 1+C.rate := by
  have h : (∑ j, q C i j) ≤ ∑ j, C.rate*C.K i j :=
    Finset.sum_le_sum fun j _ => by
      unfold q
      split
      · exact mul_nonneg C.rateNonneg (C.nonneg i j)
      · exact le_rfl
  rw [← Finset.mul_sum,C.stochastic,mul_one] at h
  constructor
  · unfold hazard
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun j _ => q_nonneg C i j)]
  · unfold hazard
    linarith
theorem hazard_pos (C : Clock X) (i : X) : 0 < hazard C i :=
  lt_of_lt_of_le zero_lt_one (hazard_bounds C i).1
theorem jump_nonneg (C : Clock X) (i j : X) : 0 ≤ jump C i j :=
  div_nonneg (q_nonneg C _ _) (hazard_pos C i).le
theorem jump_contraction (C : Clock X) (i : X) :
    (∑ j, jump C i j) ≤ C.rate/(1+C.rate) := by
  have hb := hazard_bounds C i
  have hr := C.rateNonneg
  simp only [jump,← Finset.sum_div]
  apply (div_le_div_iff₀ (hazard_pos C i) (by linarith)).mpr
  have hz : (∑ j, q C i j) = hazard C i - 1 := by simp [hazard]
  rw [hz]; nlinarith

theorem jump_tilt (D : Branch X) (i j : X) :
    nextJump D i j = tilt (jump D.toClock) D.h i j := by
  by_cases e : j=i <;> simp [nextJump,jump,q,tilt,Branch.inside,e]; ring

theorem harmonic_embedded (D : Branch X) (i : X) :
    marked D i + act (jump D.toClock) D.h i = D.h i := by
  have hpair (j : X) : q D.toClock i j * (D.h j-D.h i) =
      D.rate * (D.K i j * D.h j - D.K i j * D.h i) := by
    by_cases e : j=i <;> simp [q,e]; ring
  have hsum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _ => hpair j)
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.mul_sum,D.stochastic,
    one_mul] at hsum
  have hh := D.harmonic i
  change (1+D.rate)*D.h i-D.rate*(∑ j, D.K i j*D.h j) = D.b i at hh
  have he : act (jump D.toClock) D.h i =
      (∑ j, q D.toClock i j * D.h j)/hazard D.toClock i := by
    simp only [act,jump,Finset.sum_div]; apply Finset.sum_congr rfl; intro j _; ring
  rw [marked,he,←add_div]; apply (div_eq_iff (hazard_pos _ _).ne').mpr
  unfold hazard; linarith only [hh,hsum] -- product terms normalize before linear elimination

theorem transformed_event_row (D : Branch X) (i : X) :
    (∑ j, nextJump D i j)+ finish D i = 1 := by
  simp only [jump_tilt]
  have h : finish D i = marked D i / D.h i := by unfold finish marked Branch.exit; ring
  rw [h]; apply tilted_exit_balance _ _ _ _ (D.pos i).ne'
  linarith only [harmonic_embedded D i]

omit [DecidableEq X] in
theorem step_add (K : X → X → ℝ) (v w : X → ℝ) (n : ℕ) (i : X) :
    step K n (fun j => v j+w j) i = step K n v i + step K n w i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [step,act,ih,mul_add,Finset.sum_add_distrib]

omit [DecidableEq X] in
private theorem step_shift (K : X → X → ℝ) (v : X → ℝ) (n : ℕ) (i : X) :
    step K n (act K v) i = step K (n+1) v i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => exact Finset.sum_congr rfl (fun j _ => congrArg (fun z => K i j*z) (ih j))

theorem absorption_sum (D : Branch X) (i : X) :
    HasSum (fun n => step (jump D.toClock) n (marked D) i) (D.h i) := by
  let K := jump D.toClock
  let d := D.rate/(1+D.rate)
  let H := ∑ j, D.h j
  have h0 : 0 ≤ H := Finset.sum_nonneg fun j _ => (D.pos j).le
  have hr := D.rateNonneg
  have hd : 0 ≤ d := div_nonneg hr (by linarith)
  have hd1 : d < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hK : ∀ i j, 0 ≤ K i j := jump_nonneg _
  have hb (n : ℕ) : ∀ j, step K n D.h j ≤ H*d^n := by
    induction n with
    | zero => intro j; simpa [step,H] using Finset.single_le_sum (s:=Finset.univ)
                (fun j _ => (D.pos j).le) (Finset.mem_univ j)
    | succ n ih =>
      intro j
      calc
        _ ≤ ∑ k, K j k * (H*d^n) := Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (ih k)
          (hK j k))
        _ ≤ d * (H*d^n) := by
          rw [←Finset.sum_mul];
          exact mul_le_mul_of_nonneg_right (jump_contraction _ _) (mul_nonneg h0 (pow_nonneg hd _))
        _ = _ := by ring
  have rem0 : Tendsto (fun n => step K n D.h i) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => step_nonneg K _ hK (fun j => (D.pos j).le) n i) (fun n => hb n i)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hd hd1).const_mul H
  have hs (n : ℕ) : step K n (marked D) i + step K (n+1) D.h i = step K n D.h i := by
    rw [←step_shift,←step_add]
    exact congrArg (fun v => step K n v i) (funext (harmonic_embedded D))
  have sums (n : ℕ) : (∑ k ∈ Finset.range n, step K k (marked D) i) = D.h i-step K n D.h i := by
    induction n with
    | zero => simp [step]
    | succ n ih => rw [Finset.sum_range_succ,ih]; linarith only [hs n]
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => step_nonneg K _ hK
    (fun j => div_nonneg (D.exitNonneg j) (hazard_pos D.toClock j).le) n i) (D.h i)).mpr
  change Tendsto (fun n => ∑ k ∈ Finset.range n, step K k (marked D) i) atTop (𝓝 (D.h i))
  simp only [sums]
  simpa using rem0.const_sub (D.h i)
end A62U12.Stopped
