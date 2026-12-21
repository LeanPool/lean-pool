/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzyPassageExpense

/-! Supports the binary-movie formalization, beginning with `color_loss`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
variable {X : Type*} [Fintype X] [DecidableEq X]
omit [DecidableEq X] in
theorem color_loss (C : Rival X) (b : X → Bool) (a : {i // b i=true } → ℝ) (ha : ∀ i,
    0 ≤ a i) (i : {x // b x=true}) :
    loss (colorPassage C b a ha) i=exits C i := by
  change (∑ j : {j // b j=true},C.rate i j)+(∑ j : X,if b j then 0 else C.rate i j)=∑ j,C.rate i j
  rw [←Finset.sum_subtype (Finset.univ.filter (fun j => b j=true))
    (by simp) (C.rate i),Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro x _;cases h : b x <;> simp
variable {B E : Type*} [Fintype B] [DecidableEq B] [Fintype E] (P : Passage B E)
/-- Total surviving mass at age `t`, summed over the internal states. -/
def ageMass (t : ℝ) := ∑ i,ageRow P t i
theorem mass_balance (t : ℝ) :
    HasDerivAt (ageMass P) (-successDensity P (fun _ _ => 1) t) t := by
  have d := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => age_forward P t i)
  convert d using 1 <;> try rfl
  simp only [successDensity, loss, mul_one, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => ageRow P t j * P.q j i)]; ring
theorem success_le_exit (accept : B → E → ℝ) (h : ∀ i e,
    accept i e ∈ Icc 0 1) (t : ℝ) (ht : 0 ≤ t) :
    0≤successDensity P accept t ∧ successDensity P accept t≤successDensity P (fun _ _ => 1) t := by
  have nn (i : B) (e : E) := mul_nonneg (age_nonneg P t ht i) (P.out0 i e)
  exact ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun e _ => mul_nonneg (nn ..) (h i e).1,
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h i
      e).2 (nn ..)⟩
theorem finite_gate_budget (accept : B → E → ℝ) (h : ∀ i e, accept i e ∈ Icc 0 1) (T : ℝ)
    (ht : 0 ≤ T) : (∫ t in 0..T, successDensity P accept t) ≤ ∑ i, P.a i := by
  have cont (a : B → E → ℝ) : Continuous (successDensity P a) :=
    continuous_iff_continuousAt.mpr fun t => (success_derivative P a t).continuousAt
  have le :=
    intervalIntegral.integral_mono_on (μ := volume) ht ((cont accept).intervalIntegrable 0 T)
      ((cont _).intervalIntegrable 0 T) (fun t htt => (success_le_exit P accept h t htt.1).2)
  have eq :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
      (fun t _ => (mass_balance P t).neg) ((cont _).neg.neg.intervalIntegrable 0 T)
  simp only [neg_neg, Pi.neg_apply] at eq
  have pos : 0 ≤ ageMass P T := Finset.sum_nonneg fun i _ => age_nonneg P _ ht i
  have init : ageMass P 0 = ∑ i, P.a i := by simp [ageMass, age_initial]
  linarith
theorem gate_integrable (accept : B → E → ℝ) (h : ∀ i e, accept i e ∈ Icc 0 1) :
    IntegrableOn (successDensity P accept) (Ioi 0) := by
  have cont : Continuous (successDensity P accept) :=
    continuous_iff_continuousAt.mpr fun t => (success_derivative P accept t).continuousAt
  apply
    integrableOn_Ioi_of_intervalIntegral_norm_bounded (∑ i, P.a i) 0 (b := fun t : ℝ => t)
      (fun t => (cont.intervalIntegrable 0 t).1) tendsto_id
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  apply le_trans _ (finite_gate_budget P accept h t ht)
  apply le_of_eq; apply intervalIntegral.integral_congr; intro s hs
  rw [uIcc_of_le ht] at hs
  exact Real.norm_of_nonneg (success_le_exit P accept h s hs.1).1
theorem success_mass_preserved (accept : B → E → ℝ) (c : ℝ) (hc : 0 < c) :
    (∫ t in Ioi 0, ∑ i, ∑ e, ageRow P (c * t) i * (c * P.out i e) * accept i e) =
      ∫ t in Ioi 0, successDensity P accept t := by
  simp only [success_dilation, integral_const_mul]
  simpa using integral_comp_mul_left_Ioi' (successDensity P accept) 0 hc
end A62U12.Ideal
