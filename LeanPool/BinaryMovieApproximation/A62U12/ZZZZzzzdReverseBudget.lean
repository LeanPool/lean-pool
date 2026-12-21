/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzaPalmOccupation

/-! Supports the binary-movie formalization, beginning with `affinityQ`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X)
/-- Log ratio of stationary forward edge flux to reverse edge flux. -/
def affinityQ (i j : X) := Real.log (flux C i j/flux C j i)
/-- Per-state sum of outgoing rates times the corresponding edge flux affinities. -/
def rowKL (i : X) := ∑ j,C.rate i j*affinityQ C i j
omit [DecidableEq X] in
theorem row_kl_nonneg (i : X) : 0≤rowKL C i := by
  have hh (j : X) : flux C i j-flux C j i≤flux C i j*affinityQ C i j := by
    by_cases h : 0<C.rate i j
    · exact A62U12.entropy_minorant (mul_pos (C.positive i) h) (mul_pos (C.positive j)
      (C.reciprocal i j h))
    · have ha := (not_lt.mp h).antisymm (C.nonneg i j)
      have hb := (not_lt.mp (fun p => h (C.reciprocal _ _ p))).antisymm (C.nonneg j i)
      simp [flux,ha,hb]
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hh j)
  rw [Finset.sum_sub_distrib,show (∑ j,flux C i j)=∑ j,flux C j i from C.stationary
    i,sub_self] at sum
  have eq : C.π i*rowKL C i=∑ j,flux C i j*affinityQ C i j := by
    simp [rowKL,Finset.mul_sum,flux,mul_assoc]
  exact nonneg_of_mul_nonneg_right (eq ▸ sum) (C.positive i)
variable (b : X → Bool) (g : X → X → ℝ) (hg : ∀ j i, g j i ∈ Icc 0 1)
local notation "P" => palmPass C b g hg
theorem occupation_le_pi (T : ℝ) (ht : 0 ≤ T) (i : Inside b) :
    (∫ t in 0..T,ageRow P t i)≤C.π i := by
  have hn : 0≤residualPalm C b g hg T i := Finset.sum_nonneg fun j _ => mul_nonneg (C.positive
    _).le (killed_kernel_nonneg P ht ..)
  linarith [palm_occupation C b g hg T ht i]
theorem total_reverse_budget (T : ℝ) (ht : 0 ≤ T) :
    (∫ t in 0..T, ∑ i : Inside b, ageRow P t i * rowKL C i) ≤ dissipation C := by
  have cont (i : Inside b) : Continuous (fun t => ageRow P t i) :=
    continuous_iff_continuousAt.mpr fun t => (age_forward P t i).continuousAt
  rw [intervalIntegral.integral_finsetSum (f := fun (i : Inside b) (t : ℝ) =>
      ageRow P t i * rowKL C i)
      (fun i _ => ((cont i).mul continuous_const).intervalIntegrable ..)]
  simp only [intervalIntegral.integral_mul_const]
  have h :=
    Finset.sum_le_sum (s := Finset.univ) fun (i : Inside b) _ =>
      mul_le_mul_of_nonneg_right (occupation_le_pi C b g hg T ht i) (row_kl_nonneg C i)
  apply h.trans
  have hn : 0 ≤ ∑ j, if b j then 0 else C.π j * rowKL C j :=
    Finset.sum_nonneg fun j _ => by
      split <;>
        first
        | exact le_rfl
        | exact mul_nonneg (C.positive _).le (row_kl_nonneg C _)
  have eq : (∑ j, C.π j * rowKL C j) = dissipation C := by
    simp only [dissipation, rowKL, Finset.mul_sum, affinityQ, flux, mul_assoc]
  linarith [palette_sum b (fun j => C.π j * rowKL C j)]
theorem total_live_time (T : ℝ) (ht : 0 ≤ T) : (∫ t in 0..T, ageMass P t) ≤ 1 := by
  have cont (i : Inside b) : Continuous (fun t => ageRow P t i) :=
    continuous_iff_continuousAt.mpr fun t => (age_forward P t i).continuousAt
  unfold ageMass
  rw [intervalIntegral.integral_finsetSum (fun i _ => (cont i).intervalIntegrable ..)]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => occupation_le_pi C b g hg T ht i
  have hn : 0 ≤ ∑ j, if b j then 0 else C.π j :=
    Finset.sum_nonneg fun j _ => by
      split <;>
        first
        | exact le_rfl
        | exact (C.positive _).le
  linarith [palette_sum b C.π, C.norm]
theorem exit_first_moment (T : ℝ) (ht : 0 ≤ T) :
    (∫ t in 0..T,t*successDensity P (fun _ _ => 1) t)≤1 := by
  let z:=successDensity P (fun _ _ => 1)
  have c1 : Continuous (ageMass P) := continuous_iff_continuousAt.mpr fun t => (mass_balance P
    t).continuousAt
  have c2 : Continuous z := continuous_iff_continuousAt.mpr fun t => (success_derivative P _
    t).continuousAt
  have d (t : ℝ) : HasDerivAt (fun s => s*ageMass P s) (ageMass P t-t*z t) t := by
    simpa [z,id_eq,sub_eq_add_neg,Pi.mul_def] using (hasDerivAt_id t).mul (mass_balance P t)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=T) (fun t _ => d t) ((c1.sub
    (continuous_id.mul c2)).intervalIntegrable ..)
  rw [intervalIntegral.integral_sub (g:=fun t : ℝ => t*z t) (c1.intervalIntegrable ..)
    ((continuous_id.mul c2).intervalIntegrable ..)] at eq
  have pos := mul_nonneg ht (Finset.sum_nonneg (s:=Finset.univ) (fun i _ => age_nonneg P T ht i))
  change 0≤T*ageMass P T at pos
  change (∫ t in 0..T,t*z t)≤1
  simp only [zero_mul,sub_zero] at eq; linarith [total_live_time C b g hg T ht]
end A62U12.Ideal
