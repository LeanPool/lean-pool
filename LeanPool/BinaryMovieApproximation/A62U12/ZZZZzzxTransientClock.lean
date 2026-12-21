/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzwKilledRival

/-! Supports the binary-movie formalization, beginning with `ageFlux`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
variable {B E : Type*} [Fintype B] [DecidableEq B] [Fintype E] (P : Passage B E)
/-- Directed internal flux at age `t` under the surviving state row. -/
def ageFlux (t : ℝ) (i j : B) := ageRow P t i*P.q i j
/-- Current-dependent perturbation of internal rates under the time dilation by `c`. -/
def ageTilt (c t : ℝ) (i j : B) := P.q i j*(1+(c-1)*
  ((ageFlux P (c*t) i j-ageFlux P (c*t) j i)/(ageFlux P (c*t) i j+ageFlux P (c*t) j i)))
theorem age_initial (i : B) : ageRow P 0 i=P.a i := by simp [ageRow,propM,Matrix.one_apply,mul_ite]
theorem age_tilt_support {c t : ℝ} (hc : |c - 1| < 1) (ht : 0 ≤ t) (i j : B) :
    0≤ageTilt P c t i j ∧ (0<ageTilt P c t i j ↔ 0<P.q i j) := by
  have hc0 : 0<c := by linarith [(abs_lt.mp hc).1]
  have f (i j : B) : 0≤ageFlux P (c*t) i j := mul_nonneg (age_nonneg P _
    (mul_nonneg hc0.le ht) i) (P.q0 i j)
  let a := ageFlux P (c*t) i j;let b := ageFlux P (c*t) j i
  have h : |(a-b)/(a+b)|≤1 := by
    rw [abs_div,abs_of_nonneg (add_nonneg (f i j) (f j i))]
    by_cases z : a+b=0
    · change |a-b|/(a+b)≤1;simp [z]
    · rw [div_le_one (lt_of_le_of_ne (add_nonneg (f i j) (f j i)) (Ne.symm z)),abs_le]
      constructor <;> linarith only [show 0≤a from f i j,show 0≤b from f j i]
  have hh : |(c-1)*((a-b)/(a+b))|<1 := by
    rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) h).trans_lt hc
  have p : 0<1+(c-1)*((a-b)/(a+b)) := by linarith [(abs_lt.mp hh).1]
  exact ⟨mul_nonneg (P.q0 ..) p.le,mul_pos_iff_of_pos_right p⟩
theorem local_clock_current {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (i j : B) :
    ageRow P (c*t) i*ageTilt P c t i j-ageRow P (c*t) j*ageTilt P c t j i=
    c*(ageFlux P (c*t) i j-ageFlux P (c*t) j i) := by
  let a := ageFlux P (c*t) i j;let b := ageFlux P (c*t) j i
  simp only [ageTilt,←mul_assoc];change a*(1+(c-1)*((a-b)/(a+b)))-b*(1+(c-1)*((b-a)/(b+a)))=c*(a-b)
  by_cases h : a+b=0
  · have ha : 0≤a := mul_nonneg (age_nonneg P _ (mul_nonneg hc ht) _) (P.q0 ..)
    have hb : 0≤b := mul_nonneg (age_nonneg P _ (mul_nonneg hc ht) _) (P.q0 ..)
    have za : a=0 := by linarith
    have zb : b=0 := by linarith
    simp [za,zb]
  · rw [add_comm b a];exact A62U12.tilted_net h
/-- The physical transient row at ct solves the actual age-dependent
perturbed forward equation, with *all* exits multiplied by c. -/
theorem transient_clock_equation {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (i : B) :
    HasDerivAt (fun s => ageRow P (c*s) i)
      ((∑ j,(ageRow P (c*t) j*ageTilt P c t j i-ageRow P (c*t) i*ageTilt P c t i j))-
       ageRow P (c*t) i*(∑ e,c*P.out i e)) t := by
  have hh := (age_forward P (c*t) i).scomp t ((hasDerivAt_id t).const_mul c)
  convert hh using 1 <;> try rfl
  simp only [local_clock_current P hc ht,←Finset.mul_sum,Finset.sum_sub_distrib,ageFlux,loss]
  simp only [smul_eq_mul,mul_one];ring
/-- Density of an accepted exit at time `t`, weighted by its state and exit label. -/
def successDensity (accept : B → E → ℝ) (t : ℝ) :=
  ∑ i, ∑ e, ageRow P t i * P.out i e * accept i e
theorem success_dilation (accept : B → E → ℝ) (c t : ℝ) :
    (∑ i, ∑ e, ageRow P (c * t) i * (c * P.out i e) * accept i e) =
      c * successDensity P accept (c * t) :=
  by simp [successDensity, Finset.mul_sum, mul_left_comm, mul_assoc]
theorem success_derivative (accept : B → E → ℝ) (t : ℝ) :
    DifferentiableAt ℝ (successDensity P accept) t := by
  apply DifferentiableAt.fun_sum; intro i _
  apply DifferentiableAt.fun_sum; intro e _
  exact ((((age_forward P t i).mul_const _).mul_const _).differentiableAt)
theorem success_clock_score (accept : B → E → ℝ) (t : ℝ) :
    HasDerivAt (fun c => ∑ i, ∑ e, ageRow P (c * t) i * (c * P.out i e) * accept i e)
      (successDensity P accept t + t * deriv (successDensity P accept) t) 1 := by
  simp only [success_dilation]
  have hh :=
    (success_derivative P accept (1 * t)).hasDerivAt.scomp (1 : ℝ)
      ((hasDerivAt_id (1 : ℝ)).mul_const t)
  convert (hasDerivAt_id (1 : ℝ)).mul hh using 1 <;>
    first
    | rfl
    | (simp)
end A62U12.Ideal
