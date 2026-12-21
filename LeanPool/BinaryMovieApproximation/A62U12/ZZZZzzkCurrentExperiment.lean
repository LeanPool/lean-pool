/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.FCurrent
public import LeanPool.BinaryMovieApproximation.A62U12.ZZAAgeIntegrals

/-! Supports the binary-movie formalization, beginning with `Rival`. -/

@[expose] public section

noncomputable section

namespace A62U12.Ideal
open A62U12.Accuracy MeasureTheory Set
open scoped ENNReal NNReal
/-- Primitive finite competitor. Positive exit clocks; zero off-diagonal pairs
are allowed. No information, cost, or approximation inequality is a field. -/
structure Rival (X : Type*) [Fintype X] where
  /-- Stationary weights of the finite rival states. -/
  π : X→ℝ
  /-- Transition rates between the rival’s hidden states. -/
  rate : X→X→ℝ
  positive : ∀ i,0<π i
  norm : ∑ i,π i=1
  nonneg : ∀ i j,0≤rate i j
  loop : ∀ i,rate i i=0
  live : ∀ i,0<∑ j,rate i j
  reciprocal : ∀ i j,0<rate i j → 0<rate j i
  stationary : ∀ i,∑ j,π i*rate i j=∑ j,π j*rate j i
variable {X : Type*} [Fintype X] (C : Rival X)
/-- Stationary directed edge flux, occupancy times jump rate. -/
def flux (i j : X) := C.π i*C.rate i j
/-- Antisymmetric flux imbalance divided by the sum of forward and reverse fluxes. -/
def currentScore (i j : X) := (flux C i j-flux C j i)/(flux C i j+flux C j i)
/-- Tilt an edge rate by one plus the perturbation parameter times its normalized flux
imbalance. -/
def perturbed (θ : ℝ) (i j : X) := C.rate i j*(1+θ*currentScore C i j)
/-- Total outgoing transition rate at a rival state. -/
def exits (i : X) := ∑ j,C.rate i j
/-- First-order change in total escape rate under the edge-current perturbation. -/
def exitSlope (i : X) := ∑ j,C.rate i j*currentScore C i j
theorem score_bounds (i j : X) : |currentScore C i j|≤1 := by
  have ha := mul_nonneg (C.positive i).le (C.nonneg i j)
  have hb := mul_nonneg (C.positive j).le (C.nonneg j i)
  change |(C.π i*C.rate i j-C.π j*C.rate j i)/(C.π i*C.rate i j+C.π j*C.rate j i)|≤1
  rw [abs_div,abs_of_nonneg (add_nonneg ha hb)]
  by_cases zero : C.π i*C.rate i j+C.π j*C.rate j i=0
  · simp [zero]
  · rw [div_le_one (lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm zero)),abs_le];constructor <;>
    linarith
theorem perturbed_support (θ : ℝ) (ht : |θ| < 1) (i j : X) :
    0≤perturbed C θ i j ∧ (0<perturbed C θ i j ↔ 0<C.rate i j) := by
  have bound : |θ*currentScore C i j|<1 :=
    by rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) (score_bounds C i j)).trans_lt ht
  have hs : 0<1+θ*currentScore C i j := by linarith [(abs_lt.mp bound).1]
  exact ⟨mul_nonneg (C.nonneg ..) hs.le,mul_pos_iff_of_pos_right hs⟩
theorem tilted_current (θ : ℝ) (i j : X) :
    C.π i*perturbed C θ i j-C.π j*perturbed C θ j i=(1+θ)*(flux C i j-flux C j i) := by
  change C.π i*(C.rate i j*(1+θ*currentScore C i j))-C.π j*(C.rate j i*(1+θ*currentScore C j i))=_
  rw [←mul_assoc,←mul_assoc];change flux C i j*(1+θ*currentScore C i j)-flux C j
    i*(1+θ*currentScore C j i)=_
  let a := flux C i j;let b := flux C j i
  change a*(1+θ*((a-b)/(a+b)))-b*(1+θ*((b-a)/(b+a)))=(1+θ)*(a-b)
  by_cases h : a+b=0
  · have ha : 0≤a := mul_nonneg (C.positive _).le (C.nonneg ..)
    have hb : 0≤b := mul_nonneg (C.positive _).le (C.nonneg ..)
    have za : a=0 := by linarith
    have zb : b=0 := by linarith
    simp [za,zb]
  · rw [add_comm b a];field_simp;ring
theorem unchanged_occupation (θ : ℝ) (i : X) :
    ∑ j,C.π i*perturbed C θ i j=∑ j,C.π j*perturbed C θ j i := by
  apply sub_eq_zero.mp;rw [←Finset.sum_sub_distrib]
  simp only [tilted_current, ← Finset.mul_sum, Finset.sum_sub_distrib, flux, C.stationary,
    sub_self, mul_zero]
theorem perturbed_exit (θ : ℝ) (i : X) : ∑ j,perturbed C θ i j=exits C i+θ*exitSlope C i := by
  simp only [perturbed,exits,exitSlope,mul_add,mul_one,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1;apply Finset.sum_congr rfl;intro j _;ring
/-- Stationary sum of flux times the logarithmic forward/reverse flux ratio. -/
def dissipation := ∑ i,∑ j,flux C i j*Real.log (flux C i j/flux C j i)
theorem local_symmetric (i j : X) :
    flux C i j*(currentScore C i j)^2+flux C j i*(currentScore C j i)^2 ≤
    (flux C i j*Real.log (flux C i j/flux C j i)+flux C j i*Real.log (flux C j i/flux C i j))/2 :=
      by
  let a := flux C i j;let b := flux C j i
  by_cases pos : 0<C.rate i j
  · have ha : 0<a := mul_pos (C.positive _) pos
    have hb : 0<b := mul_pos (C.positive _) (C.reciprocal _ _ pos)
    have sum := add_pos ha hb
    change a*((a-b)/(a+b))^2+b*((b-a)/(b+a))^2≤(a*Real.log (a/b)+b*Real.log (b/a))/2
    rw [show b/a=(a/b)⁻¹ by simp,Real.log_inv]
    rw [add_comm b a]
    convert pseudoentropy_le_half ha hb using 1
    · field_simp [sum.ne'];ring
    · ring
  · have za : C.rate i j=0 := (le_of_not_gt pos).antisymm (C.nonneg ..)
    have zb : C.rate j i=0 := (not_lt.mp (fun p => pos (C.reciprocal _ _ p))).antisymm (C.nonneg ..)
    simp [flux,za,zb]
theorem current_information_cost :
    2*(∑ i,∑ j,flux C i j*(currentScore C i j)^2)≤dissipation C := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => Finset.sum_le_sum (s:=Finset.univ) (fun
    j _ => local_symmetric C i j))
  simp only [Finset.sum_add_distrib,←Finset.sum_div] at h
  have swap (F : X→X→ℝ) : (∑ i,∑ j,F j i)=∑ i,∑ j,F i j := Finset.sum_comm
  rw [swap (fun i j => flux C i j*(currentScore C i j)^2),swap (fun i j => flux C i j*Real.log
    (flux C i j/flux C j i))] at h
  unfold dissipation;linarith
end A62U12.Ideal
