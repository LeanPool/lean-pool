/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzgBoundaryPrice
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzeMarkedExit

/-! Supports the binary-movie formalization, beginning with `age_pseudo_bound`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (b : X → Bool)
variable (g : X → X → ℝ) (hg : ∀ j i, g j i ∈ Icc 0 1)
local notation "P" => palmPass C b g hg
theorem age_pseudo_bound (t : ℝ) (hp : ∀ i, 0 < ageRow P t i) :
    2*(∑ i,∑ j,ageFlux P t i j*(ageCurrent P t i j)^2)≤transientEP C b g hg t := by
  let x:=ageFlux P t;let u:=ageCurrent P t
  have pair (i j : Inside b) :
      2*(x i j*(u i j)^2+x j i*(u j i)^2)≤x i j*Real.log (x i j/x j i)+x j i*Real.log (x j i/x i
        j) := by
    by_cases h : 0<C.rate i j
    · let a:=x i j;let d:=x j i
      have ha : 0<a:=mul_pos (hp i) h
      have hd : 0<d:=mul_pos (hp j) (C.reciprocal _ _ h)
      have h1 : a*((a-d)/(a+d))^2+d*((d-a)/(d+a))^2=(a-d)^2/(a+d) := by
        rw [add_comm d a];field_simp [(add_pos ha hd).ne'];ring
      change 2*(a*((a-d)/(a+d))^2+d*((d-a)/(d+a))^2)≤_
      rw [h1,show x j i/x i j=(x i j/x j i)⁻¹ by simp,Real.log_inv]
      change 2*((a-d)^2/(a+d))≤a*Real.log (a/d)+d*(-Real.log (a/d))
      linarith [A62U12.pseudoentropy_le_half ha hd]
    · have za:=(not_lt.mp h).antisymm (C.nonneg ..)
      have zb:=(not_lt.mp fun p => h (C.reciprocal _ _ p)).antisymm (C.nonneg ..)
      have z1 : x i j=0:=by change ageRow P t i*C.rate i j=0;simp [za]
      have z2 : x j i=0:=by change ageRow P t j*C.rate j i=0;simp [zb]
      simp [z1,z2]
  have tot:=Finset.sum_le_sum (s:=Finset.univ) fun (i:Inside
    b) _ => Finset.sum_le_sum (s:=Finset.univ) fun (j:Inside b) _ => pair i j
  simp only [←Finset.mul_sum,Finset.sum_add_distrib] at tot
  rw [Finset.sum_comm (f:=fun i j => x j i*(u j i)^2),Finset.sum_comm (f:=fun i j => x j i*Real.log
    (x j i/x i j))] at tot
  change 2*(∑ i,∑ j,x i j*(u i j)^2)≤∑ i,∑ j,x i j*Real.log (x i j/x j i)
  linarith
/-- Combined budget equal to twice live information plus the relative-entropy potential. -/
def cash (t : ℝ) := 2*liveInfo P t+potential C b g hg t
/-- Rate expression for the combined live-information and relative-entropy budget. -/
def cashRate (t : ℝ) := 2*infoRate P t+potRate C b g hg t
/-- Instantaneous allowance combining weighted row dissipation, survival and exit-density terms. -/
def allowance (Λ t : ℝ) := (∑ i : Inside b,ageRow P t i*rowKL C i)+Real.exp (-t)+
    t*successDensity P (fun _ _=>1) t+(Real.log Λ+2)*successDensity P (fun _ _=>1) t
theorem cash_deriv (t : ℝ) (hp : ∀ i, 0 < ageRow P t i) :
    HasDerivAt (cash C b g hg) (cashRate C b g hg t) t :=
  ((live_info_deriv P t hp).const_mul 2).add (potential_deriv C b g hg t hp)
theorem marked_entropy_rate (Λ : ℝ) (hΛ : 0 < Λ) (peak : ∀ i, exits C i ≤ Λ)
    (a : Inside b → X → ℝ) (ha : ∀ i e, a i e ∈ Icc 0 1) (t : ℝ) (ht : 0 ≤ t)
    (hp : ∀ i, 0 < ageRow P t i) :
    cashRate C b g hg t + 2 * A62U12.scoreEnergy (successDensity P a) (selectedSlope P a) t ≤
      allowance C b g hg Λ t := by
  have d := gated_info_balance P a ha t ht hp
  rw [expense_decomposition P t ht] at d
  have e := transient_entropy_balance C b g hg t hp
  have n := negative_leaks C b g hg t Λ hΛ peak hp
  have en := age_pseudo_bound C b g hg t hp
  change _ ≤ (∑ i : Inside b, ageRow P t i * rowKL C i) + Real.exp (-t) + _ + _
  unfold cashRate
  simp only [successDensity, mul_one] at n ⊢
  linarith only [d, e, n, en]
end A62U12.Ideal
