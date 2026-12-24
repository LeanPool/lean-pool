/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZIResolvent

/-! Finite Doob-conditioned prefix clocks: the killed generator tested against any
observable, including the entrance/exit sources for a complete excursion. -/

@[expose] public section
noncomputable section
namespace A62U12.Palm
variable {X : Type*} [Fintype X]
/-- Finite clock with a stochastic transition kernel, initial law and nonnegative jump rate. -/
structure Clock (X : Type*) [Fintype X] where
  /-- One-step transition probabilities of the clock. -/
  K : X → X → ℝ
  /-- Probability weights of the initial clock state. -/
  a : X → ℝ
  /-- Nonnegative rate used to scale the clock transitions. -/
  rate : ℝ
  stochastic : ∀ i, ∑ j, K i j = 1
  nonneg : ∀ i j, 0 ≤ K i j
  unitStart : ∑ i, a i = 1
  startNonneg : ∀ i, 0 ≤ a i
  rateNonneg : 0 ≤ rate

/-- Green occupation weights for this clock’s kernel, entrance law and rate. -/
def Clock.g (C : Clock X) := green C.K C.a C.rate
/-- Killed-clock operator on observables, given by `(1+r)I - rK`. -/
def Clock.res (C : Clock X) (v : X → ℝ) (i : X) :=
  (1+C.rate)*v i - C.rate*act C.K v i

theorem Clock.green_pair (C : Clock X) (v : X → ℝ) :
    (∑ i, C.g i * C.res v i) = ∑ i, C.a i * v i := by
  have hpair : (∑ i, C.g i * act C.K v i) = ∑ j, push C.K C.g j * v j := by
    simp only [act, push, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro i _; ring
  have hb (i : X) :=
    green_balance C.K C.a C.stochastic C.nonneg C.unitStart C.startNonneg C.rateNonneg i
  change ∀ i, (1 + C.rate) * C.g i = C.a i + C.rate * push C.K C.g i at hb
  calc
    _ = (∑ i, (1 + C.rate) * C.g i * v i) - C.rate * ∑ i, C.g i * act C.K v i := by
      simp only [Clock.res, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    _ = ∑ i, C.a i * v i := by
      simp only [hpair, hb, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; ring

/-- A clock equipped with a positive conditioning potential and a nonnegative exit source. -/
structure Branch (X : Type*) [Fintype X] extends Clock X where
  /-- Positive potential that solves the killed-clock equation for the exit source. -/
  h : X → ℝ
  /-- Nonnegative exit source against which the clock is conditioned. -/
  b : X → ℝ
  pos : ∀ i, 0 < h i
  exitNonneg : ∀ i, 0 ≤ b i
  harmonic : ∀ i, toClock.res h i = b i

/-- Entrance weights tilted by the branch potential, before normalization. -/
def Branch.start (D : Branch X) (i : X) := D.a i * D.h i
/-- Occupation weights tilted by the branch potential. -/
def Branch.occ (D : Branch X) (i : X) := D.toClock.g i * D.h i
/-- Exit rate after conditioning, equal to the source divided by the potential. -/
def Branch.exit (D : Branch X) (i : X) := D.b i / D.h i
/-- Transition rate inside the conditioned branch. -/
def Branch.inside (D : Branch X) (i j : X) := D.rate * tilt D.K D.h i j
/-- Internal generator on observables, summing increments against the conditioned transition
rates. -/
def Branch.motion (D : Branch X) (v : X → ℝ) (i : X) :=
  ∑ j, D.inside i j * (v j - v i)

theorem Branch.exit_mass (D : Branch X) :
    (∑ i, D.occ i * D.exit i) = ∑ i, D.start i := by
  calc
    _ = ∑ i, D.toClock.g i * D.toClock.res D.h i := by
      apply Finset.sum_congr rfl; intro i _
      simp only [Branch.occ,Branch.exit,D.harmonic]; field_simp [(D.pos i).ne']
    _ = _ := D.toClock.green_pair D.h

theorem Branch.weak_balance (D : Branch X) (v : X → ℝ) :
    (∑ i, D.occ i * (D.motion v i - D.exit i * v i)) =
      -∑ i, D.start i * v i := by
  have hx (i : X) : D.h i * D.motion v i =
      D.rate * (act D.K (fun j => D.h j * v j) i - act D.K D.h i * v i) := by
    simp only [Branch.motion,Branch.inside,tilt,act,Finset.mul_sum,Finset.sum_mul,mul_sub,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    field_simp [(D.pos i).ne']
  calc
    _ = -∑ i, D.toClock.g i * D.toClock.res (fun j => D.h j * v j) i := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _
      simp only [Branch.occ,mul_assoc,mul_sub,hx,Branch.exit]
      have hh := D.harmonic i
      change (1+D.rate)*D.h i - D.rate*act D.K D.h i = D.b i at hh
      simp only [Clock.res]; rw [← hh]
      field_simp [(D.pos i).ne']; ring
    _ = _ := by
      rw [D.toClock.green_pair]; simp only [Branch.start,mul_assoc]

end A62U12.Palm
