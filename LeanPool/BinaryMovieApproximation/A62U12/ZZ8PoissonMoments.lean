/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! Exact moments of the free signed clock, built from the actual Poisson mass
series without postulating moments, integrability or a tail bound. -/

@[expose] public section
noncomputable section
namespace A62U12.Accuracy
open ProbabilityTheory
open scoped NNReal
/-- Poisson probability mass of count `k` at nonnegative parameter `u`. -/
def pm (u : ℝ≥0) (k : ℕ) : ℝ := Real.exp (-(u:ℝ))*(u:ℝ)^k/k.factorial
/-- The Poisson-weighted series of `f` converges to the stated value. -/
def Eval (u : ℝ≥0) (f : ℕ → ℝ) (v : ℝ) := HasSum (fun k => pm u k*f k) v
theorem pm_nonneg (u : ℝ≥0) (k : ℕ) : 0 ≤ pm u k := by unfold pm; positivity
theorem poisson_zero (u : ℝ≥0) : Eval u (fun _ => 1) 1 := by
  simpa [Eval,pm] using hasSum_one_poissonMeasure u
private theorem shift {u : ℝ≥0} {f g : ℕ → ℝ} {a : ℝ} (h : Eval u f a)
    (z : g 0 = 0)
    (s : ∀ k : ℕ, g (k + 1) = ((k : ℝ) + 1) * f k) :
    Eval u g ((u:ℝ)*a) := by
  unfold Eval at *
  rw [←hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one,z,mul_zero,sub_zero]
  convert h.mul_left (u:ℝ) using 1
  ext k
  rw [s,pm,pm,Nat.factorial_succ,pow_succ]
  push_cast
  field_simp
private theorem lin {u : ℝ≥0} {f g : ℕ → ℝ} {v w : ℝ} (c : ℝ)
    (a : Eval u f v) (b : Eval u g w) : Eval u (fun k => f k + c*g k) (v+c*w) := by
  unfold Eval at *
  convert a.add (b.mul_left c) using 1
  ext k; ring
private theorem f1 (u : ℝ≥0) : Eval u (fun k => (k:ℝ)) ((u:ℝ)^1) := by
  have h := shift (poisson_zero u) (g:=fun k => (k:ℝ)) (by norm_num) (by intro k; push_cast; ring)
  convert h using 1; ring
private theorem f2 (u : ℝ≥0) : Eval u (fun k => (k:ℝ)*((k:ℝ)-1)) ((u:ℝ)^2) := by
  have h := shift (f1 u) (g:=fun k => (k:ℝ)*((k:ℝ)-1)) (by norm_num) (by intro k; push_cast; ring)
  convert h using 1; ring
private theorem f3 (u : ℝ≥0) : Eval u (fun k => (k:ℝ)*((k:ℝ)-1)*((k:ℝ)-2)) ((u:ℝ)^3) := by
  have h := shift (f2 u)
    (g:=fun k => (k:ℝ)*((k:ℝ)-1)*((k:ℝ)-2)) (by norm_num) (by
      intro k
      push_cast
      ring)
  convert h using 1; ring
private theorem f4 (u : ℝ≥0) : Eval u (fun k => (k:ℝ)*((k:ℝ)-1)*((k:ℝ)-2)*((k:ℝ)-3)) ((u:ℝ)^4) := by
  have h := shift (f3 u)
    (g:=fun k => (k:ℝ)*((k:ℝ)-1)*((k:ℝ)-2)*((k:ℝ)-3)) (by norm_num) (by
      intro k
      push_cast
      ring)
  convert h using 1; ring
/-- Expectation of an arbitrary quartic from falling factorial moments. -/
theorem quartic (u : ℝ≥0) (a b c d e : ℝ) :
    Eval u (fun k => a + b*k + c*(k:ℝ)^2 + d*(k:ℝ)^3 + e*(k:ℝ)^4)
      (a + b*u + c*((u:ℝ)^2+u) + d*((u:ℝ)^3+3*(u:ℝ)^2+u) +
       e*((u:ℝ)^4+6*(u:ℝ)^3+7*(u:ℝ)^2+u)) := by
  have z : Eval u (fun _ => 0) 0 := by simp [Eval]
  have h := lin e (lin (d+6*e) (lin (c+3*d+7*e) (lin (b+c+d+e) (lin a z (poisson_zero u))
    (f1 u)) (f2 u)) (f3 u)) (f4 u)
  convert h using 1 <;> first | (ext k; ring) | ring

/-- Iterated mean of a function of two independent Poisson counts. -/
def pairMean (u v : ℝ≥0) (f : ℕ → ℕ → ℝ) :=
  ∑' x : ℕ, pm u x * ∑' y : ℕ, pm v y * f x y

/-- Two-stage convergence assertion for the inner and outer Poisson means. -/
def PairEval (u v : ℝ≥0) (f : ℕ → ℕ → ℝ) (s : ℝ) :=
  ∃ g : ℕ → ℝ, (∀ x, Eval v (f x) (g x)) ∧ Eval u g s
theorem pair_value {u v : ℝ≥0} {f s} (h : PairEval u v f s) : pairMean u v f = s := by
  obtain ⟨g,hi,ho⟩ := h
  simp_rw [pairMean,(hi _).tsum_eq]
  exact ho.tsum_eq

theorem centered4 (v : ℝ≥0) :
    PairEval (2*v) v (fun x y => ((x:ℝ)-(y:ℝ)-(v:ℝ))^4) (27*(v:ℝ)^2+3*v) := by
  have inner (x : ℕ) : Eval v (fun y : ℕ => ((x:ℝ)-(y:ℝ)-(v:ℝ))^4)
      (((x:ℝ)-2*(v:ℝ))^4+6*(v:ℝ)*((x:ℝ)-2*(v:ℝ))^2-4*(v:ℝ)*((x:ℝ)-2*(v:ℝ))+3*(v:ℝ)^2+v) := by
    convert quartic v (((x:ℝ)-(v:ℝ))^4) (-4*((x:ℝ)-(v:ℝ))^3) (6*((x:ℝ)-(v:ℝ))^2) (-4*((x:ℝ)-(v:ℝ)))
      1 using 1
    · ext y; ring
    · ring
  refine ⟨_,inner,?_⟩
  convert quartic (2*v) ((2*(v:ℝ))^4+6*(v:ℝ)*(2*(v:ℝ))^2+8*(v:ℝ)^2+3*(v:ℝ)^2+v)
    (-4*(2*(v:ℝ))^3-24*(v:ℝ)^2-4*v) (6*(2*(v:ℝ))^2+6*v) (-8*(v:ℝ)) 1 using 1
  · ext x; ring
  · push_cast; ring
end A62U12.Accuracy
