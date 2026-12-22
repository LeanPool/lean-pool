/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153SlowPoissonMoments

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
/-! # Moments of actual finite independent convolution powers -/

@[expose] public section

noncomputable section
open scoped BigOperators lp NNReal

namespace C153.SlowParity

/-- A countably weighted path model with displacement, nonnegative
weights, and total weight one. -/
structure PathLaw (ι : Type*) where
  /-- The nonnegative probability of each counted path. -/
  weight : ι → ℝ
  /-- The displacement attached to each counted path. -/
  value : ι → ℕ
  nonneg : ∀ i, 0 ≤ weight i
  total : HasSum weight 1

namespace PathLaw

/-- Path expectation of one test, by its convergent real series. -/
abbrev Moment {ι : Type*} (P : PathLaw ι) (F : ℕ → ℝ) (u : ℝ) : Prop :=
  HasSum (fun i ↦ P.weight i * F (P.value i)) u

/-- One physical slow Poisson path from the stationary entrance. -/
def poisson (r : ℝ≥0) : PathLaw (ℕ × Bool) where
  weight := fun j ↦ C153.IntegerSmoothing.poissonNat r j.1 / 2
  value := fun j ↦ displacement j.2 j.1
  nonneg := fun j ↦ div_nonneg (C153.IntegerSmoothing.poissonNat_nonneg _ _) (by norm_num)
  total := by
    have hC : HasSum (fun _ : Bool ↦ (1 / 2 : ℝ)) 1 := by
      convert hasSum_fintype (fun _ : Bool ↦ (1 / 2 : ℝ)) using 1
      norm_num
    have hN := C153.IntegerSmoothing.poissonNat_hasSum r
    have h2 := hN.mul hC (hN.summable.mul_of_nonneg hC.summable
      (fun _ ↦ C153.IntegerSmoothing.poissonNat_nonneg _ _) (fun _ ↦ by norm_num))
    simpa only [mul_one, div_eq_mul_inv, one_div, one_mul] using h2

/-- Independent combination of two physical path models, adding their
displacements and multiplying their probabilities. -/
def seq {ι κ : Type*} (P : PathLaw ι) (Q : PathLaw κ) : PathLaw (ι × κ) where
  weight := fun j ↦ P.weight j.1 * Q.weight j.2
  value := fun j ↦ P.value j.1 + Q.value j.2
  nonneg := fun j ↦ mul_nonneg (P.nonneg _) (Q.nonneg _)
  total := by
    simpa only [mul_one] using P.total.mul Q.total
      (P.total.summable.mul_of_nonneg Q.total.summable P.nonneg Q.nonneg)

/-- The exact deterministic zero endpoint used for a zero convolution power. -/
def zero : PathLaw PUnit where
  weight := fun _ ↦ 1
  value := fun _ ↦ 0
  nonneg := fun _ ↦ by norm_num
  total := by simp

/-- Iteration index for independent repetitions of the one-step path. -/
abbrev PowIndex (ι : Type) : ℕ → Type
  | 0 => PUnit
  | n + 1 => PowIndex ι n × ι

/-- Repeated independent actual displacement. -/
def power {ι : Type} (P : PathLaw ι) : (n : ℕ) → PathLaw (PowIndex ι n)
  | 0 => zero
  | n + 1 => (power P n).seq P

/-- A complete suite of first and second ordinary moments and signed
parity moments. These are sums on the physical path, not empirical inputs. -/
structure Statistics {ι : Type*} (P : PathLaw ι)
  (mean variance signedMass signedFirst : ℝ) : Prop where
  mean_sum : P.Moment (fun x ↦ (x : ℝ)) mean
  variance_sum : P.Moment (fun x ↦ ((x : ℝ) - mean) ^ 2) variance
  signed_mass_sum : P.Moment paritySign signedMass
  signed_first_sum : P.Moment (fun x ↦ (x : ℝ) * paritySign x) signedFirst

private theorem product_hasSum {ι κ : Type*} {f : ι → ℝ} {g : κ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun i : ι × κ ↦ f i.1 * g i.2) (a * b) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

/-- Centering the ordinary first moment makes it exactly zero. -/
theorem Statistics.centered_first {ι : Type*} {P : PathLaw ι}
    {m v q d : ℝ} (h : P.Statistics m v q d) :
    P.Moment (fun x ↦ (x : ℝ) - m) 0 := by
  convert h.mean_sum.sub (P.total.mul_right m) using 1
  · funext i
    ring
  · ring

/-- Independence makes ordinary mean and variance additive; signed first
moment obeys the parity-weighted product rule. -/
theorem Statistics.seq {ι κ : Type*} {P : PathLaw ι} {Q : PathLaw κ}
    {m v q d m' v' q' d' : ℝ} (h : P.Statistics m v q d) (h' : Q.Statistics m' v' q' d') :
    (P.seq Q).Statistics (m + m') (v + v') (q * q') (d * q' + q * d') := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert (product_hasSum h.mean_sum Q.total).add (product_hasSum P.total h'.mean_sum) using 1
    · funext j
      simp only [PathLaw.seq, Nat.cast_add]
      ring
    · ring
  · have hc := product_hasSum h.centered_first h'.centered_first
    have hv := (product_hasSum h.variance_sum Q.total).add
      ((hc.mul_right 2).add (product_hasSum P.total h'.variance_sum))
    convert hv using 1
    · funext j
      simp only [PathLaw.seq, Nat.cast_add]
      ring
    · ring
  · convert product_hasSum h.signed_mass_sum h'.signed_mass_sum using 1
    funext j
    simp only [PathLaw.seq, paritySign, pow_add]
    ring
  · convert (product_hasSum h.signed_first_sum h'.signed_mass_sum).add
      (product_hasSum h.signed_mass_sum h'.signed_first_sum) using 1
    funext j
    simp only [PathLaw.seq, paritySign, pow_add, Nat.cast_add]
    ring

private theorem zero_stats : zero.Statistics 0 0 1 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Moment, zero, paritySign]

/-- Exact signed and ordinary moments of an independent convolution power
when the one-step signed first moment vanishes. -/
theorem power_stats {ι : Type} {P : PathLaw ι} {m v q : ℝ} (h : P.Statistics m v q 0) (n : ℕ) :
    (P.power n).Statistics (n * m) (n * v) (q ^ n) 0 := by
  induction n with
  | zero => simpa [power] using zero_stats
  | succ n ih =>
    have hh := ih.seq h
    simpa only [power, Nat.cast_succ, add_mul, one_mul, pow_succ, zero_mul, mul_zero,
      add_zero] using hh

end PathLaw
end C153.SlowParity
