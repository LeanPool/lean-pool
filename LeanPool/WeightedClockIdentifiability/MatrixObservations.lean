/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.ObservationSeparation
public import LeanPool.WeightedClockIdentifiability.SparseDeterminants

/-! Actual finite determinant response tables imply the scalar two-amplitude
equations. Equality of determinant observations, rather than equality of
coefficients, is the competitor premise. Denominator nonvanishing is explicit
here; PositiveResponse derives the physical prerequisites separately. -/

@[expose] public section

namespace CXS6106n.MatrixObservations
open Matrix ObservationSeparation SparseDeterminants
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The determinant-ratio response at a specified diagonal increment. -/
def response (A B : Matrix E E ℝ) (c : E → ℝ) : ℝ :=
  (1 + diagonal c * B).det / (1 + diagonal c * A).det

/-- The responses at singleton and pair increments of amplitudes one and two. -/
def table (A B : Matrix E E ℝ) : ObservationTable E where
  singleton1 e := response A B (singletonIncrement e 1)
  singleton2 e := response A B (singletonIncrement e 2)
  pair1 e f := response A B (pairIncrement e f 1)
  pair2 e f := response A B (pairIncrement e f 2)

/-- Nonvanishing response denominators at all singleton and allowed pair settings. -/
def Denominators (allowed : E → E → Prop) (A : Matrix E E ℝ) : Prop :=
  (∀ e, ∀ d ∈ ({1,2} : Finset ℝ), (1 + diagonal (singletonIncrement e d) * A).det ≠ 0) ∧
  (∀ e f, allowed e f → ∀ d ∈ ({1,2} : Finset ℝ),
    (1 + diagonal (pairIncrement e f d) * A).det ≠ 0)

theorem determinant_table_valid (allowed : E → E → Prop)
    (hdistinct : ∀ e f, allowed e f → e ≠ f) (A B : Matrix E E ℝ)
    (hden : Denominators allowed A) : ValidTable allowed (table A B) A B := by
  constructor
  · intro e
    simpa [singleton_det] using hden.1 e 1 (by simp)
  · intro e
    simpa [singleton_det, mul_comm] using hden.1 e 2 (by simp)
  · intro e
    simp [singletonObservation, table, response, singleton_det, mul_comm]
  · intro e
    simp [singletonObservation, table, response, singleton_det, mul_comm]
  · intro e f hef
    simpa [pair_det A e f (hdistinct e f hef), pairDenominator, principalMinor₂,
      mul_comm] using hden.2 e f hef 1 (by simp)
  · intro e f hef
    simpa [pair_det A e f (hdistinct e f hef), pairDenominator, principalMinor₂,
      mul_comm] using hden.2 e f hef 2 (by simp)
  · intro e f hef
    simp [table, response, pair_det _ e f (hdistinct e f hef), pairObservation,
      pairDenominator, principalMinor₂, mul_comm]
  · intro e f hef
    simp [table, response, pair_det _ e f (hdistinct e f hef), pairObservation,
      pairDenominator, principalMinor₂, mul_comm]

/-- Matching actual determinant ratios at the two singleton/pair settings
forces the source diagonal/minor/product invariants for arbitrary real matrices.
Only the reference observation table is required to be nonflat. -/
theorem observations_determine_invariants (allowed : E → E → Prop)
    (hdistinct : ∀ e f, allowed e f → e ≠ f) (A B A' B' : Matrix E E ℝ)
    (hden : Denominators allowed A) (hden' : Denominators allowed A')
    (hs1 : ∀ e, response A' B' (singletonIncrement e 1) = response A B (singletonIncrement e 1))
    (hs2 : ∀ e, response A' B' (singletonIncrement e 2) = response A B (singletonIncrement e 2))
    (hp1 : ∀ e f, allowed e f →
      response A' B' (pairIncrement e f 1) = response A B (pairIncrement e f 1))
    (hp2 : ∀ e f, allowed e f →
      response A' B' (pairIncrement e f 2) = response A B (pairIncrement e f 2))
    (hflat : NonflatTable allowed (table A B)) :
    (∀ e, A' e e = A e e ∧ B' e e = B e e) ∧
    (∀ e f, allowed e f →
      principalMinor₂ A' e f = principalMinor₂ A e f ∧
      principalMinor₂ B' e f = principalMinor₂ B e f ∧
      A' e f * A' f e = A e f * A f e ∧ B' e f * B' f e = B e f * B f e) := by
  have hv := determinant_table_valid allowed hdistinct A B hden
  have hv' := determinant_table_valid allowed hdistinct A' B' hden'
  have hvalid' : ValidTable allowed (table A B) A' B' := by
    refine ⟨hv'.singleton_den1, hv'.singleton_den2, ?_, ?_,
      hv'.pair_den1, hv'.pair_den2, ?_, ?_⟩
    · intro e; exact (hv'.singleton_obs1 e).trans (hs1 e)
    · intro e; exact (hv'.singleton_obs2 e).trans (hs2 e)
    · intro e f hef; exact (hv'.pair_obs1 e f hef).trans (hp1 e f hef)
    · intro e f hef; exact (hv'.pair_obs2 e f hef).trans (hp2 e f hef)
  exact table_unique allowed (table A B) A B A' B' hv hvalid' hflat

end
end CXS6106n.MatrixObservations
