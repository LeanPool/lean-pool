/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzznJumpRecords

/-! Supports the binary-movie formalization, beginning with `record_congr`. -/

@[expose] public section

noncomputable section

namespace A62U12.Ideal
open A62U12.Accuracy MeasureTheory Set
open scoped ENNReal NNReal
variable {X : Type*} [Fintype X] (C : Rival X)
theorem record_congr (n : ℕ) (i : X) (F G : List (X × ℝ) → ℝ)
    (agree : ∀ l, recordDensity C 0 i l ≠ 0 → F l = G l) :
    recordTest C 0 n i F=recordTest C 0 n i G := by
  induction n generalizing i F G with
  | zero => exact agree [] one_ne_zero
  | succ n ih =>
    unfold recordTest;apply Finset.sum_congr rfl;intro j _
    apply integral_congr_ae;filter_upwards with z
    by_cases h : raceDensity C 0 i j z=0
    · simp [h]
    · congr 1;apply ih;intro l hl
      exact agree ((j,z)::l) (mul_ne_zero h hl)
/-- Second moment of the record’s likelihood score under the unperturbed law. -/
def recordFisher (n : ℕ) (i : X) := recordTest C 0 n i (fun l =>
    ((deriv (fun θ => recordDensity C θ i l) 0)/recordDensity C 0 i l)^2)
theorem full_record_fisher (n : ℕ) (i : X) : recordFisher C n i=pathCost C n i := by
  have e : recordFisher C n i=recordTest C 0 n i (fun l => (0+recordScore C i l)^2) := by
    apply record_congr;intro l hl;rw [(record_derivative C i l).deriv];rw [zero_add];field_simp
  rw [e,record_second_moment];ring
theorem stationary_launch (g : X → ℝ) :
    (∑ i,C.π i*exits C i*(∑ j,jumpMark C i j*g j))=
      ∑ j,C.π j*exits C j*g j := by
  simp only [Finset.mul_sum];rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro j _
  have e (i) : C.π i*exits C i*(jumpMark C i j*g j)=(C.π i*C.rate i j)*g j := by
    unfold jumpMark;field_simp [show exits C i≠0 from (C.live i).ne']
  simp_rw [e];rw [←Finset.sum_mul,←C.stationary,←Finset.mul_sum];rfl
theorem launch_fisher_additive (n : ℕ) :
    (∑ i,C.π i*exits C i*recordFisher C n i)=n*(∑ i,C.π i*exits C i*raceFisher C i) := by
  simp only [full_record_fisher]
  induction n with
  | zero => simp [pathCost]
  | succ n ih =>
    simp only [pathCost,mul_add,Finset.sum_add_distrib,stationary_launch,ih,Nat.cast_succ]
    ring
/-- For every finite bidirectional-support stationary competitor and every number
of consecutive completed true jumps. The clamped-launch weights are the actual
baseline stationary jump intensities, not the ordinary-time state distribution.
This is not a bound for a deterministic time window or conditioning on success. -/
theorem competitor_record_entropy (n : ℕ) :
    2*(∑ i,C.π i*exits C i*recordFisher C n i)≤n*dissipation C := by
  rw [launch_fisher_additive]
  calc
    _=(n:ℝ)*(2*∑ i,C.π i*exits C i*raceFisher C i) := by ring
    _≤_ := mul_le_mul_of_nonneg_left (competitor_race_entropy C) (Nat.cast_nonneg _)
end A62U12.Ideal
