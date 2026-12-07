/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import LeanPool.FixedTargetFourierLimits.PhysicalTimeK
public import LeanPool.FixedTargetFourierLimits.NoisyTargetPMF

/-! The physical prepared autonomous ring of C153 v0.11, §4.2. -/

@[expose] public section

noncomputable section

namespace C153.PreparedRing

open C153.FiniteSampleCH C153.PhysicalTimeK C153.NoisyTargetPMF
open C153.EndpointFourierJoin C153.PMFFourierRecursion MeasureTheory
open scoped BigOperators

/-- The phase after advancing by `k` ring events. -/
def advance {q : ℕ} (hq : 0 < q) (b : Fin q) (k : ℕ) : Fin q :=
  ⟨(b.val + k) % q, Nat.mod_lt _ hq⟩

/-- The number of positive displacement marks in `k` ring events. -/
def wraps {q : ℕ} (b : Fin q) (k : ℕ) : ℕ :=
  (b.val + k) / q

theorem center_lt {q : ℕ} (hq : 0 < q) : (q - 1) / 2 < q := by omega

/-- The one-time deterministic preparation of the manuscript's clock. -/
def center {q : ℕ} (hq : 0 < q) : Fin q :=
  ⟨(q - 1) / 2, center_lt hq⟩

theorem wraps_one {q : ℕ} (hq : 0 < q) (b : Fin q) :
    wraps b 1 = if b.val + 1 = q then 1 else 0 := by
  unfold wraps
  split_ifs with h
  · rw [h, Nat.div_self hq]
  · exact Nat.div_eq_of_lt (by omega : b.val + 1 < q)

/-- A rate-`q` advance plus two phase-preserving visible jumps of rate `D`. -/
def ringRates {q : ℕ} (hq : 0 < q) (D : ℝ) (a b : Fin q) (r : ℤ) : ℝ :=
  (if a = advance hq b 1 ∧ r = (wraps b 1 : ℤ) then (q : ℝ) else 0) +
  (if a = b ∧ r = 1 then D else 0) +
  (if a = b ∧ r = -1 then D else 0)

theorem ringRates_nonneg {q : ℕ} (hq : 0 < q) (D : ℝ) (hD : 0 ≤ D)
    (a b : Fin q) (r : ℤ) : 0 ≤ ringRates hq D a b r := by
  unfold ringRates
  positivity

theorem ringRates_support {q : ℕ} (hq : 0 < q) (D : ℝ)
    (a b : Fin q) (r : ℤ) (hr : r < -(1 : ℤ) ∨ (1 : ℤ) < r) :
    ringRates hq D a b r = 0 := by
  have hn : r ≠ -1 := by omega
  have hp : r ≠ 1 := by omega
  have hz : r ≠ 0 := by omega
  have hw : r ≠ (wraps b 1 : ℤ) := by
    rw [wraps_one hq]
    split_ifs
    · exact hp
    · exact hz
  simp [ringRates, hw, hp, hn]

theorem center_preparation_nonneg {q : ℕ} (hq : 0 < q) (b : Fin q) :
    (0 : ℝ) ≤ if b = center hq then 1 else 0 := by
  split_ifs <;> norm_num

theorem center_preparation_sum {q : ℕ} (hq : 0 < q) :
    (∑ b : Fin q, if b = center hq then (1 : ℝ) else 0) = 1 := by simp

/-- The range-one, `q`-phase physical model of §4.2. It evolves autonomously
from a single deterministic preparation at `(q-1)/2`. -/
def model {q : ℕ} (hq : 0 < q) (D : ℝ) (hD : 0 ≤ D) : Model q 1 where
  rates := ringRates hq D
  rates_nonneg := ringRates_nonneg hq D hD
  rates_support := ringRates_support hq D
  preparation b := if b = center hq then 1 else 0
  preparation_nonneg := center_preparation_nonneg hq
  preparation_sum := center_preparation_sum hq

private theorem sum_range_ite {A : Type*} [AddCommMonoid A] (u : ℤ)
    (hu : u ∈ Finset.Icc (-1 : ℤ) 1) (a : A) :
    (∑ r ∈ Finset.Icc (-1 : ℤ) 1, if r = u then a else 0) = a := by
  simp [hu]

private theorem wrap_mem {q : ℕ} (hq : 0 < q) (b : Fin q) :
    (wraps b 1 : ℤ) ∈ Finset.Icc (-1 : ℤ) 1 := by
  rw [wraps_one hq]
  split_ifs <;> norm_num

private theorem ringRates_sum {q : ℕ} (hq : 0 < q) (D : ℝ) (a b : Fin q) :
    (∑ r ∈ Finset.Icc (-1 : ℤ) 1, ringRates hq D a b r) =
      (if a = advance hq b 1 then (q : ℝ) else 0) +
      (if a = b then D else 0) + (if a = b then D else 0) := by
  simp only [ringRates, Finset.sum_add_distrib]
  have h (c : Prop) [Decidable c] (u : ℤ) (hu : u ∈ Finset.Icc (-1 : ℤ) 1)
      (d : ℝ) :
      (∑ r ∈ Finset.Icc (-1 : ℤ) 1, if c ∧ r = u then d else 0) =
        if c then d else 0 := by
    by_cases hc : c
    · simp only [hc, true_and, ite_true]
      exact sum_range_ite u hu _
    · simp [hc]
  rw [h _ _ (wrap_mem hq b), h _ _ (by decide), h _ _ (by decide)]

/-- Every phase has total marked-event rate `q+2D`. -/
theorem model_exitRate {q : ℕ} (hq : 0 < q) (D : ℝ) (hD : 0 ≤ D) (b : Fin q) :
    (model hq D hD).exitRate b = (q : ℝ) + D + D := by
  simp only [Model.exitRate, Nat.cast_one, model, ringRates_sum, Finset.sum_add_distrib]
  simp

/-- The column of the tilted ring-event kernel has one nonzero entry at the next phase. -/
def ringMatrix {q : ℕ} (hq : 0 < q) (z : ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  fun a b => if a = advance hq b 1 then z ^ wraps b 1 else 0

private theorem ringRates_tilted_sum {q : ℕ} (hq : 0 < q) (D : ℝ)
    (a b : Fin q) (z : ℂ) :
    (∑ r ∈ Finset.Icc (-1 : ℤ) 1, (ringRates hq D a b r : ℂ) * z ^ r) =
      (if a = advance hq b 1 then (q : ℂ) * z ^ wraps b 1 else 0) +
      (if a = b then (D : ℂ) * z else 0) +
      (if a = b then (D : ℂ) * z⁻¹ else 0) := by
  have h (c : Prop) [Decidable c] (u : ℤ) (hu : u ∈ Finset.Icc (-1 : ℤ) 1)
      (d : ℝ) :
      (∑ r ∈ Finset.Icc (-1 : ℤ) 1, ((if c ∧ r = u then d else 0 : ℝ) : ℂ) * z ^ r) =
        if c then (d : ℂ) * z ^ u else 0 := by
    by_cases hc : c
    · simp only [hc, true_and, ite_true]
      have hterm (r : ℤ) :
          ((if r = u then d else 0 : ℝ) : ℂ) * z ^ r =
            if r = u then (d : ℂ) * z ^ u else 0 := by
        split_ifs with hru <;> simp [hru]
      simp_rw [hterm]
      exact sum_range_ite u hu _
    · simp [hc]
  simp only [ringRates, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
  rw [h _ _ (wrap_mem hq b), h _ _ (by decide), h _ _ (by decide)]
  simp

/-- The clock and independent noise contribute separate commuting terms in
the tilted generator. -/
theorem model_tilted {q : ℕ} (hq : 0 < q) (D : ℝ) (hD : 0 ≤ D) (z : ℂ) :
    (model hq D hD).tilted z =
      (q : ℂ) • (ringMatrix hq z - 1) +
        ((D : ℂ) * (z - 1) + (D : ℂ) * (z⁻¹ - 1)) • 1 := by
  ext a b
  unfold Model.tilted
  rw [model_exitRate hq D hD]
  simp only [model, Nat.cast_one, ringRates_tilted_sum,
    Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul,
    ringMatrix, Complex.ofReal_add, Complex.ofReal_natCast]
  split_ifs <;> ring

private theorem advance_succ {q : ℕ} (hq : 0 < q) (b : Fin q) (k : ℕ) :
    advance hq (advance hq b k) 1 = advance hq b (k + 1) := by
  apply Fin.ext
  dsimp [advance]
  rw [Nat.mod_add_mod, Nat.add_assoc]

private theorem wraps_succ {q : ℕ} (hq : 0 < q) (b : Fin q) (k : ℕ) :
    wraps b (k + 1) = wraps b k + wraps (advance hq b k) 1 := by
  dsimp [advance, wraps]
  have he : b.val + (k + 1) = ((b.val + k) % q + 1) + q * ((b.val + k) / q) := by
    have hm := Nat.mod_add_div (b.val + k) q
    omega
  conv_lhs => rw [he, Nat.add_mul_div_left _ _ hq]
  omega

/-- A power of the tilted ring matrix follows the deterministic phase and
records exactly the cumulative number of wraps. -/
theorem ringMatrix_pow {q : ℕ} (hq : 0 < q) (z : ℂ) (k : ℕ) (a b : Fin q) :
    (ringMatrix hq z ^ k) a b =
      if a = advance hq b k then z ^ wraps b k else 0 := by
  induction k generalizing a with
  | zero =>
    have ha : advance hq b 0 = b := by
      apply Fin.ext
      simp [advance, Nat.mod_eq_of_lt b.isLt]
    simp [ha, Matrix.one_apply, wraps, Nat.div_eq_of_lt b.isLt]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih]
    rw [← advance_succ hq b k, wraps_succ hq b k]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    unfold ringMatrix
    split_ifs <;> simp [pow_add, mul_comm]

/-- The ring-power observation with deterministic initial phase is a single
power of `z`, indexed by the cumulative wrap count. -/
theorem visible_ringMatrix_pow {q : ℕ} (hq : 0 < q) (D : ℝ) (hD : 0 ≤ D)
    (z : ℂ) (k : ℕ) :
    visible (ringMatrix hq z ^ k) (fun b => ((model hq D hD).preparation b : ℂ)) =
      z ^ wraps (center hq) k := by
  unfold visible
  simp_rw [ringMatrix_pow hq]
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, model]
  have hh (b : Fin q) :
      z ^ wraps b k * (((if b = center hq then 1 else 0) : ℝ) : ℂ) =
        if b = center hq then z ^ wraps b k else 0 := by
    split_ifs <;> simp
  simp_rw [hh]
  simp

end C153.PreparedRing
