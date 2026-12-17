/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200OperationalJoin

/-! # Physical attempt counts: do not mistake constant reports for constant effort -/

@[expose] public section

noncomputable section
namespace C200.Physical.Patch.Array
open Finset Jump MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
/-- First moment of exactly the same (untruncated) Poisson count with which
the physical heat kernel is uniformized. -/
theorem poisson_expected_ticks (r : ℝ≥0) :
    (∑' n : ℕ, (poissonMeasure r).toPMF n * (n : ℝ≥0∞)) = r :=
  by
  let p : ℕ → ℝ≥0∞ := (poissonMeasure r).toPMF
  have sc (n : ℕ) : p (n + 1) * ((n + 1 : ℕ) : ℝ≥0∞) = p n * r :=
    by
    change (poissonMeasure r).toPMF _ * _ = (poissonMeasure r).toPMF _ * _
    simp only [Measure.toPMF_apply, poissonMeasure_singleton]
    rw [show ((n + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((n + 1 : ℕ) : ℝ) by
        rw [ENNReal.ofReal_natCast],
      show (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) by simp, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp
  change (∑' n, p n * (n : ℝ≥0∞)) = _
  rw [tsum_eq_zero_add' (f := fun n : ℕ => p n * (n : ℝ≥0∞)) CompleteLattice.summable]
  simp only [Nat.cast_zero, mul_zero, zero_add, sc]
  rw [ENNReal.tsum_mul_right, (poissonMeasure r).toPMF.tsum_coe, one_mul]

/-- Discount old triples and both anchors. A tagged report charges all
extra dry-site *proposals*, accepted or not, just as the paper does. -/
def dryFlag {d m : ℕ} (i : PhysicalLabels d m) : Bool :=
  match i with
  | .inl _ => false
  | .inr c => decide (2 ≤ site (design d m) c)

/-- Multiply each label by its physical signed clock and sum only the
additional marks. There is no approximation of the two anchor clocks. -/
theorem extra_intensity {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) (η : ℝ) :
    ∑ i : PhysicalLabels d m, (if dryFlag i then intensity η i else 0) =
      ((3 * (design d m).length - 2 : ℕ) : ℝ) * η :=
  by
  classical
  let ns := design d m
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, _, _⟩ := anchor_and_tip hm hd
  have f (c : Contact ns) :
    (if dryFlag (d := d) (m := m) (.inr c) then intensity η (.inr c) else 0) =
      η - (if c = a then η else 0) - (if c = b then η else 0) :=
    by
    have ea : c = a ↔ site ns c = 0 := by rw [← ha]; exact (site_injective ns).eq_iff.symm
    have eb : c = b ↔ site ns c = 1 := by rw [← hb]; exact (site_injective ns).eq_iff.symm
    rw [ea, eb];
    change (if decide (2 ≤ site ns c) = true then (if site ns c < 2 then 1 else η) else 0) = _
    simp only [decide_eq_true_eq];
    split_ifs <;>
      first
      | omega
      | ring
  change (∑ i : Fin d ⊕ Contact ns, _) = _
  rw [Fintype.sum_sum_type];
  simp only [show ∀ j : Fin d, dryFlag (m := m) (.inl j) = false from fun _ => rfl,
    Bool.false_eq_true, ite_false, sum_const_zero, zero_add, f, sum_sub_distrib, sum_const,
    card_univ, nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true, contact_card]
  have nz : 0 < ns.length := (design_size hm hd).2.1
  rw [Nat.cast_sub (show 2 ≤ 3 * (design d m).length by
  change 2 ≤ 3 * ns.length; omega)]
  push_cast; dsimp [ns]; ring

/-- Expected number of flagged draws in a sequence of n independent
physical scheduler calls, computed without any assumption on acceptance. -/
def expectedFlags {I : Type*} [Fintype I] (w : PMF I) (flag : I → Bool) : ℕ → ℝ≥0∞
  | 0 => 0
  | n + 1 => ∑ i, w i * ((if flag i then 1 else 0) + expectedFlags w flag n)

theorem expectedFlags_eq {I : Type*} [Fintype I] (w : PMF I) (flag : I → Bool) (n : ℕ) :
    expectedFlags w flag n = n * (∑ i, if flag i then w i else 0) :=
  by
  have norm : (∑ i, w i) = 1 := by simpa only [tsum_fintype] using w.tsum_coe
  induction n with
  | zero => simp [expectedFlags]
  | succ n
    ih =>
    simp only [expectedFlags, ih, mul_add, sum_add_distrib, ← sum_mul, norm, one_mul]
    simp only [mul_ite, mul_one, mul_zero, Nat.cast_succ, add_mul, one_mul]; ac_rfl

end C200.Physical.Patch.Array
