/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Scalar chord deviation and the finite midpoint energy estimate for dyadic intervals. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

/-- The length of a level-\(j\) subinterval of an interval of length `n`. -/
noncomputable def corDyadicScale (n : ℝ) (j : ℕ) : ℝ := n / 2 ^ j

/-- Evaluation on a chord at a parameter relative to the left endpoint. -/
noncomputable def corScalarChord (f : ℝ → ℝ) (a s t : ℝ) : ℝ :=
  (1 - t) * f a + t * f (a + s)

/-- Midpoint deficit from the chord, divided by the interval length. -/
noncomputable def corScalarMidpoint (f : ℝ → ℝ) (a s : ℝ) : ℝ :=
  (f (a + s / 2) - corScalarChord f a s (1 / 2)) / s

/-- The normalized largest scalar deviation from a chord. -/
noncomputable def corScalarError (f : ℝ → ℝ) (a s : ℝ) : ℝ :=
  ⨆ t : Set.Icc (0 : ℝ) 1, |f (a + t.val * s) - corScalarChord f a s t.val| / s

/-- Mean of the first `2^j` values of the function. -/
noncomputable def corDyadicAverage (j : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range (2 ^ j), f i) / 2 ^ j

theorem corDyadicScale_pos {n : ℝ} (hn : 0 < n) (j : ℕ) : 0 < corDyadicScale n j :=
  div_pos hn (by positivity)

theorem corDyadicScale_succ (n : ℝ) (j : ℕ) :
    corDyadicScale n (j + 1) = corDyadicScale n j / 2 := by
  rw [corDyadicScale, corDyadicScale, pow_succ, div_div]

private theorem sum_range_pairs (f : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m), f i =
      ∑ i ∈ Finset.range m, (f (2 * i) + f (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

theorem corDyadicAverage_succ (j : ℕ) (f : ℕ → ℝ) :
    corDyadicAverage (j + 1) f =
      corDyadicAverage j (fun i => (f (2 * i) + f (2 * i + 1)) / 2) := by
  unfold corDyadicAverage
  rw [show (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j by rw [pow_succ, Nat.mul_comm], sum_range_pairs]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, pow_succ]
  ring

theorem corDyadicAverage_le (j : ℕ) {f g : ℕ → ℝ} (h : ∀ i < 2 ^ j, f i ≤ g i) :
    corDyadicAverage j f ≤ corDyadicAverage j g :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i hi => h i (Finset.mem_range.mp hi)) (by positivity)

@[simp] theorem corDyadicAverage_const (j : ℕ) (c : ℝ) :
    corDyadicAverage j (fun _ => c) = c := by
  simp [corDyadicAverage, Nat.cast_pow, mul_comm _ c, div_eq_mul_inv]

theorem corDyadicAverage_add (j : ℕ) (f g : ℕ → ℝ) :
    corDyadicAverage j (fun i => f i + g i) = corDyadicAverage j f + corDyadicAverage j g := by
  simp only [corDyadicAverage, Finset.sum_add_distrib, add_div]

theorem corDyadicAverage_mul (j : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    corDyadicAverage j (fun i => c * f i) = c * corDyadicAverage j f := by
  simp only [corDyadicAverage, ← Finset.mul_sum, mul_div_assoc]

private noncomputable def velocity (f : ℝ → ℝ) (a s : ℝ) : ℝ :=
  (f (a + s) - f a) / s

private theorem split_velocity (f : ℝ → ℝ) (a : ℝ) {s : ℝ} (hs : 0 < s) :
    (velocity f a (s / 2) ^ 2 + velocity f (a + s / 2) (s / 2) ^ 2) / 2 =
      velocity f a s ^ 2 + 4 * corScalarMidpoint f a s ^ 2 := by
  unfold velocity corScalarMidpoint corScalarChord
  rw [show a + s / 2 + s / 2 = a + s by ring]
  field_simp
  ring

theorem cor_dyadic_child_coords (n : ℝ) (j i : ℕ) :
    ((2 * i : ℕ) : ℝ) * corDyadicScale n (j + 1) = i * corDyadicScale n j ∧
    ((2 * i + 1 : ℕ) : ℝ) * corDyadicScale n (j + 1) =
      i * corDyadicScale n j + corDyadicScale n j / 2 := by
  simp only [corDyadicScale_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  constructor <;> ring

/-- The squared midpoint deviations sum to at most one quarter of the Lipschitz bound
squared, after averaging at each level. -/
theorem cor_dyadic_midpoint_sum_le {f : ℝ → ℝ} {n L : ℝ} (hn : 0 < n)
    (hf : ∀ x y, |f y - f x| ≤ L * |y - x|) (J : ℕ) :
    let s := corDyadicScale n
    ∑ j ∈ Finset.range J, corDyadicAverage j
        (fun i => corScalarMidpoint f (i * s j) (s j) ^ 2) ≤ L ^ 2 / 4 := by
  dsimp only
  let s := corDyadicScale n
  let E (j : ℕ) := corDyadicAverage j (fun i => velocity f (i * s j) (s j) ^ 2)
  let D (j : ℕ) := corDyadicAverage j (fun i => corScalarMidpoint f (i * s j) (s j) ^ 2)
  have he (j : ℕ) : E (j + 1) = E j + 4 * D j := by
    dsimp only [E, D]
    rw [corDyadicAverage_succ, ← corDyadicAverage_mul, ← corDyadicAverage_add]
    congr 1
    funext i
    dsimp only [s]
    rw [(cor_dyadic_child_coords n j i).1, (cor_dyadic_child_coords n j i).2, corDyadicScale_succ]
    exact split_velocity f _ (corDyadicScale_pos hn _)
  have hsum : 4 * (∑ j ∈ Finset.range J, D j) = E J - E 0 := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ j ∈ Finset.range J, (E (j + 1) - E j) :=
        Finset.sum_congr rfl fun j _ => by linarith only [he j]
      _ = _ := Finset.sum_range_sub E J
  have he0 : 0 ≤ E 0 := by
    unfold E corDyadicAverage
    positivity
  have heJ : E J ≤ L ^ 2 := by
    rw [← corDyadicAverage_const J (L ^ 2)]
    apply corDyadicAverage_le
    intro i _
    have hs : 0 < s J := corDyadicScale_pos hn J
    have h := hf (i * s J) (i * s J + s J)
    rw [add_sub_cancel_left, abs_of_pos hs] at h
    have hv : |velocity f (i * s J) (s J)| ≤ L := by
      rw [velocity, abs_div, abs_of_pos hs, div_le_iff₀ hs]
      exact h
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hv 2
  change (∑ j ∈ Finset.range J, D j) ≤ _
  linarith only [hsum, he0, heJ]

end FPPLattice
