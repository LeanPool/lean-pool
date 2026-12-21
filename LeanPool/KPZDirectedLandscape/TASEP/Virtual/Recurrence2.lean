/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Poly.Intervals
import LeanPool.KPZDirectedLandscape.TASEP.Poly.Intervals2
import LeanPool.KPZDirectedLandscape.TASEP.Poly.Uniqueness
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.Ring

/-! Integer telescoping and the first two anchored primitives. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem virtual_sum_backward_difference_nat (f g : ℤ → ℝ)
    (hdiff : ∀ z, g (z - 1) - g z = f z) (x : ℤ) (k : ℕ) :
    ∑ z ∈ Finset.Ioc x (x + (k : ℤ)), f z = g x - g (x + (k : ℤ)) := by
  induction k with
  | zero => simp only [Int.ofNat_zero, add_zero, Finset.Ioc_self, Finset.sum_empty, sub_self]
  | succ k ih =>
    let u : ℤ := x + ((k + 1 : ℕ) : ℤ)
    have hu : u - 1 = x + (k : ℤ) := by dsimp [u]; omega
    have hsplit : Finset.Ioc x u = insert u (Finset.Ioc x (x + (k : ℤ))) := by
      ext z
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      dsimp [u]
      omega
    change ∑ z ∈ Finset.Ioc x u, f z = g x - g u
    rw [hsplit, Finset.sum_insert, ih, ← hdiff u, hu]
    · ring
    · simp only [Finset.mem_Ioc]
      dsimp [u]
      omega

open Classical in
/-- Summing a backward difference gives the difference of the endpoint values. -/
theorem virtual_sum_backward_difference (f g : ℤ → ℝ)
    (hdiff : ∀ z, g (z - 1) - g z = f z) {x u : ℤ} (hxu : x ≤ u) :
    ∑ z ∈ Finset.Ioc x u, f z = g x - g u := by
  have hu : x + ((u - x).toNat : ℤ) = u := by omega
  simpa only [hu] using virtual_sum_backward_difference_nat f g hdiff x (u - x).toNat

open Classical in
/-- Birth is the constant polynomial, with an anchored inverse backward difference at each
subsequent level. -/
noncomputable def virtualPolynomial {N : ℕ} (i n : Fin N) (z : ℤ) : ℝ :=
  if i ≤ n then
    (Nat.iterate (anchoredDifferenceInverse 0) (n.val - i.val) (fun _ => 1)) z
  else 0

open Classical in
theorem virtual_anchored_one :
    anchoredDifferenceInverse 0 (fun _ => 1) = fun z : ℤ => -(z : ℝ) := by
  apply anchoredDifference_ext
  · rw [anchoredDifferenceInverse_apply_anchor, Int.cast_zero, neg_zero]
  · intro z
    rw [anchoredDifferenceInverse_sub, Int.cast_sub, Int.cast_one]
    ring

open Classical in
theorem virtual_anchored_neg :
    anchoredDifferenceInverse 0 (fun z : ℤ => -(z : ℝ)) = fun z : ℤ => (z : ℝ) * ((z : ℝ) + 1) / 2
      := by
  apply anchoredDifference_ext
  · rw [anchoredDifferenceInverse_apply_anchor]
    norm_num
  · intro z
    rw [anchoredDifferenceInverse_sub, Int.cast_sub, Int.cast_one]
    ring

end KPZDirectedLandscape.TASEP
