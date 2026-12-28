/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorCover.Dyadic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Full scalar chord errors from the finite midpoint energy. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

private theorem abs_corScalarDev_le {f : ℝ → ℝ} {a s L : ℝ} (hs : 0 < s) (hL : 0 ≤ L)
    (hf : ∀ x y, |f y - f x| ≤ L * |y - x|) (t : Icc (0 : ℝ) 1) :
    |f (a + t.val * s) - corScalarChord f a s t.val| / s ≤ L := by
  let x := a + t.val * s
  have ht := t.property
  have hxs : 0 ≤ t.val * s := mul_nonneg ht.1 hs.le
  have hxe : t.val * s ≤ s := mul_le_of_le_one_left hs.le ht.2
  have hb₀ : |f x - f a| ≤ L * s := by
    refine (hf _ _).trans ?_
    dsimp only [x]
    rw [add_sub_cancel_left, abs_of_nonneg hxs]
    exact mul_le_mul_of_nonneg_left hxe hL
  have hb₁ : |f x - f (a + s)| ≤ L * s := by
    refine (hf _ _).trans ?_
    have he : x - (a + s) = t.val * s - s := by dsimp [x]; ring
    rw [he, abs_of_nonpos (sub_nonpos.mpr hxe)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hxs]) hL
  have he : f x - corScalarChord f a s t.val =
      (1 - t.val) * (f x - f a) + t.val * (f x - f (a + s)) := by
    rw [corScalarChord]
    ring
  change |f x - corScalarChord f a s t.val| / s ≤ L
  rw [div_le_iff₀ hs, he]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
  calc
    _ ≤ (1 - t.val) * (L * s) + t.val * (L * s) :=
      add_le_add (mul_le_mul_of_nonneg_left hb₀ (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hb₁ ht.1)
    _ = _ := by ring

theorem corScalarError_bounds {f : ℝ → ℝ} {a s L : ℝ} (hs : 0 < s) (hL : 0 ≤ L)
    (hf : ∀ x y, |f y - f x| ≤ L * |y - x|) :
    0 ≤ corScalarError f a s ∧ corScalarError f a s ≤ L := by
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  have hbdd : BddAbove (range fun t : Icc (0 : ℝ) 1 =>
      |f (a + t.val * s) - corScalarChord f a s t.val| / s) :=
    ⟨L, forall_mem_range.mpr (abs_corScalarDev_le hs hL hf)⟩
  exact ⟨(div_nonneg (abs_nonneg _) hs.le).trans (le_ciSup hbdd ⟨0, le_rfl, zero_le_one⟩),
    ciSup_le (abs_corScalarDev_le hs hL hf)⟩

theorem corScalarDev_le_error {f : ℝ → ℝ} {a s L : ℝ} (hs : 0 < s) (hL : 0 ≤ L)
    (hf : ∀ x y, |f y - f x| ≤ L * |y - x|) (t : Icc (0 : ℝ) 1) :
    |f (a + t.val * s) - corScalarChord f a s t.val| / s ≤ corScalarError f a s :=
  le_ciSup ⟨L, forall_mem_range.mpr (abs_corScalarDev_le hs hL hf)⟩ t

private theorem corScalarError_split {f : ℝ → ℝ} {a s L : ℝ} (hs : 0 < s) (hL : 0 ≤ L)
    (hf : ∀ x y, |f y - f x| ≤ L * |y - x|) :
    corScalarError f a s ≤ |corScalarMidpoint f a s| +
      max (corScalarError f a (s / 2)) (corScalarError f (a + s / 2) (s / 2)) / 2 := by
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  apply ciSup_le
  intro t
  have ht := t.property
  have hs' : 0 < s / 2 := by positivity
  let d := corScalarMidpoint f a s
  let e := max (corScalarError f a (s / 2)) (corScalarError f (a + s / 2) (s / 2))
  have combine (v w q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1)
      (hv : |v| / (s / 2) ≤ e) (hw : w / s = v / (s / 2) / 2 + q * d) :
      |w| / s ≤ |d| + e / 2 := by
    rw [← abs_of_pos hs, ← abs_div, hw]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_of_nonneg hq.1, abs_div, abs_div, abs_of_pos hs',
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [div_le_div_of_nonneg_right hv (by norm_num : (0 : ℝ) ≤ 2),
      mul_le_of_le_one_left (abs_nonneg d) hq.2]
  rcases le_total t.val (1 / 2) with h | h
  · let u : Icc (0 : ℝ) 1 := ⟨2 * t.val, by constructor <;> linarith only [ht.1, h]⟩
    refine combine _ _ u.val u.property
      ((corScalarDev_le_error hs' hL hf u).trans (le_max_left _ _)) ?_
    change (f (a + t.val * s) - corScalarChord f a s t.val) / s =
      (f (a + (2 * t.val) * (s / 2)) - corScalarChord f a (s / 2) (2 * t.val)) /
        (s / 2) / 2 + (2 * t.val) * d
    rw [show a + (2 * t.val) * (s / 2) = a + t.val * s by ring]
    simp only [d, corScalarMidpoint, corScalarChord]
    field_simp
    ring
  · let u : Icc (0 : ℝ) 1 := ⟨2 * t.val - 1, by constructor <;> linarith only [ht.2, h]⟩
    refine combine _ _ (1 - u.val) ⟨sub_nonneg.mpr u.property.2, by linarith only [u.property.1]⟩
      ((corScalarDev_le_error hs' hL hf u).trans (le_max_right _ _)) ?_
    change (f (a + t.val * s) - corScalarChord f a s t.val) / s =
      (f (a + s / 2 + (2 * t.val - 1) * (s / 2)) -
        corScalarChord f (a + s / 2) (s / 2) (2 * t.val - 1)) /
        (s / 2) / 2 + (1 - (2 * t.val - 1)) * d
    rw [show a + s / 2 + (2 * t.val - 1) * (s / 2) = a + t.val * s by ring]
    simp only [d, corScalarMidpoint, corScalarChord]
    rw [show a + s / 2 + s / 2 = a + s by ring]
    field_simp
    ring

private theorem corScalarError_sq_le {f : ℝ → ℝ} {a s L : ℝ} (hs : 0 < s) (hL : 0 ≤ L)
    (hf : ∀ x y, |f y - f x| ≤ L * |y - x|) :
    corScalarError f a s ^ 2 ≤ 3 * corScalarMidpoint f a s ^ 2 +
      (3 / 8) * (corScalarError f a (s / 2) ^ 2 +
        corScalarError f (a + s / 2) (s / 2) ^ 2) := by
  have hb := pow_le_pow_left₀ (corScalarError_bounds (a := a) hs hL hf).1
    (corScalarError_split (a := a) hs hL hf) 2
  rcases le_total (corScalarError f a (s / 2)) (corScalarError f (a + s / 2) (s / 2))
      with h | h
  · rw [max_eq_right h] at hb
    nlinarith only [hb, sq_nonneg (corScalarError f a (s / 2)),
      sq_nonneg (2 * |corScalarMidpoint f a s| - corScalarError f (a + s / 2) (s / 2) / 2),
      sq_abs (corScalarMidpoint f a s)]
  · rw [max_eq_left h] at hb
    nlinarith only [hb, sq_nonneg (corScalarError f (a + s / 2) (s / 2)),
      sq_nonneg (2 * |corScalarMidpoint f a s| - corScalarError f a (s / 2) / 2),
      sq_abs (corScalarMidpoint f a s)]

/-- A finite sum over any initial segment of the dyadic levels controls the squared full chord
errors. The split estimate absorbs the next-level averages with factor `3/4`. -/
theorem cor_dyadic_error_sum_le {f : ℝ → ℝ} {n L : ℝ} (hn : 0 < n) (hL : 0 ≤ L)
    (hf : ∀ x y, |f y - f x| ≤ L * |y - x|) (J : ℕ) :
    let s := corDyadicScale n
    ∑ j ∈ Finset.range J, corDyadicAverage j
        (fun i => corScalarError f (i * s j) (s j) ^ 2) ≤ 6 * L ^ 2 := by
  dsimp only
  let s := corDyadicScale n
  let E (j : ℕ) := corDyadicAverage j (fun i => corScalarError f (i * s j) (s j) ^ 2)
  let D (j : ℕ) := corDyadicAverage j (fun i => corScalarMidpoint f (i * s j) (s j) ^ 2)
  have he (j : ℕ) : E j ≤ 3 * D j + (3 / 4) * E (j + 1) := by
    dsimp only [E, D]
    rw [corDyadicAverage_succ, ← corDyadicAverage_mul, ← corDyadicAverage_mul,
      ← corDyadicAverage_add]
    apply corDyadicAverage_le
    intro i _
    dsimp only [s]
    rw [(cor_dyadic_child_coords n j i).1, (cor_dyadic_child_coords n j i).2,
      corDyadicScale_succ]
    have h := corScalarError_sq_le (a := i * s j) (corDyadicScale_pos hn j) hL hf
    exact h.trans_eq (by ring)
  have hsum : ∑ j ∈ Finset.range J, E j ≤
      3 * (∑ j ∈ Finset.range J, D j) + (3 / 4) * (∑ j ∈ Finset.range J, E (j + 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => he j
  have hd : ∑ j ∈ Finset.range J, D j ≤ L ^ 2 / 4 := cor_dyadic_midpoint_sum_le hn hf J
  have he0 : 0 ≤ E 0 := by
    rw [← corDyadicAverage_const 0 (0 : ℝ)]
    exact corDyadicAverage_le _ fun i _ => sq_nonneg _
  have heJ : E J ≤ L ^ 2 := by
    rw [← corDyadicAverage_const J (L ^ 2)]
    apply corDyadicAverage_le
    intro i _
    obtain ⟨h0, htop⟩ := corScalarError_bounds (a := i * s J) (corDyadicScale_pos hn J) hL hf
    exact pow_le_pow_left₀ h0 htop 2
  have htel := Finset.sum_range_sub E J
  rw [Finset.sum_sub_distrib] at htel
  change ∑ j ∈ Finset.range J, E j ≤ _
  linarith only [hsum, hd, he0, heJ, htel]

end FPPLattice
