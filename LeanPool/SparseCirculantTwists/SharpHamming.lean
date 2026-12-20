/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.SharpModes

/-! A centered coordinate cut is a negative direction. -/

@[expose] public section

noncomputable section

namespace Twist.Sharp
variable {p k m : ℕ} [NeZero p] [NeZero m]

/-- Center a function by subtracting its arithmetic mean. -/
def centered {V : Type} [Fintype V] (f : V → ℝ) (x : V) :=
  f x - (∑ u, f u) / Fintype.card V

theorem sum_centered {V : Type} [Fintype V] [Nonempty V] (f : V → ℝ) :
    ∑ x, centered f x = 0 := by
  simp only [centered, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_div_cancel₀ _ (by positivity : (Fintype.card V : ℝ) ≠ 0), sub_self]

theorem centered_sub {V : Type} [Fintype V] (f : V → ℝ) (x y : V) :
    centered f x - centered f y = f x - f y := by
  unfold centered
  ring

/-- Indicator of the zero slice of the ith coordinate. -/
def slice (i : Fin k) (u : Cube p k) : ℝ := if u i = 0 then 1 else 0

theorem slice_pos (i : Fin k) : 0 < ∑ u : Cube p k, slice i u := by
  refine Finset.sum_pos' (fun u _ => ?_) ⟨0, Finset.mem_univ _, ?_⟩
  · unfold slice
    split <;> norm_num
  · simp [slice]

private theorem slice_jump (i : Fin k) (a : ZMod p) (ha : a ≠ 0) :
    (∑ u : Cube p k, (centered (slice i) u - centered (slice i) (u - axis i a)) ^ 2) =
      2 * ∑ u : Cube p k, slice i u := by
  have h (u : Cube p k) :
      (centered (slice i) u - centered (slice i) (u - axis i a)) ^ 2 =
        slice i u + slice i (u - axis i a) := by
    rw [centered_sub]
    simp only [slice, Pi.sub_apply, axis_same]
    by_cases hu : u i = 0
    · simp [hu, ha]
    rw [ite_eq_right hu]
    split <;> norm_num
  simp_rw [h]
  rw [Finset.sum_add_distrib, two_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight (axis i a)) _ _ (fun _ => rfl)

/-- For an active coordinate the negative curvature is exactly minus
the size of its zero slice. -/
theorem form_slice {χ : Cube p k →+ ZMod m} {i : Fin k} (hi : line χ i ≠ 0) :
    form (cayley (jumps p k)) (charAngle χ) (centered (slice i)) =
      -∑ u : Cube p k, slice i u := by
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  rw [form_sum, jumps, Finset.sum_image axis_injOn, Finset.sum_product, Finset.sum_eq_single i]
  · have he : ∑ a ∈ Finset.univ.erase (0 : ZMod p), Real.cos (charAngle (line χ i) a) = -1 := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), sum_cos hi]
      simp [charAngle, angle]
    calc
      _ = ∑ a ∈ Finset.univ.erase (0 : ZMod p),
          Real.cos (charAngle (line χ i) a) * (2 * ∑ u : Cube p k, slice i u) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [slice_jump i a (Finset.mem_erase.mp ha).1]
            rfl
      _ = _ := by rw [← Finset.sum_mul, he]; ring
  · intro j _ hji
    apply Finset.sum_eq_zero
    intro a _
    have he (u : Cube p k) : centered (slice i) u - centered (slice i) (u - axis j a) = 0 := by
      simp [centered_sub, slice, axis_ne (Ne.symm hji)]
    simp only [he, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, mul_zero]
  · simp

/-- All nontrivial characters have a strictly negative transverse direction. -/
theorem negative_direction {χ : Cube p k →+ ZMod m} (hχ : χ ≠ 0) :
    ∃ x : Cube p k → ℝ, x ≠ 0 ∧ ∑ u, x u = 0 ∧
        form (cayley (jumps p k)) (charAngle χ) x < 0 := by
  obtain ⟨i, hi⟩ := exists_active hχ
  let x : Cube p k → ℝ := centered (slice i)
  have h : form (cayley (jumps p k)) (charAngle χ) x < 0 :=
    (form_slice hi).trans_lt (neg_lt_zero.mpr (slice_pos i))
  refine ⟨x, ?_, sum_centered _, h⟩
  intro e
  rw [e] at h
  simp [form] at h

theorem hamming_no_stable {χ : Cube p k →+ ZMod m} (hχ : χ ≠ 0) :
    ¬CharStable (jumps p k) χ := by
  obtain ⟨x, hx, hs, ht⟩ := negative_direction hχ
  exact fun h => not_le_of_gt ht (h x hx hs).le

end Twist.Sharp
