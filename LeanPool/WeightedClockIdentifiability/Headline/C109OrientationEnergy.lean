/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Positive energy for the C109 path orientation equations

This formalizes the finite path-block argument in Appendix B.3 of C109 v0.4.
-/

open scoped BigOperators

@[expose] public section

namespace C109OrientationEnergy

variable {ι : Type*}

/-- The skew change caused by flipping an unordered pair. -/
def swapEntry (swap : ι → ι → Prop) [DecidableRel swap]
    (v : ι → ℝ) (i j : ι) : ℝ :=
  if swap i j then v i - v j else 0

private theorem swapEntry_antisymm (swap : ι → ι → Prop) [DecidableRel swap]
    (hs : ∀ ⦃i j⦄, swap i j → swap j i) (v : ι → ℝ) (i j : ι) :
    swapEntry swap v j i = -swapEntry swap v i j := by
  by_cases h : swap i j
  · simp [swapEntry, h, hs h, neg_sub]
  · have hj : ¬ swap j i := fun hj => h (hs hj)
    simp [swapEntry, h, hj]

variable [Fintype ι]

private theorem swap_quadratic_zero (swap : ι → ι → Prop) [DecidableRel swap]
    (hs : ∀ ⦃i j⦄, swap i j → swap j i) (v x : ι → ℝ) :
    (∑ i, x i * ∑ j, swapEntry swap v i j * x j) = 0 := by
  simp only [Finset.mul_sum]
  let f := fun i j => x i * (swapEntry swap v i j * x j)
  change (∑ i, ∑ j, f i j) = 0
  have hneg : (∑ i, ∑ j, f j i) = -(∑ i, ∑ j, f i j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [f]
    rw [swapEntry_antisymm swap hs v i j]
    ring
  rw [Finset.sum_comm] at hneg
  linear_combination hneg / 2

private theorem no_swap_of_positive_kernel (swap : ι → ι → Prop) [DecidableRel swap]
    (hs : ∀ ⦃i j⦄, swap i j → swap j i) (hirr : ∀ i, ¬ swap i i) (v w : ι → ℝ)
    (hv : Function.Injective v)
    (hw : ∀ i, 0 < w i) (hzero : ∀ i, (∑ j, swapEntry swap v i j * w j) = 0) :
    ∀ i j, ¬ swap i j := by
  classical
  intro u z huz
  let support := Finset.univ.filter fun i => ∃ j, swap i j
  have hsupport : support.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, huz⟩⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image support v hsupport
  obtain ⟨j, hij⟩ := (Finset.mem_filter.mp hi).2
  have hpos : 0 < ∑ k, swapEntry swap v i k * w k := by
    have hdiff (k : ι) (hik : swap i k) : 0 < v i - v k := by
      have hk : k ∈ support := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hs hik⟩
      have hne : k ≠ i := by
        intro he
        subst k
        exact hirr i hik
      exact sub_pos.mpr (lt_of_le_of_ne (hmax k hk) (fun he => hne (hv he)))
    apply Finset.sum_pos'
    · intro k _
      by_cases hik : swap i k
      · simpa [swapEntry, hik] using (mul_pos (hdiff k hik) (hw k)).le
      · simp [swapEntry, hik]
    · exact ⟨j, Finset.mem_univ _, by
        simpa [swapEntry, hij] using mul_pos (hdiff j hij) (hw j)⟩
  exact (ne_of_gt hpos) (hzero i)

/-- The homogeneous equations force the path coordinates. At nonzero scale
the orientation has no flipped pair. This also applies at scale one. -/
theorem homogeneous_path_rigidity (swap : ι → ι → Prop) [DecidableRel swap]
    (hs : ∀ ⦃i j⦄, swap i j → swap j i) (hirr : ∀ i, ¬ swap i i)
    (v d x : ι → ℝ) (hv : Function.Injective v) (hd : ∀ i, 0 < d i)
    (scale c s : ℝ) (hc : c ≠ 0)
    (hTotal : c * (∑ i, (d i)⁻¹) = s) (hMass : (∑ i, x i) = scale * s)
    (hSystem : ∀ i, d i * x i + (∑ j, swapEntry swap v i j * x j) = scale * c) :
    (∀ i, x i = scale * c * (d i)⁻¹) ∧ (scale ≠ 0 → ∀ i j, ¬ swap i j) := by
  let a := scale * c
  let w := fun i => (d i)⁻¹
  have hInv (i : ι) : d i * w i = 1 := mul_inv_cancel₀ (ne_of_gt (hd i))
  have hm : (∑ i, x i) = a * ∑ i, w i := by rw [hMass, mul_assoc, hTotal]
  have hEnergy : (∑ i, d i * (x i)^2) = a * ∑ i, x i := by
    calc
      _ = ∑ i, (a * x i - x i * ∑ j, swapEntry swap v i j * x j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        linear_combination x i * hSystem i
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, swap_quadratic_zero swap hs, sub_zero]
  have hExpand (i : ι) :
      d i * (x i - a * w i)^2 = d i * (x i)^2 - (2 * a) * x i + a^2 * w i := by
    linear_combination (-(2 * a) * x i + a^2 * w i) * hInv i
  have hSquares : (∑ i, d i * (x i - a * w i)^2) = 0 := by
    simp only [hExpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hEnergy, hm]
    ring
  have hnonneg (i : ι) : 0 ≤ d i * (x i - a * w i)^2 :=
    mul_nonneg (hd i).le (sq_nonneg _)
  have hx (i : ι) : x i = a * w i := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnonneg j).mp
      hSquares i (Finset.mem_univ i)
    by_contra h
    exact (ne_of_gt (mul_pos (hd i) (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))) hz
  refine ⟨hx, fun hs0 => ?_⟩
  have ha : a ≠ 0 := mul_ne_zero hs0 hc
  have hzero (i : ι) : (∑ j, swapEntry swap v i j * w j) = 0 := by
    have h := hSystem i
    simp_rw [hx, mul_left_comm (d i) a, hInv i, mul_one,
      mul_left_comm (swapEntry swap v i _) a, ← Finset.mul_sum] at h
    have he : a * (∑ j, swapEntry swap v i j * w j) = 0 := by linear_combination h
    exact (mul_eq_zero.mp he).resolve_left ha
  exact no_swap_of_positive_kernel swap hs hirr v w hv (fun i => inv_pos.mpr (hd i)) hzero

end C109OrientationEnergy

end
