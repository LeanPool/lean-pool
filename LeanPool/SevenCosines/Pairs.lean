/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.Gold
public import LeanPool.SevenCosines.Nine
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Counting pairs of roots of unity from cosine solutions -/

@[expose] public section

namespace Sept
noncomputable section
open Real

theorem root_cos {z : ℂ} (h : Root z) : ∃ t ∈ C, tr z = 2 * (t : ℂ) := by
  obtain ⟨n, hn, hz⟩ := h
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨k, -, hk⟩ := (Complex.isPrimitiveRoot_exp n hn.ne').eq_pow_of_pow_eq_one hz
  let q := (k : ℚ) / n
  refine ⟨Real.cos (2 * π * q), ⟨q, rfl⟩, ?_⟩
  have H : z = Complex.exp (((2 * π * (q : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [← hk, ← Complex.exp_natCast_mul]
    unfold q; push_cast
    congr 1; ring
  rw [H, Complex.ofReal_cos]
  unfold tr
  rw [← Complex.exp_neg]
  unfold Complex.cos
  rw [neg_mul]
  ring

/-- Roots of unity whose traces equal twice the given real value. -/
def fiber (t : ℝ) := {z : ℂ | Root z ∧ tr z = 2 * (t : ℂ)}
/-- The Cartesian product of root-of-unity trace fibers over a point on the affine line. -/
def block (a b t : ℝ) := fiber t ×ˢ fiber (a + b * t)

theorem Root.nz {z : ℂ} (h : Root z) : z ≠ 0 := by
  obtain ⟨n, hn, hz⟩ := h
  rintro rfl
  simp [hn.ne'] at hz

theorem fiber_card {t : ℝ} (ht : t ∈ C) :
    (fiber t).encard = if |t| = 1 then 1 else 2 := by
  obtain ⟨z, hz, h⟩ := cos_root ht
  have hn := hz.nz
  have H : fiber t = {z, z⁻¹} := by
    ext w
    change (Root w ∧ tr w = _) ↔ w = z ∨ w = z⁻¹
    constructor
    · rintro ⟨hw, he⟩
      have hw' := hw.nz
      rw [← h] at he
      unfold tr at he
      have hzero : (w - z) * (w - z⁻¹) = 0 := by
        field_simp at he ⊢
        linear_combination he
      simpa only [mul_eq_zero, sub_eq_zero] using hzero
    · rintro (rfl | rfl)
      · exact ⟨hz, h⟩
      · obtain ⟨n, hn, hp⟩ := hz
        exact ⟨⟨n, hn, by simp [inv_pow, hp]⟩, by simpa [tr, add_comm] using h⟩
  have he : z = z⁻¹ ↔ |t| = 1 := by
    have H2 : z = z⁻¹ ↔ z ^ 2 = 1 := by
      rw [← one_div, eq_div_iff hn, sq]
    rw [H2, sq_eq_one_iff]
    unfold tr at h
    constructor
    · intro he
      rcases he with he|he <;> rw [he] at h <;> simp only [inv_one, inv_neg] at h
      · have : t = 1 := by apply Complex.ofReal_injective; push_cast; linear_combination -h / 2
        simp [this]
      · have : t = -1 := by apply Complex.ofReal_injective; push_cast; linear_combination -h / 2
        simp [this]
    · intro he
      have he' : (t : ℂ) ^ 2 = 1 := by
        have hsq : t ^ 2 = 1 := by rw [← sq_abs, he, one_pow]
        exact_mod_cast hsq
      have H3 : (z ^ 2 - 1) ^ 2 = 0 := by
        field_simp at h
        linear_combination (z ^ 2 + 1 + 2 * t * z) * h + 4 * z ^ 2 * he'
      exact sq_eq_one_iff.mp (sub_eq_zero.mp (sq_eq_zero_iff.mp H3))
  rw [H]
  split
  · rename_i hzz
    rw [← he.mpr hzz]; simp
  · exact Set.encard_pair (mt he.mp ‹_›)

theorem pair_union (a b : ℝ) :
    pairs a b = ⋃ t ∈ solutions a b, block a b t := by
  ext ⟨w, z⟩
  rw [Set.mem_iUnion]
  simp only [Set.mem_iUnion, block, fiber, Set.mem_prod, Set.mem_ofPred_eq, pairs, solutions]
  constructor
  · rintro ⟨hw, hz, h⟩
    obtain ⟨t, ht, he⟩ := root_cos hw
    obtain ⟨v, hv, hv'⟩ := root_cos hz
    have H : a + b * t = v := by
      apply Complex.ofReal_injective
      push_cast
      rw [he, hv'] at h
      linear_combination -h / 2
    exact ⟨t, ⟨ht, H.symm ▸ hv⟩, ⟨hw, he⟩, hz, by rw [H, hv']⟩
  · rintro ⟨t, -, ⟨hw, he⟩, hz, hz'⟩
    refine ⟨hw, hz, ?_⟩
    rw [he, hz']; push_cast; ring

theorem pairs_upper {a b : ℝ} (hab : a * b ≠ 0) :
    (pairs a b).encard ≤ 4 * (solutions a b).encard := by
  classical
  have H : (solutions a b).Finite := Set.finite_of_encard_le_coe (k := 9) (realNine hab)
  rw [pair_union, H.encard_eq_coe_toFinset_card]
  conv_lhs => rw [← H.coe_toFinset]
  apply le_trans (Finset.set_encard_biUnion_le H.toFinset (block a b))
  calc
    _ ≤ ∑ _ ∈ H.toFinset, (4 : ℕ∞) := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨h1, h2⟩ := H.mem_toFinset.mp ht
      rw [block, Set.encard_prod, fiber_card h1, fiber_card h2]
      split <;> split <;> norm_num
    _ = _ := by simp [mul_comm]

theorem special_pairs_lower {a b : ℝ} (hab : a * b ≠ 0) (h : Special a b) :
    26 ≤ (pairs a b).encard := by
  obtain ⟨x, hx, hxy, h0, h1⟩ := witnesses (left_ne_zero_of_mul hab) (right_ne_zero_of_mul hab) h
  have H : (⋃ i : Fin 7, block a b (x i)) ⊆ pairs a b := by
    rw [pair_union]
    exact Set.iUnion_subset fun i ↦ Set.subset_iUnion₂_of_subset (x i) (hxy i) (Set.Subset.refl _)
  have D : Pairwise (fun i j ↦ Disjoint (block a b (x i)) (block a b (x j))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hp hq
    have e : 2 * (x i : ℂ) = 2 * (x j : ℂ) := hp.1.2.symm.trans hq.1.2
    exact hij (hx (Complex.ofReal_injective (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) e)))
  apply le_trans _ (Set.encard_le_encard H)
  rw [Set.encard_iUnion_of_finite (s := fun i ↦ block a b (x i)) D,
      finsum_eq_sum_of_fintype]
  have F (i : Fin 7) : (block a b (x i)).encard = if i = 0 then 2 else 4 := by
    rw [block, Set.encard_prod, fiber_card (hxy i).1, fiber_card (hxy i).2]
    by_cases hi : i = 0
    · subst i
      rcases h0 with h0|h0 <;> simp [h0.1, h0.2]
    · norm_num [hi, (h1 i hi).1, (h1 i hi).2]
  simp_rw [F]
  norm_num [Fin.sum_univ_succ]

end
end Sept
