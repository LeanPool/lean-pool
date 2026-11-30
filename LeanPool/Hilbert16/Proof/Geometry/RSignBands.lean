/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SamplingSigns

/-! Signs of the source product on all height bands, source §2.3, lines 217–222.
DAG node `G04B_RSignBands`. -/

@[expose] public section

noncomputable section
namespace Hilbert16.SamplingData
open ChebyshevData

/-- A root row makes the source product zero, directly from its defining product. -/
theorem R_at_level (s : ℕ) (i : Fin (2 * s)) : (R s).eval (level s i) = 0 := by
  classical
  simp only [R, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

/-- Between the two roots of one consecutive pair, that pair is negative and every
other pair is positive. Source §2.3, line 219. -/
theorem R_negative_in_band (s : ℕ) (hs : 2 ≤ s) (i : Fin s) (y : ℝ)
    (hy : level s ⟨2 * i.val, by omega⟩ < y ∧
      y < level s ⟨2 * i.val + 1, by omega⟩) : (R s).eval y < 0 := by
  classical
  have hm := (heightControl s hs).2.2.2.2.2.2.2.1
  rw [R_eval_pairs, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  apply mul_neg_of_neg_of_pos
  · exact mul_neg_of_pos_of_neg (sub_pos.mpr hy.1) (sub_neg.mpr hy.2)
  · apply Finset.prod_pos
    intro j hj
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with hlt | hgt
    · have h0 := hm (show (⟨2*j.val, by omega⟩ : Fin (2*s)) <
          ⟨2*i.val, by omega⟩ from by change 2*j.val < 2*i.val; omega)
      have h1 := hm (show (⟨2*j.val+1, by omega⟩ : Fin (2*s)) <
          ⟨2*i.val, by omega⟩ from by change 2*j.val+1 < 2*i.val; omega)
      exact mul_pos (by linarith [hy.1]) (by linarith [hy.1])
    · have h0 := hm (show (⟨2*i.val+1, by omega⟩ : Fin (2*s)) <
          ⟨2*j.val, by omega⟩ from by change 2*i.val+1 < 2*j.val; omega)
      have h1 := hm (show (⟨2*i.val+1, by omega⟩ : Fin (2*s)) <
          ⟨2*j.val+1, by omega⟩ from by change 2*i.val+1 < 2*j.val+1; omega)
      exact mul_pos_of_neg_of_neg (by linarith [hy.2]) (by linarith [hy.2])

/-- A negative product has a negative paired factor, which places the height in
one of the A bands. Together with the preceding lemma this is exact sign classification. -/
theorem R_negative_iff_band (s : ℕ) (hs : 2 ≤ s) (y : ℝ) :
    (R s).eval y < 0 ↔ ∃ i : Fin s,
      level s ⟨2 * i.val, by omega⟩ < y ∧
        y < level s ⟨2 * i.val + 1, by omega⟩ := by
  constructor
  · intro h
    have hm := (heightControl s hs).2.2.2.2.2.2.2.1
    rw [R_eval_pairs] at h
    have hex : ∃ i : Fin s,
        (y - level s ⟨2 * i.val, by omega⟩) *
          (y - level s ⟨2 * i.val + 1, by omega⟩) < 0 := by
      by_contra! hn
      exact (not_le_of_gt h) (Finset.prod_nonneg (fun i _ ↦ hn i))
    obtain ⟨i, hi⟩ := hex
    have hord := hm (show (⟨2*i.val, by omega⟩ : Fin (2*s)) <
      ⟨2*i.val+1, by omega⟩ from by simp)
    refine ⟨i, ?_⟩
    rcases mul_neg_iff.mp hi with h | h <;> constructor <;> linarith
  · rintro ⟨i, hi⟩
    exact R_negative_in_band s hs i y hi

/-- A positive product lies below all pairs, above all pairs, or between adjacent
pairs. Source §2.3, line 220. Choose the first pair whose upper endpoint exceeds y;
positivity excludes its A interval, and minimality places y above the previous pair. -/
theorem R_positive_bands (s : ℕ) (hs : 2 ≤ s) (y : ℝ) (hy : 0 < (R s).eval y) :
    y < level s ⟨0, by omega⟩ ∨
    level s ⟨2 * s - 1, by omega⟩ < y ∨
    ∃ i : Fin (s - 1), level s ⟨2*i.val+1, by omega⟩ < y ∧
      y < level s ⟨2*i.val+2, by omega⟩ := by
  classical
  have hne (i : Fin (2*s)) : y ≠ level s i := by
    intro h
    rw [h, R_at_level] at hy
    exact (lt_irrefl 0) hy
  let t := Finset.univ.filter (fun i : Fin s ↦ y < level s ⟨2*i.val+1, by omega⟩)
  by_cases ht : t.Nonempty
  · let j := t.min' ht
    have hj : y < level s ⟨2*j.val+1, by omega⟩ :=
      (Finset.mem_filter.mp (Finset.min'_mem t ht)).2
    have hlo : y < level s ⟨2*j.val, by omega⟩ := by
      by_contra! hh
      have hlt := lt_of_le_of_ne hh (Ne.symm (hne ⟨2*j.val, by omega⟩))
      exact (not_lt_of_gt hy) (R_negative_in_band s hs j y ⟨hlt, hj⟩)
    by_cases hj0 : j.val = 0
    · left
      simpa only [hj0, Nat.mul_zero] using hlo
    · right; right
      let i : Fin (s - 1) := ⟨j.val - 1, by omega⟩
      have hprev : level s ⟨2*i.val+1, by omega⟩ < y := by
        by_contra! hh
        have hlt : y < level s ⟨2*i.val+1, by omega⟩ :=
          lt_of_le_of_ne hh (hne _)
        have hmem : (⟨i.val, by omega⟩ : Fin s) ∈ t :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hmin := Finset.min'_le t _ hmem
        change j.val ≤ i.val at hmin
        dsimp [i] at hmin
        omega
      refine ⟨i, hprev, ?_⟩
      convert hlo using 1
      congr 2
      dsimp [i]
      omega
  · right; left
    have hn : ¬ y < level s ⟨2*(s-1)+1, by omega⟩ := by
      intro h
      apply ht
      exact ⟨⟨s-1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    have heq : 2*(s-1)+1 = 2*s-1 := by omega
    simp only [heq] at hn
    exact lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm (hne _))

end Hilbert16.SamplingData
