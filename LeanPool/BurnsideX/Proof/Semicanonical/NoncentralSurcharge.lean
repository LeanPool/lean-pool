/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.Cost
public import LeanPool.BurnsideX.Proof.Turns.CutFamilies

/-! # The 218 surcharge bound away from a retained central occurrence -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- If each selected counted occurrence meets the changed middle in fewer
than 31 periods and cannot span it, the total uncredited surcharge is below
218. The retained central occurrence is deliberately omitted from this family. -/
theorem nonspanning_boundary_surcharge_lt_218 (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (leftCut rightCut : ℕ) (hcuts : leftCut ≤ rightCut)
    (s : Finset ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) × FreeGroup
        (Fin m)))
    (hdata : ∀ p ∈ s, IsMaximalRankOccurrence n r A p.1.1 p.1.2.1 p.1.2.2 ∧
      p.2 ^ n ∈ relators n r ∧ ∃ K : ℕ,
        p.1.2.1 <+: (List.replicate K p.2.toWord).flatten ∧
        (78 : ℚ) * p.2.toWord.length ≤ p.1.2.1.length)
    (hpos : ∀ p ∈ s, leftCut ≤ p.1.1.length + p.1.2.1.length ∧ p.1.1.length ≤ rightCut)
    (hgeometry : ∀ p ∈ s,
      min (p.1.1.length + p.1.2.1.length) rightCut - max p.1.1.length leftCut < 31 *
          p.2.toWord.length ∧
      ¬(p.1.1.length ≤ leftCut ∧ rightCut ≤ p.1.1.length + p.1.2.1.length))
    (cx cz : ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) × FreeGroup
        (Fin m)) → ℚ) :
    let left := fun p : (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m) => ((leftCut - p.1.1.length : ℕ) : ℚ) / p.2.toWord.length;
    let middle := fun p : (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m) => ((min (p.1.1.length + p.1.2.1.length) rightCut -
        max p.1.1.length leftCut : ℕ) : ℚ) / p.2.toWord.length;
    let right := fun p : (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m) => ((p.1.1.length + p.1.2.1.length - rightCut : ℕ) : ℚ) / p.2.toWord.length;
    (∀ p ∈ s, cx p < 78 ∧ cz p < 78 ∧ cx p ≤ left p ∧ cz p ≤ right p) →
      s.sum (fun p => cx p + middle p + cz p) < 218 := by
  classical
  intro left middle right hcharges
  have hapos (p) (hp : p ∈ s) : 0 < p.2.toWord.length :=
    List.length_pos_iff.mpr (fun h =>
      (root_properties_of_pow_mem_relators n r (by omega) hr p.2 (hdata p hp).2.1).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp h))
  have hcard : s.card ≤ 2 := by
    apply long_cut_families_card_le_two m n hm hn hbound r hprev A leftCut rightCut s
      (fun p hp => ⟨(hdata p hp).1, (hdata p hp).2.1,
        (hdata p hp).2.2.choose, (hdata p hp).2.2.choose_spec.1⟩) hpos
    intro p hp
    obtain ⟨_, _, K, _, hmeasure⟩ := hdata p hp
    have hcount : 78 * p.2.toWord.length ≤ p.1.2.1.length := by exact_mod_cast hmeasure
    have hmiddle := (hgeometry p hp).1
    have hposition := hpos p hp
    have hpositive := hapos p hp
    have hparts : p.1.2.1.length = (leftCut - p.1.1.length) +
        (min (p.1.1.length + p.1.2.1.length) rightCut - max p.1.1.length leftCut) +
        (p.1.1.length + p.1.2.1.length - rightCut) := by omega
    omega
  have hcharge (p) (hp : p ∈ s) : cx p + middle p + cz p < 109 := by
    have hmid : middle p < 31 := by
      apply (div_lt_iff₀ (Nat.cast_pos.mpr (hapos p hp))).mpr
      exact_mod_cast (hgeometry p hp).1
    obtain ⟨hcx, hcz, hcxTrace, hczTrace⟩ := hcharges p hp
    have hnospan := (hgeometry p hp).2
    by_cases hbefore : p.1.1.length ≤ leftCut
    · have hstop : p.1.1.length + p.1.2.1.length ≤ rightCut := by omega
      have hrzero : right p = 0 := by
        dsimp only [right]
        rw [Nat.sub_eq_zero_of_le hstop, Nat.cast_zero, zero_div]
      have hczZero : cz p ≤ 0 := by simpa only [hrzero] using hczTrace
      calc
        cx p + middle p + cz p < (78 : ℚ) + 31 + 0 :=
          add_lt_add_of_lt_of_le (add_lt_add hcx hmid) hczZero
        _ = 109 := by norm_num
    · have hlzero : left p = 0 := by
        dsimp only [left]
        rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_div]
      have hcxZero : cx p ≤ 0 := by simpa only [hlzero] using hcxTrace
      calc
        cx p + middle p + cz p < (0 : ℚ) + 31 + 78 :=
          add_lt_add (add_lt_add_of_le_of_lt hcxZero hmid) hcz
        _ = 109 := by norm_num
  by_cases hs : s.Nonempty
  · calc
      s.sum (fun p => cx p + middle p + cz p) < s.sum (fun _ => (109 : ℚ)) :=
        Finset.sum_lt_sum_of_nonempty hs hcharge
      _ = (s.card : ℚ) * 109 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * 109 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by norm_num)
      _ = 218 := by norm_num
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    norm_num

end BurnsideX.Proof

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A one-sided affected occurrence has surcharge below 78+q. When q≤62,
its counted length forces a sixteen-period outside trace, so at most two
such occurrences contribute. This includes the 60-free near-output middle. -/
theorem one_sided_boundary_surcharge_lt (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (leftCut rightCut q : ℕ) (hcuts : leftCut ≤ rightCut) (hq : q ≤ 62)
    (s : Finset ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) × FreeGroup
        (Fin m)))
    (hdata : ∀ p ∈ s, IsMaximalRankOccurrence n r A p.1.1 p.1.2.1 p.1.2.2 ∧
      p.2 ^ n ∈ relators n r ∧ ∃ K : ℕ,
        p.1.2.1 <+: (List.replicate K p.2.toWord).flatten ∧
        (78 : ℚ) * p.2.toWord.length ≤ p.1.2.1.length)
    (hpos : ∀ p ∈ s, leftCut ≤ p.1.1.length + p.1.2.1.length ∧ p.1.1.length ≤ rightCut)
    (hgeometry : ∀ p ∈ s,
      min (p.1.1.length + p.1.2.1.length) rightCut - max p.1.1.length leftCut < q *
          p.2.toWord.length ∧
      (leftCut ≤ p.1.1.length ∨ p.1.1.length + p.1.2.1.length ≤ rightCut))
    (cx cz : ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) × FreeGroup
        (Fin m)) → ℚ) :
    let left := fun p : (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m) => ((leftCut - p.1.1.length : ℕ) : ℚ) / p.2.toWord.length;
    let middle := fun p : (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m) => ((min (p.1.1.length + p.1.2.1.length) rightCut -
        max p.1.1.length leftCut : ℕ) : ℚ) / p.2.toWord.length;
    let right := fun p : (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m) => ((p.1.1.length + p.1.2.1.length - rightCut : ℕ) : ℚ) / p.2.toWord.length;
    (∀ p ∈ s, cx p < 78 ∧ cz p < 78 ∧ cx p ≤ left p ∧ cz p ≤ right p) →
      s.sum (fun p => cx p + middle p + cz p) < 2 * (78 + (q : ℚ)) := by
  classical
  intro left middle right hcharges
  have hapos (p) (hp : p ∈ s) : 0 < p.2.toWord.length :=
    List.length_pos_iff.mpr (fun h =>
      (root_properties_of_pow_mem_relators n r (by omega) hr p.2 (hdata p hp).2.1).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp h))
  have hcard : s.card ≤ 2 := by
    apply long_cut_families_card_le_two m n hm hn hbound r hprev A leftCut rightCut s
      (fun p hp => ⟨(hdata p hp).1, (hdata p hp).2.1,
        (hdata p hp).2.2.choose, (hdata p hp).2.2.choose_spec.1⟩) hpos
    intro p hp
    obtain ⟨_, _, K, _, hmeasure⟩ := hdata p hp
    have hcount : 78 * p.2.toWord.length ≤ p.1.2.1.length := by exact_mod_cast hmeasure
    have hmiddle := (hgeometry p hp).1
    have hside := (hgeometry p hp).2
    have hposition := hpos p hp
    have hpositive := hapos p hp
    have hmul := Nat.mul_le_mul_right p.2.toWord.length hq
    have hparts : p.1.2.1.length = (leftCut - p.1.1.length) +
        (min (p.1.1.length + p.1.2.1.length) rightCut - max p.1.1.length leftCut) +
        (p.1.1.length + p.1.2.1.length - rightCut) := by omega
    rcases hside with hside | hside <;> omega
  have hcharge (p) (hp : p ∈ s) : cx p + middle p + cz p < 78 + (q : ℚ) := by
    have hmid : middle p < (q : ℚ) := by
      apply (div_lt_iff₀ (Nat.cast_pos.mpr (hapos p hp))).mpr
      exact_mod_cast (hgeometry p hp).1
    obtain ⟨hcx, hcz, hcxTrace, hczTrace⟩ := hcharges p hp
    rcases (hgeometry p hp).2 with hafter | hstop
    · have hlzero : left p = 0 := by
        dsimp only [left]
        rw [Nat.sub_eq_zero_of_le hafter, Nat.cast_zero, zero_div]
      have hcxZero : cx p ≤ 0 := by simpa only [hlzero] using hcxTrace
      calc
        cx p + middle p + cz p < (0 : ℚ) + q + 78 :=
          add_lt_add (add_lt_add_of_le_of_lt hcxZero hmid) hcz
        _ = 78 + q := by rw [zero_add, add_comm]
    · have hrzero : right p = 0 := by
        dsimp only [right]
        rw [Nat.sub_eq_zero_of_le hstop, Nat.cast_zero, zero_div]
      have hczZero : cz p ≤ 0 := by simpa only [hrzero] using hczTrace
      calc
        cx p + middle p + cz p < (78 : ℚ) + q + 0 :=
          add_lt_add_of_lt_of_le (add_lt_add hcx hmid) hczZero
        _ = 78 + q := add_zero _
  have hpositive : (0 : ℚ) < 78 + q := add_pos_of_pos_of_nonneg (by norm_num) (Nat.cast_nonneg _)
  by_cases hs : s.Nonempty
  · calc
      s.sum (fun p => cx p + middle p + cz p) < s.sum (fun _ => (78 : ℚ) + q) :=
        Finset.sum_lt_sum_of_nonempty hs hcharge
      _ = (s.card : ℚ) * (78 + q) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (78 + q) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hpositive.le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    exact mul_pos (by norm_num) hpositive

end BurnsideX.Proof
