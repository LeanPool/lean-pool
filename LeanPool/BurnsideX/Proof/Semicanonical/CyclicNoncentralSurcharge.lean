/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.NoncentralSurcharge

/-! # Threshold-47 noncentral accounting for cyclic greedy cuts -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- At threshold 47, a nonspanning occurrence with less than 31 periods
inside the changed interval has at least 16 periods outside on one side.
There are at most two such occurrences. Each residual boundary charge is
below 47, so their total surcharge is below 2*(47+31)=156. -/
theorem nonspanning_cyclic_boundary_surcharge_lt_156 (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (leftCut rightCut : ℕ)
    (s : Finset ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) × FreeGroup
        (Fin m)))
    (hdata : ∀ p ∈ s, IsMaximalRankOccurrence n r A p.1.1 p.1.2.1 p.1.2.2 ∧
      p.2 ^ n ∈ relators n r ∧ ∃ K : ℕ,
        p.1.2.1 <+: (List.replicate K p.2.toWord).flatten ∧
        (47 : ℚ) * p.2.toWord.length ≤ p.1.2.1.length)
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
    (∀ p ∈ s, cx p < 47 ∧ cz p < 47 ∧ cx p ≤ left p ∧ cz p ≤ right p) →
      s.sum (fun p => cx p + middle p + cz p) < 156 := by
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
    have hcount : 47 * p.2.toWord.length ≤ p.1.2.1.length := by exact_mod_cast hmeasure
    have hmiddle := (hgeometry p hp).1
    have hnospan := (hgeometry p hp).2
    have hposition := hpos p hp
    have hpositive := hapos p hp
    have hparts : p.1.2.1.length = (leftCut - p.1.1.length) +
        (min (p.1.1.length + p.1.2.1.length) rightCut - max p.1.1.length leftCut) +
        (p.1.1.length + p.1.2.1.length - rightCut) := by omega
    by_cases hbefore : p.1.1.length ≤ leftCut
    · have hstop : p.1.1.length + p.1.2.1.length ≤ rightCut := by omega
      omega
    · omega
  have hcharge (p) (hp : p ∈ s) : cx p + middle p + cz p < 78 := by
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
        cx p + middle p + cz p < (47 : ℚ) + 31 + 0 :=
          add_lt_add_of_lt_of_le (add_lt_add hcx hmid) hczZero
        _ = 78 := by norm_num
    · have hlzero : left p = 0 := by
        dsimp only [left]
        rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_div]
      have hcxZero : cx p ≤ 0 := by simpa only [hlzero] using hcxTrace
      calc
        cx p + middle p + cz p < (0 : ℚ) + 31 + 47 :=
          add_lt_add (add_lt_add_of_le_of_lt hcxZero hmid) hcz
        _ = 78 := by norm_num
  by_cases hs : s.Nonempty
  · calc
      s.sum (fun p => cx p + middle p + cz p) < s.sum (fun _ => (78 : ℚ)) :=
        Finset.sum_lt_sum_of_nonempty hs hcharge
      _ = (s.card : ℚ) * 78 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * 78 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by norm_num)
      _ = 156 := by norm_num
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    norm_num

end BurnsideX.Proof
