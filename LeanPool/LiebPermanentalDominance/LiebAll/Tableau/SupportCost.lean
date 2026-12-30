/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MomentNat

/-!
# Selecting an extraction order for a support

Stop when the mean-support cutoff reaches the requested support, or at the
smallest order in the interval. Compare the resulting fraction with the hook
bound by integer cross multiplication. Only feasibility of the order matters.
-/

public section

namespace Lieb.Tableau

variable {n lo hi s k l : ℕ}

/-- Search at most `fuel` subsequent orders. -/
@[expose] def seekPivot (lo hi s A U G l : ℕ) : ℕ → ℕ → ℕ
  | k, 0 => k
  | k, fuel + 1 =>
    let r := rateNat lo hi s A U G k
    if (k + 1) * r.1 < l * (r.1 + r.2) then seekPivot lo hi s A U G l (k + 1) fuel else k

theorem seekPivot_bounds (lo hi s A U G l k fuel : ℕ) :
    k ≤ seekPivot lo hi s A U G l k fuel ∧ seekPivot lo hi s A U G l k fuel ≤ k + fuel := by
  induction fuel generalizing k with
  | zero => simp [seekPivot]
  | succ fuel ih =>
    rw [seekPivot]
    dsimp only
    split
    · have := ih (k + 1)
      omega
    · omega

/-- Choose the smaller of two fractions. -/
@[expose] def minRatio (a b : ℕ × ℕ) : ℕ × ℕ :=
  if a.1 * b.2 ≤ b.1 * a.2 then a else b

theorem minRatio_sound (a b : ℕ × ℕ) {x : ℝ} (ha : 0 < a.2) (hb : 0 < b.2)
    (hxa : x ≤ ratio a) (hxb : x ≤ ratio b) :
    0 < (minRatio a b).2 ∧ x ≤ ratio (minRatio a b) := by
  unfold minRatio
  split
  · exact ⟨ha, hxa⟩
  · exact ⟨hb, hxb⟩

/-- Numerator and denominator of a support bound. The short-support input
`E` is used throughout propagation. Above `lo` the hook bound is used alone. -/
@[expose] def supportCost (lo hi H s A U G : ℕ) (E hook : ℕ → ℕ × ℕ) (l : ℕ) : ℕ × ℕ :=
  if l ≤ lo then
    let k := seekPivot lo hi s A U G l l (lo - l)
    minRatio (momentNat lo hi H s A U G E k - s, s * k.descFactorial l) (hook l)
  else hook l

theorem supportCost_pos (lo hi H s A U G : ℕ) (E hook : ℕ → ℕ × ℕ) (l : ℕ) (hs : 0 < s)
    (hh : 0 < (hook l).2) : 0 < (supportCost lo hi H s A U G E hook l).2 := by
  have hl := (seekPivot_bounds lo hi s A U G l l (lo - l)).1
  unfold supportCost
  split
  · unfold minRatio
    dsimp only
    split
    · exact Nat.mul_pos hs (Nat.descFactorial_pos.2 hl)
    · exact hh
  · exact hh

theorem supportMass_le_nat (p : Nat.Partition n) (hlo : lo ≤ n) (hhi : n ≤ hi)
    (hk : k ≤ lo) (hl : l ≤ k) (hpos : 0 < l)
    (hs : 0 < s) (A U G H : ℕ)
    (hcap : ∀ x ∈ (YoungDiagram.ofPartition p).cells,
      ((x.2 : ℝ) - x.1) ^ 2 ≤ A / (s : ℝ) * n)
    (hU : contentSq p ≤ U / (s : ℝ) * (n : ℝ) ^ 2)
    (hG : G / (s : ℝ) * (n : ℝ) ^ 3 ≤ (contentSum p : ℝ) ^ 2)
    (E : ℕ → ℕ × ℕ) (hE : ∀ j ≤ H, 0 < (E j).2) (he : ∀ j ≤ H, mass p j ≤ ratio (E j)) :
    supportMass p (hl.trans (hk.trans hlo)) ≤
      ratio (momentNat lo hi H s A U G E k - s, s * k.descFactorial l) := by
  have h := moment_le_nat p hlo hhi hk hs A U G H hcap hU hG E hE he
  refine (supportMass_le p (hk.trans hlo) hl hpos).trans ?_
  have hs' : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have hf : (0 : ℝ) < k.descFactorial l := Nat.cast_pos.2 (Nat.descFactorial_pos.2 hl)
  simp only [ratio, Nat.cast_mul]
  rw [le_div_iff₀ (mul_pos hs' hf), ← mul_assoc, mul_comm _ (s : ℝ), mul_assoc, div_mul_cancel₀ _
    hf.ne']
  have ht : (momentNat lo hi H s A U G E k : ℝ) - s ≤
      ((momentNat lo hi H s A U G E k - s : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, ← Nat.cast_add]
    exact Nat.cast_le.2 (by omega)
  exact le_trans (by linarith only [h]) ht

theorem supportCost_sound (p : Nat.Partition n) (hlo : lo ≤ n) (hhi : n ≤ hi)
    (hl : l ≤ n) (hpos : 0 < l) (hs : 0 < s) (A U G H : ℕ)
    (hcap : ∀ x ∈ (YoungDiagram.ofPartition p).cells,
      ((x.2 : ℝ) - x.1) ^ 2 ≤ A / (s : ℝ) * n)
    (hU : contentSq p ≤ U / (s : ℝ) * (n : ℝ) ^ 2)
    (hG : G / (s : ℝ) * (n : ℝ) ^ 3 ≤ (contentSum p : ℝ) ^ 2)
    (E : ℕ → ℕ × ℕ) (hE : ∀ j ≤ H, 0 < (E j).2) (he : ∀ j ≤ H, mass p j ≤ ratio (E j))
    (hook : ℕ → ℕ × ℕ) (hh : 0 < (hook l).2) (hhook : supportMass p hl ≤ ratio (hook l)) :
    supportMass p hl ≤ ratio (supportCost lo hi H s A U G E hook l) := by
  unfold supportCost
  split
  · rename_i hll
    obtain ⟨hk, hu⟩ := seekPivot_bounds lo hi s A U G l l (lo - l)
    rw [Nat.add_sub_of_le hll] at hu
    have hb := supportMass_le_nat p hlo hhi hu hk hpos hs A U G H hcap hU hG E hE he
    exact (minRatio_sound _ _ (Nat.mul_pos hs (Nat.descFactorial_pos.2 hk)) hh hb hhook).2
  · exact hhook

end Lieb.Tableau
