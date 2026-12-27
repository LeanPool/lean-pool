/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DefectBoundState.Existence

/-!
# Defect bound state: localization

Candidate model only. Claims only what Lean proves.

Squared amplitude at site `n` is `A^2 * (r^2)^n`, so every localization
quantity is a geometric sum at `q = r * r ∈ [0, 1)`. This module proves
the normalization sum in closed form `totalEnergy = A^2 / (1 - r^2)` as
within-plus-tail at every radius, the exact tail fraction `(r^2) ^ N`
outside radius `N` with exponential suppression bounds, the mean-
position localization length bound `q / (1 - q)` for every finite radius
from the moment sum, the defect-site weight `1 - r^2` and inverse
participation ratio `(1 - r^2) / (1 + r^2)`, and strong-defect
consequences: a defect at least twice the coupling puts at least three
quarters of the weight on the defect site with mean position at most `1
/ 3`.

The localization length here is the mean position of this specified
chain mode. It is not sigma, not a healing length, and no such
identification is claimed; see the overlap fence in `Basic`.
-/

namespace LeanPool.DefectBoundState

public section

theorem energyWithin_nonneg {A r : Rat} (N : Nat) :
    0 ≤ energyWithin A r N := by
  unfold energyWithin
  exact Rat.mul_nonneg (sq_nonneg A)
    (geomSum_nonneg (sq_nonneg r) N)

theorem energyWithin_zero (A r : Rat) :
    energyWithin A r 0 = 0 := by
  unfold energyWithin
  rw [geomSum_zero]
  grind

theorem energyWithin_succ (A r : Rat) (N : Nat) :
    energyWithin A r (N + 1)
      = energyWithin A r N
        + ansatz A r N * ansatz A r N := by
  unfold energyWithin
  rw [geomSum_succ, ansatz_sq]
  grind

theorem totalEnergy_pos {A r : Rat}
    (hA : A ≠ 0) (h1 : -1 < r) (h2 : r < 1) :
    0 < totalEnergy A r := by
  unfold totalEnergy
  exact div_pos_of_pos (sq_pos_of_ne hA)
    (one_sub_sq_pos_of_mem h1 h2)

theorem energyTail_nonneg {A r : Rat}
    (h1 : -1 < r) (h2 : r < 1) (N : Nat) :
    0 ≤ energyTail A r N := by
  unfold energyTail
  apply Rat.mul_nonneg (sq_nonneg A)
  exact div_nonneg_of_nonneg
    (pow_nonneg (sq_nonneg r) N)
    (one_sub_sq_pos_of_mem h1 h2)

/-- Main: normalization sum closed form. At every
radius `N`, energy within plus energy outside is
exactly the total `A^2 / (1 - r^2)`; the within
fraction is `1 - (r^2)^N` and the tail fraction is
`(r^2)^N`. The infinite normalization sum is
thereby pinned by finite sums, with no limit
argument and no slack. -/
theorem normalization_total :
    ∀ A r : Rat, A ≠ 0 → -1 < r → r < 1 →
      ∀ N : Nat,
        energyWithin A r N + energyTail A r N
            = totalEnergy A r
          ∧ energyTail A r N / totalEnergy A r
            = (r * r) ^ N
          ∧ energyWithin A r N / totalEnergy A r
            = 1 - (r * r) ^ N
          ∧ 0 < totalEnergy A r := by
  intro A r hA h1 h2 N
  have hq := sq_lt_one_of_mem h1 h2
  have hden : (1 : Rat) - r * r ≠ 0 := by grind
  have hA2 : A * A ≠ 0 := by
    intro h
    rcases (by grind : A = 0 ∨ A = 0) with h' | h'
    · exact hA h'
    · exact hA h'
  have hsum : energyWithin A r N + energyTail A r N
      = totalEnergy A r := by
    unfold energyWithin energyTail totalEnergy
    rw [geomSum_eq_div (by grind : r * r ≠ 1)]
    grind
  refine ⟨hsum, ?_, ?_, totalEnergy_pos hA h1 h2⟩
  · unfold energyTail totalEnergy
    grind
  · have htot : totalEnergy A r ≠ 0 := by
      have := totalEnergy_pos hA h1 h2
      grind
    have htail : energyTail A r N / totalEnergy A r
        = (r * r) ^ N := by
      unfold energyTail totalEnergy
      grind
    grind

/-- Normalized amplitude: if `A^2 = 1 - r^2` the
total energy is exactly `1`. Stated conditionally;
no square root is constructed over `Rat`. -/
theorem totalEnergy_eq_one_of {A r : Rat}
    (h1 : -1 < r) (h2 : r < 1)
    (hA : A * A = 1 - r * r) :
    totalEnergy A r = 1 := by
  unfold totalEnergy
  rw [hA]
  have hden : (1 : Rat) - r * r ≠ 0 := by
    have := one_sub_sq_pos_of_mem h1 h2
    grind
  grind

theorem energyTail_succ (A r : Rat) (N : Nat) :
    energyTail A r (N + 1)
      = (r * r) * energyTail A r N := by
  unfold energyTail
  rw [Rat.pow_succ]
  grind

theorem energyTail_mono_succ {A r : Rat}
    (h1 : -1 < r) (h2 : r < 1) (N : Nat) :
    energyTail A r (N + 1) ≤ energyTail A r N := by
  rw [energyTail_succ]
  have hq := sq_lt_one_of_mem h1 h2
  have htail : 0 ≤ energyTail A r N :=
    energyTail_nonneg h1 h2 N
  have h := Rat.mul_le_mul_of_nonneg_right
    (show r * r ≤ 1 by grind) htail
  grind

/-- Exponential suppression bound for the squared
decay: for `0 < q < 1`,
`q ^ N ≤ 1 / (1 + N * (1 - q) / q)`, from Bernoulli
at `x = (1 - q) / q`. The tail fraction therefore
beats every fixed rational threshold at large
radius, at an explicit rate. -/
theorem one_pow_rat (N : Nat) : (1 : Rat) ^ N = 1 := by
  induction N with
  | zero => grind
  | succ k ih => rw [Rat.pow_succ, ih]; grind

theorem pow_le_inv_bernoulli {q : Rat}
    (h0 : 0 < q) (h1 : q < 1) (N : Nat) :
    q ^ N ≤ 1 / (1 + (N : Rat) * ((1 - q) / q)) := by
  have hx : (0 : Rat) ≤ (1 - q) / q :=
    div_nonneg_of_nonneg (by grind) h0
  have hbern := bernoulli hx N
  have hbase : (1 : Rat) + (1 - q) / q = 1 / q := by
    grind
  rw [hbase] at hbern
  have hpowpos : 0 < q ^ N := pow_pos_of_pos h0 N
  have hinv : (1 / q) ^ N = 1 / q ^ N := by
    have hmul : q ^ N * (1 / q) ^ N = 1 := by
      rw [← mul_pow_rat]
      have hqq : q * (1 / q) = 1 := by grind
      rw [hqq, one_pow_rat]
    grind
  rw [hinv] at hbern
  have hden : (0 : Rat)
      < 1 + (N : Rat) * ((1 - q) / q) := by
    have hnn := natCast_nonneg N
    have h := Rat.mul_nonneg hnn hx
    grind
  rw [le_div_iff_of_pos hden]
  have h1' : (1 + (N : Rat) * ((1 - q) / q)) * q ^ N
      ≤ 1 := by
    have hmul := Rat.mul_le_mul_of_nonneg_right hbern
      (show (0 : Rat) ≤ q ^ N by grind)
    have heq : (1 / q ^ N) * q ^ N = 1 := by grind
    grind
  grind

/-- Main: energy outside radius `N` is exponentially
suppressed. The tail is exactly `(r^2)^N` of the
total, each extra site multiplies it by `r^2 < 1`,
the Bernoulli bound `1 / (1 + N (1-q)/q)` applies
when `r ≠ 0`, and for `r^2 ≤ 1 / 2` the tail
fraction is at most `1 / (N + 1)`. -/
theorem energy_tail_suppression :
    ∀ A r : Rat, A ≠ 0 → -1 < r → r < 1 → r ≠ 0 →
      ∀ N : Nat,
        energyTail A r N
            = (r * r) ^ N * totalEnergy A r
          ∧ energyTail A r (N + 1)
            = (r * r) * energyTail A r N
          ∧ (r * r) ^ N
            ≤ 1 / (1 + (N : Rat)
                * ((1 - r * r) / (r * r)))
          ∧ (r * r ≤ 1 / 2 →
              (r * r) ^ N ≤ 1 / ((N : Rat) + 1)) := by
  intro A r hA h1 h2 hr N
  have hq := sq_lt_one_of_mem h1 h2
  have hqpos : 0 < r * r := sq_pos_of_ne hr
  have hnorm := normalization_total A r hA h1 h2 N
  refine ⟨?_, energyTail_succ A r N,
    pow_le_inv_bernoulli hqpos hq.2 N, ?_⟩
  · have htot : totalEnergy A r ≠ 0 := by
      have := totalEnergy_pos hA h1 h2
      grind
    grind
  · intro hhalf
    have hmono : (r * r) ^ N ≤ (1 / 2 : Rat) ^ N :=
      pow_mono_base hq.1 hhalf N
    have hbern := bernoulli (show (0 : Rat) ≤ 1 by grind) N
    have h2N : (N : Rat) + 1 ≤ (2 : Rat) ^ N := by
      have hbase : (1 : Rat) + 1 = 2 := by grind
      rw [hbase] at hbern
      grind
    have hprod : (1 / 2 : Rat) ^ N * (2 : Rat) ^ N = 1 := by
      rw [← mul_pow_rat,
        show (1 / 2 : Rat) * 2 = 1 by grind, one_pow_rat]
    have hle : (1 / 2 : Rat) ^ N ≤ 1 / ((N : Rat) + 1) := by
      rw [le_div_iff_of_pos
        (by have := natCast_nonneg N; grind :
          (0 : Rat) < (N : Rat) + 1)]
      have hmul := Rat.mul_le_mul_of_nonneg_left h2N
        (pow_nonneg (by grind : (0 : Rat) ≤ 1 / 2) N)
      grind
    grind

/-- Mean-position bound from the moment sum: for
`0 ≤ q < 1` and every radius, the finite mean
position of squared amplitude is at most
`q / (1 - q)`, the localization length. The proof
compares the two closed forms; the difference is
`N q^N (1 - q) ≥ 0` after clearing denominators. -/
theorem finiteMean_le {q : Rat}
    (h0 : 0 ≤ q) (h1 : q < 1) (N : Nat) :
    finiteMean q (N + 1) ≤ q / (1 - q) := by
  unfold finiteMean
  have hgeom : 0 < geomSum q (N + 1) := by
    have h := geomSum_succ_ge_one h0 N
    grind
  rw [div_le_iff_of_pos hgeom]
  have hkey : (1 - q) * momentSum q (N + 1)
      ≤ q * geomSum q (N + 1) := by
    have hmul := Rat.mul_le_mul_of_nonneg_right
      (show (0 : Rat) ≤ 1 - q by grind)
      (show (0 : Rat) ≤ 1 - q by grind)
    have hform := momentSum_mul_sq q (N + 1)
    have hgeomform := geomSum_mul_one_sub q (N + 1)
    have hdiff : q * ((1 - q) * geomSum q (N + 1))
        - (1 - q) * ((1 - q) * momentSum q (N + 1))
        = ((N + 1 : Nat) : Rat) * q ^ (N + 1)
          * (1 - q) := by
      rw [Rat.pow_succ] at hform
      push_cast at hform ⊢
      grind
    have hnonneg : (0 : Rat)
        ≤ ((N + 1 : Nat) : Rat) * q ^ (N + 1)
          * (1 - q) := by
      apply Rat.mul_nonneg _ (by grind)
      exact Rat.mul_nonneg (natCast_nonneg _)
        (pow_nonneg h0 _)
    by_cases hlt : q * geomSum q (N + 1)
        < (1 - q) * momentSum q (N + 1)
    · have hmul2 := Rat.mul_lt_mul_of_pos_left hlt
        (show (0 : Rat) < 1 - q by grind)
      grind
    · grind
  have heq : (q / (1 - q)) * geomSum q (N + 1)
      = (q * geomSum q (N + 1)) / (1 - q) := by grind
  rw [heq, le_div_iff_of_pos (by grind : (0 : Rat) < 1 - q)]
  grind

theorem finiteMean_nonneg {q : Rat}
    (h0 : 0 ≤ q) (_h1 : q < 1) (N : Nat) :
    0 ≤ finiteMean q (N + 1) := by
  unfold finiteMean
  apply div_nonneg_of_nonneg
    (momentSum_nonneg h0 _)
  have h := geomSum_succ_ge_one h0 N
  grind

theorem finiteMean_two (q : Rat) :
    finiteMean q 2 = q / (1 + q) := by
  unfold finiteMean
  rw [momentSum_two, geomSum_two]

/-- Main: localization length bound. For a bound
decay factor, the finite mean position at every
radius is between `0` and `r^2 / (1 - r^2)`; in the
pure on-site case this is `t^2 / (d^2 - t^2)`, which
shrinks as the defect strengthens and blows up at
the existence threshold `d^2 = t^2`. -/
theorem localization_mean_bound :
    ∀ r : Rat, -1 < r → r < 1 → ∀ N : Nat,
      0 ≤ finiteMean (r * r) (N + 1)
        ∧ finiteMean (r * r) (N + 1)
            ≤ (r * r) / (1 - r * r)
        ∧ (∀ d t : Rat, d ≠ 0 → r = -t / d →
            (r * r) / (1 - r * r)
              = (t * t) / (d * d - t * t)) := by
  intro r h1 h2 N
  have hq := sq_lt_one_of_mem h1 h2
  refine ⟨finiteMean_nonneg hq.1 hq.2 N,
    finiteMean_le hq.1 hq.2 N, ?_⟩
  intro d t hd hr
  rw [hr]
  grind

/-- Main: defect-site weight and inverse
participation ratio. The defect site carries
exactly the fraction `1 - r^2` of total energy;
the fourth-power sum over squared total is exactly
`(1 - r^2) / (1 + r^2)`, strictly between `0` and
`1` for a bound mode with `r ≠ 0`, decreasing as
the decay weakens. -/
theorem defect_weight_ipr :
    ∀ A r : Rat, A ≠ 0 → -1 < r → r < 1 → r ≠ 0 →
      (A * A) / totalEnergy A r = defectWeight r
        ∧ totalFourth A r
            / (totalEnergy A r * totalEnergy A r)
          = ipr r
        ∧ 0 < ipr r ∧ ipr r < 1
        ∧ 0 < defectWeight r ∧ defectWeight r < 1
        ∧ ipr r = defectWeight r / (1 + r * r) := by
  intro A r hA h1 h2 hr
  have hq := sq_lt_one_of_mem h1 h2
  have hqpos : 0 < r * r := sq_pos_of_ne hr
  have hA2 : A * A ≠ 0 := by
    intro h
    rcases (by grind : A = 0 ∨ A = 0) with h' | h'
    · exact hA h'
    · exact hA h'
  have hden1 : (1 : Rat) - r * r ≠ 0 := by grind
  have hden2 : (1 : Rat) + r * r ≠ 0 := by grind
  have hden3 : (1 : Rat) - (r * r) * (r * r) ≠ 0 := by
    have hlt : (r * r) * (r * r) < 1 := by
      have h := mul_le_mul_nonneg
        (show r * r ≤ 1 by grind)
        (show r * r ≤ r * r by grind) hq.1 hq.1
      have h2 := Rat.mul_lt_mul_of_pos_left hq.2
        (show (0 : Rat) < 1 by grind)
      grind
    grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold totalEnergy defectWeight
    grind
  · unfold totalFourth totalEnergy ipr
    grind
  · unfold ipr
    exact div_pos_of_pos (by grind) (by grind)
  · unfold ipr
    rw [Rat.div_lt_iff (by grind : (0 : Rat) < 1 + r * r)]
    grind
  · unfold defectWeight; grind
  · unfold defectWeight; grind
  · unfold ipr defectWeight; grind

theorem ipr_anti {q₁ q₂ : Rat}
    (h0 : 0 ≤ q₁) (h : q₁ < q₂) :
    (1 - q₂) / (1 + q₂) < (1 - q₁) / (1 + q₁) := by
  rw [Rat.div_lt_iff (by grind : (0 : Rat) < 1 + q₂)]
  have heq : ((1 - q₁) / (1 + q₁)) * (1 + q₂)
      = ((1 - q₁) * (1 + q₂)) / (1 + q₁) := by grind
  rw [heq, Rat.lt_div_iff
    (by grind : (0 : Rat) < 1 + q₁)]
  grind

/-- Strong defect localization: if `|d| ≥ 2t` in the
pure on-site case (either sign), then
`r^2 ≤ 1 / 4`, the defect site carries at least
`3 / 4` of the weight, the localization length is
at most `1 / 3`, and the tail fraction beyond
radius `N` is at most `(1 / 4) ^ N`. -/
theorem strong_defect_localization {a d t : Rat}
    (ht : 0 < t) (hstrong : 2 * t ≤ d ∨ d ≤ -(2 * t)) :
    ∃ E A r : Rat, IsBoundMode a d t t E A r
      ∧ r * r ≤ 1 / 4
      ∧ 3 / 4 ≤ defectWeight r
      ∧ (r * r) / (1 - r * r) ≤ 1 / 3
      ∧ ∀ N : Nat, (r * r) ^ N ≤ (1 / 4 : Rat) ^ N := by
  have hsign : d < -t ∨ t < d := by
    rcases hstrong with h | h <;> grind
  obtain ⟨hmode, -, -⟩ :=
    pure_onsite_explicit a d t ht hsign
  have hq14 : (-t / d) * (-t / d) ≤ 1 / 4 := by
    have hd2 : 4 * (t * t) ≤ d * d := by
      rcases hstrong with h | h
      · have hsq := sq_le_sq_of_nonneg
          (show (0 : Rat) ≤ 2 * t by grind) h
        grind
      · have hsq := sq_le_sq_of_nonneg
          (show (0 : Rat) ≤ 2 * t by grind)
          (show 2 * t ≤ -d by grind)
        grind
    have hd : d ≠ 0 := by
      rcases hsign with h | h <;> grind
    have heq : (-t / d) * (-t / d)
        = (t * t) / (d * d) := by grind
    rw [heq, div_le_iff_of_pos
      (sq_pos_of_ne hd)]
    grind
  refine ⟨a + d + t * t / d, 1, -t / d, hmode, hq14, ?_,
    ?_, ?_⟩
  · unfold defectWeight
    grind
  · rw [div_le_iff_of_pos (by grind :
      (0 : Rat) < 1 - (-t / d) * (-t / d))]
    grind
  · intro N
    exact pow_mono_base (sq_nonneg _) hq14 N

end

end LeanPool.DefectBoundState
