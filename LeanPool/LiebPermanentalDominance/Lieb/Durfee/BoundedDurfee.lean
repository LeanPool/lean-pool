/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Frozen.DurfeeRank
public import LeanPool.LiebPermanentalDominance.Lieb.Frozen.NormImmanant
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Permanent

import LeanPool.LiebPermanentalDominance.Lieb.Basic.ImmanantAPI
import LeanPool.LiebPermanentalDominance.Lieb.Durfee.HeightDropSeven
import LeanPool.LiebPermanentalDominance.Lieb.Durfee.PurePeeling
import LeanPool.LiebPermanentalDominance.Lieb.Rep.SchurWeyl

/-!
# Ordinary permanental dominance for Durfee rank at most 7 and order at most 63

Assembles pure peeling and the symbolic
first-row height drop for heights `2 ≤ h ≤ 7` (`Lieb.Durfee.HeightDropSeven`,
`paper/paper.tex`) by strong induction on the Durfee rank `δ(p)`.

This module is completely independent of the large-order analytic machinery (`Derangement/`,
`Spike/`, `Assembly/`, `Permanent/ContinuousGoodSet`).

## Main results

* `Lieb.Durfee.normImmanant_le_permanent_of_durfeeRank_le_seven`: ordinary permanental dominance
  for every `n : ℕ`, every partition `p : Nat.Partition n` with `Lieb.partitionDurfeeRank p ≤
  7`, and every
  complex Hermitian PSD matrix `A`.
* `Lieb.Durfee.normImmanant_le_permanent_of_le_63`: ordinary permanental dominance for every
  `n ≤ 63`, every complex Hermitian PSD matrix `A`, and every partition `p : Nat.Partition n`.
-/

public section

namespace Lieb.Durfee

open scoped ComplexOrder

private theorem durfeeRank_eq_public {n : ℕ} (p : Nat.Partition n) :
    Lieb.Durfee.durfeeRank p = Lieb.partitionDurfeeRank p := rfl

private theorem eq_indiscrete_of_colLen_le_one {n : ℕ} (p : Nat.Partition n)
    (h1 : (YoungDiagram.ofPartition p).colLen 0 ≤ 1) :
    p = Nat.Partition.indiscrete n := by
  have hcard : p.parts.card ≤ 1 := by
    rwa [← Multiset.length_sort (r := (· ≥ ·)),
      ← YoungDiagram.rowLens_ofPartition_eq_sort_parts, YoungDiagram.length_rowLens]
  apply Nat.Partition.ext
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.Partition.indiscrete]
  · have hpos : p.parts.card ≠ 0 := by
      intro h0
      have hparts0 : p.parts = 0 := Multiset.card_eq_zero.mp h0
      have := p.parts_sum
      rw [hparts0, Multiset.sum_zero] at this
      omega
    have hcard1 : p.parts.card = 1 := by omega
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hcard1
    have han : a = n := by
      have := p.parts_sum
      rw [ha, Multiset.sum_singleton] at this
      exact this
    subst han
    rw [ha]
    simp [Nat.Partition.indiscrete, Nat.Partition.ofSums, Multiset.filter_singleton, hn.ne']

private theorem normImmanant_re_le_permanent_of_durfeeRank_le_seven_aux :
    ∀ d : ℕ, d ≤ 7 → ∀ {n : ℕ} (p : Nat.Partition n),
      Lieb.Durfee.durfeeRank p ≤ d →
      ∀ (A : Matrix (Fin n) (Fin n) ℂ), A.PosSemidef →
        (normImmanant p A).re ≤ A.permanent.re := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd7 n p hpd A hA
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hp0 : p = Nat.Partition.indiscrete 0 := Nat.Partition.ext (by
        simp [Nat.Partition.indiscrete])
      rw [hp0, Lieb.normImmanant_indiscrete]
    · set r := Lieb.Durfee.durfeeRank p with hrdef
      have hr_pos : 1 ≤ r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        have hn0 : n = 0 := (Lieb.Durfee.durfeeRank_eq_zero_iff p).mp hr0
        omega
      obtain ⟨mu, hmu_col, hmu_rows, hmu_ge⟩ := Lieb.Durfee.exists_durfee_core_ge hn p
      rw [← hrdef] at hmu_col hmu_rows
      by_cases hr1 : r = 1
      · have hmu_ind : mu = Nat.Partition.indiscrete n :=
          eq_indiscrete_of_colLen_le_one mu (by omega)
        have hle := hmu_ge A hA
        rwa [hmu_ind, Lieb.normImmanant_indiscrete] at hle
      · have h2 : 2 ≤ (YoungDiagram.ofPartition mu).colLen 0 := by omega
        have h7 : (YoungDiagram.ofPartition mu).colLen 0 ≤ 7 := by omega
        have hsq : (YoungDiagram.ofPartition mu).colLen 0 ≤
          (YoungDiagram.ofPartition mu).rowLen 0 := by
          rw [hmu_col]
          exact hmu_rows 0 (by omega)
        obtain ⟨w, hw0, hw1, hsupp, hdrop⟩ :=
          Lieb.Durfee.height_drop_of_core_le_seven mu h2 h7 hsq
        calc (normImmanant p A).re
            ≤ (normImmanant mu A).re := hmu_ge A hA
          _ ≤ ∑ ν, w ν * (normImmanant ν A).re := hdrop A hA
          _ ≤ ∑ ν, w ν * A.permanent.re := by
              refine Finset.sum_le_sum fun ν _ => ?_
              by_cases hwz : w ν = 0
              · simp [hwz]
              · have hlt : (YoungDiagram.ofPartition ν).colLen 0 < r := by
                  rw [← hmu_col]; exact hsupp ν hwz
                have hνd : Lieb.Durfee.durfeeRank ν ≤ r - 1 := by
                  have := Lieb.Durfee.durfeeRank_le_colLen ν
                  omega
                have hrec := ih (r - 1) (by omega) (by omega) ν hνd A hA
                exact mul_le_mul_of_nonneg_left hrec (hw0 ν)
          _ = A.permanent.re := by
              rw [← Finset.sum_mul, hw1, one_mul]

/-- **Bounded Durfee-rank ordinary permanental dominance (`δ(p) ≤ 7`)**: for every integer `n : ℕ`,
every partition `p : Nat.Partition n` with `Lieb.partitionDurfeeRank p ≤ 7`, and every complex
Hermitian
positive semidefinite matrix `A : Matrix (Fin n) (Fin n) ℂ`, both `normImmanant p A` and
`A.permanent` are real and `(normImmanant p A).re ≤ A.permanent.re`. -/
theorem normImmanant_le_permanent_of_durfeeRank_le_seven :
    ∀ n : ℕ, ∀ p : Nat.Partition n, Lieb.partitionDurfeeRank p ≤ 7 →
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
        (normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
          (normImmanant p A).re ≤ A.permanent.re := by
  intro n p hp A hA
  have hperim : A.permanent.im = 0 := by
    have h := Lieb.normImmanant_im_eq_zero_of_posSemidef (Nat.Partition.indiscrete n) hA
    rwa [Lieb.normImmanant_indiscrete] at h
  exact ⟨Lieb.normImmanant_im_eq_zero_of_posSemidef p hA, hperim,
    normImmanant_re_le_permanent_of_durfeeRank_le_seven_aux 7 le_rfl p hp A hA⟩

/-- **Small-order ordinary permanental dominance (`n ≤ 63`)**: immediate corollary of
`normImmanant_le_permanent_of_durfeeRank_le_seven` since `δ(p) ^ 2 ≤ n ≤ 63 < 8 ^ 2` forces
`δ(p) ≤ 7`. -/
theorem normImmanant_le_permanent_of_le_63 :
    ∀ n : ℕ, n ≤ 63 → ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
      ∀ p : Nat.Partition n,
        (normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
          (normImmanant p A).re ≤ A.permanent.re := by
  intro n hn A hA p
  have hsq : Lieb.Durfee.durfeeRank p * Lieb.Durfee.durfeeRank p ≤ n :=
    Lieb.Durfee.durfeeRank_sq_le p
  have hd7 : Lieb.partitionDurfeeRank p ≤ 7 := by
    rw [← durfeeRank_eq_public]
    nlinarith
  exact normImmanant_le_permanent_of_durfeeRank_le_seven n p hd7 A hA

end Lieb.Durfee
