/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Frozen.NormImmanant
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Permanent

import LeanPool.LiebPermanentalDominance.Lieb.Assembly.CertifiedEngine
import LeanPool.LiebPermanentalDominance.Lieb.Basic.ImmanantAPI
import LeanPool.LiebPermanentalDominance.Lieb.BoundedBox.SharpWidthDrop
import LeanPool.LiebPermanentalDominance.Lieb.BoundedBox.WeakPeeling
import LeanPool.LiebPermanentalDominance.Lieb.PermCap.SharpPermanentCap
import LeanPool.LiebPermanentalDominance.Lieb.Rep.SchurWeyl

/-!
# Explicit finite-order Lieb permanental dominance

Assembly module proving Lieb permanental dominance for all complex Hermitian
positive semidefinite matrices above explicit numerical order thresholds.

## Main results

* `Lieb.normImmanant_le_permanent_of_ge_10_240`: ordinary permanental dominance holds
  unconditionally for every `n ≥ 10 ^ 240`, every complex Hermitian PSD matrix `A`, and every
  partition `p : Nat.Partition n`.
  (The sharper `n ≥ 10 ^ 132` theorem is stated in `Lieb/Frozen/DominanceLargeOrder.lean` via
  `Lieb/Provider/DominanceLargeOrder.lean`.)
-/

public section

namespace Lieb

open scoped ComplexOrder

private theorem colLen_zero_eq_card {n : ℕ} (p : Nat.Partition n) :
    (YoungDiagram.ofPartition p).colLen 0 = p.parts.card := by
  rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    Multiset.length_sort]

private theorem rowLen_mem_parts {n : ℕ} (p : Nat.Partition n) {i : ℕ}
    (hi : i < (YoungDiagram.ofPartition p).colLen 0) :
    (YoungDiagram.ofPartition p).rowLen i ∈ p.parts := by
  have hlen : i < (YoungDiagram.ofPartition p).rowLens.length := by
    rwa [YoungDiagram.length_rowLens]
  have hmem : (YoungDiagram.ofPartition p).rowLens[i] ∈
      (YoungDiagram.ofPartition p).rowLens := List.getElem_mem hlen
  rw [YoungDiagram.get_rowLens] at hmem
  rwa [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.mem_sort] at hmem

/-- Sharp bounded-box reduction (`WeakPeeling` height descent + `SharpWidthDrop` width bound
`C_* = 1019 / 250`): any dominance violation on a PSD matrix yields a violating partition inside
the sharp bounded box `h^2 ≤ n`, `λ_i ≥ h`, `λ_1 ≤ (1019 / 250) * h ≤ (1019 / 250) * √n`. -/
theorem exists_sharpBoundedBox_violation {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hviol : ∃ q : Nat.Partition n, A.permanent.re < (normImmanant q A).re) :
    ∃ p : Nat.Partition n,
      (YoungDiagram.ofPartition p).colLen 0 * (YoungDiagram.ofPartition p).colLen 0 ≤ n ∧
      (∀ i < (YoungDiagram.ofPartition p).colLen 0,
        (YoungDiagram.ofPartition p).colLen 0 ≤ (YoungDiagram.ofPartition p).rowLen i) ∧
      ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤
        (1019 / 250 : ℝ) * ((YoungDiagram.ofPartition p).colLen 0 : ℝ) ∧
      ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤ (1019 / 250 : ℝ) * Real.sqrt n ∧
      A.permanent.re < (normImmanant p A).re := by
  obtain ⟨q, hq⟩ := hviol
  obtain ⟨p, hmax, hmin, hparts, hh2⟩ := exists_boundedHeight_maximizer hn hA
  have hp_gt : A.permanent.re < (normImmanant p A).re := lt_of_lt_of_le hq (hmax q)
  have hcol : (YoungDiagram.ofPartition p).colLen 0 = p.parts.card := colLen_zero_eq_card p
  have hsq : (YoungDiagram.ofPartition p).colLen 0 * (YoungDiagram.ofPartition p).colLen 0 ≤ n := by
    rw [hcol, ← sq]; exact hh2
  have hrow : ∀ i < (YoungDiagram.ofPartition p).colLen 0,
      (YoungDiagram.ofPartition p).colLen 0 ≤ (YoungDiagram.ofPartition p).rowLen i := by
    intro i hi
    rw [hcol]
    exact hparts _ (rowLen_mem_parts p hi)
  have hmin_col : ∀ ν : Nat.Partition n, (normImmanant ν A).re = (normImmanant p A).re →
      (YoungDiagram.ofPartition p).colLen 0 ≤ (YoungDiagram.ofPartition ν).colLen 0 := by
    intro ν hν
    rw [colLen_zero_eq_card, colLen_zero_eq_card]
    exact hmin ν hν
  have hW_lt := width_lt_sharp_of_minHeight_maximizer' n hn A hA p hp_gt hmax hmin_col
  have hsub_le : (((YoungDiagram.ofPartition p).colLen 0 - 1 : ℕ) : ℝ) ≤
      ((YoungDiagram.ofPartition p).colLen 0 : ℝ) := by
    exact_mod_cast Nat.sub_le _ 1
  have hWh : ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤
      (1019 / 250 : ℝ) * ((YoungDiagram.ofPartition p).colLen 0 : ℝ) := by
    linarith
  have hcol_le_sqrt : ((YoungDiagram.ofPartition p).colLen 0 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast hsq
  have hW_sqrt : ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤
      (1019 / 250 : ℝ) * Real.sqrt (n : ℝ) := by
    linarith
  exact ⟨p, hsq, hrow, hWh, hW_sqrt, hp_gt⟩

/-- **Explicit Lieb permanental dominance for all `n ≥ 10 ^ 240`**: for every integer `n ≥ 10
^ 240`, every complex
Hermitian positive semidefinite matrix `A : Matrix (Fin n) (Fin n) ℂ`, and every partition
`p : Nat.Partition n`, both `normImmanant p A` and `A.permanent` are real and
`(normImmanant p A).re ≤ A.permanent.re`. -/
theorem normImmanant_le_permanent_of_ge_10_240 (n : ℕ) (hn : 10 ^ 240 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) (p : Nat.Partition n) :
    (normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
      (normImmanant p A).re ≤ A.permanent.re := by
  have hperim : A.permanent.im = 0 := by
    have h := normImmanant_im_eq_zero_of_posSemidef (Nat.Partition.indiscrete n) hA
    rwa [normImmanant_indiscrete] at h
  refine ⟨normImmanant_im_eq_zero_of_posSemidef p hA, hperim, ?_⟩
  by_cases hz : ∃ i, A i i = 0
  · obtain ⟨i, hi⟩ := hz
    rw [normImmanant_eq_zero_of_posSemidef_diag_eq_zero p hA hi,
      permanent_eq_zero_of_posSemidef_diag_eq_zero hA hi]
  · obtain ⟨B, c, hB, hBdiag, hc, himm, hper⟩ :=
      psd_reduction_to_corr hA fun i h => hz ⟨i, h⟩
    rw [himm p, hper, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    by_contra hlt
    replace hlt := not_le.1 hlt
    have hn1 : 1 ≤ n := le_trans (by norm_num) hn
    have hn100 : 10 ^ 100 ≤ n := le_trans (by norm_num) hn
    obtain ⟨q, hsq, hrow, hWh, hW_sqrt, hq_gt⟩ :=
      exists_sharpBoundedBox_violation hn1 hB ⟨p, hlt⟩
    have hle := no_boundedBox_violation_0423 n hn B hB hBdiag q hsq hrow hW_sqrt
      (fun hgt => permanent_cap_0423 hn100 B hB hBdiag q hsq hrow hWh hgt)
      (fun hgt => eigenvalue_le_pow_0423 hn hB hBdiag
        (permanent_cap_0423 hn100 B hB hBdiag q hsq hrow hWh hgt))
    exact not_lt.mpr hle hq_gt

end Lieb
