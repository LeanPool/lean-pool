/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rounded vertices on the straight chord -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP
open scoped BigOperators

/-- Round both coordinates of the point at fraction `i / k` of the chord. -/
@[expose] noncomputable def scLargeUpperVertex (n k : ℕ) (y : ℤ) (i : ℕ) : Vertex 1 :=
  (⌊(i : ℝ) * n / k⌋, fun _ => ⌊(i : ℝ) * y / k⌋)

/-- Positive longitudinal length when the floors of consecutive points are separated. -/
@[expose] noncomputable def scLargeUpperLength (n k i : ℕ) : ℕ :=
  ((scLargeUpperVertex n k 0 (i + 1)).1 - (scLargeUpperVertex n k 0 i).1).toNat

/-- Signed transverse displacement of a rounded chord. -/
@[expose] noncomputable def scLargeUpperHeight (k : ℕ) (y : ℤ) (i : ℕ) : ℤ :=
  (scLargeUpperVertex 0 k y (i + 1)).2 0 - (scLargeUpperVertex 0 k y i).2 0

theorem scLargeUpper_vertex_zero (n k : ℕ) (y : ℤ) :
    scLargeUpperVertex n k y 0 = 0 := by
  ext <;> simp [scLargeUpperVertex]

theorem scLargeUpper_vertex_end (n k : ℕ) (y : ℤ) (hk : k ≠ 0) :
    scLargeUpperVertex n k y k = vtx n y := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  ext <;> simp [scLargeUpperVertex, vtx, mul_div_cancel_left₀ _ hk']

private theorem scLargeUpper_diff_of_floor (a b : ℝ) :
    |((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ) - (a - b)| ≤ 1 := by
  rw [Int.cast_sub, abs_le]
  exact ⟨by linarith only [Int.lt_floor_add_one a, Int.floor_le b],
    by linarith only [Int.floor_le a, Int.lt_floor_add_one b]⟩

private theorem scLargeUpper_long (n k i : ℕ) :
    |(((scLargeUpperVertex n k 0 (i + 1)).1 -
      (scLargeUpperVertex n k 0 i).1 : ℤ) : ℝ) - n / k| ≤ 1 := by
  have h := scLargeUpper_diff_of_floor (((i + 1 : ℕ) : ℝ) * n / k) ((i : ℝ) * n / k)
  rw [show (((i + 1 : ℕ) : ℝ) * n / k) - (i : ℝ) * n / k = (n : ℝ) / k by push_cast; ring] at h
  exact h

private theorem scLargeUpper_length_cast (n k i : ℕ) (hn : 4 ≤ (n : ℝ) / k) :
    (scLargeUpperLength n k i : ℤ) =
      (scLargeUpperVertex n k 0 (i + 1)).1 - (scLargeUpperVertex n k 0 i).1 := by
  have h := (abs_le.mp (scLargeUpper_long n k i)).1
  apply Int.toNat_of_nonneg
  exact_mod_cast (show (0 : ℝ) ≤ (((scLargeUpperVertex n k 0 (i + 1)).1 -
    (scLargeUpperVertex n k 0 i).1 : ℤ) : ℝ) by
    linarith only [h, hn])

theorem scLargeUpper_step (n k : ℕ) (y : ℤ) (i : ℕ) (hn : 4 ≤ (n : ℝ) / k) :
    scLargeUpperVertex n k y (i + 1) =
      scLargeUpperVertex n k y i + vtx (scLargeUpperLength n k i) (scLargeUpperHeight k y i) :=
        by
  ext
  · have h := scLargeUpper_length_cast n k i hn
    simp only [scLargeUpperVertex] at h
    simp [scLargeUpperVertex, vtx, h]
  · have h (j : Fin 1) : j = 0 := Subsingleton.elim _ _
    simp [scLargeUpperVertex, scLargeUpperHeight, vtx, h]

theorem scLargeUpper_step_bounds (n k : ℕ) (y : ℤ) (i : ℕ)
    (hn : 4 ≤ (n : ℝ) / k) (ht : |(y : ℝ) / n| ≤ 2) :
    let s := scLargeUpperLength n k i
    let j := scLargeUpperHeight k y i
    1 ≤ s ∧ (n : ℝ) / k / 2 ≤ s ∧ (s : ℝ) ≤ (n : ℝ) / k + 1 ∧
      |(j : ℝ)| ≤ 3 * s ∧ |(j : ℝ) - (y : ℝ) / n * s| ≤ 3 := by
  intro s j
  have hs : |(s : ℝ) - (n : ℝ) / k| ≤ 1 := by
    rw [← Int.cast_natCast, scLargeUpper_length_cast n k i hn]
    exact scLargeUpper_long n k i
  have hj : |(j : ℝ) - (y : ℝ) / k| ≤ 1 := by
    have h := scLargeUpper_diff_of_floor (((i + 1 : ℕ) : ℝ) * y / k) ((i : ℝ) * y / k)
    rw [show (((i + 1 : ℕ) : ℝ) * y / k) - (i : ℝ) * y / k = (y : ℝ) / k by push_cast; ring] at h
    exact h
  have hn' : 0 < (n : ℝ) := by
    by_contra! h
    have hzero := div_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg k : 0 ≤ (k : ℝ))
    linarith only [hn, hzero]
  have hmul : (y : ℝ) / n * ((n : ℝ) / k) = (y : ℝ) / k := by field_simp
  have hres : |(j : ℝ) - (y : ℝ) / n * s| ≤ 3 := calc
    _ = |((j : ℝ) - (y : ℝ) / k) - (y : ℝ) / n * ((s : ℝ) - (n : ℝ) / k)| := by
      congr 1
      rw [mul_sub, hmul]
      ring
    _ ≤ |(j : ℝ) - (y : ℝ) / k| + |(y : ℝ) / n * ((s : ℝ) - (n : ℝ) / k)| := abs_sub _ _
    _ ≤ 3 := by
      rw [abs_mul]
      have h := mul_le_mul ht hs (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [h, hj]
  obtain ⟨hlo, hhi⟩ := abs_le.mp hs
  have hs3 : 3 ≤ (s : ℝ) := by linarith only [hlo, hn]
  refine ⟨by exact_mod_cast (show 1 ≤ (s : ℝ) by linarith only [hs3]), ?_, ?_, ?_, hres⟩
  · linarith only [hlo, hn]
  · linarith only [hhi]
  · have h := abs_add_le ((j : ℝ) - (y : ℝ) / n * s) ((y : ℝ) / n * s)
    rw [sub_add_cancel, abs_mul ((y : ℝ) / n), abs_of_nonneg (show (0 : ℝ) ≤ (s : ℝ) from
      Nat.cast_nonneg s)] at h
    linarith only [h, hres, hs3, mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg s)]

theorem scLargeUpper_length_sum (n k : ℕ) (hn : 4 ≤ (n : ℝ) / k) :
    ∑ i : Fin k, (scLargeUpperLength n k i : ℝ) = n := by
  have hk : k ≠ 0 := by rintro rfl; norm_num at hn
  have hcast (i : ℕ) : (scLargeUpperLength n k i : ℝ) =
      ((scLargeUpperVertex n k 0 (i + 1)).1 : ℝ) - (scLargeUpperVertex n k 0 i).1 := by
    exact_mod_cast scLargeUpper_length_cast n k i hn
  simp_rw [hcast]
  rw [Fin.sum_univ_eq_sum_range (fun i =>
    ((scLargeUpperVertex n k 0 (i + 1)).1 : ℝ) - (scLargeUpperVertex n k 0 i).1),
    Finset.sum_range_sub (fun i => ((scLargeUpperVertex n k 0 i).1 : ℝ)),
    scLargeUpper_vertex_end n k 0 hk, scLargeUpper_vertex_zero]
  simp [vtx]

theorem scLargeUpper_l1Dist_bounds (n k : ℕ) (y : ℤ) (i : ℕ)
    (hn : 4 ≤ (n : ℝ) / k) (ht : |(y : ℝ) / n| ≤ 2) :
    let L := l1Dist (scLargeUpperVertex n k y i) (scLargeUpperVertex n k y (i + 1))
    (n : ℝ) / k / 2 ≤ L ∧ (L : ℝ) + 1 ≤ 6 * ((n : ℝ) / k) := by
  intro L
  let s := scLargeUpperLength n k i
  let j := scLargeUpperHeight k y i
  obtain ⟨_, hlo, hhi, habs, _⟩ := scLargeUpper_step_bounds n k y i hn ht
  have hL : (L : ℝ) = (s : ℝ) + |(j : ℝ)| := by
    dsimp only [L]
    rw [scLargeUpper_step n k y i hn]
    simp only [l1Dist, Prod.fst_add, Prod.snd_add, Pi.add_apply, Fin.sum_univ_one,
      sub_add_cancel_left,
      Int.natAbs_neg, vtx, Int.natAbs_natCast, Nat.cast_add]
    change (s : ℝ) + (j.natAbs : ℝ) = _
    rw [← Int.cast_natCast (j.natAbs), Int.natCast_natAbs, Int.cast_abs]
  rw [hL]
  exact ⟨by linarith only [hlo, abs_nonneg (j : ℝ)], by linarith only [hhi, habs, hn]⟩

/-- The residue class of the chord index. -/
@[expose] def scLargeUpperColor {k J : ℕ} (hJ : 0 < J) (i : Fin k) : Fin J :=
  ⟨i.val % J, Nat.mod_lt _ hJ⟩

theorem scLargeUpper_separated (n k J : ℕ) (y : ℤ) (hJ : 0 < J) {i j : Fin k}
    (hij : i < j) (hc : scLargeUpperColor hJ i = scLargeUpperColor hJ j) :
    (J : ℝ) * (n / (k : ℝ)) - 1 ≤
      ((scLargeUpperVertex n k y j).1 : ℝ) - (scLargeUpperVertex n k y i).1 := by
  have hmod : i.val ≡ j.val [MOD J] := congrArg Fin.val hc
  have hdvd := (Nat.modEq_iff_dvd' hij.le).mp hmod
  have hgap := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) hdvd
  have hgap' : (i : ℝ) + J ≤ (j : ℝ) := by
    have hp : (i : ℕ) + J ≤ j := by omega
    exact_mod_cast hp
  have hn : 0 ≤ (n : ℝ) / k := by positivity
  have hscale := mul_le_mul_of_nonneg_right hgap' hn
  have hi := Int.floor_le ((i : ℝ) * n / k)
  have hj := Int.lt_floor_add_one ((j : ℝ) * n / k)
  dsimp only [scLargeUpperVertex]
  rw [add_mul] at hscale
  simp_rw [mul_div_assoc] at hi hj ⊢
  linarith only [hi, hj, hscale]

theorem scLargeUpper_center_sum (μ : PtNorm 1) (n k : ℕ) (y : ℤ)
    (hn : 4 ≤ (n : ℝ) / k) (ht : |(y : ℝ) / n| ≤ 2) :
    let t := (y : ℝ) / n
    ∑ i : Fin k, (scLargeUpperLength n k i : ℝ) *
      slopeCost μ ((scLargeUpperHeight k y i : ℝ) / scLargeUpperLength n k i) ≤
        (n : ℝ) * slopeCost μ t + (k : ℝ) * (3 * μ.val (pt2 0 1)) := by
  intro t
  let s (i : Fin k) := scLargeUpperLength n k i
  let j (i : Fin k) := scLargeUpperHeight k y i
  have hc : ∀ i : Fin k, (s i : ℝ) * slopeCost μ ((j i : ℝ) / s i) ≤
      (s i : ℝ) * slopeCost μ t + 3 * μ.val (pt2 0 1) := by
    intro i
    obtain ⟨hsi, _, _, _, hres⟩ := scLargeUpper_step_bounds n k y i hn ht
    have hs : 0 < (s i : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hsi)
    have h := abs_slopeCost_sub_le μ ((j i : ℝ) / s i) t
    have hh := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) hs.le
    have hscale : (s i : ℝ) * |(j i : ℝ) / s i - t| = |(j i : ℝ) - t * s i| := by
      rw [← abs_of_pos hs, ← abs_mul, abs_of_pos hs]
      congr 1
      rw [mul_sub, mul_div_cancel₀ _ hs.ne', mul_comm (s i : ℝ) t]
    rw [mul_left_comm (s i : ℝ) (μ.val (pt2 0 1)), hscale, mul_sub] at hh
    have hm := mul_le_mul_of_nonneg_left hres (apply_nonneg μ.val (pt2 0 1))
    linarith only [hh, hm]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hc i)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, scLargeUpper_length_sum n k hn,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hsum
  exact hsum

theorem scLargeUpper_passage_le_sum (z : ℕ → Vertex 1) (ω : Config 1) (k : ℕ) :
    (passageTime ω (z 0) (z k) : ℝ) ≤
      ∑ i : Fin k, (passageTime ω (z i) (z (i + 1)) : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (passageTime ω (z i) (z (i + 1)) : ℝ))]
  induction k with
  | zero => simp [passageTime_self]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h := passageTime_triangle ω (z 0) (z k) (z (k + 1))
    exact (show (passageTime ω (z 0) (z (k + 1)) : ℝ) ≤
      (passageTime ω (z 0) (z k) : ℝ) + (passageTime ω (z k) (z (k + 1)) : ℝ) by
        exact_mod_cast h).trans (add_le_add_left ih _)

end FPPLattice
