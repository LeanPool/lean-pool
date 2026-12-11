/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call43RealSeatCandidate
public import LeanPool.C173.C173SpringKernel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Dark Trace -/

public section
noncomputable section
open Matrix
open scoped BigOperators

namespace C173.SpringBridge

open C173.Call38 C173.Call43

private theorem column_symm (G : PairGraph) (b : Bool) (i j : Site) :
    darkColumn G b j i = darkColumn G b i j := by
  cases b
  · simp only [darkColumn, Bool.false_eq_true, ite_false]
    rw [(projector_symm G i j).2]
  · simp only [darkColumn, ite_true]
    rw [(projector_symm G i j).1]

private theorem gram_row (G : PairGraph) (b c : Bool) (i : Site) :
    (∑ j : Site, darkColumn G b j i * darkColumn G c j i) =
      if b=c then darkColumn G b i i else 0 := by
  calc
    _ = ∑ j : Site, darkColumn G b i j * darkColumn G c i j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [column_symm G b i j, column_symm G c i j]
    _ = _ := real_column_gram G b c i i

private theorem column_diagonal (G : PairGraph) (i : Site) (b : Bool) :
    darkColumn G b i i = if b then 6/16 else 9/16 := by
  have h := projector_diagonal G i
  cases b <;> simp [darkColumn, h.1, h.2]

/-- The crossed sum on the two literal 16-site dark projector tables
is their spectral diagonal product with ranks 6 and 9. No assumed
orthonormal eigenbasis or freely supplied rank is used. -/
theorem native_spring_dark_projector_product
    (G : PairGraph) (p m q n : ℝ) :
    (∑ i : Site, ∑ j : Site, (p * darkColumn G true j i + m * darkColumn G false j i)*
      (q * darkColumn G true j i + n * darkColumn G false j i)) = 6 * p * q + 9 * m * n := by
  have h (i j : Site) :
      (p * darkColumn G true j i + m * darkColumn G false j i)*
      (q * darkColumn G true j i + n * darkColumn G false j i) =
      (p * q) * (darkColumn G true j i * darkColumn G true j i)+
      (p * n) * (darkColumn G true j i * darkColumn G false j i)+
      (m * q) * (darkColumn G false j i * darkColumn G true j i)+
      (m * n) * (darkColumn G false j i * darkColumn G false j i) := by ring
  have hRow (i : Site) : (∑ j : Site, (p * darkColumn G true j i + m * darkColumn G false j i)*
      (q * darkColumn G true j i + n * darkColumn G false j i)) =
        (p * q) * (6/16) + (m * n) * (9/16) := by
    simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, gram_row, column_diagonal]
    norm_num
  simp_rw [hRow]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- The two connected crossed Wick contractions for the actual (38)
quadratic dark force, with both genuine Call38 dark covariance legs.
Their combined trace equals the original kernel with multiplicities
6 and 9 and the full factor 2T². -/
theorem native_spring_connected_dark_covariance
    (G : PairGraph) (α κ T s t : ℝ) :
    let C := darkCovEntry G α κ T s t
    (∑ i : Site, ∑ j : Site, (
      C 0 0 i j * (C 1 1 i j + α * (C 1 0 i j + C 0 1 i j) + α ^ 2 * C 0 0 i j)+
      (C 1 0 i j + α * C 0 0 i j) * (C 0 1 i j + α * C 0 0 i j))) =
      2 * T ^ 2 * C173.SpringProfile.twoTimeKernel α |s-t| κ := by
  let p := darkRate α κ true
  let m := darkRate α κ false
  let e (l : ℝ) := T/l * Real.exp (-l*|t-s|)
  let B (u v : ℝ) (i j : Site) := u * darkColumn G true j i + v * darkColumn G false j i
  let C := darkCovEntry G α κ T s t
  have h00 (i j : Site) : C 0 0 i j = B (e p) (e m) i j := by
    simp [C, darkCovEntry, temporal, B, e, p, m]
  have h01 (i j : Site) : C 0 1 i j = B (p * e p) (m * e m) i j := by
    simp [C, darkCovEntry, temporal, B, e, p, m]
    ring
  have h10 (i j : Site) : C 1 0 i j = B (p * e p) (m * e m) i j := by
    simp [C, darkCovEntry, temporal, B, e, p, m]
    ring
  have h11 (i j : Site) : C 1 1 i j = B (p ^ 2 * e p) (m ^ 2 * e m) i j := by
    simp [C, darkCovEntry, temporal, B, e, p, m]
    ring
  have hA (i j : Site) :
      C 1 1 i j + α * (C 1 0 i j + C 0 1 i j) + α ^ 2 * C 0 0 i j =
        B ((p + α) ^ 2 * e p) ((m + α) ^ 2 * e m) i j := by
    simp only [h00, h01, h10, h11, B]
    ring
  have hB (i j : Site) :
      C 1 0 i j + α * C 0 0 i j = B ((p + α) * e p) ((m + α) * e m) i j := by
    simp only [h00, h10, B]
    ring
  have hD (i j : Site) :
      C 0 1 i j + α * C 0 0 i j = B ((p + α) * e p) ((m + α) * e m) i j := by
    rw [h01, h00]
    unfold B
    ring
  have HS : (∑ i : Site, ∑ j : Site, (
      C 0 0 i j * (C 1 1 i j + α * (C 1 0 i j + C 0 1 i j) + α ^ 2 * C 0 0 i j)+
      (C 1 0 i j + α * C 0 0 i j) * (C 0 1 i j + α * C 0 0 i j))) =
    ∑ i : Site, ∑ j : Site, (
      B (e p) (e m) i j * B ((p + α) ^ 2 * e p) ((m + α) ^ 2 * e m) i j +
      B ((p + α) * e p) ((m + α) * e m) i j * B ((p + α) * e p) ((m + α) * e m) i j) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hA i j, hB i j, hD i j, h00 i j]
  change (∑ i : Site, ∑ j : Site, (
      C 0 0 i j * (C 1 1 i j + α * (C 1 0 i j + C 0 1 i j) + α ^ 2 * C 0 0 i j)+
      (C 1 0 i j + α * C 0 0 i j) * (C 0 1 i j + α * C 0 0 i j))) = _
  rw [HS]
  simp only [Finset.sum_add_distrib, B, native_spring_dark_projector_product]
  have hex (x : ℝ) : Real.exp (-x*|t-s|) ^ 2 = Real.exp (-2 * x*|s-t|) := by
    rw [pow_two, ← Real.exp_add, abs_sub_comm t s]
    congr 1
    ring
  have EE (x : ℝ) : (e x) ^ 2 = (T/x) ^ 2 * Real.exp (-2 * x*|s-t|) := by
    dsimp only [e]
    rw [mul_pow, hex]
  calc
    _ = 2 * (6 * (p + α) ^ 2 * (e p) ^ 2 + 9 * (m + α) ^ 2 * (e m) ^ 2) := by ring
    _ = _ := by
      rw [EE, EE]
      simp only [C173.SpringProfile.twoTimeKernel, C173.SpringProfile.darkMode, p, m,
        darkRate, ite_true,
        Bool.false_eq_true, ite_false]
      ring

end C173.SpringBridge
