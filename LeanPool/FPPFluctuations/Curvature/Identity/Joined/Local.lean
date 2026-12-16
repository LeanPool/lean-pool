/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Joined.Budget
public import LeanPool.FPPFluctuations.Curvature.Identity.Joined.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Freq.ShellGeometry
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI

/-! Reading the shell tests on each clipped piece and transferring scale units. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph
open scoped ENNReal

theorem joined_piece_length_eq (L : ℕ) (i₀ a b : ℤ) (I : ℤ × ℤ) :
    (((i₀ + min b I.2 : ℤ) : ℝ) - ((i₀ + max a I.1 : ℤ) : ℝ)) * L =
      joinedPieceLength L a b I := by
  simp only [joinedPieceLength, Int.cast_add, Int.cast_sub]
  ring

theorem joined_shell_lag_eq (L : ℕ) (i₀ : ℤ) (I : ℤ × ℤ) :
    (((i₀ + I.2 : ℤ) : ℝ) - ((i₀ + I.1 : ℤ) : ℝ)) * L = ((I.2 : ℝ) - I.1) * L := by
  simp only [Int.cast_add]
  ring

theorem joined_local_tests (μ : PtNorm 1) (t h : ℝ) (L : ℕ) (N : ℝ)
    (c₁ uStar ε p lam : ℝ) (i₀ : ℤ) {r Z : ℝ} (ω : Config 1)
    (hL : (L : ℝ) ≤ N) (hL₁ : 1 ≤ L) (hp : 0 ≤ p) (hr : 0 < r) (hZ : 0 ≤ Z)
    (hz : shellZ μ t h L N c₁ uStar ε p lam i₀ r ω ≤ ENNReal.ofReal Z)
    {I : ℤ × ℤ} (hI : I ∈ shellIntervals (shellCount L N)) :
    IntervalTests μ t h L (i₀ + I.1) (i₀ + I.2) c₁ uStar ε p
      (Z * chiRatio ((I.2 - I.1) * L) r ^ lam) ω :=
  intervalTests_of_intervalZ_le μ t h L hL₁ (i₀ + I.1) (i₀ + I.2)
    (add_lt_add_right (freq_shellIntervals_length hL hI).1 i₀)
    c₁ uStar ε p hp ω _
    (joined_intervalZ_le_of_shellZ_le μ t h L N c₁ uStar ε p lam i₀ ω hL (by omega) hr hZ hz hI)

theorem joined_piece_linear (μ : PtNorm 1) (t h : ℝ) {K L : ℕ}
    (hL : 1 ≤ L) (i₀ a b : ℤ) (c₁ uStar ε p lam r Z : ℝ) (hZ : 0 ≤ Z) (hp : 0 ≤ p)
    (hr : 0 < r) (ω : Config 1)
    {I : ℤ × ℤ} (hI : I ∈ joinedShellPieces K a b)
    (hTest : IntervalTests μ t h L (i₀ + I.1) (i₀ + I.2) c₁ uStar ε p
      (Z * chiRatio ((I.2 - I.1) * L) r ^ lam) ω)
    (v : JoinedWalkPiece)
    (hv : IsLayeredWalk L (i₀ + max a I.1) (i₀ + min b I.2) v.walk) :
    c₁ * |v.offset t| / scaleR μ (joinedPieceLength L a b I) t -
        joinedPieceError μ t h L p lam Z r a b I v.start v.finish ≤ v.cost μ t ω := by
  let i := i₀ + max a I.1
  let j := i₀ + min b I.2
  let B := joinedPieceLength L a b I
  have hB := joined_piece_length_eq L i₀ a b I
  change (((j : ℤ) : ℝ) - ((i : ℤ) : ℝ)) * L = B at hB
  have hI' := (joinedShellPieces_mem.mp hI).2
  have hB' : (L : ℝ) ≤ B := joinedPieceLength_ge hI
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  by_cases hn : v.walk.Nil
  · obtain ⟨x, y, π⟩ := v
    change π.Nil at hn
    cases hn
    simp only [JoinedWalkPiece.offset, JoinedWalkPiece.cost, sub_self, lineOffset,
      Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Int.cast_zero, mul_zero, abs_zero, zero_div,
      reducedCost, walkCost, Walk.darts_nil, List.map_nil, List.sum_nil, NNReal.coe_zero,
      tangentLine, add_zero, zero_sub, neg_nonpos]
    unfold joinedPieceError testError
    have hh : (0 : ℝ) ≤ ((I.2 : ℝ) - I.1) * L :=
      mul_nonneg (sub_nonneg.mpr (by exact_mod_cast
        ((le_max_right ..).trans (hI'.le.trans (min_le_right ..))))) hL₀.le
    have hpow : 0 ≤ chiRatio ((I.2 - I.1) * L) r ^ lam :=
      Real.rpow_nonneg ((div_nonneg hh hr.le).trans (le_max_left ..)) _
    have hl : 0 ≤ Real.log (2 + ((I.2 - I.1) * L) / B) :=
      Real.log_nonneg (by have := div_nonneg hh (hL₀.le.trans hB'); linarith)
    have hlog : 0 ≤ Real.log (profileH μ t h B x x) :=
      Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (joined_profileH_ge_two μ t h B x x))
    have hQ : 0 ≤ scaleR μ B t := Real.sSup_nonneg fun _ ha => ha.1.le
    have hbase := add_nonneg (add_nonneg (mul_nonneg hZ hpow) hl) hlog
    exact mul_nonneg (mul_nonneg hp (Real.rpow_nonneg hbase _)) hQ
  · have hleft : ((i₀ + I.1 : ℤ) : ℝ) * L ≤ (i : ℝ) * L :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (add_le_add_right (le_max_right a I.1) i₀))
        hL₀.le
    have hright : (i : ℝ) * L + B ≤ ((i₀ + I.2 : ℤ) : ℝ) * L := by
      have hh : (j : ℝ) * L ≤ ((i₀ + I.2 : ℤ) : ℝ) * L :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (add_le_add_right (min_le_right b I.2) i₀))
          hL₀.le
      linarith only [hB, hh]
    have hs (x : Vertex 1) (hx : x ∈ v.walk.support) :
        (i : ℝ) * L ≤ x.1 ∧ (x.1 : ℝ) ≤ (i : ℝ) * L + B := by
      obtain ⟨h₁, h₂⟩ := joined_walk_columns hL v.walk hv hn hx
      refine ⟨by exact_mod_cast h₁, ?_⟩
      have hh : (x.1 : ℝ) ≤ (j : ℝ) * L := by exact_mod_cast h₂
      linarith only [hB, hh]
    have hh := hTest.1 B ((i : ℝ) * L) hB' hleft hright v.start v.finish v.walk
      (IsLayeredWalk.mono hv (add_le_add_right (le_max_right a I.1) i₀) (add_le_add_right
        (min_le_right b I.2) i₀)) hs
    rw [joined_shell_lag_eq] at hh
    exact hh

/-- The upper growth estimate squares to the transverse scale comparison. -/
theorem joined_scaleW_le (μ : PtNorm 1) (t : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : scaleR μ b t ≤ Real.sqrt (b / a) * scaleR μ a t) :
    scaleW μ b t ≤ (b / a) * scaleW μ a t := by
  have h₀ : 0 ≤ scaleR μ b t := Real.sSup_nonneg fun _ hx => hx.1.le
  have h₁ := pow_le_pow_left₀ h₀ h 2
  rw [mul_pow, Real.sq_sqrt (div_nonneg (ha.le.trans hab) ha.le)] at h₁
  exact h₁

end FPPCurvature
