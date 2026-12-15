/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScBalShift.Selection
import LeanPool.FPPFluctuations.Lattice.ScTight.Minimum
import LeanPool.FPPFluctuations.Lattice.ScTightGlobal
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lemmas

/-! Coercivity allows the same tie rule on all starts and on finite intervals. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory Filter Set
open scoped ENNReal

theorem ScStripFrame.twoOfferReal_lower (b : ScStripFrame) (μ : PtNorm 1)
    (N : ℕ) (hN : 2 ≤ N) (φ : Fin 2 → ℝ → ℝ) (ξ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (v : Config 1 × ℝ) (Z : ℝ)
    (hfree : ∀ i j, -Z - (|b.startHeight μ i| + |b.endHeight μ N j|) / 4 ≤
      b.freeKernel μ 0 N v.1 i j)
    (hφ : ∀ l s, |s| / 2 ≤ φ l s) (a : ScOfferIndex) :
    (|b.startHeight μ a.2.1| + |b.endHeight μ N a.2.2|) / 4 -
      (Z + (|z 0| + |z 1| + |ξ|) / 2 + |2 * ξ * v.2|) ≤ b.twoOfferReal μ N φ ξ z v a := by
  obtain ⟨first, i, j⟩ := a
  have hfin := stripTime_lt_top (by exact_mod_cast hN : (0 : ℤ) + 2 ≤ (N : ℤ)) v.1
    (sc_tight_start_inStrip N i) (sc_tight_end_inStrip N j)
  have hk := b.freeKernel_le_stripKernel μ 0 N v.1 i j
  rw [b.sc_tight_stripKernel_eq μ N v.1 i j hfin.ne, EReal.coe_le_coe_iff] at hk
  let X := b.startHeight μ i - z 0
  let Y := b.endHeight μ N j - z 1
  have hX := abs_add_le X (z 0)
  rw [sub_add_cancel] at hX
  have hY := abs_add_le Y (z 1)
  rw [sub_add_cancel] at hY
  have hp := abs_add_le (X + ξ) (-ξ)
  rw [add_neg_cancel_right, abs_neg] at hp
  have hm := abs_add_le (X - ξ) ξ
  rw [sub_add_cancel] at hm
  have hy := hφ 1 Y
  cases first
  · change _ ≤ _ + ((φ 0 (X - ξ) + 2 * ξ * v.2) + φ 1 Y)
    linarith only [hk, hfree i j, hX, hY, hm, hy, hφ 0 (X - ξ), neg_abs_le (2 * ξ * v.2)]
  · change _ ≤ _ + (φ 0 (X + ξ) + φ 1 Y)
    linarith only [hk, hfree i j, hX, hY, hp, hy, hφ 0 (X + ξ), abs_nonneg (2 * ξ * v.2)]

private theorem sc_offer_finite_band (w : ℝ) (hw : 0 < w) (a R : ℝ) :
    {i : ℤ | |((i : ℝ) - a) / w| ≤ R}.Finite := by
  obtain ⟨m, hm⟩ := exists_int_gt (|a| + R * w)
  refine (finite_Icc (-m) m).subset ?_
  intro i hi
  change |((i : ℝ) - a) / w| ≤ R at hi
  rw [abs_div, abs_of_pos hw, div_le_iff₀ hw] at hi
  have hb := abs_add_le ((i : ℝ) - a) a
  rw [sub_add_cancel] at hb
  have hab := abs_le.mp (hb.trans (by linarith only [hi, hm] : |(i : ℝ) - a| + |a| ≤ m))
  exact ⟨by exact_mod_cast hab.1, by exact_mod_cast hab.2⟩

theorem ScStripFrame.exists_twoOfferReal_minimizer (b : ScStripFrame) (μ : PtNorm 1)
    (N : ℕ) (hN : 2 ≤ N) (φ : Fin 2 → ℝ → ℝ) (ξ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (v : Config 1 × ℝ) (Z : ℝ)
    (hfree : ∀ i j, -Z - (|b.startHeight μ i| + |b.endHeight μ N j|) / 4 ≤
      b.freeKernel μ 0 N v.1 i j)
    (hφ : ∀ l s, |s| / 2 ≤ φ l s) {S : Set ℤ} (hS : 0 ∈ S) :
    ∃ a : ScOfferIndex, a.2.1 ∈ S ∧ ∀ t : ScOfferIndex, t.2.1 ∈ S →
      b.twoOfferReal μ N φ ξ z v a ≤ b.twoOfferReal μ N φ ξ z v t := by
  let cost := b.twoOfferReal μ N φ ξ z v
  let a₀ : ScOfferIndex := (true, 0, 0)
  let K := Z + (|z 0| + |z 1| + |ξ|) / 2 + |2 * ξ * v.2|
  let R := 4 * (cost a₀ + K)
  let B := {a : ScOfferIndex | a.2.1 ∈ S ∧ cost a ≤ cost a₀}
  have hw := b.sc_tight_width_pos μ
  have hfin : B.Finite := by
    refine (Set.finite_univ.prod ((sc_offer_finite_band _ hw 0 R).prod
      (sc_offer_finite_band _ hw (b.t * N) R))).subset ?_
    intro a ha
    have hc : cost a ≤ cost a₀ := ha.2
    have hl := b.twoOfferReal_lower μ N hN φ ξ z v Z hfree hφ a
    change _ / 4 - K ≤ cost a at hl
    have hsum : |b.startHeight μ a.2.1| + |b.endHeight μ N a.2.2| ≤ R := by
      dsimp only [R]
      linarith only [hl, hc]
    refine ⟨mem_univ _, ?_, (le_add_of_nonneg_left (abs_nonneg _)).trans hsum⟩
    simpa only [mem_ofPred_eq, sub_zero, ScStripFrame.startHeight] using
      (le_add_of_nonneg_right (abs_nonneg (b.endHeight μ N a.2.2))).trans hsum
  obtain ⟨a, ha, hmin⟩ := B.exists_min_image cost hfin ⟨a₀, hS, le_rfl⟩
  refine ⟨a, ha.1, fun t ht => ?_⟩
  by_cases hb : cost t ≤ cost a₀
  · exact hmin t ⟨ht, hb⟩
  · exact ha.2.trans (le_of_not_ge hb)

theorem ScStripFrame.twoMin_eq_of_minimizer (b : ScStripFrame) (μ : PtNorm 1)
    (N : ℕ) (hN : 2 ≤ N) (φ : Fin 2 → ℝ → ℝ) (ξ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (v : Config 1 × ℝ) (a : ScOfferIndex)
    (ha : ∀ t, b.twoOfferReal μ N φ ξ z v a ≤ b.twoOfferReal μ N φ ξ z v t) :
    b.twoMin μ N φ ξ v.2 v.1 z = b.twoOffer μ N φ ξ v.2 v.1 z a.1 a.2.1 a.2.2 := by
  let F (e : Bool) (i j : ℤ) := b.twoOffer μ N φ ξ v.2 v.1 z e i j
  change (⨅ e, ⨅ i, ⨅ j, F e i j) = F a.1 a.2.1 a.2.2
  refine le_antisymm ((iInf_le (fun e => ⨅ i, ⨅ j, F e i j) a.1).trans
    (iInf₂_le (f := F a.1) a.2.1 a.2.2)) ?_
  refine le_iInf fun first => le_iInf₂ fun i j => ?_
  dsimp only [F]
  rw [b.twoOffer_eq_coe_real μ N hN φ ξ z v a,
    b.twoOffer_eq_coe_real μ N hN φ ξ z v (first, i, j), EReal.coe_le_coe_iff]
  exact ha (first, i, j)

end FPPLattice
