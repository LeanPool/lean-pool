/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs
import LeanPool.FPPFluctuations.Lattice.ScTightGlobal
import LeanPool.FPPFluctuations.Lattice.ScWidth.Spec
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith

/-! Deterministic coercivity and attainment of penalized strip minima. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory Set
open scoped ENNReal

theorem ScStripFrame.sc_tight_width_pos (b : ScStripFrame) (μ : PtNorm 1) :
    0 < b.width μ :=
  (scWidth_spec μ (Nat.cast_pos.mpr (zero_lt_one.trans_le b.hn)) b.hQ b.t).1

theorem sc_tight_start_inStrip (N : ℕ) (i : ℤ) : InStrip 0 N (vtx 0 i) :=
  ⟨le_rfl, Int.natCast_nonneg N⟩

theorem sc_tight_end_inStrip (N : ℕ) (k : ℤ) : InStrip 0 N (vtx N k) :=
  ⟨Int.natCast_nonneg N, le_rfl⟩

theorem ScStripFrame.sc_tight_stripKernel_eq (b : ScStripFrame) (μ : PtNorm 1)
    (N : ℕ) (ω : Config 1) (i k : ℤ)
    (hfin : stripTime 0 N ω (vtx 0 i) (vtx N k) ≠ ⊤) :
    b.stripKernel μ 0 N ω i k =
      (b.reduced μ (vtx 0 i) (vtx N k)
        (stripTime 0 N ω (vtx 0 i) (vtx N k)).toReal : EReal) := by
  have hd : vtx (N : ℤ) k - vtx 0 i = vtx N (k - i) :=
    Prod.ext (sub_zero _) rfl
  have hc : ((stripTime 0 N ω (vtx 0 i) (vtx N k)).toReal : EReal) =
      (stripTime 0 N ω (vtx 0 i) (vtx N k) : EReal) := by
    rw [← EReal.toReal_coe_ennreal]
    exact EReal.coe_toReal (EReal.coe_ennreal_eq_top_iff.not.mpr hfin)
      (EReal.coe_ennreal_ne_bot _)
  simp only [ScStripFrame.stripKernel, ScStripFrame.reduced, zero_add, hd,
    Prod.fst_zero]
  let r := (stripTime 0 N ω (vtx 0 i) (vtx N k)).toReal
  let a := scLinear μ b.t (b.secant μ) (vtx N (k - i))
  change (_ - (a : EReal)) * ((1 / b.Q : ℝ) : EReal) = (( (r - a) / b.Q : ℝ) : EReal)
  rw [div_eq_mul_one_div (r - a), EReal.coe_mul, EReal.coe_sub, hc]

theorem ScStripFrame.sc_tight_penaltyPair_eq (b : ScStripFrame) (μ : PtNorm 1)
    (N : ℕ) (hN : 2 ≤ N) (φ : Fin 2 → ℝ → ℝ) (ω : Config 1)
    (z : EuclideanSpace ℝ (Fin 2)) (i k : ℤ) :
    b.penaltyPair μ 0 N φ ω z i k =
      ((b.reduced μ (vtx 0 i) (vtx N k)
        (stripTime 0 N ω (vtx 0 i) (vtx N k)).toReal +
        (φ 0 (b.startHeight μ i - z 0) + φ 1 (b.endHeight μ N k - z 1)) : ℝ) : EReal) := by
  have hfin := stripTime_lt_top (by exact_mod_cast hN : (0 : ℤ) + 2 ≤ (N : ℤ)) ω
    (sc_tight_start_inStrip N i) (sc_tight_end_inStrip N k)
  rw [ScStripFrame.penaltyPair, b.sc_tight_stripKernel_eq μ N ω i k hfin.ne, EReal.coe_add
    (b.reduced μ (vtx 0 i) (vtx N k) _)]

theorem ScStripFrame.sc_tight_measurable_penalized (b : ScStripFrame) (μ : PtNorm 1)
    (N : ℕ) (hN : 2 ≤ N) (φ : Fin 2 → ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    Measurable (fun ω => b.penalized μ 0 N φ ω z) := by
  apply Measurable.iInf
  intro i
  apply Measurable.iInf
  intro k
  simp only [b.sc_tight_penaltyPair_eq μ N hN, ScStripFrame.reduced]
  exact ((((measurable_stripTime 0 N _ _).ennreal_toReal.sub_const _).div_const _).add_const
    _).coe_real_ereal

theorem ScStripFrame.sc_tight_penalized_le_pair (b : ScStripFrame) (μ : PtNorm 1)
    (N : ℕ) (φ : Fin 2 → ℝ → ℝ) (ω : Config 1)
    (z : EuclideanSpace ℝ (Fin 2)) (i k : ℤ) :
    b.penalized μ 0 N φ ω z ≤ b.penaltyPair μ 0 N φ ω z i k :=
  iInf₂_le (f := fun i k => b.penaltyPair μ 0 N φ ω z i k) i k

theorem ScStripFrame.sc_tight_pair_lower (b : ScStripFrame) (μ : PtNorm 1)
    (N : ℕ) (φ : Fin 2 → ℝ → ℝ) (ω : Config 1)
    (z : EuclideanSpace ℝ (Fin 2)) {a Z : ℝ}
    (hfree : ∀ i k, -Z - (|b.startHeight μ i| + |b.endHeight μ N k|) / 4 ≤
      b.freeKernel μ 0 N ω i k)
    (hφ : ∀ l s, a * |s| ≤ φ l s) (ha : 0 ≤ a) (i k : ℤ) :
    (((a - 1 / 4) * (|b.startHeight μ i| + |b.endHeight μ N k|) -
      Z - a * (|z 0| + |z 1|) : ℝ) : EReal) ≤ b.penaltyPair μ 0 N φ ω z i k := by
  have htriangle (s t : ℝ) : |s| - |t| ≤ |s - t| := by
    have h := abs_add_le (s - t) t
    rw [sub_add_cancel] at h
    linarith only [h]
  have h₀ := (mul_le_mul_of_nonneg_left (htriangle (b.startHeight μ i) (z 0)) ha).trans
    (hφ 0 (b.startHeight μ i - z 0))
  have h₁ := (mul_le_mul_of_nonneg_left (htriangle (b.endHeight μ N k) (z 1)) ha).trans
    (hφ 1 (b.endHeight μ N k - z 1))
  refine le_trans (b := ((b.freeKernel μ 0 N ω i k +
    (φ 0 (b.startHeight μ i - z 0) + φ 1 (b.endHeight μ N k - z 1)) : ℝ) : EReal)) ?_ ?_
  · exact EReal.coe_le_coe_iff.mpr (by nlinarith only [h₀, h₁, hfree i k])
  · rw [EReal.coe_add, ScStripFrame.penaltyPair]
    exact add_le_add_left (b.freeKernel_le_stripKernel μ 0 N ω i k) _

private theorem sc_tight_finite_int_band (w : ℝ) (hw : 0 < w) (a R : ℝ) :
    {i : ℤ | |((i : ℝ) - a) / w| ≤ R}.Finite := by
  obtain ⟨l, hl⟩ := exists_int_gt (|a| + R * w)
  refine (finite_Icc (-l) l).subset ?_
  intro i hi
  change |((i : ℝ) - a) / w| ≤ R at hi
  rw [abs_div, abs_of_pos hw, div_le_iff₀ hw] at hi
  have hb := abs_add_le ((i : ℝ) - a) a
  rw [sub_add_cancel] at hb
  have h := abs_le.mp (hb.trans (by linarith only [hi, hl] : |(i : ℝ) - a| + |a| ≤ l))
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

theorem ScStripFrame.sc_tight_exists_minimum (b : ScStripFrame) (μ : PtNorm 1)
    (N : ℕ) (hN : 2 ≤ N) (φ : Fin 2 → ℝ → ℝ) (ω : Config 1)
    (z : EuclideanSpace ℝ (Fin 2)) (Z : ℝ)
    (hfree : ∀ i k, -Z - (|b.startHeight μ i| + |b.endHeight μ N k|) / 4 ≤
      b.freeKernel μ 0 N ω i k)
    (hφ : ∀ l s, |s| / 2 ≤ φ l s) :
    ∃ (i k : ℤ) (m : ℝ), b.penaltyPair μ 0 N φ ω z i k = (m : EReal) ∧
      b.penalized μ 0 N φ ω z = (m : EReal) := by
  let f (p : ℤ × ℤ) := b.penaltyPair μ 0 N φ ω z p.1 p.2
  let g := f (0, 0)
  let R := 4 * (g.toReal + Z + (|z 0| + |z 1|) / 2)
  have he (i k : ℤ) : (f (i, k)).toReal = (b.reduced μ (vtx 0 i) (vtx N k)
      (stripTime 0 N ω (vtx 0 i) (vtx N k)).toReal +
      (φ 0 (b.startHeight μ i - z 0) + φ 1 (b.endHeight μ N k - z 1))) := by
    dsimp only [f]
    rw [b.sc_tight_penaltyPair_eq μ N hN, EReal.toReal_coe]
  have hc (i k : ℤ) : ((f (i, k)).toReal : EReal) = f (i, k) := by
    rw [he]
    exact (b.sc_tight_penaltyPair_eq μ N hN φ ω z i k).symm
  let S := {p : ℤ × ℤ | f p ≤ g}
  have hS : S.Finite := by
    have hwidth := b.sc_tight_width_pos μ
    refine ((sc_tight_finite_int_band _ hwidth 0 R).prod
      (sc_tight_finite_int_band _ hwidth (b.t * N) R)).subset ?_
    rintro ⟨i, k⟩ hik
    have hbound := b.sc_tight_pair_lower μ N φ ω z hfree
      (a := 1 / 2) (fun l s => by linarith only [hφ l s]) (by norm_num) i k
    change f (i, k) ≤ f (0, 0) at hik
    have h := hbound.trans hik
    change _ ≤ f (0, 0) at h
    rw [← hc 0 0, EReal.coe_le_coe_iff] at h
    have hm : |b.startHeight μ i| + |b.endHeight μ N k| ≤ R := by
      dsimp only [R, g]
      linarith only [h]
    exact ⟨by simpa only [mem_ofPred_eq, sub_zero, ScStripFrame.startHeight] using
      (le_add_of_nonneg_right (abs_nonneg (b.endHeight μ N k))).trans hm,
      (le_add_of_nonneg_left (abs_nonneg (b.startHeight μ i))).trans hm⟩
  obtain ⟨⟨i, k⟩, hik, hmin⟩ := S.exists_min_image f hS ⟨(0, 0), show f (0, 0) ≤ g from le_rfl⟩
  refine ⟨i, k, (f (i, k)).toReal, (hc i k).symm, ?_⟩
  rw [hc]
  refine le_antisymm (b.sc_tight_penalized_le_pair μ N φ ω z i k) (le_iInf₂ fun u v => ?_)
  by_cases hp : (u, v) ∈ S
  · exact hmin (u, v) hp
  · change ¬ f (u, v) ≤ g at hp
    exact (show f (i, k) ≤ g from hik).trans (le_of_lt (lt_of_not_ge hp))

end FPPLattice
