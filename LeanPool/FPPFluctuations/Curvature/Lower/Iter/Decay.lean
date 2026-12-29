/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.SecondDiff
import LeanPool.FPPFluctuations.Curvature.Contact.Main.Useful
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Symm
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.RegDouble.Chart
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Iteration of planar derivative-window shrinkage

The envelopes in the width and shrink estimates may start at different times.
A bound for the shrink envelope at the extreme chart slope controls the earlier
windows. A grid then yields both decay bounds in pl:1750–1768.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology Pointwise

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem iter_window_mem {μ : PtNorm 1} (s l : ℝ) :
    s ∈ derivWindow μ (deriv (slopeCost μ) s) l := by
  change |deriv (slopeCost μ) s - deriv (slopeCost μ) s| ≤ Real.exp (-l)
  rw [sub_self, abs_zero]
  exact (Real.exp_pos _).le

private theorem iter_window_inf_le_one (μ : PtNorm 1) (l : ℝ) :
    sInf (derivWindow μ (deriv (slopeCost μ) 1) l) ≤ 1 := by
  by_cases hb : BddBelow (derivWindow μ (deriv (slopeCost μ) 1) l)
  · exact csInf_le hb (iter_window_mem 1 l)
  · rw [Real.sInf_of_not_bddBelow hb]
    exact zero_le_one

/-- An upper endpoint in any chart can be bounded using a window at the extreme
slope whose upper derivative cutoff is the same. -/
private theorem iter_window_sup_le (μ : PtNorm 1) (hm : Monotone (deriv (slopeCost μ)))
    {a K : ℝ} (hK : 0 ≤ K) (hwide : ∀ j ≥ a,
      windowWidth μ (deriv (slopeCost μ) 1) j ≤ K)
    {s l : ℝ} (hs : s ≤ 1) (hl : a ≤ l) :
    sSup (derivWindow μ (deriv (slopeCost μ) s) l) ≤ K + 1 := by
  let g := deriv (slopeCost μ)
  let S := derivWindow μ (g s) l
  have hextreme (j : ℝ) (hj : a ≤ j) :
      sSup (derivWindow μ (g 1) j) ≤ K + 1 := by
    have hw := hwide j hj
    rw [windowWidth] at hw
    linarith only [hw, iter_window_inf_le_one μ j]
  change sSup S ≤ K + 1
  by_cases hS : BddAbove S
  · apply csSup_le ⟨s, iter_window_mem s l⟩
    intro x hx
    by_cases hx1 : x ≤ 1
    · linarith only [hx1, hK]
    have h1x := le_of_not_ge hx1
    change |g x - g s| ≤ Real.exp (-l) at hx
    let d := g s + Real.exp (-l) - g 1
    have hdx : g x - g 1 ≤ d := by
      have := (abs_le.mp hx).2
      dsimp [d]
      linarith only [this]
    have hd0 : 0 ≤ d := (sub_nonneg.mpr (hm h1x)).trans hdx
    by_cases hd : d = 0
    · have hEq : g x = g 1 := by linarith only [hdx, hd, hm h1x]
      have hcut : g 1 = g s + Real.exp (-l) := by
        dsimp [d] at hd
        linarith only [hd]
      obtain ⟨b, hb⟩ := hS
      have hy : g 1 < g (max x b + 1) := by
        refine lt_of_le_of_ne (hm (show 1 ≤ max x b + 1 by linarith [le_max_left x b])) ?_
        intro he
        have hmem : max x b + 1 ∈ S := by
          change |g (max x b + 1) - g s| ≤ Real.exp (-l)
          rw [← he, hcut, add_sub_cancel_left, abs_of_pos (Real.exp_pos _)]
        have hh := hb hmem
        linarith only [hh, le_max_right x b]
      let e := min (Real.exp (-l)) ((g (max x b + 1) - g 1) / 2)
      have hep : 0 < e := lt_min (Real.exp_pos _) (by linarith only [hy])
      have hel : e ≤ Real.exp (-l) := min_le_left _ _
      have hlt : e < g (max x b + 1) - g 1 := by
        have := min_le_right (Real.exp (-l)) ((g (max x b + 1) - g 1) / 2)
        linarith only [this, hy]
      let j := -Real.log e
      have hej : Real.exp (-j) = e := by simp only [j, neg_neg, Real.exp_log hep]
      have hlj : l ≤ j :=
        neg_le_neg_iff.mp (Real.exp_le_exp.mp (by rwa [hej]))
      have hb' : BddAbove (derivWindow μ (g 1) j) := by
        refine ⟨max x b + 1, fun y hy' => le_of_not_gt fun hby => ?_⟩
        change |g y - g 1| ≤ Real.exp (-j) at hy'
        rw [hej] at hy'
        linarith only [(abs_le.mp hy').2, hm hby.le, hlt]
      have hmem : x ∈ derivWindow μ (g 1) j := by
        change |g x - g 1| ≤ Real.exp (-j)
        rw [hEq, sub_self, abs_zero]
        exact (Real.exp_pos _).le
      exact (le_csSup hb' hmem).trans (hextreme j (hl.trans hlj))
    · have hdp := lt_of_le_of_ne hd0 (Ne.symm hd)
      let j := -Real.log d
      have hej : Real.exp (-j) = d := by simp only [j, neg_neg, Real.exp_log hdp]
      have hdl : d ≤ Real.exp (-l) := by dsimp [d]; linarith only [hm hs]
      have hlj : l ≤ j :=
        neg_le_neg_iff.mp (Real.exp_le_exp.mp (by rwa [hej]))
      obtain ⟨b, hb⟩ := hS
      have hb' : BddAbove (derivWindow μ (g 1) j) := by
        refine ⟨max 1 b, fun y hy => ?_⟩
        by_cases hy1 : y ≤ 1
        · exact hy1.trans (le_max_left _ _)
        change |g y - g 1| ≤ Real.exp (-j) at hy
        rw [hej] at hy
        have hym : g s ≤ g y := hm (hs.trans (le_of_not_ge hy1))
        have hmem : y ∈ S := by
          change |g y - g s| ≤ Real.exp (-l)
          rw [abs_of_nonneg (sub_nonneg.mpr hym)]
          have := (abs_le.mp hy).2
          dsimp [d] at this
          linarith only [this]
        exact (hb hmem).trans (le_max_right _ _)
      have hmem : x ∈ derivWindow μ (g 1) j := by
        change |g x - g 1| ≤ Real.exp (-j)
        rwa [hej, abs_of_nonneg (sub_nonneg.mpr (hm h1x))]
      exact (le_csSup hb' hmem).trans (hextreme j (hl.trans hlj))
  · rw [Real.sSup_of_not_bddAbove hS]
    linarith only [hK]

private theorem iter_window_width_le (μ : PtNorm 1) (hm : Monotone (deriv (slopeCost μ)))
    (hodd : ∀ s, deriv (slopeCost μ) (-s) = -deriv (slopeCost μ) s)
    {a K : ℝ} (hK : 0 ≤ K) (hwide : ∀ j ≥ a,
      windowWidth μ (deriv (slopeCost μ) 1) j ≤ K)
    {s l : ℝ} (hs : |s| ≤ 1) (hl : a ≤ l) :
    windowWidth μ (deriv (slopeCost μ) s) l ≤ 2 * (K + 1) := by
  have hneg : derivWindow μ (deriv (slopeCost μ) (-s)) l =
      -derivWindow μ (deriv (slopeCost μ) s) l := by
    ext x
    change (|deriv (slopeCost μ) x - deriv (slopeCost μ) (-s)| ≤ Real.exp (-l)) ↔
      (|deriv (slopeCost μ) (-x) - deriv (slopeCost μ) s| ≤ Real.exp (-l))
    rw [hodd s, hodd x, show -deriv (slopeCost μ) x - deriv (slopeCost μ) s =
      -(deriv (slopeCost μ) x - -deriv (slopeCost μ) s) by ring, abs_neg]
  have hupper := iter_window_sup_le μ hm hK hwide (le_of_abs_le hs) hl
  have hsneg : -s ≤ 1 := by linarith only [(abs_le.mp hs).1]
  have hlower := iter_window_sup_le μ hm hK hwide hsneg hl
  rw [hneg, Real.sSup_neg] at hlower
  rw [windowWidth]
  linarith only [hupper, hlower]

private theorem iter_envelope_bddAbove (μ : PtNorm 1) (q : ℝ) {a l C : ℝ}
    (hC : 0 ≤ C) (hU : ∀ j ≥ a, windowWidth μ q j ≤ C) :
    BddAbove ((fun j : ℝ => Real.exp (-(l - j)) * windowWidth μ q j) '' Icc a l) := by
  refine ⟨C, ?_⟩
  rintro _ ⟨j, hj, rfl⟩
  exact (mul_le_mul_of_nonneg_left (hU j hj.1) (Real.exp_pos _).le).trans
    (mul_le_of_le_one_left hC (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr hj.2))))

private theorem iter_extreme_bound (μ : PtNorm 1) {a b C : ℝ}
    (hV : 0 < windowEnvelope μ (deriv (slopeCost μ) 1) a b)
    (hU : ∀ j ≥ b, windowWidth μ (deriv (slopeCost μ) 1) j ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j ≥ a, windowWidth μ (deriv (slopeCost μ) 1) j ≤ K := by
  let q := deriv (slopeCost μ) 1
  let V := windowEnvelope μ q a b
  have hbdd :
      BddAbove ((fun j : ℝ => Real.exp (-(b - j)) * windowWidth μ q j) '' Icc a b) := by
    by_contra hb
    exact hV.ne' (Real.sSup_of_not_bddAbove hb)
  refine ⟨max C (Real.exp (b - a) * V),
    (mul_pos (Real.exp_pos _) hV).le.trans (le_max_right _ _), fun j hj => ?_⟩
  by_cases hjb : b ≤ j
  · exact (hU j hjb).trans (le_max_left _ _)
  have he := le_csSup hbdd ⟨j, ⟨hj, le_of_not_ge hjb⟩, rfl⟩
  change Real.exp (-(b - j)) * windowWidth μ q j ≤ V at he
  have h := mul_le_mul_of_nonneg_left he (Real.exp_pos (b - j)).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h
  exact h.trans ((mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (sub_le_sub_left hj b)) hV.le).trans (le_max_right _ _))

/-- The part of the envelope before the common large-time threshold is still
included in the supremum. Only the new terms use width monotonicity. -/
private theorem iter_envelope_split (μ : PtNorm 1) (q : ℝ) {a l m C : ℝ}
    (ha : a ≤ l) (hlm : l ≤ m) (hC : 0 ≤ C)
    (hU : ∀ j ≥ a, windowWidth μ q j ≤ C)
    (hmono : ∀ j ≥ l, 0 ≤ windowWidth μ q j ∧ windowWidth μ q j ≤ windowWidth μ q l) :
    windowEnvelope μ q a m ≤
      max (Real.exp (l - m) * windowEnvelope μ q a l) (windowWidth μ q l) := by
  apply csSup_le ((nonempty_Icc.mpr (ha.trans hlm)).image _)
  rintro _ ⟨j, hj, rfl⟩
  by_cases hjl : j ≤ l
  · apply le_max_of_le_left
    change Real.exp (-(m - j)) * windowWidth μ q j ≤ _
    rw [show -(m - j) = (l - m) + -(l - j) by ring, Real.exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (le_csSup (iter_envelope_bddAbove μ q hC hU) ⟨j, ⟨hj.1, hjl⟩, rfl⟩) (Real.exp_pos _).le
  · apply le_max_of_le_right
    obtain ⟨hn, hle⟩ := hmono j (le_of_not_ge hjl)
    exact (mul_le_of_le_one_left hn
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr hj.2)))).trans hle

private theorem iter_prepare (μ : PtNorm 1) (hm : Monotone (deriv (slopeCost μ)))
    (hodd : ∀ s, deriv (slopeCost μ) (-s) = -deriv (slopeCost μ) s)
    {a w c C : ℝ} (hc : 0 < c) {delay loss : ℝ → ℝ}
    (hwidth : ∀ s : ℝ, |s| ≤ 1 → ∀ l ≥ w,
      let q := deriv (slopeCost μ) s
      c * Real.exp (-4 * l) ≤ windowWidth μ q l ∧ windowWidth μ q l ≤ C ∧
        ∀ j ≥ w, j ≤ l → windowWidth μ q l ≤ windowWidth μ q j)
    (hdelay : Tendsto (fun l => l - delay l) atTop atTop)
    (hshrink : ∀ᶠ l in atTop, ∀ s : ℝ, |s| ≤ 1 →
      let q := deriv (slopeCost μ) s
      a ≤ l - delay l ∧
        windowWidth μ q l ≤ (1 - loss l) * windowEnvelope μ q a (l - delay l)) :
    ∃ B A : ℝ, 0 < B ∧ ∀ s : ℝ, |s| ≤ 1 →
      let q := deriv (slopeCost μ) s
      (∀ l ≥ A, windowWidth μ q l ≤ windowEnvelope μ q a l ∧ windowEnvelope μ q a l ≤ B) ∧
      (∀ x ≥ A, ∀ y ≥ x, windowEnvelope μ q a y ≤ windowEnvelope μ q a x) ∧
      ∀ x ≥ A, ∀ l y k : ℝ, x ≤ l - delay l → l - delay l ≤ l → l + 1 ≤ y →
        k ≤ 1 → k ≤ loss l →
        windowEnvelope μ q a y ≤ Real.exp (-k) * windowEnvelope μ q a x := by
  obtain ⟨A, hA⟩ := eventually_atTop.1
    (hshrink.and ((hdelay.eventually_ge_atTop w).and (eventually_ge_atTop (max a w))))
  let b := A - delay A
  have hwA : w ≤ A := (le_max_right _ _).trans (hA A le_rfl).2.2
  have hwB : w ≤ b := (hA A le_rfl).2.1
  have hposV : 0 < windowEnvelope μ (deriv (slopeCost μ) 1) a b := by
    have hu := (hwidth 1 (by norm_num) A hwA).1
    have hsh := ((hA A le_rfl).1 1 (by norm_num)).2
    have hprod := (mul_pos hc (Real.exp_pos _)).trans_le (hu.trans hsh)
    -- A nonzero real supremum has a bounded image.
    have hne : windowEnvelope μ (deriv (slopeCost μ) 1) a b ≠ 0 := by
      intro he
      change 0 < (1 - loss A) * windowEnvelope μ (deriv (slopeCost μ) 1) a b at hprod
      rw [he, mul_zero] at hprod
      exact (lt_irrefl 0) hprod
    have hbdd :
        BddAbove ((fun j : ℝ => Real.exp (-(b - j)) *
          windowWidth μ (deriv (slopeCost μ) 1) j) '' Icc a b) := by
      by_contra hb
      exact hne (Real.sSup_of_not_bddAbove hb)
    have hbU := le_csSup hbdd ⟨b, ⟨((hA A le_rfl).1 1 (by norm_num)).1, le_rfl⟩, rfl⟩
    have hbU' : windowWidth μ (deriv (slopeCost μ) 1) b ≤
        windowEnvelope μ (deriv (slopeCost μ) 1) a b := by
      rw [windowEnvelope]
      simpa only [sub_self, neg_zero, Real.exp_zero, one_mul] using hbU
    exact (mul_pos hc (Real.exp_pos _)).trans_le
      ((hwidth 1 (by norm_num) b hwB).1.trans hbU')
  obtain ⟨K, hK, hKbound⟩ := iter_extreme_bound μ hposV
    (fun j hj => (hwidth 1 (by norm_num) j (hwB.trans hj)).2.1)
  let B := 2 * (K + 1)
  refine ⟨B, A, by dsimp [B]; linarith only [hK], fun s hs => ?_⟩
  let q := deriv (slopeCost μ) s
  let U := windowWidth μ q
  let V := windowEnvelope μ q a
  have hB : 0 ≤ B := by dsimp [B]; linarith only [hK]
  have hU (j : ℝ) (hj : a ≤ j) : U j ≤ B := iter_window_width_le μ hm hodd hK hKbound hs hj
  have hAaw : max a w ≤ A := (hA A le_rfl).2.2
  have hwa : w ≤ A := (le_max_right _ _).trans hAaw
  have haa : a ≤ A := (le_max_left _ _).trans hAaw
  have hUV (l : ℝ) (hl : A ≤ l) : U l ≤ V l := by
    have h := le_csSup (iter_envelope_bddAbove μ q (l := l) hB hU)
      ⟨l, ⟨haa.trans hl, le_rfl⟩, rfl⟩
    change windowWidth μ q l ≤ windowEnvelope μ q a l
    rw [windowEnvelope]
    simpa only [sub_self, neg_zero, Real.exp_zero, one_mul] using h
  have hVnonneg (l : ℝ) (hl : A ≤ l) : 0 ≤ V l :=
    ((mul_pos hc (Real.exp_pos _)).le.trans (hwidth s hs l (hwa.trans hl)).1).trans (hUV l hl)
  have hsplit {l m : ℝ} (hl : A ≤ l) (hlm : l ≤ m) :
      V m ≤ max (Real.exp (l - m) * V l) (U l) := by
    apply iter_envelope_split μ q (haa.trans hl) hlm hB hU
    intro j hj
    have hwj := hwa.trans (hl.trans hj)
    exact ⟨(mul_pos hc (Real.exp_pos _)).le.trans (hwidth s hs j hwj).1,
      (hwidth s hs j hwj).2.2 l (hwa.trans hl) hj⟩
  have hanti (x : ℝ) (hx : A ≤ x) (y : ℝ) (hxy : x ≤ y) : V y ≤ V x :=
    (hsplit hx hxy).trans (max_le
      (mul_le_of_le_one_left (hVnonneg x hx)
        (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hxy))) (hUV x hx))
  refine ⟨fun l hl => ⟨hUV l hl, ?_⟩, hanti, ?_⟩
  · change windowEnvelope μ q a l ≤ B
    rw [windowEnvelope]
    apply csSup_le ((nonempty_Icc.mpr (haa.trans hl)).image _)
    rintro _ ⟨j, hj, rfl⟩
    exact (mul_le_mul_of_nonneg_left (hU j hj.1) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_left hB (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (sub_nonneg.mpr hj.2))))
  · intro x hx l y k hxs hsl hly hk hkLoss
    have hxl := hxs.trans hsl
    have hl := hx.trans hxl
    have hsh := ((hA l hl).1 s hs).2
    have hq : 1 - loss l ≤ Real.exp (-k) :=
      (show 1 - loss l ≤ -k + 1 by linarith only [hkLoss]).trans (Real.add_one_le_exp _)
    have hnext : l ≤ l + 1 := le_add_of_nonneg_right zero_le_one
    calc
      V y ≤ V (l + 1) := hanti _ (hl.trans hnext) _ hly
      _ ≤ max (Real.exp (-1) * V l) (U l) := by
        simpa only [sub_add_cancel_left] using hsplit hl hnext
      _ ≤ Real.exp (-k) * V x := max_le
        (mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hk)) (hanti _ hx _ hxl)
          (hVnonneg l hl) (Real.exp_pos _).le)
        (hsh.trans (mul_le_mul hq (hanti _ hx _ hxs)
          (hVnonneg _ (hx.trans hxs)) (Real.exp_pos _).le))

/-- The grid estimate used in `Lattice/PowWidth/Iteration.lean`, for a real-valued
envelope with an arbitrary uniform bound. -/
private theorem iter_grid {V : ℝ → ℝ} {a b C D k : ℝ} (hab : a ≤ b)
    (hC : 0 ≤ C) (hD : 0 < D) (hk : 0 ≤ k) (hVa : V a ≤ C)
    (hanti : ∀ x ≥ a, ∀ y ≥ x, V y ≤ V x)
    (hstep : ∀ x ≥ a, x + D ≤ b → V (x + D) ≤ Real.exp (-k) * V x) :
    V b ≤ C * Real.exp (-k * ((b - a) / D - 1)) := by
  have hgrid : ∀ n : ℕ, a + (n : ℝ) * D ≤ b →
      V (a + (n : ℝ) * D) ≤ C * Real.exp (-k * (n : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro _
      simpa only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Real.exp_zero, mul_one] using hVa
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      intro hbound
      have hna : a ≤ a + (n : ℝ) * D := le_add_of_nonneg_right (by positivity)
      have hbase := ih ((le_add_of_nonneg_right hD.le).trans hbound)
      calc
        _ ≤ Real.exp (-k) * V (a + (n : ℝ) * D) := hstep _ hna hbound
        _ ≤ Real.exp (-k) * (C * Real.exp (-k * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hbase (Real.exp_pos _).le
        _ = _ := by
          rw [show -k * ((n : ℝ) + 1) = -k + (-k * (n : ℝ)) by ring, Real.exp_add]
          ring
  let n := ⌊(b - a) / D⌋₊
  have hfloor : (n : ℝ) ≤ (b - a) / D := Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hD.le)
  have hbound : a + (n : ℝ) * D ≤ b := by
    have := (le_div_iff₀ hD).mp hfloor
    linarith only [this]
  have hround : (b - a) / D - 1 ≤ (n : ℝ) := by
    have := Nat.lt_floor_add_one ((b - a) / D)
    dsimp [n]
    linarith only [this]
  calc
    _ ≤ V (a + (n : ℝ) * D) := hanti _ (le_add_of_nonneg_right (by positivity)) _ hbound
    _ ≤ C * Real.exp (-k * (n : ℝ)) := hgrid n hbound
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hround (neg_nonpos.mpr hk))) hC

private theorem iter_log_thin : ∀ᶠ b : ℝ in atTop, 44 * Real.log b ≤ b := by
  have hsmall := Real.isLittleO_log_id_atTop.bound (show 0 < (1 / 44 : ℝ) by norm_num)
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℝ)] with b hb h₁
  change ‖Real.log b‖ ≤ (1 / 44 : ℝ) * ‖b‖ at hb
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h₁),
    abs_of_nonneg (zero_le_one.trans h₁)] at hb
  linarith only [hb]

private theorem iter_log_delay : Tendsto (fun l : ℝ => l - 10 * Real.log l) atTop atTop := by
  refine tendsto_atTop.2 fun z => ?_
  filter_upwards [iter_log_thin, eventually_ge_atTop (2 * z), eventually_ge_atTop (0 : ℝ)]
    with l hl hz hn
  linarith only [hl, hz, hn]

private theorem iter_grid_count {b z : ℝ} (hz : 1 ≤ z) (hb : 44 * z ≤ b) :
    b / (44 * z) ≤ (b - b / 2) / (10 * z + 1) - 1 := by
  have hzpos : 0 < z := zero_lt_one.trans_le hz
  have hD : 0 < 10 * z + 1 := by linarith only [hz]
  have hD₁ : 10 * z + 1 ≤ 11 * z := by linarith only [hz]
  have hB : 0 ≤ b / 2 := by linarith only [hb, hz]
  have hquarter : b / (44 * z) = (b / 2) / (11 * z) / 2 := by
    field_simp
    ring
  have hone : 2 ≤ (b / 2) / (11 * z) :=
    (le_div_iff₀ (mul_pos (by norm_num) hzpos)).mpr (by linarith only [hb])
  have hcompare := div_le_div_of_nonneg_left hB hD hD₁
  rw [show b - b / 2 = b / 2 by ring, hquarter]
  linarith only [hone, hcompare]

private theorem iter_growing_decay {U V : ℝ → ℝ → ℝ} {C A ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hUV : ∀ s : ℝ, |s| ≤ 1 →
      (∀ l ≥ A, U s l ≤ V s l ∧ V s l ≤ C) ∧
      (∀ x ≥ A, ∀ y ≥ x, V s y ≤ V s x) ∧
      ∀ x ≥ A, ∀ l y k : ℝ, x ≤ l - 10 * Real.log l → l - 10 * Real.log l ≤ l → l + 1 ≤ y →
        k ≤ 1 → k ≤ ε / (l / Real.log l ^ 4) →
        V s y ≤ Real.exp (-k) * V s x) :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
      ∀ᶠ b : ℝ in atTop, ∀ s : ℝ, |s| ≤ 1 → U s b ≤ B * Real.exp (-(c * Real.log b ^ 3)) := by
  let η := min 1 ε
  have hη : 0 < η := lt_min zero_lt_one hε
  have hsmall := (Real.isLittleO_pow_log_id_atTop (n := 4)).bound (show 0 < (1 : ℝ) by norm_num)
  refine ⟨C, η / 704, hC, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * A), eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (2 * Real.log 2)), iter_log_thin, hsmall]
    with b hbA hb hlog hthin hsmall
  intro s hs
  obtain ⟨hV, hanti, hstep⟩ := hUV s hs
  have haA : A ≤ b / 2 := by linarith only [hbA]
  have hbpos := zero_lt_one.trans_le hb
  have hab : b / 2 ≤ b := by linarith only [hb]
  have hz : 1 ≤ Real.log b := (le_max_left _ _).trans hlog
  have hzpos := zero_lt_one.trans_le hz
  have hz₂ : 2 * Real.log 2 ≤ Real.log b := (le_max_right _ _).trans hlog
  have hpow : Real.log b ^ 4 ≤ b := by
    change ‖Real.log b ^ 4‖ ≤ 1 * ‖b‖ at hsmall
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hzpos.le _),
      abs_of_pos hbpos, one_mul] at hsmall
  let D := 10 * Real.log b + 1
  let k := η * (Real.log b / 2) ^ 4 / b
  have hD : 0 < D := by dsimp [D]; positivity
  have hk : 0 < k := by dsimp [k]; positivity
  have hk₁ : k ≤ 1 := by
    have hh : (Real.log b / 2) ^ 4 ≤ Real.log b ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hz]) _
    exact (div_le_one hbpos).mpr ((mul_le_of_le_one_left (by positivity)
      (min_le_left (1 : ℝ) ε)).trans (hh.trans hpow))
  have hgrid := iter_grid (V := V s) hab hC.le hD hk.le (hV _ haA).2
    (fun x hx y hy => hanti x (haA.trans hx) y hy) (fun x hx hxb => ?_)
  · have hcount := mul_le_mul_of_nonneg_left (iter_grid_count hz hthin) hk.le
    change k * (b / (44 * Real.log b)) ≤ k * ((b - b / 2) / D - 1) at hcount
    have hfactor : k * (b / (44 * Real.log b)) = η / 704 * Real.log b ^ 3 := by
      dsimp [k]
      field_simp [hbpos.ne', hzpos.ne']
      ring
    rw [hfactor] at hcount
    exact ((hV b (haA.trans hab)).1.trans hgrid).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [hcount])) hC.le)
  · let l := x + 10 * Real.log b
    have hxl : x ≤ l := le_add_of_nonneg_right (by positivity)
    have hbl := hx.trans hxl
    have hlb : l ≤ b := by dsimp [D, l] at *; linarith only [hxb]
    have hlpos : 0 < l := (half_pos hbpos).trans_le hbl
    have hlogl : Real.log l ≤ Real.log b := Real.log_le_log hlpos hlb
    have hhalf : Real.log b / 2 ≤ Real.log l := by
      have hh := Real.log_le_log (half_pos hbpos) hbl
      rw [Real.log_div hbpos.ne' (by norm_num)] at hh
      linarith only [hh, hz₂]
    have hlogpos : 0 < Real.log l := (half_pos hzpos).trans_le hhalf
    have hpow' : (Real.log b / 2) ^ 4 ≤ Real.log l ^ 4 :=
      pow_le_pow_left₀ (by positivity) hhalf _
    have hloss : k ≤ ε / (l / Real.log l ^ 4) := calc
      k ≤ η * (Real.log b / 2) ^ 4 / l :=
        div_le_div_of_nonneg_left (by positivity) hlpos hlb
      _ ≤ ε * Real.log l ^ 4 / l :=
        div_le_div_of_nonneg_right (mul_le_mul (min_le_right _ _) hpow'
          (by positivity) hε.le) hlpos.le
      _ = _ := by rw [div_div_eq_mul_div]
    exact hstep x (haA.trans hx) l (x + D) k
      (by dsimp [l]; linarith only [hlogl])
      (sub_le_self _ (by positivity))
      (by dsimp [l, D]; linarith)
      hk₁ hloss

private theorem iter_constant_decay {U V : ℝ → ℝ → ℝ} {C A L ε : ℝ}
    (hC : 0 < C) (hL : 0 < L) (hε : 0 < ε)
    (hUV : ∀ s : ℝ, |s| ≤ 1 →
      (∀ l ≥ A, U s l ≤ V s l ∧ V s l ≤ C) ∧
      (∀ x ≥ A, ∀ y ≥ x, V s y ≤ V s x) ∧
      ∀ x ≥ A, ∀ l y k : ℝ, x ≤ l - L → l - L ≤ l → l + 1 ≤ y →
        k ≤ 1 → k ≤ ε / 1 →
        V s y ≤ Real.exp (-k) * V s x) :
    ∃ B α : ℝ, 0 < B ∧ 0 < α ∧ α ≤ 1 ∧
      ∀ᶠ b : ℝ in atTop, ∀ s : ℝ, |s| ≤ 1 → U s b ≤ B * Real.exp (-α * b) := by
  let D := L + 1
  let k := min 1 ε
  have hD : 0 < D := add_pos hL zero_lt_one
  have hk : 0 < k := lt_min zero_lt_one hε
  have hk₁ : k ≤ 1 := min_le_left _ _
  refine ⟨C * Real.exp (k * (A / D + 1)), k / D, by positivity, div_pos hk hD,
    (div_le_one hD).mpr (hk₁.trans (le_add_of_nonneg_left hL.le)), ?_⟩
  filter_upwards [eventually_ge_atTop A] with b hb
  intro s hs
  obtain ⟨hV, hanti, hstep⟩ := hUV s hs
  have hgrid := iter_grid (V := V s) hb hC.le hD hk.le (hV _ le_rfl).2 hanti
    (fun x hx _ => hstep x hx (x + L) (x + D) k (by linarith)
      (sub_le_self _ hL.le) (by dsimp [D]; linarith) hk₁ (by simpa only [div_one] using
        (min_le_right (1 : ℝ) ε)))
  refine ((hV b hb).1.trans hgrid).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- `f:initial` (pl:1752–1754, proof pl:1760–1768), given the width,
shrinkage, and differentiability estimates. -/
theorem windowWidth_initial_of_useful_of_inputs
    (h_windowWidth_bounds_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ κ l₀ c C : ℝ, 0 < κ ∧ 1 ≤ l₀ ∧ 0 < c ∧ 0 < C ∧ ∀ s₀ : ℝ, |s₀| ≤ 1 →
        let q := deriv (slopeCost μ) s₀
        ∀ l : ℝ, l₀ ≤ l →
          (derivWindow μ q l).Nonempty ∧ BddAbove (derivWindow μ q l) ∧
          BddBelow (derivWindow μ q l) ∧
          deriv (slopeCost μ) (sSup (derivWindow μ q l)) = q + Real.exp (-l) ∧
          deriv (slopeCost μ) (sInf (derivWindow μ q l)) = q - Real.exp (-l) ∧
          (∀ s ∈ derivWindow μ q l, |deriv (slopeCost μ) s| ≤ μ.val (pt2 0 1) - 3 * κ) ∧
          c * Real.exp (-4 * l) ≤ windowWidth μ q l ∧ windowWidth μ q l ≤ C ∧
          windowWidth μ q l ≤ windowEnvelope μ q l₀ l ∧ windowEnvelope μ q l₀ l ≤ C ∧
          ∀ l' : ℝ, l₀ ≤ l' → l' ≤ l →
            windowWidth μ q l ≤ windowWidth μ q l' ∧
            windowEnvelope μ q l₀ l ≤ windowEnvelope μ q l₀ l')
    (h_windowWidth_shrink_of_contactBound :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ (a : ℝ) (movementParameter : Option ℕ),
        (match movementParameter with | none => 0 < a | some m => a = 200 ∧ m₀ ≤ m) →
        ContactBound P μ a →
        ∃ l₀ ε L₀ : ℝ, 1 ≤ l₀ ∧ 0 < ε ∧ 2 ≤ L₀ ∧
        ∀ᶠ l : ℝ in atTop, ∀ s₀ : ℝ, |s₀| ≤ 1 →
          let q := deriv (slopeCost μ) s₀
          let L := if movementParameter.isNone then 10 * Real.log l else L₀
          let M := if movementParameter.isNone then l / Real.log l ^ 4 else 1
          l₀ ≤ l - L ∧
            windowWidth μ q l ≤ (1 - ε / M) * windowEnvelope μ q l₀ (l - L))
    (h_secondDiff_le_rpow_and_isC1HolderOnCircle :
      ∀ (F : Measure ℝ≥0)
      [IsProbabilityMeasure F] (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
      (_hε' : ε < 1 / 2),
      (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
        secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε)) ∧
      IsC1HolderOnCircle μ (1 / 2 - ε) ∧
      (∀ t : ℝ, DifferentiableAt ℝ (slopeCost μ) t) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
        |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ l : ℝ in atTop, ∀ s₀ : ℝ, |s₀| ≤ 1 →
      windowWidth μ (deriv (slopeCost μ) s₀) l ≤ C * Real.exp (-(c * Real.log l ^ 3)) := by
  obtain ⟨_, _, hd, _⟩ :=
    h_secondDiff_le_rpow_and_isC1HolderOnCircle F hU P hP μ hμ (1 / 4) (by norm_num) (by norm_num)
  have hm : Monotone (deriv (slopeCost μ)) :=
    fun s t hst => (slopeCost_convexOn μ).monotoneOn_deriv (fun u _ => hd u)
      (mem_univ s) (mem_univ t) hst
  have hodd := regDouble_deriv_neg μ hd (fun t => (slopeCost_neg F P hP μ hμ t).symm)
  obtain ⟨_, w, c, C, _, _, hc, _, hwidth⟩ := h_windowWidth_bounds_of_useful F hU P hP μ hμ
  have hwidth' (s : ℝ) (hs : |s| ≤ 1) (l : ℝ) (hl : w ≤ l) :
      let q := deriv (slopeCost μ) s
      c * Real.exp (-4 * l) ≤ windowWidth μ q l ∧ windowWidth μ q l ≤ C ∧
        ∀ j ≥ w, j ≤ l → windowWidth μ q l ≤ windowWidth μ q j := by
    obtain ⟨_, _, _, _, _, _, hlo, hup, _, _, hanti⟩ := hwidth s hs l hl
    exact ⟨hlo, hup, fun j hj hjl => (hanti j hj hjl).1⟩
  obtain ⟨a, ha, hcontact⟩ := exists_contactBound_of_useful F hU P hP μ hμ
  obtain ⟨_, _, hsh⟩ := h_windowWidth_shrink_of_contactBound F hU P hP μ hμ
  obtain ⟨_, ε, _, _, hε, _, hshrink⟩ := hsh a none ha hcontact
  obtain ⟨B, A, hB, hstep⟩ := iter_prepare μ hm hodd hc hwidth' iter_log_delay hshrink
  exact iter_growing_decay (A := A) hB hε hstep

/-- `f:finalW` (pl:1756–1758), given the width, shrinkage, and differentiability
estimates and assuming `cts_200`. -/
theorem windowWidth_final_of_contactBound_of_inputs
    (h_windowWidth_bounds_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ κ l₀ c C : ℝ, 0 < κ ∧ 1 ≤ l₀ ∧ 0 < c ∧ 0 < C ∧ ∀ s₀ : ℝ, |s₀| ≤ 1 →
        let q := deriv (slopeCost μ) s₀
        ∀ l : ℝ, l₀ ≤ l →
          (derivWindow μ q l).Nonempty ∧ BddAbove (derivWindow μ q l) ∧
          BddBelow (derivWindow μ q l) ∧
          deriv (slopeCost μ) (sSup (derivWindow μ q l)) = q + Real.exp (-l) ∧
          deriv (slopeCost μ) (sInf (derivWindow μ q l)) = q - Real.exp (-l) ∧
          (∀ s ∈ derivWindow μ q l, |deriv (slopeCost μ) s| ≤ μ.val (pt2 0 1) - 3 * κ) ∧
          c * Real.exp (-4 * l) ≤ windowWidth μ q l ∧ windowWidth μ q l ≤ C ∧
          windowWidth μ q l ≤ windowEnvelope μ q l₀ l ∧ windowEnvelope μ q l₀ l ≤ C ∧
          ∀ l' : ℝ, l₀ ≤ l' → l' ≤ l →
            windowWidth μ q l ≤ windowWidth μ q l' ∧
            windowEnvelope μ q l₀ l ≤ windowEnvelope μ q l₀ l')
    (h_windowWidth_shrink_of_contactBound :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ (a : ℝ) (movementParameter : Option ℕ),
        (match movementParameter with | none => 0 < a | some m => a = 200 ∧ m₀ ≤ m) →
        ContactBound P μ a →
        ∃ l₀ ε L₀ : ℝ, 1 ≤ l₀ ∧ 0 < ε ∧ 2 ≤ L₀ ∧
        ∀ᶠ l : ℝ in atTop, ∀ s₀ : ℝ, |s₀| ≤ 1 →
          let q := deriv (slopeCost μ) s₀
          let L := if movementParameter.isNone then 10 * Real.log l else L₀
          let M := if movementParameter.isNone then l / Real.log l ^ 4 else 1
          l₀ ≤ l - L ∧
            windowWidth μ q l ≤ (1 - ε / M) * windowEnvelope μ q l₀ (l - L))
    (h_secondDiff_le_rpow_and_isC1HolderOnCircle :
      ∀ (F : Measure ℝ≥0)
      [IsProbabilityMeasure F] (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
      (_hε' : ε < 1 / 2),
      (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
        secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε)) ∧
      IsC1HolderOnCircle μ (1 / 2 - ε) ∧
      (∀ t : ℝ, DifferentiableAt ℝ (slopeCost μ) t) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
        |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (h200 : ContactBound P μ 200) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ α ≤ 1 ∧ ∀ᶠ l : ℝ in atTop, ∀ s₀ : ℝ, |s₀| ≤ 1 →
      windowWidth μ (deriv (slopeCost μ) s₀) l ≤ C * Real.exp (-α * l) := by
  obtain ⟨_, _, hd, _⟩ :=
    h_secondDiff_le_rpow_and_isC1HolderOnCircle F hU P hP μ hμ (1 / 4) (by norm_num) (by norm_num)
  have hm : Monotone (deriv (slopeCost μ)) :=
    fun s t hst => (slopeCost_convexOn μ).monotoneOn_deriv (fun u _ => hd u)
      (mem_univ s) (mem_univ t) hst
  have hodd := regDouble_deriv_neg μ hd (fun t => (slopeCost_neg F P hP μ hμ t).symm)
  obtain ⟨_, w, c, C, _, _, hc, _, hwidth⟩ := h_windowWidth_bounds_of_useful F hU P hP μ hμ
  have hwidth' (s : ℝ) (hs : |s| ≤ 1) (l : ℝ) (hl : w ≤ l) :
      let q := deriv (slopeCost μ) s
      c * Real.exp (-4 * l) ≤ windowWidth μ q l ∧ windowWidth μ q l ≤ C ∧
        ∀ j ≥ w, j ≤ l → windowWidth μ q l ≤ windowWidth μ q j := by
    obtain ⟨_, _, _, _, _, _, hlo, hup, _, _, hanti⟩ := hwidth s hs l hl
    exact ⟨hlo, hup, fun j hj hjl => (hanti j hj hjl).1⟩
  obtain ⟨m₀, _, hsh⟩ := h_windowWidth_shrink_of_contactBound F hU P hP μ hμ
  obtain ⟨_, ε, L, _, hε, hL, hshrink⟩ := hsh 200 (some m₀) ⟨rfl, le_rfl⟩ h200
  have hdelay : Tendsto (fun l : ℝ => l - L) atTop atTop :=
    tendsto_atTop.2 fun z => eventually_atTop.2 ⟨z + L, fun l hl => by linarith only [hl]⟩
  obtain ⟨B, A, hB, hstep⟩ := iter_prepare μ hm hodd hc hwidth' hdelay hshrink
  exact iter_constant_decay (A := A) hB (by linarith only [hL]) hε hstep

end FPPCurvature
