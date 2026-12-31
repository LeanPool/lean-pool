/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTransfer
public import LeanPool.FPPFluctuations.Lattice.PowTree.Defs
public import LeanPool.FPPFluctuations.Lattice.PowWidth.Defs
public import LeanPool.FPPFluctuations.Lattice.PowShrink.Direction
public import LeanPool.FPPFluctuations.Lattice.PowShrink.Shape
import LeanPool.FPPFluctuations.Lattice.PowShrink.Envelope
import LeanPool.FPPFluctuations.Lattice.PowShrink.Error
import LeanPool.FPPFluctuations.Lattice.PowShrink.Schedule
import LeanPool.FPPFluctuations.Lattice.PowShrink.Window
import LeanPool.FPPFluctuations.Lattice.PowWidth.Endpoints
import LeanPool.FPPFluctuations.Lattice.PowWidth.Regularity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Delayed shrink bounds from the fixed-movement obstruction and the consequences of width decay.
-/

public section

namespace FPPLattice

open CurvatureVariance Set Filter
open scoped Topology

private theorem pow_shrink_eventually_no_bad_window (μ : PtNorm 1) (a c : ℝ)
    (movementParameter : Option ℕ)
    (hob : ∀ (t w : ℕ → ℝ), Tendsto (fun n => w n / n) atTop (𝓝 0) →
      (∀ᶠ n in atTop, |t n| ≤ 3 / 2 ∧ (n : ℝ) ^ (1 / 8 : ℝ) ≤ w n ∧ PowSlowWindow n (t n) (w n) μ) →
      ∀ᶠ n in atTop,
        c * w n / (powMovement a movementParameter n : ℝ) ≤ powErrorScale μ n (t n) (w n) ^ 2)
    (hdefault : ∀ᶠ n : ℕ in atTop, PowSlowWindow n 0 ((n : ℝ) ^ (1 / 8 : ℝ)) μ)
    (B : ℕ → ℝ → ℝ → Prop)
    (hbad : ∀ n t w, B n t w →
      |t| ≤ 3 / 2 ∧ (n : ℝ) ^ (1 / 8 : ℝ) ≤ w ∧ PowSlowWindow n t w μ ∧
        powErrorScale μ n t w ^ 2 < c * w / (powMovement a movementParameter n : ℝ))
    (hsmall : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ t w, B n t w → w / n < δ) :
    ∀ᶠ n : ℕ in atTop, ¬ ∃ t w, B n t w := by
  classical
  let tw : ℕ → ℝ × ℝ := fun n =>
    if h : ∃ p : ℝ × ℝ, B n p.1 p.2 then h.choose else (0, (n : ℝ) ^ (1 / 8 : ℝ))
  have hchosen (n : ℕ) (h : ∃ t w, B n t w) : B n (tw n).1 (tw n).2 := by
    have hp : ∃ p : ℝ × ℝ, B n p.1 p.2 := by obtain ⟨t, w, hw⟩ := h; exact ⟨(t, w), hw⟩
    simpa only [tw, dite_eq_left hp] using hp.choose_spec
  have hotherwise (n : ℕ) (h : ¬ ∃ t w, B n t w) : tw n = (0, (n : ℝ) ^ (1 / 8 : ℝ)) :=
    dite_eq_right (fun ⟨p, hp⟩ => h ⟨p.1, p.2, hp⟩)
  have hadm : ∀ᶠ n in atTop, |(tw n).1| ≤ 3 / 2 ∧
      (n : ℝ) ^ (1 / 8 : ℝ) ≤ (tw n).2 ∧ PowSlowWindow n (tw n).1 (tw n).2 μ := by
    filter_upwards [hdefault] with n hn
    by_cases h : ∃ t w, B n t w
    · obtain ⟨h₁, h₂, h₃, _⟩ := hbad _ _ _ (hchosen n h)
      exact ⟨h₁, h₂, h₃⟩
    · rw [hotherwise n h]
      exact ⟨by norm_num, le_rfl, hn⟩
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 8 : ℝ) / n) atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 7 / 8 by norm_num)).comp
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    change (n : ℝ) ^ (-(7 / 8) : ℝ) = _
    rw [show (-(7 / 8) : ℝ) = 1 / 8 - 1 by norm_num, Real.rpow_sub hn', Real.rpow_one]
  have htw : Tendsto (fun n => (tw n).2 / n) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro δ hδ
      filter_upwards [hadm] with n hn
      exact hδ.trans_le (div_nonneg ((Real.rpow_nonneg (Nat.cast_nonneg n) _).trans hn.2.1)
        (Nat.cast_nonneg n))
    · intro δ hδ
      filter_upwards [hsmall δ hδ, hlim.eventually (gt_mem_nhds hδ)] with n h hn
      by_cases h' : ∃ t w, B n t w
      · exact h _ _ (hchosen n h')
      · rw [hotherwise n h']
        exact hn
  filter_upwards [hob (fun n => (tw n).1) (fun n => (tw n).2) htw hadm] with n hn h
  exact (not_lt_of_ge hn) (hbad _ _ _ (hchosen n h)).2.2.2

private theorem pow_shrink_error_lt {c D E w m ε M L : ℝ}
    (hD : 0 < D) (hw : 0 < w) (hm : 0 < m) (hε : 0 < ε) (hM : 0 < M) (hE : 0 ≤ E)
    (hbound : E ≤ D * Real.sqrt w * (Real.sqrt (2 * (ε / M)) + Real.exp (-(2 / 5) * L)))
    (hsmall : m * (ε / M + Real.exp (-(4 / 5) * L)) < c / (4 * D ^ 2)) :
    E ^ 2 < c * w / m := by
  let x := ε / M
  let y := Real.exp (-(2 / 5) * L)
  have hx : 0 ≤ x := div_nonneg hε.le hM.le
  have hy : 0 ≤ y := (Real.exp_pos _).le
  have hy₂ : y ^ 2 = Real.exp (-(4 / 5) * L) := by
    dsimp [y]
    rw [pow_two, ← Real.exp_add]
    congr 1; ring
  have hsqrt := Real.sq_sqrt (show 0 ≤ 2 * x by positivity)
  have hsum : (Real.sqrt (2 * x) + y) ^ 2 ≤ 4 * (x + y ^ 2) := by
    nlinarith only [sq_nonneg (Real.sqrt (2 * x) - y), hsqrt, sq_nonneg y]
  have hsq := pow_le_pow_left₀ hE hbound 2
  change E ^ 2 ≤ (D * Real.sqrt w * (Real.sqrt (2 * x) + y)) ^ 2 at hsq
  rw [mul_pow, mul_pow, Real.sq_sqrt hw.le] at hsq
  apply (lt_div_iff₀ hm).mpr
  calc
    E ^ 2 * m ≤ (D ^ 2 * w * (Real.sqrt (2 * x) + y) ^ 2) * m :=
      mul_le_mul_of_nonneg_right hsq hm.le
    _ ≤ (D ^ 2 * w * (4 * (x + y ^ 2))) * m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity)) hm.le
    _ = (4 * D ^ 2) * (m * (x + y ^ 2)) * w := by ring
    _ < c * w := by
      rw [hy₂]
      have h := (lt_div_iff₀ (show 0 < 4 * D ^ 2 by positivity)).mp hsmall
      rw [mul_comm (4 * D ^ 2)]
      exact mul_lt_mul_of_pos_right h hw

/-- power.tex, lines 588–638. The fixed-movement obstruction implies delayed shrinkage. -/
theorem pow_shrink_of_obstruction
    (μ : PtNorm 1) (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) (hC1 : IsC1HolderOnCircle μ
        (1 / 4))
    (a : ℝ) (movementParameter : Option ℕ)
    (hm : (movementParameter = none ∧ 0 < a ∧ a < 1) ∨
      (∃ m : ℕ, movementParameter = some m ∧ 0 < m ∧ a = 200))
    (hobstruction :
      ∃ c : ℝ, 0 < c ∧ ∀ c₀ : ℝ, 0 < c₀ → ∀ (t w : ℕ → ℝ),
        Tendsto (fun n => w n / n) atTop (𝓝 0) →
        (∀ᶠ n in atTop, |t n| ≤ 3 / 2 ∧ (n : ℝ) ^ c₀ ≤ w n ∧ PowSlowWindow n (t n) (w n) μ) →
        ∀ᶠ n in atTop,
          c * w n / (powMovement a movementParameter n : ℝ) ≤ powErrorScale μ n (t n) (w n) ^ 2) :
    ∃ l₀ ε L₀ : ℝ, 1 ≤ l₀ ∧ 0 < ε ∧ 2 ≤ L₀ ∧
    ∀ᶠ l : ℝ in atTop, ∀ t : Set.Icc (-1 : ℝ) 1,
      let L := if movementParameter.isNone then 10 * Real.log l else L₀
      let M := if movementParameter.isNone then powShrinkFactor (a / 200) l else 1
      ∃ hl : l₀ ≤ l - L, powWidth μ t l ≤
        (1 - ε / M) * powWidthEnvelope μ t l₀ ⟨l - L, hl⟩ := by
  obtain ⟨l₀, b, hl₀, hb, hend, hvanish⟩ := pow_width_endpoints μ hS hC1
  obtain ⟨hd, H, hH, hholder⟩ := pow_slopeCost_deriv_holder μ hC1
  have hmono := (pow_slopeCost_deriv_strictMono μ hS hd).monotone
  obtain ⟨C, hC, henv⟩ := pow_shrink_envelope_bound μ hS hC1 hb hend
  obtain ⟨c, hc, hob⟩ := hobstruction
  let D := 4 + 2 * C
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨ε, L₀, hε, hε', hL₀, hsched⟩ :=
    pow_shrink_schedule a movementParameter hm l₀ (c / (4 * D ^ 2)) (by positivity)
  refine ⟨l₀, ε, L₀, hl₀, hε, hL₀, ?_⟩
  let B (n : ℕ) (z w : ℝ) : Prop :=
    (|z| ≤ 3 / 2 ∧ (n : ℝ) ^ (1 / 8 : ℝ) ≤ w ∧ PowSlowWindow n z w μ ∧
      powErrorScale μ n z w ^ 2 < c * w / (powMovement a movementParameter n : ℝ)) ∧
      ∃ l : ℝ, ∃ t : Icc (-1 : ℝ) 1, Real.log n ≤ 7 * l ∧ w = (n : ℝ) * powWidth μ t l
  have hsmall (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∀ z w, B n z w → w / n < δ := by
    obtain ⟨j, _, hj⟩ := hvanish (δ / 2) (half_pos hδ)
    filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (7 * j)]
      with n hn z w hz
    obtain ⟨l, t, hlog, rfl⟩ := hz.2
    have hn₀ : (n : ℝ) ≠ 0 := by
      exact_mod_cast (show n ≠ 0 by have := hz.1.2.2.1.1; omega)
    rw [mul_div_cancel_left₀ _ hn₀]
    exact (hj l (by change 7 * j ≤ Real.log n at hn; linarith only [hn, hlog]) t).trans_lt
      (by linarith only [hδ])
  have hnot := pow_shrink_eventually_no_bad_window μ a c movementParameter
    (hob (1 / 8) (by norm_num)) (pow_shrink_default_slow μ H hH hholder)
    B (fun _ _ _ h => h.1) hsmall
  obtain ⟨N, hN⟩ := eventually_atTop.mp hnot
  filter_upwards [hsched, pow_shrink_length b hb, pow_shrink_window_error μ hd hmono,
    eventually_ge_atTop (Real.log N + 1), eventually_ge_atTop (1 : ℝ)] with l hsch hlen herr hlarge
      hl₁ t
  let L := if movementParameter.isNone then 10 * Real.log l else L₀
  let M := if movementParameter.isNone then powShrinkFactor (a / 200) l else 1
  let k := l - L
  let x := sInf (powDerivativeWindow μ t l)
  let y := sSup (powDerivativeWindow μ t l)
  let u := powWidth μ t l
  let z := (x + y) / 2
  let n := ⌈Real.exp (2 * l - L) / u⌉₊
  let w := (n : ℝ) * u
  obtain ⟨hL, hL', hk, hM, hmove⟩ := hsch
  change l₀ ≤ k at hk
  have hkl : k + 2 ≤ l := by dsimp [k]; linarith only [hL]
  have hl : l₀ ≤ l := by linarith only [hk, hkl]
  have hL₀' : 0 ≤ L := by linarith only [hL]
  obtain ⟨hx, hy, hx', hy', hu⟩ := hend l hl t
  obtain ⟨hn, hnlog, hnlog', hw, hw', hwp⟩ := hlen L u hL' hu (pow_width_le_four μ t l)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hMn : 0 < M := zero_lt_one.trans_le hM
  have hδ : 0 ≤ ε / M := by positivity
  have hδ' : ε / M ≤ 1 / 2 := (div_le_self hε.le hM).trans (hε'.trans (by norm_num))
  refine ⟨hk, ?_⟩
  by_contra! hfail
  obtain ⟨hf₁, hf₂⟩ := pow_shrink_widths_of_failure μ t hk hδ hδ' hfail
  have hB (s : ℝ) (hs : s ∈ ({x, y} : Set ℝ)) :
      envelopeB μ (1 / 10) 1 n s ≤ Real.sqrt (2 * (2 * (ε / M)) * w) +
        C * w ^ (1 / 10 : ℝ) * Real.exp ((l - L) * (4 / 5)) :=
    henv t l k n (2 * (ε / M)) hk hkl hnR hf₁ hf₂ s (by simpa only [mem_insert_iff,
      mem_singleton_iff] using hs)
  have huv : y - x = u := rfl
  have hxy : x ≤ y := by linarith only [huv, pow_width_nonneg μ t l]
  have hgap : deriv (slopeCost μ) y - deriv (slopeCost μ) x = 2 * Real.exp (-l) := by
    change deriv (slopeCost μ) x = _ at hx'
    change deriv (slopeCost μ) y = _ at hy'
    rw [hx', hy']
    ring
  obtain ⟨hz, hslow, hE, hE'⟩ := herr n x y L (2 * (ε / M)) C hn (hnlog' hL₀')
    hxy hx hy hgap hL₀' (by positivity) hC.le (by rwa [huv]) (by rwa [huv])
    (by simpa only [huv] using hB)
  rw [huv] at hslow hE hE'
  obtain ⟨hmpos, hmsmall⟩ := hmove n hnlog (hnlog' hL₀')
  have hmpos' : (0 : ℝ) < powMovement a movementParameter n := by exact_mod_cast hmpos
  have hwpos : 0 < w := (Real.exp_pos _).trans_le hw
  have hlt := pow_shrink_error_lt hD hwpos hmpos' hε hMn hE hE' hmsmall
  apply hN n _ ⟨z, w, ⟨hz, hwp hL₀', hslow, hlt⟩, l, t, hnlog' hL₀', rfl⟩
  by_cases hN₀ : N = 0
  · simp [hN₀]
  · have hNpos : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN₀
    have hnpos : 0 < (n : ℝ) := zero_lt_one.trans_le hnR
    have hh := Real.log_le_log_iff hNpos hnpos |>.mp
      (show Real.log N ≤ Real.log n from (by linarith only [hlarge] : Real.log N ≤ l).trans hnlog)
    exact_mod_cast hh

end FPPLattice
