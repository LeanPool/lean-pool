/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200DirectMoments

/-! # Exponential conditional-list certification at the actual spatial rate -/

@[expose] public section

namespace C200.Coding
open Real Filter Set Finset C200.Physical U3
open scoped Topology ENNReal
noncomputable section

/-- Common positive moment order and two short-block thresholds with rate slack.
The first moment and second moment are for the actual joint and side distributions. -/
structure TypicalParams {R k : ℕ} (u T : Fin R → ℝ) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (B : ℝ) where
  /-- The base block length used to choose both moment thresholds. -/
  n : ℕ
  positive : 0 < n
  /-- The upper joint self-information threshold for one base block. -/
  A : ℝ
  /-- The lower side self-information threshold for one base block. -/
  S : ℝ
  margin : A - S < n * B
  /-- The positive exponential tilting parameter used in both moment bounds. -/
  s : ℝ
  hs : 0 < s
  hsmall : s < 1 / 2
  left_gain : lowMoment (nativePair R (k + 1) n u T (shared blank read)) s < Real.exp (s * A)
  right_gain :
    highMoment (nativePair R k n u T (sideProfile read)) (0 : Fin k → G n) s <
      Real.exp (-s * S)

/-- The asymptotic entropy threshold is the difference of the *true* signed
joint and side entropy rates. Every strict excess above it gives one fixed base
block and one common positive moment order with simultaneous exponential gains. -/
theorem actual_typical_parameters {R k : ℕ} (u T : Fin R → ℝ) (hT : ∀ j, 0 < T j)
    (blank : Fin R) (read : Fin (k + 1) → Fin R) :
    ∃ hj hd : ℝ,
      Tendsto (fun n => shannon (directLaw R (k + 1) n u T (shared blank read)) / n) atTop
          (𝓝 hj) ∧
        Tendsto (fun n => shannon (directLaw R k n u T (sideProfile read)) / n) atTop (𝓝 hd) ∧
          ∀ B : ℝ, hj - hd < B → Nonempty (TypicalParams u T blank read B) :=
  by
  let jp := shared blank read
  let dp := sideProfile read
  obtain ⟨hj, _, jh, _, jU⟩ := signed_spatial_rate R (k + 1) u T hT (fun _ => blank) read
  obtain ⟨hd, _, dh, dL, _⟩ :=
    signed_spatial_rate R k u T hT (fun _ => read 0) (fun i => read i.succ)
  refine ⟨hj, hd, jh, dh, ?_⟩
  intro B gap
  have ab := finite_block_slack jU dL gap
  obtain ⟨n, hpos, C, D, jlo, dhi, margin⟩ := ((eventually_gt_atTop (0 : ℕ)).and ab).exists
  have rpos : 0 < (n : ℝ) := by exact_mod_cast hpos
  let A := n * C
  let S := n * D
  let J := nativePair R (k + 1) n u T jp
  let V := nativePair R k n u T dp
  have jbound : shannon J < A :=
    by
    change shannon J / (n : ℝ) < C at jlo
    simpa [A, mul_comm] using (div_lt_iff₀ rpos).mp jlo
  have dbound : S < entropyGiven V (0 : Fin k → G n) :=
    by
    change D < entropyGiven V (0 : Fin k → G n) / (n : ℝ) at dhi
    simpa [S, mul_comm] using (lt_div_iff₀ rpos).mp dhi
  have jg : ∀ᶠ s in nhdsWithin 0 (Ioi 0), lowMoment J s < Real.exp (s * A) :=
    joint_thermal_gain R n u T hT (nativeDescriptor (k + 1) n jp) A jbound
  have dg :
    ∀ᶠ s in nhdsWithin 0 (Ioi 0), highMoment V (0 : Fin k → G n) s < Real.exp (-s * S) :=
    thermal_side_gain R k n u T hT dp S dbound
  have hsmall : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), s < 1 / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hpos' : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hs, hsm, j, d⟩ := (hpos'.and (hsmall.and (jg.and dg))).exists
  exact
    ⟨⟨n, hpos, A, S, (by dsimp [A, S]; nlinarith [mul_lt_mul_of_pos_left margin rpos]), s, hs,
        hsm, j, d⟩⟩

/-- Left and right decay constants for the actual two-tailed spatial certificate. -/
def rhoLeft {R k : ℕ} {u T : Fin R → ℝ} {blank : Fin R} {read : Fin (k + 1) → Fin R} {B : ℝ}
    (P : TypicalParams u T blank read B) :=
  Real.exp (-(P.s * P.A)) * lowMoment (nativePair R (k + 1) P.n u T (shared blank read)) P.s

/-- High side-mass decay constant paired with the joint light-atom constant. -/
def rhoRight {R k : ℕ} {u T : Fin R → ℝ} {blank : Fin R} {read : Fin (k + 1) → Fin R} {B : ℝ}
    (P : TypicalParams u T blank read B) :=
  Real.exp (P.s * P.S) *
    highMoment (nativePair R k P.n u T (sideProfile read)) (0 : Fin k → G P.n) P.s

/-- Both bases of the geometric probability bound are nonnegative and strictly less
than one; the constants do not depend on the eventual inner block size. -/
theorem rate_bases {R k : ℕ} {u T : Fin R → ℝ} {blank : Fin R} {read : Fin (k + 1) → Fin R}
    {B : ℝ} (P : TypicalParams u T blank read B) :
    0 ≤ rhoLeft P ∧ rhoLeft P < 1 ∧ 0 ≤ rhoRight P ∧ rhoRight P < 1 :=
  by
  have nn {X : Type} (a : X → ℝ≥0∞) : 0 ≤ lowMoment a P.s :=
    tsum_nonneg fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg _
  have nh {X A : Type} [Fintype A] [DecidableEq A] (a : X × A → ℝ≥0∞) (y : A) :
    0 ≤ highMoment a y P.s :=
    tsum_nonneg fun _ =>
      mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  refine
    ⟨mul_nonneg (Real.exp_nonneg _) (nn _), ?_, mul_nonneg (Real.exp_nonneg _) (nh _ _), ?_⟩
  · have e := mul_lt_mul_of_pos_left P.left_gain (Real.exp_pos (-(P.s * P.A)))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at e
    exact e
  · have e := mul_lt_mul_of_pos_left P.right_gain (Real.exp_pos (P.s * P.S))
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero] at e
    exact e

/-- The optimal actual rational top lists lose exponentially little mass, up to
ONE whole-table L¹ approximation, for every length that is a multiple of the
chosen base block. This is a fixed-K achievability lemma and does not assert
that a particular rational thermal approximation is computable at any bit cost. -/
theorem actual_top_miss {R k : ℕ} {u T : Fin R → ℝ} (hT : ∀ i, 0 < T i) {blank : Fin R}
    {read : Fin (k + 1) → Fin R} {B : ℝ} (P : TypicalParams u T blank read B) (t : ℕ)
    (Q : Side (t * P.n) k → G (t * P.n) → ℚ) (hq : ∀ s a, 0 ≤ Q s a) :
    let L := t * P.n
    let cap := ⌈Real.exp ((L : ℝ) * B)⌉₊
    let p := jointTable L u T blank read
    missedTable (fun s a => (Q s a : ℝ)) (fun s => topList cap (Q s)) ≤
      rhoLeft P ^ t + rhoRight P ^ t + ∑ s, ∑ a, |(Q s a : ℝ) - p s a| :=
  by
  let L := t * P.n
  let cap := ⌈Real.exp ((L : ℝ) * B)⌉₊
  let p := jointTable L u T blank read
  let lo := Real.exp (-(t : ℝ) * P.A)
  let hi := Real.exp (-(t : ℝ) * P.S)
  have fit : hi ≤ (cap : ℝ) * lo :=
    by
    have h := Nat.le_ceil (Real.exp ((L : ℝ) * B))
    have u : hi ≤ Real.exp ((L : ℝ) * B) * lo :=
      by
      dsimp [hi, lo, L]; rw [← Real.exp_add, Real.exp_le_exp, Nat.cast_mul]
      nlinarith [mul_le_mul_of_nonneg_left P.margin.le (Nat.cast_nonneg t : 0 ≤ (t : ℝ))]
    exact u.trans (mul_le_mul_of_nonneg_right h (Real.exp_nonneg _))
  have base :=
    top_miss_moments p Q (fun _ _ => ENNReal.toReal_nonneg) hq lo hi P.s (Real.exp_pos _)
      (Real.exp_pos _) P.hs cap fit
  let J := lowMoment (nativePair R (k + 1) P.n u T (shared blank read)) P.s
  let D := highMoment (nativePair R k P.n u T (sideProfile read)) (0 : Fin k → G P.n) P.s
  have joint : (∑ s, ∑ a, (p s a) ^ (1 - P.s)) ≤ J ^ t :=
    by
    have h := (direct_moments R (k + 1) P.n t u T hT (shared blank read) P.hs P.hsmall).1
    rw [report_test_coords] at h
    exact h
  have side : (∑ s, (∑ a, p s a) ^ (1 + P.s)) ≤ D ^ t :=
    by
    have h := (direct_moments R k P.n t u T hT (sideProfile read) P.hs P.hsmall).2
    simpa only [p, fun s => joint_side_real L u T hT blank read s] using h
  have hLo : lo ^ P.s = Real.exp (-(P.s * P.A)) ^ t := by
    rw [← Real.exp_natCast_mul, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1;
    ring
  have hHi : (hi ^ P.s)⁻¹ = Real.exp (P.s * P.S) ^ t := by
    rw [← Real.exp_natCast_mul, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ←
      Real.exp_neg];
    congr 1; ring
  have b1 :=
    mul_le_mul_of_nonneg_left joint (Real.rpow_nonneg (x := lo) (Real.exp_nonneg _) P.s)
  have b2 :=
    div_le_div_of_nonneg_right side (Real.rpow_nonneg (x := hi) (Real.exp_nonneg _) P.s)
  apply base.trans
  apply add_le_add_left
  apply add_le_add
  · change _ ≤ (Real.exp (-(P.s * P.A)) * J) ^ t
    rw [mul_pow, ← hLo]
    exact b1
  · change _ ≤ (Real.exp (P.s * P.S) * D) ^ t
    rw [mul_pow, ← hHi, mul_comm (hi ^ P.s)⁻¹, ← div_eq_mul_inv]
    exact b2

end
end C200.Coding
