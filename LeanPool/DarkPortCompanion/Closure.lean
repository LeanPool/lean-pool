/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DarkPortCompanion.Detector

/-!
# Closure of log-convex sequences

Companion results by Joe Bolle with Kai (AI assistant),
Apache-2.0, helping the original proposer Fierthraix
(LeanPool issue #1545; Fierthraix/dark-port-log-convexity
v1.0.0, MIT, OpenAI Codex for Fierthraix), whose detector
inequality is equation (B8) of Hertz et al. (2026),
DOI 10.1007/s40509-026-00402-0.  No original code is copied
and no quantum-optical theorem is claimed.  Proved here:
finite log-convex rational sequences are closed under
mixture, pointwise product, loss weighting, affine
reindexing with stride two, powers, and pointwise maximum,
while pointwise minimum and reciprocals behave oppositely.
These are the coefficient-level operations a loss or
mixture model applies before any generating function is
formed.
-/

namespace LeanPool.DarkPortCompanion

public section

/-- Main result: the sum of two nonnegative log-convex
sequences is log-convex.  Mixing two count distributions
therefore preserves log-convexity at the coefficient level,
the finite companion to the mixture behaviour behind the
original proposal of Fierthraix (issue #1545) and Hertz
et al., DOI 10.1007/s40509-026-00402-0.  The cross term is
controlled by the root-free arithmetic-geometric mean step
`two_mul_le_of_sq_le_mul`. -/
theorem logConvex_add {a b : Nat → Rat}
    (ha : NonnegSeq a) (hb : NonnegSeq b)
    (hca : LogConvex a) (hcb : LogConvex b) :
    LogConvex (addSeq a b) := by
  intro n
  unfold addSeq
  have h1 := hca n
  have h2 := hcb n
  have hprod : (a (n + 1) * a (n + 1))
        * (b (n + 1) * b (n + 1))
      ≤ (a n * a (n + 2)) * (b n * b (n + 2)) :=
    mul_le_mul_nonneg h1 h2 (sq_nonneg _) (sq_nonneg _)
  have hcross : 2 * (a (n + 1) * b (n + 1))
      ≤ a n * b (n + 2) + b n * a (n + 2) := by
    apply two_mul_le_of_sq_le_mul
    · exact Rat.mul_nonneg (ha _) (hb _)
    · exact Rat.mul_nonneg (ha n) (hb _)
    · exact Rat.mul_nonneg (hb n) (ha _)
    · grind
  grind

/-- Main result: every weighted mixture `w * a + (1-w) * b`
with `w` in `[0, 1]` of nonnegative log-convex sequences is
log-convex.  Convex combinations of sources are safe. -/
theorem logConvex_mix {a b : Nat → Rat} {w : Rat}
    (ha : NonnegSeq a) (hb : NonnegSeq b)
    (hca : LogConvex a) (hcb : LogConvex b)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    LogConvex (mixSeq w a b) := by
  have hsum := logConvex_add
    (nonnegSeq_scale ha hw0)
    (nonnegSeq_scale hb (by grind))
    (logConvex_scale hca w)
    (logConvex_scale hcb (1 - w))
  intro n
  have h := hsum n
  unfold addSeq mixSeq at *
  grind

/-- Mixture at weight `0` is the second sequence exactly;
the endpoint is not a limit statement. -/
theorem mixSeq_zero (a b : Nat → Rat) : mixSeq 0 a b = b := by
  funext n
  unfold mixSeq
  grind

/-- Mixture at weight `1` is the first sequence exactly. -/
theorem mixSeq_one (a b : Nat → Rat) : mixSeq 1 a b = a := by
  funext n
  unfold mixSeq
  grind

/-- Three-source mixtures are log-convex, by iterating the
two-source closure; no new cross term appears. -/
theorem logConvex_add_three {a b c : Nat → Rat}
    (ha : NonnegSeq a) (hb : NonnegSeq b)
    (hc : NonnegSeq c) (hca : LogConvex a)
    (hcb : LogConvex b) (hcc : LogConvex c) :
    LogConvex (addSeq (addSeq a b) c) :=
  logConvex_add
    (fun n => by
      unfold addSeq
      have h1 := ha n
      have h2 := hb n
      grind)
    hc (logConvex_add ha hb hca hcb) hcc

/-- Main result: the pointwise product of log-convex
sequences is log-convex, with no sign hypothesis, since
both sides are products of the two given inequalities.
Contrast the detector triple, where products multiply the
constant instead. -/
theorem logConvex_prod {a b : Nat → Rat}
    (hca : LogConvex a) (hcb : LogConvex b) :
    LogConvex (prodSeq a b) := by
  intro n
  unfold prodSeq
  have hprod := mul_le_mul_nonneg (hca n) (hcb n)
    (sq_nonneg _) (sq_nonneg _)
  grind

/-- Loss weighting preserves log-convexity for every
transmission factor: `eta^n * a n` is log-convex whenever
`a` is, because both sides acquire the same factor
`eta^(2n+2)`.  This is the coefficient shadow of the affine
transmission change in the original loss result. -/
theorem logConvex_lossSeq {a : Nat → Rat}
    (h : LogConvex a) (eta : Rat) :
    LogConvex (lossSeq eta a) := by
  intro n
  unfold lossSeq
  have hmul := Rat.mul_le_mul_of_nonneg_left (h n)
    (sq_nonneg (eta ^ (n + 1)))
  have e1 : eta ^ n * eta ^ (n + 2)
      = eta ^ (n + 1) * eta ^ (n + 1) := by
    have h1 := pow_add_rat eta n (n + 2)
    have h2 := pow_add_rat eta (n + 1) (n + 1)
    have he : n + (n + 2) = (n + 1) + (n + 1) := by grind
    grind
  grind

/-- Main result: combined affine reindexing, loss
weighting, and scaling preserve log-convexity:
`c * eta^n * a (n + m)` is log-convex whenever `a` is.
Offset, transmission, and normalization can therefore be
applied in any order at the coefficient level. -/
theorem logConvex_affine_loss_reindex {a : Nat → Rat}
    (h : LogConvex a) (c eta : Rat) (m : Nat) :
    LogConvex (fun n => c * eta ^ n * a (n + m)) := by
  have hcomp := logConvex_scale
    (logConvex_lossSeq (logConvex_shift h m) eta) c
  intro n
  have h' := hcomp n
  unfold lossSeq shiftSeq at h'
  grind

/-- Stride-one affine reindexing is exactly shifting. -/
theorem strideSeq_one (m : Nat) (a : Nat → Rat) :
    strideSeq 1 m a = shiftSeq m a := by
  funext n
  unfold strideSeq shiftSeq
  grind

/-- Stride-zero reindexing is the constant sequence at the
offset term, hence log-convex: collapsing all counts to
one level destroys information but not the inequality. -/
theorem logConvex_stride_zero (m : Nat) (a : Nat → Rat) :
    LogConvex (strideSeq 0 m a) := by
  intro n
  unfold strideSeq
  grind

/-- Main result: stride-two affine reindexing preserves
log-convexity for positive sequences.  The even and odd
subsequences of a positive log-convex count sequence are
log-convex.  The proof multiplies the two outer
log-convexity inequalities and cancels the middle square,
using positivity exactly where cancellation needs it. -/
theorem logConvex_stride_two {a : Nat → Rat}
    (ha : PosSeq a) (h : LogConvex a) (m : Nat) :
    LogConvex (strideSeq 2 m a) := by
  intro n
  unfold strideSeq
  have e1 : m + 2 * (n + 1) = (m + 2 * n) + 2 := by grind
  have e2 : m + 2 * (n + 2) = (m + 2 * n) + 4 := by grind
  rw [e1, e2]
  have h0 := h (m + 2 * n)
  have h1 := h (m + 2 * n + 1)
  have h2 := h (m + 2 * n + 2)
  have i1 : m + 2 * n + 1 + 1 = (m + 2 * n) + 2 := by grind
  have i2 : m + 2 * n + 1 + 2 = (m + 2 * n) + 3 := by grind
  have i3 : m + 2 * n + 2 + 1 = (m + 2 * n) + 3 := by grind
  have i4 : m + 2 * n + 2 + 2 = (m + 2 * n) + 4 := by grind
  rw [i1, i2] at h1
  rw [i3, i4] at h2
  have hprod : (a (m + 2 * n + 1) * a (m + 2 * n + 1))
        * (a ((m + 2 * n) + 3) * a ((m + 2 * n) + 3))
      ≤ (a (m + 2 * n) * a ((m + 2 * n) + 2))
        * (a ((m + 2 * n) + 2) * a ((m + 2 * n) + 4)) :=
    mul_le_mul_nonneg h0 h2 (sq_nonneg _) (sq_nonneg _)
  have hmid : (a ((m + 2 * n) + 2) * a ((m + 2 * n) + 2))
        * (a ((m + 2 * n) + 2) * a ((m + 2 * n) + 2))
      ≤ (a (m + 2 * n + 1) * a (m + 2 * n + 1))
        * (a ((m + 2 * n) + 3) * a ((m + 2 * n) + 3)) := by
    have hsq := sq_le_sq_of_nonneg (sq_nonneg _) h1
    grind
  have hcancel : a ((m + 2 * n) + 2)
        * a ((m + 2 * n) + 2)
      ≤ a (m + 2 * n) * a ((m + 2 * n) + 4) := by
    apply le_of_mul_le_mul_pos
      (c := a ((m + 2 * n) + 2) * a ((m + 2 * n) + 2))
    · exact Rat.mul_pos (ha _) (ha _)
    · grind
  exact hcancel

/-- The even subsequence of a positive log-convex sequence
is log-convex. -/
theorem logConvex_even {a : Nat → Rat} (ha : PosSeq a)
    (h : LogConvex a) : LogConvex (strideSeq 2 0 a) :=
  logConvex_stride_two ha h 0

/-- The odd subsequence of a positive log-convex sequence
is log-convex. -/
theorem logConvex_odd {a : Nat → Rat} (ha : PosSeq a)
    (h : LogConvex a) : LogConvex (strideSeq 2 1 a) :=
  logConvex_stride_two ha h 1

/-- Powers preserve order on nonnegative rationals, by
induction on the exponent. -/
theorem pow_le_pow_of_nonneg {x y : Rat} (hx : 0 ≤ x)
    (h : x ≤ y) : ∀ k : Nat, x ^ k ≤ y ^ k
  | 0 => by grind
  | k + 1 => by
      have ih := pow_le_pow_of_nonneg hx h k
      have e1 : x ^ (k + 1) = x ^ k * x := by grind
      have e2 : y ^ (k + 1) = y ^ k * y := by grind
      rw [e1, e2]
      exact mul_le_mul_nonneg ih h (pow_nonneg hx k) hx

/-- Pointwise powers of a nonnegative log-convex sequence
are log-convex for every natural exponent: raising counts
to a power cannot break the inequality. -/
theorem logConvex_powSeq {a : Nat → Rat}
    (h : LogConvex a) (k : Nat) :
    LogConvex (fun n => (a n) ^ k) := by
  intro n
  have hpow := pow_le_pow_of_nonneg (sq_nonneg (a (n + 1)))
    (h n) k
  have e1 : (a (n + 1) * a (n + 1)) ^ k
      = (a (n + 1)) ^ k * (a (n + 1)) ^ k :=
    pow_mul_rat _ _ k
  have e2 : (a n * a (n + 2)) ^ k
      = (a n) ^ k * (a (n + 2)) ^ k :=
    pow_mul_rat _ _ k
  grind

/-- Cross-multiplied division comparison, the ratio form
of log-convexity without square roots. -/
theorem div_le_div_cross {a b c d : Rat} (hb : 0 < b)
    (hd : 0 < d) (h : a * d ≤ c * b) : a / b ≤ c / d := by
  by_cases hle : a / b ≤ c / d
  · exact hle
  · exfalso
    have hlt : c / d < a / b := by grind
    have hpos : (0 : Rat) < b * d := Rat.mul_pos hb hd
    have hmul : (c / d) * (b * d) < (a / b) * (b * d) :=
      Rat.mul_lt_mul_of_pos_right hlt hpos
    have e1 : (c / d) * (b * d) = c * b := by grind
    have e2 : (a / b) * (b * d) = a * d := by grind
    rw [e1, e2] at hmul
    grind

/-- Ratios of a positive log-convex sequence increase:
`a (n+1) / a n <= a (n+2) / a (n+1)`.  Growth, once
present, does not decelerate. -/
theorem logConvex_ratio_mono {a : Nat → Rat}
    (ha : PosSeq a) (h : LogConvex a) (n : Nat) :
    a (n + 1) / a n ≤ a (n + 2) / a (n + 1) :=
  div_le_div_cross (ha n) (ha (n + 1)) (by
    have h' := h n
    grind)

/-- Reciprocals reverse log-convexity: a positive
log-convex sequence has log-concave reciprocals, with the
inequality flipped at every triple. -/
theorem logConvex_reciprocal_reverse {a : Nat → Rat}
    (ha : PosSeq a) (h : LogConvex a) (n : Nat) :
    (1 / a n) * (1 / a (n + 2))
      ≤ (1 / a (n + 1)) * (1 / a (n + 1)) := by
  have hdiv : (1 : Rat) / (a n * a (n + 2))
        ≤ 1 / (a (n + 1) * a (n + 1)) :=
    div_le_div_of_le
      (Rat.mul_pos (ha (n + 1)) (ha (n + 1)))
      (Rat.mul_pos (ha n) (ha (n + 2))) (h n) (by grind)
  have e1 : (1 : Rat) / (a n * a (n + 2))
      = (1 / a n) * (1 / a (n + 2)) := by grind
  have e2 : (1 : Rat) / (a (n + 1) * a (n + 1))
      = (1 / a (n + 1)) * (1 / a (n + 1)) := by grind
  rw [e1, e2] at hdiv
  exact hdiv

/-- Pointwise maximum of rationals, for the envelope
closure below. -/
@[expose] def maxRat (x y : Rat) : Rat := if x ≤ y then y else x

/-- Pointwise minimum of rationals. -/
@[expose] def minRat (x y : Rat) : Rat := if x ≤ y then x else y

theorem le_maxRat_left (x y : Rat) : x ≤ maxRat x y := by
  unfold maxRat; split <;> grind

theorem le_maxRat_right (x y : Rat) : y ≤ maxRat x y := by
  unfold maxRat; split <;> grind

theorem maxRat_le {x y z : Rat} (hx : x ≤ z) (hy : y ≤ z) :
    maxRat x y ≤ z := by
  unfold maxRat; split <;> grind

/-- The pointwise maximum of two nonnegative log-convex
sequences is log-convex: the upper envelope of two count
profiles keeps the inequality, since at the middle index
one sequence attains the maximum and its own neighbours
bound it. -/
theorem logConvex_maxSeq {a b : Nat → Rat}
    (ha : NonnegSeq a) (hb : NonnegSeq b)
    (hca : LogConvex a) (hcb : LogConvex b) :
    LogConvex (fun n => maxRat (a n) (b n)) := by
  intro n
  show maxRat (a (n + 1)) (b (n + 1))
      * maxRat (a (n + 1)) (b (n + 1))
    ≤ maxRat (a n) (b n) * maxRat (a (n + 2)) (b (n + 2))
  by_cases hcase : a (n + 1) ≤ b (n + 1)
  · have hmax : maxRat (a (n + 1)) (b (n + 1)) = b (n + 1) := by
      unfold maxRat; split <;> grind
    rw [hmax]
    have hle1 : b n ≤ maxRat (a n) (b n) :=
      le_maxRat_right _ _
    have hle2 : b (n + 2) ≤ maxRat (a (n + 2)) (b (n + 2)) :=
      le_maxRat_right _ _
    have hmul := mul_le_mul_nonneg hle1 hle2 (hb n) (hb _)
    have h' := hcb n
    grind
  · have hmax : maxRat (a (n + 1)) (b (n + 1)) = a (n + 1) := by
      unfold maxRat; split <;> grind
    rw [hmax]
    have hle1 : a n ≤ maxRat (a n) (b n) :=
      le_maxRat_left _ _
    have hle2 : a (n + 2) ≤ maxRat (a (n + 2)) (b (n + 2)) :=
      le_maxRat_left _ _
    have hmul := mul_le_mul_nonneg hle1 hle2 (ha n) (ha _)
    have h' := hca n
    grind

/-- The pointwise minimum does not preserve log-convexity:
the minimum of the geometric sequences with ratios `10`
and `1/10` has middle term `10` flanked by `1` and `1`.
Envelope closure is one-sided. -/
theorem logConvex_minSeq_fails :
    LogConvex (geomSeq 1 10)
      ∧ LogConvex (geomSeq 100 (1 / 10))
      ∧ ¬ LogConvex
          (fun n => minRat (geomSeq 1 10 n)
            (geomSeq 100 (1 / 10) n)) := by
  refine ⟨geomSeq_logConvex _ _, geomSeq_logConvex _ _, ?_⟩
  intro h
  have h0 := h 0
  unfold minRat geomSeq at h0
  grind

/-- Nonnegativity is preserved by mixture, so the closure
theorems compose: a mixture can be mixed again. -/
theorem nonnegSeq_mix {a b : Nat → Rat} {w : Rat}
    (ha : NonnegSeq a) (hb : NonnegSeq b)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    NonnegSeq (mixSeq w a b) :=
  fun n => by
    unfold mixSeq
    have h1 := Rat.mul_nonneg hw0 (ha n)
    have h2 := Rat.mul_nonneg (show (0 : Rat) ≤ 1 - w
      by grind) (hb n)
    grind

/-- Nonnegativity is preserved by loss weighting with a
nonnegative transmission. -/
theorem nonnegSeq_lossSeq {a : Nat → Rat} {eta : Rat}
    (ha : NonnegSeq a) (heta : 0 ≤ eta) :
    NonnegSeq (lossSeq eta a) :=
  fun n => Rat.mul_nonneg (pow_nonneg heta n) (ha n)

/-- Positivity is preserved by stride reindexing, so the
stride-two closure can be iterated to stride four. -/
theorem posSeq_strideSeq {a : Nat → Rat} (ha : PosSeq a)
    (k m : Nat) : PosSeq (strideSeq k m a) :=
  fun _n => ha _

/-- Iterating stride two gives stride four log-convexity
for positive sequences, with offset composing as
`m + 2 * m'`. -/
theorem logConvex_stride_four {a : Nat → Rat}
    (ha : PosSeq a) (h : LogConvex a) (m m' : Nat) :
    LogConvex (strideSeq 2 m' (strideSeq 2 m a)) :=
  logConvex_stride_two (posSeq_strideSeq ha 2 m)
    (logConvex_stride_two ha h m) m'

/-- Loss weighting is pointwise product with a geometric
sequence: the two closure operations coincide. -/
theorem lossSeq_eq_prod_geom (eta : Rat) (a : Nat → Rat) :
    lossSeq eta a = prodSeq (geomSeq 1 eta) a := by
  funext n
  unfold lossSeq prodSeq geomSeq
  grind

/-- A mixture of log-convex sequences satisfies the
detector bound at every triple, composing mixture closure
with the log-convexity-to-detector implication. -/
theorem detector_of_mix {a b : Nat → Rat} {w : Rat}
    (ha : NonnegSeq a) (hb : NonnegSeq b)
    (hca : LogConvex a) (hcb : LogConvex b)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (n : Nat) :
    DetectorBound (mixSeq w a b n) (mixSeq w a b (n + 1))
      (mixSeq w a b (n + 2)) :=
  detector_of_logConvex (nonnegSeq_mix ha hb hw0 hw1)
    (logConvex_mix ha hb hca hcb hw0 hw1) n

end

end LeanPool.DarkPortCompanion
