/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DarkPortCompanion.Generating

/-!
# Falsification and identifiability limits

Companion results by Joe Bolle with Kai (AI assistant),
Apache-2.0, helping the original proposer Fierthraix
(LeanPool issue #1545; Fierthraix/dark-port-log-convexity
v1.0.0, MIT, OpenAI Codex for Fierthraix), whose detector
inequality is equation (B8) of Hertz et al. (2026),
DOI 10.1007/s40509-026-00402-0.  No original code is copied
and no quantum-optical theorem is claimed.  Proved here:
interval data can falsify or certify the detector bound
robustly, while satisfaction, finite observations, mixture
weights, loss factors, and finitely many generating values
do not identify the underlying object.  These are the
honest fences around what the finite core can decide.
-/

namespace LeanPool.DarkPortCompanion

public section

/-- A strict detector violation with nonnegative outer
product also refutes plain log-convexity at that triple:
falsification of the weaker bound falsifies the stronger
one. -/
theorem violation_not_logConvex_triple {p0 p1 p2 : Rat}
    (hprod : 0 ≤ p0 * p2) (hviol : 2 * p0 * p2 < p1 * p1) :
    ¬ (p1 * p1 ≤ p0 * p2) := by
  grind

/-- Satisfaction does not imply log-convexity: the
saturating triple `(1, 2, 2)` obeys the detector bound
while violating the constant-one inequality.  Passing the
detector test is strictly weaker evidence than
log-convexity. -/
theorem detector_not_logConvex_triple :
    DetectorBound 1 2 2 ∧ ¬ ((2 : Rat) * 2 ≤ 1 * 2) := by
  refine ⟨detector_constant_two_sharp.1, by grind⟩

/-- Main result: interval falsification.  If the middle
term is at least `L >= 0`, the outer terms are at most
`U0, U2` with `U0 >= 0`, and `L^2 > 2 U0 U2`, then the
detector bound is false, however the exact values sit in
their intervals.  A measured violation beyond interval
uncertainty therefore falsifies any model predicting the
bound of Fierthraix (issue #1545) and Hertz et al.,
DOI 10.1007/s40509-026-00402-0, at that triple. -/
theorem interval_falsification {p0 p1 p2 L U0 U2 : Rat}
    (hL : 0 ≤ L) (_hU0 : 0 ≤ U0) (hp0 : 0 ≤ p0)
    (hp2 : 0 ≤ p2)
    (h1 : L ≤ p1) (h0 : p0 ≤ U0) (h2 : p2 ≤ U2)
    (hviol : 2 * U0 * U2 < L * L) :
    ¬ DetectorBound p0 p1 p2 := by
  intro hdet
  unfold DetectorBound at hdet
  have hsq : L * L ≤ p1 * p1 :=
    sq_le_sq_of_nonneg hL h1
  have hmul : p0 * p2 ≤ U0 * U2 :=
    mul_le_mul_nonneg h0 h2 hp0 hp2
  grind

/-- Interval certification, the converse direction: if
`|p1| <= U`, the outer terms are at least `L0, L2 >= 0`,
and `U^2 <= 2 L0 L2`, then the detector bound holds
however the exact values sit in their intervals. -/
theorem interval_certification {p0 p1 p2 U L0 L2 : Rat}
    (hU : absRat p1 ≤ U) (hL0 : 0 ≤ L0) (hL2 : 0 ≤ L2)
    (h0 : L0 ≤ p0) (h2 : L2 ≤ p2)
    (hcert : U * U ≤ 2 * L0 * L2) :
    DetectorBound p0 p1 p2 := by
  unfold DetectorBound
  have hsq : p1 * p1 ≤ U * U := by
    rw [absRat_le_iff] at hU
    have hU0 : 0 ≤ U := by
      have hnn := absRat_nonneg p1
      grind
    by_cases hp1 : 0 ≤ p1
    · exact sq_le_sq_of_nonneg hp1 (by grind)
    · have hneg : 0 ≤ -p1 := by grind
      have hle : -p1 ≤ U := by grind
      have h := sq_le_sq_of_nonneg hneg hle
      grind
  have hmul : L0 * L2 ≤ p0 * p2 :=
    mul_le_mul_nonneg h0 h2 hL0 hL2
  grind

/-- The interval falsification threshold is sharp: at
equality `L^2 = 2 U0 U2` the extremal triple `(U0, L, U2)`
itself saturates the bound, so the strict inequality in
`interval_falsification` cannot be weakened. -/
theorem interval_threshold_sharp {L U0 U2 : Rat}
    (h : L * L = 2 * U0 * U2) :
    DetectorBound U0 L U2 ∧ detectorSlack U0 L U2 = 0 := by
  unfold DetectorBound detectorSlack
  constructor <;> grind

/-- Main result: finite observations do not identify the
tail.  For every `N` there are two nonnegative sequences
agreeing on all indices up to `N`, differing at `N + 1`,
one log-convex and one not.  No finite initial segment,
however long, certifies log-convexity of the whole count
sequence. -/
theorem finite_observations_not_identify_tail (N : Nat) :
    ∃ a b : Nat → Rat,
      (∀ n, n ≤ N → a n = b n)
      ∧ a (N + 1) ≠ b (N + 1)
      ∧ LogConvex a ∧ ¬ LogConvex b ∧ NonnegSeq b := by
  refine ⟨fun _ => 1,
    fun n => if n = N + 1 then 0 else 1, ?_, ?_,
    constSeq_logConvex 1, ?_, ?_⟩
  · intro n hn
    show (1 : Rat) = if n = N + 1 then 0 else 1
    split <;> grind
  · show (1 : Rat) ≠ if N + 1 = N + 1 then 0 else 1
    split <;> grind
  · intro h
    have h' := h (N + 1)
    have e1 : (if N + 1 + 1 = N + 1 then (0 : Rat) else 1)
        = 1 := by
      split <;> grind
    have e2 : (if N + 1 = N + 1 then (0 : Rat) else 1)
        = 0 := by
      split <;> grind
    have e3 : (if N + 1 + 2 = N + 1 then (0 : Rat) else 1)
        = 1 := by
      split <;> grind
    have h'' : (if N + 1 + 1 = N + 1 then (0 : Rat) else 1)
          * (if N + 1 + 1 = N + 1 then (0 : Rat) else 1)
        ≤ (if N + 1 = N + 1 then (0 : Rat) else 1)
          * (if N + 1 + 2 = N + 1 then (0 : Rat) else 1) := h'
    rw [e1, e2, e3] at h''
    grind
  · intro n
    show 0 ≤ if n = N + 1 then (0 : Rat) else 1
    split <;> grind

/-- The detector triple does not identify the tail either:
two sequences share the first three terms, one log-convex
and one not, so the bound at one triple certifies nothing
about later counts. -/
theorem detector_triple_not_identify_tail :
    ∃ a b : Nat → Rat,
      a 0 = b 0 ∧ a 1 = b 1 ∧ a 2 = b 2
      ∧ LogConvex a ∧ ¬ LogConvex b := by
  obtain ⟨a, b, hagree, -, ha, hb, -⟩ :=
    finite_observations_not_identify_tail 2
  exact ⟨a, b, hagree 0 (by grind), hagree 1 (by grind),
    hagree 2 (by grind), ha, hb⟩

/-- Same outer and middle terms, different right terms,
both obeying the bound: the bound constrains `p2` to a
half-line, never to a value, away from saturation. -/
theorem detector_right_not_identified :
    DetectorBound 1 2 2 ∧ DetectorBound 1 2 3
      ∧ (2 : Rat) ≠ 3 := by
  refine ⟨detector_constant_two_sharp.1, ?_, by grind⟩
  unfold DetectorBound
  grind

/-- Mixture components are not identifiable from the
mixture: the constant sequence `1` is the equal mixture
of `0` and `2` and also of `1` and `1`. -/
theorem mixture_not_identifiable :
    ∃ a b c d : Nat → Rat,
      mixSeq (1 / 2) a b = mixSeq (1 / 2) c d
      ∧ a ≠ c ∧ b ≠ d := by
  refine ⟨fun _ => 0, fun _ => 2, fun _ => 1, fun _ => 1,
    ?_, ?_, ?_⟩
  · funext n
    unfold mixSeq
    grind
  · intro h
    have h0 := congrFun h 0
    grind
  · intro h
    have h0 := congrFun h 0
    grind

/-- Loss factor and source are not jointly identifiable
from the loss-weighted sequence: transmission `1/2` acting
on the constant sequence `2` and transmission `1` acting
on the geometric sequence `2 * (1/2)^n` give the same
observed sequence. -/
theorem loss_not_identifiable :
    ∃ eta eta' : Rat, ∃ a a' : Nat → Rat,
      lossSeq eta a = lossSeq eta' a' ∧ eta ≠ eta' := by
  refine ⟨1 / 2, 1, fun _ => 2, geomSeq 2 (1 / 2), ?_,
    by grind⟩
  funext n
  unfold lossSeq geomSeq
  rw [pow_one_rat n]
  grind

/-- Scale is not identifiable from the normalized triple:
every positive rescaling of a saturating triple saturates,
so absolute count rate is invisible to the bound. -/
theorem detector_scale_not_identifiable {c : Rat} :
    DetectorBound c (2 * c) (2 * c)
      ∧ detectorSlack c (2 * c) (2 * c) = 0 := by
  have h := detectorBound_family c 1
  have hs := detectorSlack_family c 1
  refine ⟨by grind, by grind⟩

/-- Two quadratic generating polynomials can agree at both
`x = 0` and `x = 1` while differing in every coefficient
but the constant and at `x = 2`: finitely many generating
values do not identify coefficients. -/
theorem generating_values_not_identify_coeffs :
    quad 1 0 0 0 = quad 1 (-1) 1 0
      ∧ quad 1 0 0 1 = quad 1 (-1) 1 1
      ∧ quad 1 0 0 2 ≠ quad 1 (-1) 1 2 := by
  unfold quad
  refine ⟨by grind, by grind, by grind⟩

/-- A detector-satisfying triple need not come from a
normalized distribution: scaling a normalized saturating
triple by `3` keeps saturation and breaks normalization,
so the bound alone carries no normalization information. -/
theorem detector_not_normalized :
    DetectorBound (3 / 5) (6 / 5) (6 / 5)
      ∧ (3 / 5 : Rat) + 6 / 5 + 6 / 5 ≠ 1 := by
  refine ⟨?_, by grind⟩
  unfold DetectorBound
  grind

/-- Conversely a normalized triple can violate the bound:
`(1/10, 8/10, 1/10)` is a probability triple with middle
square `64/100` against budget `2/100`.  Normalization is
no substitute for the bound. -/
theorem normalized_can_violate :
    (1 / 10 : Rat) + 8 / 10 + 1 / 10 = 1
      ∧ ¬ DetectorBound (1 / 10) (8 / 10) (1 / 10) := by
  refine ⟨by grind, ?_⟩
  unfold DetectorBound
  grind

/-- The bound at every triple of a sequence still does
not imply log-convexity: the sequence `1, 2, 2, 2, ...`
obeys the detector bound at every consecutive triple
while failing log-convexity at the first one.  Detector
evidence everywhere is still weaker than log-convexity. -/
theorem detector_everywhere_not_logConvex :
    (∀ n, DetectorBound
      ((fun k => if k = 0 then (1 : Rat) else 2) n)
      ((fun k => if k = 0 then (1 : Rat) else 2) (n + 1))
      ((fun k => if k = 0 then (1 : Rat) else 2) (n + 2)))
    ∧ ¬ LogConvex (fun k => if k = 0 then (1 : Rat) else 2) := by
  constructor
  · intro n
    by_cases hn : n = 0
    · subst hn
      show DetectorBound (if 0 = 0 then (1 : Rat) else 2)
        (if 0 + 1 = 0 then (1 : Rat) else 2)
        (if 0 + 2 = 0 then (1 : Rat) else 2)
      split <;> split <;> split <;>
        unfold DetectorBound <;> grind
    · have e0 : (if n = 0 then (1 : Rat) else 2) = 2 := by
        split <;> grind
      have e1 : (if n + 1 = 0 then (1 : Rat) else 2) = 2 := by
        split <;> grind
      have e2 : (if n + 2 = 0 then (1 : Rat) else 2) = 2 := by
        split <;> grind
      show DetectorBound (if n = 0 then (1 : Rat) else 2)
        (if n + 1 = 0 then (1 : Rat) else 2)
        (if n + 2 = 0 then (1 : Rat) else 2)
      rw [e0, e1, e2]
      unfold DetectorBound
      grind
  · intro h
    have h0 := h 0
    have e0 : (if 0 = 0 then (1 : Rat) else 2) = 1 := by
      split <;> grind
    have e1 : (if 0 + 1 = 0 then (1 : Rat) else 2) = 2 := by
      split <;> grind
    have e2 : (if 0 + 2 = 0 then (1 : Rat) else 2) = 2 := by
      split <;> grind
    have h0' : (if 0 + 1 = 0 then (1 : Rat) else 2)
          * (if 0 + 1 = 0 then (1 : Rat) else 2)
        ≤ (if 0 = 0 then (1 : Rat) else 2)
          * (if 0 + 2 = 0 then (1 : Rat) else 2) := h0
    rw [e0, e1, e2] at h0'
    grind

/-- Slack is not identifiable from the middle term alone:
triples with the same middle term `2` realize slack `0`
and slack `2`. -/
theorem slack_not_identified_by_middle :
    detectorSlack 1 2 2 = 0
      ∧ detectorSlack 1 2 3 = 2 := by
  unfold detectorSlack
  constructor <;> grind

/-- Robust falsification needs only one-sided interval
information: an upper bound on the outer product and a
lower bound on the middle square already decide.  Stated
in product form, the form interval arithmetic naturally
produces. -/
theorem product_interval_falsification {p0 p1 p2 U V : Rat}
    (hprod : p0 * p2 ≤ U) (hmid : V ≤ p1 * p1)
    (hviol : 2 * U < V) :
    ¬ DetectorBound p0 p1 p2 := by
  intro hdet
  unfold DetectorBound at hdet
  grind

/-- Main result: capstone.  The finite core around the
detector bound of Fierthraix (issue #1545), equation (B8)
of Hertz et al., DOI 10.1007/s40509-026-00402-0, in one
statement: log-convexity implies the bound with constant
one, constant two is sharp, vanishing outer terms force
the middle term to vanish, log-convex sequences close
under mixture, product, affine loss reindexing and stride
two, the quadratic discriminant at zero is the bound and
is sign-controlled on its interval, affine substitution
preserves the derivative bound, derivative coefficients
carry the sharp factorial factor `4/3`, interval data
falsify robustly, and finite observations do not identify
the tail.  Nothing here reproves the original
quantum-optical theorem or claims it. -/
theorem capstone_dark_port_companion :
    (∀ (a : Nat → Rat), NonnegSeq a → LogConvex a →
      ∀ n, DetectorBound (a n) (a (n + 1)) (a (n + 2)))
    ∧ (DetectorBound 1 2 2 ∧ detectorSlack 1 2 2 = 0
      ∧ ∀ C : Rat, C < 2 → ¬ (2 * 2 ≤ C * 1 * 2))
    ∧ (∀ {p0 p1 p2 : Rat}, DetectorBound p0 p1 p2 →
        p0 = 0 ∨ p2 = 0 → p1 = 0)
    ∧ (∀ {a b : Nat → Rat}, NonnegSeq a → NonnegSeq b →
        LogConvex a → LogConvex b → LogConvex (addSeq a b))
    ∧ (∀ {a b : Nat → Rat} {w : Rat}, NonnegSeq a →
        NonnegSeq b → LogConvex a → LogConvex b →
        0 ≤ w → w ≤ 1 → LogConvex (mixSeq w a b))
    ∧ (∀ {a b : Nat → Rat}, LogConvex a → LogConvex b →
        LogConvex (prodSeq a b))
    ∧ (∀ {a : Nat → Rat}, LogConvex a → ∀ (c eta : Rat)
        (m : Nat),
        LogConvex (fun n => c * eta ^ n * a (n + m)))
    ∧ (∀ {a : Nat → Rat}, PosSeq a → LogConvex a →
        ∀ m, LogConvex (strideSeq 2 m a))
    ∧ (∀ p0 p1 p2 : Rat,
        quadDeriv p0 p1 p2 0 * quadDeriv p0 p1 p2 0
            ≤ quad p0 p1 p2 0 * quadSecond p0 p1 p2 0
          ↔ DetectorBound p0 p1 p2)
    ∧ (∀ {p0 p1 p2 x : Rat}, 0 ≤ p2 → x ≤ 0 →
        0 ≤ p1 + p2 * x → DetectorBound p0 p1 p2 →
        quadDeriv p0 p1 p2 x * quadDeriv p0 p1 p2 x
          ≤ quad p0 p1 p2 x * quadSecond p0 p1 p2 x)
    ∧ (∀ {p0 p1 p2 alpha beta x : Rat},
        quadDeriv p0 p1 p2 (alpha + beta * x)
            * quadDeriv p0 p1 p2 (alpha + beta * x)
          ≤ quad p0 p1 p2 (alpha + beta * x)
            * quadSecond p0 p1 p2 (alpha + beta * x) →
        (beta * quadDeriv p0 p1 p2 (alpha + beta * x))
            * (beta * quadDeriv p0 p1 p2 (alpha + beta * x))
          ≤ quad p0 p1 p2 (alpha + beta * x)
            * ((beta * beta)
              * quadSecond p0 p1 p2 (alpha + beta * x)))
    ∧ (∀ {a : Nat → Rat}, LogConvex a →
        derivCoeff a 1 * derivCoeff a 1
          ≤ (4 / 3) * derivCoeff a 0 * derivCoeff a 2)
    ∧ (∀ {p0 p1 p2 L U0 U2 : Rat}, 0 ≤ L → 0 ≤ U0 →
        0 ≤ p0 → 0 ≤ p2 → L ≤ p1 → p0 ≤ U0 → p2 ≤ U2 →
        2 * U0 * U2 < L * L → ¬ DetectorBound p0 p1 p2)
    ∧ (∀ N : Nat, ∃ a b : Nat → Rat,
        (∀ n, n ≤ N → a n = b n)
        ∧ a (N + 1) ≠ b (N + 1)
        ∧ LogConvex a ∧ ¬ LogConvex b) := by
  refine ⟨fun a ha h n => detector_of_logConvex ha h n,
    detector_constant_two_sharp,
    fun h h0 => detector_zero_forces_middle_zero h h0,
    fun ha hb hca hcb => logConvex_add ha hb hca hcb,
    fun ha hb hca hcb hw0 hw1 =>
      logConvex_mix ha hb hca hcb hw0 hw1,
    fun hca hcb => logConvex_prod hca hcb,
    fun h c eta m => logConvex_affine_loss_reindex h c eta m,
    fun ha h m => logConvex_stride_two ha h m,
    fun p0 p1 p2 => quad_deriv_detector_iff p0 p1 p2,
    fun h2 hx hxp h => (quad_discriminant_sign h2 hx hxp h).1,
    fun h => affine_substitution_preserves_deriv_bound h,
    fun h => (derivative_coeff_factor_sharp h).1,
    fun hL hU0 hp0 hp2 h1 h0 h2 hviol =>
      interval_falsification hL hU0 hp0 hp2 h1 h0 h2 hviol,
    fun N => by
      obtain ⟨a, b, hagree, hdiff, ha, hb, -⟩ :=
        finite_observations_not_identify_tail N
      exact ⟨a, b, hagree, hdiff, ha, hb⟩⟩

end

end LeanPool.DarkPortCompanion
