/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DarkPortCompanion.Basic

/-!
# Detector bound: consequences and sharpness

Companion results by Joe Bolle with Kai (AI assistant),
Apache-2.0.  The detector inequality `p1^2 <= 2 * p0 * p2`
is the original result of Fierthraix (LeanPool issue #1545;
Fierthraix/dark-port-log-convexity v1.0.0, MIT, OpenAI
Codex for Fierthraix), equation (B8) of Hertz et al.
(2026), DOI 10.1007/s40509-026-00402-0.  It is assumed here
as a hypothesis on rationals; nothing in this file proves
it for any quantum state, copies the original code, or
claims the original theorem.  What is proved is what the
inequality alone forces, where its constant `2` is sharp,
and which operations on triples preserve or destroy it.
-/

namespace LeanPool.DarkPortCompanion

public section

/-- The rational equality family `p0 = c`, `p1 = 2ck`,
`p2 = 2ck^2` saturates the detector bound exactly, for
every scale `c` and ratio parameter `k`.  Saturation is
therefore not an irrational accident: rational count
triples can sit on the boundary. -/
theorem detectorSlack_family (c k : Rat) :
    detectorSlack c (2 * c * k) (2 * c * (k * k)) = 0 := by
  unfold detectorSlack
  grind

theorem detectorBound_family (c k : Rat) :
    DetectorBound c (2 * c * k) (2 * c * (k * k)) := by
  rw [detectorBound_iff_slack_nonneg, detectorSlack_family]
  grind

/-- Main result: the constant `2` in the detector bound of
Fierthraix (issue #1545), equation (B8) of Hertz et al.,
DOI 10.1007/s40509-026-00402-0, is best possible already
over the rationals.  The triple `(1, 2, 2)` saturates it,
and every smaller constant `C < 2` is violated by that
same triple, so no improvement of the constant is
available from the inequality's shape alone. -/
theorem detector_constant_two_sharp :
    DetectorBound 1 2 2
      ∧ detectorSlack 1 2 2 = 0
      ∧ ∀ C : Rat, C < 2 → ¬ (2 * 2 ≤ C * 1 * 2) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold DetectorBound; grind
  · unfold detectorSlack; grind
  · intro C hC hle; grind

/-- A constant works for the whole saturating family if and
only if it is at least `2`: sharpness is a property of the
family, not of one numerical accident. -/
theorem detector_constant_family_iff {C : Rat} :
    (∀ c k : Rat,
        (2 * c * k) * (2 * c * k)
          ≤ C * c * (2 * c * (k * k)))
      ↔ 2 ≤ C := by
  constructor
  · intro h
    have h1 := h 1 1
    grind
  · intro hC c k
    have hsq : 0 ≤ c * c * (k * k) := by
      have h1 := sq_nonneg c
      have h2 := sq_nonneg k
      have := Rat.mul_nonneg h1 h2
      grind
    have hmul := Rat.mul_le_mul_of_nonneg_left
      (show (2 : Rat) ≤ C from hC) (by grind : (0:Rat) ≤
        2 * (c * c * (k * k)))
    grind

/-- No constant at all bounds arbitrary nonnegative triples:
with outer terms fixed at `1`, the middle term can be
arbitrarily large.  The detector bound is therefore a
substantive restriction on triples, not a normalization
artifact. -/
theorem detector_no_universal_constant (C : Rat) :
    ∃ p1 : Rat, 0 ≤ p1 ∧ ¬ (p1 * p1 ≤ C * 1 * 1) := by
  by_cases hC : C < 0
  · exact ⟨0, by grind, by grind⟩
  · refine ⟨C + 1, by grind, ?_⟩
    have hpos : (0 : Rat) < C + 1 := by grind
    have hsq := sq_nonneg C
    grind

/-- If the left outer term vanishes, the bound forces the
middle term to vanish: a dark port with no zero-count
weight can have no one-count weight either, under the
bound as hypothesis. -/
theorem detector_zero_left {p1 p2 : Rat}
    (h : DetectorBound 0 p1 p2) : p1 = 0 := by
  unfold DetectorBound at h
  by_cases hp : p1 = 0
  · exact hp
  · exfalso
    have hpos := sq_pos_of_ne hp
    grind

/-- Symmetrically, vanishing right outer term forces the
middle term to vanish. -/
theorem detector_zero_right {p0 p1 : Rat}
    (h : DetectorBound p0 p1 0) : p1 = 0 := by
  unfold DetectorBound at h
  by_cases hp : p1 = 0
  · exact hp
  · exfalso
    have hpos := sq_pos_of_ne hp
    grind

/-- Main result: either outer term vanishing forces the
middle term to vanish.  Contrapositively, a nonzero middle
count certifies both outer counts are nonzero in any
triple obeying the bound of Fierthraix (issue #1545) and
Hertz et al., DOI 10.1007/s40509-026-00402-0. -/
theorem detector_zero_forces_middle_zero {p0 p1 p2 : Rat}
    (h : DetectorBound p0 p1 p2) (h0 : p0 = 0 ∨ p2 = 0) :
    p1 = 0 := by
  rcases h0 with rfl | rfl
  · exact detector_zero_left h
  · exact detector_zero_right h

/-- A nonzero middle term forces the outer product to be
strictly positive, so the outer terms share a strict sign. -/
theorem detector_outer_product_pos {p0 p1 p2 : Rat}
    (h : DetectorBound p0 p1 p2) (hp : p1 ≠ 0) :
    0 < p0 * p2 := by
  unfold DetectorBound at h
  have hpos := sq_pos_of_ne hp
  grind

/-- With a positive left term, the bound is a lower bound
on the right term: `p2 >= p1^2 / (2 p0)`.  This is the
form an experimenter uses to predict the two-count floor
from the zero- and one-count rates. -/
theorem detector_right_ge {p0 p1 p2 : Rat} (h0 : 0 < p0)
    (h : DetectorBound p0 p1 p2) :
    p1 * p1 / (2 * p0) ≤ p2 := by
  unfold DetectorBound at h
  exact div_le_of_le_mul (by grind : (0 : Rat) < 2 * p0)
    (by grind)

/-- With a positive right term, symmetrically the left
term is bounded below by `p1^2 / (2 p2)`. -/
theorem detector_left_ge {p0 p1 p2 : Rat} (h2 : 0 < p2)
    (h : DetectorBound p0 p1 p2) :
    p1 * p1 / (2 * p2) ≤ p0 := by
  unfold DetectorBound at h
  exact div_le_of_le_mul (by grind : (0 : Rat) < 2 * p2)
    (by grind)

/-- If the left term is a probability, so at most `1`, the
bound caps the middle square by twice the right term
alone. -/
theorem detector_sq_le_two_right {p0 p1 p2 : Rat}
    (_h0 : 0 ≤ p0) (h01 : p0 ≤ 1) (h2 : 0 ≤ p2)
    (h : DetectorBound p0 p1 p2) : p1 * p1 ≤ 2 * p2 := by
  unfold DetectorBound at h
  have hmul := Rat.mul_le_mul_of_nonneg_right h01
    (show (0 : Rat) ≤ 2 * p2 by grind)
  grind

/-- If the right term is at most `1`, the middle square is
capped by twice the left term alone. -/
theorem detector_sq_le_two_left {p0 p1 p2 : Rat}
    (h0 : 0 ≤ p0) (_h2 : 0 ≤ p2) (h21 : p2 ≤ 1)
    (h : DetectorBound p0 p1 p2) : p1 * p1 ≤ 2 * p0 := by
  unfold DetectorBound at h
  have hmul := Rat.mul_le_mul_of_nonneg_left h21
    (show (0 : Rat) ≤ 2 * p0 by grind)
  grind

/-- Normalized triple: if the three terms are nonnegative
and sum to `1`, the right term is at least half the middle
square.  A one-count rate of `1/2` forces a two-count rate
of at least `1/8` under the bound. -/
theorem detector_normalized_right_floor {p0 p1 p2 : Rat}
    (h0 : 0 ≤ p0) (h1 : 0 ≤ p1) (h2 : 0 ≤ p2)
    (hsum : p0 + p1 + p2 = 1)
    (h : DetectorBound p0 p1 p2) :
    p1 * p1 / 2 ≤ p2 ∧ p1 * p1 / 2 ≤ p0 := by
  have hle0 : p0 ≤ 1 := by grind
  have hle2 : p2 ≤ 1 := by grind
  have ha := detector_sq_le_two_right h0 hle0 h2 h
  have hb := detector_sq_le_two_left h0 h2 hle2 h
  constructor <;> grind

/-- The bound implies the weaker sum-of-squares cap
`p1^2 <= p0^2 + p2^2`, by arithmetic-geometric mean on the
outer terms. -/
theorem detector_sq_le_sum_sq {p0 p1 p2 : Rat}
    (h : DetectorBound p0 p1 p2) :
    p1 * p1 ≤ p0 * p0 + p2 * p2 := by
  unfold DetectorBound at h
  have hdiff := sq_nonneg (p0 - p2)
  grind

/-- The sum-of-squares cap is strictly weaker: `(1, 21/10,
2)` obeys it while violating the detector bound, so the
product form carries information the sum form loses. -/
theorem detector_sum_sq_not_converse :
    (21 / 10 : Rat) * (21 / 10) ≤ 1 * 1 + 2 * 2
      ∧ ¬ DetectorBound 1 (21 / 10) 2 := by
  unfold DetectorBound
  constructor <;> grind

/-- The bound also caps the middle square by half the
square of the outer sum, a form using only total outer
weight. -/
theorem detector_sq_le_half_outer_sum_sq {p0 p1 p2 : Rat}
    (h : DetectorBound p0 p1 p2) :
    p1 * p1 ≤ (p0 + p2) * (p0 + p2) / 2 := by
  unfold DetectorBound at h
  have hdiff := sq_nonneg (p0 - p2)
  grind

/-- Scaling a whole triple by any rational preserves the
bound, since both sides scale by the square of the factor.
Overall count-rate normalization is invisible to the
bound. -/
theorem detector_scale_triple {p0 p1 p2 : Rat} (c : Rat)
    (h : DetectorBound p0 p1 p2) :
    DetectorBound (c * p0) (c * p1) (c * p2) := by
  unfold DetectorBound at *
  have hsq : 0 ≤ c * c := sq_nonneg c
  have hmul := Rat.mul_le_mul_of_nonneg_left h hsq
  grind

/-- Slack scales by the square of a triple scaling factor,
so relative slack, not absolute slack, is the
scale-invariant quantity. -/
theorem detectorSlack_scale_triple (c p0 p1 p2 : Rat) :
    detectorSlack (c * p0) (c * p1) (c * p2)
      = (c * c) * detectorSlack p0 p1 p2 := by
  unfold detectorSlack
  grind

/-- Shrinking only the middle term by a factor of absolute
value at most `1` preserves the bound: middle-term loss
alone cannot create a violation. -/
theorem detector_shrink_middle {p0 p1 p2 t : Rat}
    (ht : t * t ≤ 1) (_hprod : 0 ≤ p0 * p2)
    (h : DetectorBound p0 p1 p2) :
    DetectorBound p0 (t * p1) p2 := by
  unfold DetectorBound at *
  have hsq : 0 ≤ p1 * p1 := sq_nonneg p1
  have hmul := Rat.mul_le_mul_of_nonneg_right ht hsq
  grind

/-- Loss weighting of a triple, `(p0, eta p1, eta^2 p2)`,
multiplies slack by `eta^2` exactly and so preserves the
bound for every transmission `eta`, including unphysical
ones: preservation is algebra, not physics. -/
theorem detectorSlack_loss_triple (eta p0 p1 p2 : Rat) :
    detectorSlack p0 (eta * p1) ((eta * eta) * p2)
      = (eta * eta) * detectorSlack p0 p1 p2 := by
  unfold detectorSlack
  grind

theorem detector_loss_triple {p0 p1 p2 : Rat} (eta : Rat)
    (h : DetectorBound p0 p1 p2) :
    DetectorBound p0 (eta * p1) ((eta * eta) * p2) := by
  rw [detectorBound_iff_slack_nonneg,
    detectorSlack_loss_triple]
  have hsq : 0 ≤ eta * eta := sq_nonneg eta
  have hslack : 0 ≤ detectorSlack p0 p1 p2 :=
    detectorBound_iff_slack_nonneg.mp h
  exact Rat.mul_nonneg hsq hslack

/-- Increasing either outer term (with the other
nonnegative) preserves the bound: outer weight is purely
protective. -/
theorem detector_mono_outer {p0 p0' p1 p2 p2' : Rat}
    (h0 : p0 ≤ p0') (h2 : p2 ≤ p2') (hp0 : 0 ≤ p0)
    (hp2 : 0 ≤ p2) (h : DetectorBound p0 p1 p2) :
    DetectorBound p0' p1 p2' := by
  unfold DetectorBound at *
  have hmul := mul_le_mul_nonneg h0 h2 hp0 hp2
  grind

/-- Perturbing the middle term by `d` changes slack by
exactly `-2 p1 d - d^2`: the sensitivity of the bound to
one-count miscalibration is explicit, with no linear
approximation hidden. -/
theorem detectorSlack_perturb_middle (p0 p1 p2 d : Rat) :
    detectorSlack p0 (p1 + d) p2
      = detectorSlack p0 p1 p2 - 2 * p1 * d - d * d := by
  unfold detectorSlack
  grind

/-- Saturation determines the right term from the other
two when the left term is positive: on the boundary, the
triple has only two degrees of freedom. -/
theorem detector_eq_right_of_slack_zero {p0 p1 p2 : Rat}
    (h0 : 0 < p0) (h : detectorSlack p0 p1 p2 = 0) :
    p2 = p1 * p1 / (2 * p0) := by
  unfold detectorSlack at h
  have heq : 2 * p0 * p2 = p1 * p1 := by grind
  grind

/-- On the boundary with positive left term, the squared
middle-to-left ratio is twice the right-to-left ratio: the
ratio form of saturation. -/
theorem detector_eq_ratio_sq {p0 p1 p2 : Rat}
    (h0 : 0 < p0) (h : detectorSlack p0 p1 p2 = 0) :
    (p1 / p0) * (p1 / p0) = 2 * (p2 / p0) := by
  unfold detectorSlack at h
  have heq : 2 * p0 * p2 = p1 * p1 := by grind
  grind

/-- Mixtures of detector triples obey the bound: the
componentwise sum of two nonnegative triples satisfying
the bound satisfies it again.  Mixing two sources cannot
manufacture a violation, at the level of the inequality
alone. -/
theorem detector_add_triple {a0 a1 a2 b0 b1 b2 : Rat}
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2)
    (ha : DetectorBound a0 a1 a2)
    (hb : DetectorBound b0 b1 b2) :
    DetectorBound (a0 + b0) (a1 + b1) (a2 + b2) := by
  unfold DetectorBound at *
  have hprod : (a1 * a1) * (b1 * b1)
      ≤ (2 * a0 * a2) * (2 * b0 * b2) :=
    mul_le_mul_nonneg ha hb (sq_nonneg a1) (sq_nonneg b1)
  have hcross : a1 * b1 ≤ a0 * b2 + b0 * a2 := by
    have hX : 0 ≤ a0 * b2 := Rat.mul_nonneg ha0 hb2
    have hY : 0 ≤ b0 * a2 := Rat.mul_nonneg hb0 ha2
    have hu : 0 ≤ a1 * b1 := Rat.mul_nonneg ha1 hb1
    have hsq : (a1 * b1) * (a1 * b1)
        ≤ (a0 * b2 + b0 * a2) * (a0 * b2 + b0 * a2) := by
      have hdiff := sq_nonneg (a0 * b2 - b0 * a2)
      grind
    exact le_of_sq_le_sq hu (by grind) hsq
  grind

/-- Weighted mixtures of detector triples obey the bound
for every weight in `[0, 1]`, by scaling and adding. -/
theorem detector_mix_triple {a0 a1 a2 b0 b1 b2 w : Rat}
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (ha : DetectorBound a0 a1 a2)
    (hb : DetectorBound b0 b1 b2) :
    DetectorBound (w * a0 + (1 - w) * b0)
      (w * a1 + (1 - w) * b1)
      (w * a2 + (1 - w) * b2) := by
  have hwa := detector_scale_triple w ha
  have hwb := detector_scale_triple (1 - w) hb
  have hsum := detector_add_triple
    (Rat.mul_nonneg hw0 ha0) (Rat.mul_nonneg hw0 ha1)
    (Rat.mul_nonneg hw0 ha2)
    (Rat.mul_nonneg (by grind) hb0)
    (Rat.mul_nonneg (by grind) hb1)
    (Rat.mul_nonneg (by grind) hb2) hwa hwb
  exact hsum

/-- Componentwise products do not preserve the bound with
constant `2`: the product of the saturating triple with
itself violates it.  The constants multiply instead, as
the next theorem records. -/
theorem detector_prod_triple_fails :
    DetectorBound 1 2 2
      ∧ ¬ DetectorBound (1 * 1) (2 * 2) (2 * 2) := by
  unfold DetectorBound
  constructor <;> grind

/-- Products obey the bound with constant `4`, the product
of the two constants: factor bookkeeping is exact. -/
theorem detector_prod_triple_factor_four
    {a0 a1 a2 b0 b1 b2 : Rat}
    (ha : DetectorBound a0 a1 a2)
    (hb : DetectorBound b0 b1 b2) :
    (a1 * b1) * (a1 * b1) ≤ 4 * (a0 * b0) * (a2 * b2) := by
  unfold DetectorBound at *
  have hprod := mul_le_mul_nonneg ha hb (sq_nonneg a1)
    (sq_nonneg b1)
  grind

/-- Reciprocals reverse the bound with reciprocal
constant: positive triples obeying the bound have
reciprocals obeying `1/p1^2 >= (1/2) (1/p0) (1/p2)`. -/
theorem detector_reciprocal {p0 p1 p2 : Rat}
    (h0 : 0 < p0) (h1 : 0 < p1) (h2 : 0 < p2)
    (h : DetectorBound p0 p1 p2) :
    (1 / 2) * (1 / p0) * (1 / p2)
      ≤ (1 / p1) * (1 / p1) := by
  unfold DetectorBound at h
  have hsq : 0 < p1 * p1 := Rat.mul_pos h1 h1
  have hden : 0 < 2 * p0 * p2 := by
    have := Rat.mul_pos h0 h2
    grind
  have hdiv := div_le_div_of_le hsq hden h (by grind :
    (0 : Rat) ≤ 1)
  have e1 : (1 : Rat) / (2 * p0 * p2)
      = (1 / 2) * (1 / p0) * (1 / p2) := by grind
  have e2 : (1 : Rat) / (p1 * p1)
      = (1 / p1) * (1 / p1) := by grind
  rw [e1, e2] at hdiv
  exact hdiv

/-- A triple with zero middle term and nonnegative outer
product obeys the bound with slack twice the outer
product: silence in the middle is never a violation. -/
theorem detector_zero_middle {p0 p2 : Rat}
    (hprod : 0 ≤ p0 * p2) : DetectorBound p0 0 p2 := by
  unfold DetectorBound
  grind

/-- Strict violation is an open condition in the middle
term: if a triple violates, slightly shrinking the middle
term still violates, so falsification is robust to small
middle-term error in the favourable direction. -/
theorem detector_violation_robust_middle {p0 p1 p2 : Rat}
    (h1 : 0 < p1) (hviol : 2 * p0 * p2 < p1 * p1) :
    ∃ d : Rat, 0 < d ∧ 2 * p0 * p2 < (p1 - d) * (p1 - d) := by
  refine ⟨(p1 * p1 - 2 * p0 * p2) / (4 * p1),
    div_pos_of_pos (by grind) (by grind), ?_⟩
  have hdpos : 0 < (p1 * p1 - 2 * p0 * p2) / (4 * p1) :=
    div_pos_of_pos (by grind) (by grind)
  have hdeq : 2 * p1 * ((p1 * p1 - 2 * p0 * p2) / (4 * p1))
      = (p1 * p1 - 2 * p0 * p2) / 2 := by grind
  have hdsq : 0 < ((p1 * p1 - 2 * p0 * p2) / (4 * p1))
      * ((p1 * p1 - 2 * p0 * p2) / (4 * p1)) :=
    Rat.mul_pos hdpos hdpos
  grind

end

end LeanPool.DarkPortCompanion
