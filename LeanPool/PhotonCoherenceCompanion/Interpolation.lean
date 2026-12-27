/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PhotonCoherenceCompanion.Rank

/-!
# Interpolation between packets

Mixing two finite packets mode by mode,
`mix a b t i = (1 - t) * a i + t * b i`, is the finite
analogue of interpolating between two states.  Linear
summaries interpolate exactly.  Squared coherence is convex
along the segment: it never exceeds the interpolated
endpoint values, so a budget met at both endpoints is met
everywhere between them, and the convexity gap is exactly
`t * (1 - t)` times the squared coherence of the difference
packet.  Interior mixing of genuinely different packets is
therefore strictly below the endpoint interpolation.

Mass-one nonnegative packets mix to mass-one nonnegative
packets, so the spectral bounds of the earlier module apply
all along the segment.  Nothing here asserts that a physical
state space is convex in this mode-wise sense; the statement
is about finite rational packets, as a companion to
Fierthraix's proposal in LeanPool issue #1550.
-/

namespace LeanPool.PhotonCoherenceCompanion

public section

/-- Mode-wise interpolation between two packets. -/
@[expose] def mixPacket (a b : Nat -> Rat) (t : Rat)
    (i : Nat) : Rat :=
  (1 - t) * a i + t * b i

/-- Mode-wise difference of two packets. -/
@[expose] def diffPacket (a b : Nat -> Rat) (i : Nat) : Rat :=
  a i - b i

theorem mixPacket_apply (a b : Nat -> Rat) (t : Rat)
    (i : Nat) :
    mixPacket a b t i = (1 - t) * a i + t * b i := rfl

theorem mixPacket_zero (a b : Nat -> Rat) (i : Nat) :
    mixPacket a b 0 i = a i := by
  unfold mixPacket; grind

theorem mixPacket_one (a b : Nat -> Rat) (i : Nat) :
    mixPacket a b 1 i = b i := by
  unfold mixPacket; grind

theorem mixPacket_self (a : Nat -> Rat) (t : Rat) (i : Nat) :
    mixPacket a a t i = a i := by
  unfold mixPacket; grind

theorem mixPacket_swap (a b : Nat -> Rat) (t : Rat)
    (i : Nat) :
    mixPacket a b t i = mixPacket b a (1 - t) i := by
  unfold mixPacket; grind

theorem mixPacket_ext {a b a' b' : Nat -> Rat} {t : Rat}
    {n : Nat}
    (ha : ∀ i, i < n -> a i = a' i)
    (hb : ∀ i, i < n -> b i = b' i) :
    coherenceSq (mixPacket a b t) n
      = coherenceSq (mixPacket a' b' t) n := by
  apply coherenceSq_ext
  intro i hi
  unfold mixPacket
  rw [ha i hi, hb i hi]

theorem mixPacket_nonneg {a b : Nat -> Rat} {t : Rat}
    {n : Nat} (ht0 : 0 <= t) (ht1 : t <= 1)
    (ha : ∀ i, i < n -> 0 <= a i)
    (hb : ∀ i, i < n -> 0 <= b i) :
    ∀ i, i < n -> 0 <= mixPacket a b t i := by
  intro i hi
  unfold mixPacket
  have h1 : 0 <= (1 - t) * a i :=
    Rat.mul_nonneg (by grind) (ha i hi)
  have h2 : 0 <= t * b i :=
    Rat.mul_nonneg ht0 (hb i hi)
  grind

/-- Linear summaries interpolate exactly, with no convexity
gap: mass and linear coherence of a mix are the mix of the
endpoint values, for every rational `t`. -/
theorem mass_mixPacket (a b : Nat -> Rat) (t : Rat)
    (n : Nat) :
    mass (mixPacket a b t) n
      = (1 - t) * mass a n + t * mass b n := by
  unfold mass mixPacket
  rw [sumTo_add, sumTo_const_mul, sumTo_const_mul]

theorem coherenceSum_mixPacket (a b : Nat -> Rat) (t : Rat)
    (n : Nat) :
    coherenceSum (mixPacket a b t) n
      = (1 - t) * coherenceSum a n
        + t * coherenceSum b n :=
  mass_mixPacket a b t n

theorem mass_one_mixPacket {a b : Nat -> Rat} {t : Rat}
    {n : Nat} (ha : mass a n = 1) (hb : mass b n = 1) :
    mass (mixPacket a b t) n = 1 := by
  rw [mass_mixPacket, ha, hb]; grind

theorem mass_mixPacket_of_equal {a b : Nat -> Rat}
    {t m : Rat} {n : Nat}
    (ha : mass a n = m) (hb : mass b n = m) :
    mass (mixPacket a b t) n = m := by
  rw [mass_mixPacket, ha, hb]; grind

/-! ## Convexity of squared coherence

Pointwise, the convexity gap is a single square:
`(1-t) x^2 + t y^2 - ((1-t) x + t y)^2 = t (1-t) (x-y)^2`.
Summing gives the exact gap for the whole packet, from
which convexity and strictness both follow. -/

theorem mix_sq_gap_pointwise (x y t : Rat) :
    (1 - t) * (x * x) + t * (y * y)
        - ((1 - t) * x + t * y) * ((1 - t) * x + t * y)
      = t * (1 - t) * ((x - y) * (x - y)) := by
  grind

theorem mix_sq_le_pointwise {x y t : Rat}
    (ht0 : 0 <= t) (ht1 : t <= 1) :
    ((1 - t) * x + t * y) * ((1 - t) * x + t * y)
      <= (1 - t) * (x * x) + t * (y * y) := by
  have hgap := mix_sq_gap_pointwise x y t
  have hnn : 0 <= t * (1 - t) * ((x - y) * (x - y)) :=
    Rat.mul_nonneg
      (Rat.mul_nonneg ht0 (by grind)) (sq_nonneg (x - y))
  grind

theorem coherenceSq_diffPacket_nonneg (a b : Nat -> Rat)
    (n : Nat) :
    0 <= coherenceSq (diffPacket a b) n :=
  coherenceSq_nonneg _ n

theorem coherenceSq_diffPacket_eq_zero_iff
    {a b : Nat -> Rat} {n : Nat} :
    coherenceSq (diffPacket a b) n = 0
      ↔ ∀ i, i < n -> a i = b i := by
  rw [coherenceSq_eq_zero_iff]
  constructor
  · intro h i hi
    have h1 := h i hi
    unfold diffPacket at h1
    grind
  · intro h i hi
    unfold diffPacket
    rw [h i hi]; grind

/-- Exact convexity gap for a whole packet: interpolated
endpoint squared coherence minus mixed squared coherence is
`t * (1 - t)` times the squared coherence of the difference.
This identity, not just the inequality, is what makes the
budget and strictness results below exact. -/
theorem interpolation_gap_identity (a b : Nat -> Rat)
    (t : Rat) (n : Nat) :
    (1 - t) * coherenceSq a n + t * coherenceSq b n
        - coherenceSq (mixPacket a b t) n
      = t * (1 - t) * coherenceSq (diffPacket a b) n := by
  have hpoint : ∀ i,
      (1 - t) * (a i * a i) + t * (b i * b i)
          - mixPacket a b t i * mixPacket a b t i
        = t * (1 - t)
          * (diffPacket a b i * diffPacket a b i) := by
    intro i
    unfold mixPacket diffPacket
    have h := mix_sq_gap_pointwise (a i) (b i) t
    grind
  have hsum :
      sumTo (fun i =>
        (1 - t) * (a i * a i) + t * (b i * b i)
          - mixPacket a b t i * mixPacket a b t i) n
        = t * (1 - t) * coherenceSq (diffPacket a b) n := by
    show sumTo (fun i =>
          (1 - t) * (a i * a i) + t * (b i * b i)
            - mixPacket a b t i * mixPacket a b t i) n
        = t * (1 - t)
          * sumTo (fun i =>
              diffPacket a b i * diffPacket a b i) n
    rw [← sumTo_const_mul]
    exact sumTo_ext (fun i _ => hpoint i)
  rw [sumTo_sub, sumTo_add, sumTo_const_mul,
    sumTo_const_mul] at hsum
  unfold coherenceSq at hsum ⊢
  grind

/-- Main result: squared coherence is convex under
interpolation between packets.  The mixed packet never
carries more squared coherence than the interpolated
endpoint values, for any mixing parameter in `[0, 1]`. -/
theorem interpolation_coherence_convex {a b : Nat -> Rat}
    {t : Rat} {n : Nat} (ht0 : 0 <= t) (ht1 : t <= 1) :
    coherenceSq (mixPacket a b t) n
      <= (1 - t) * coherenceSq a n
        + t * coherenceSq b n := by
  have hgap := interpolation_gap_identity a b t n
  have hnn : 0 <= t * (1 - t)
      * coherenceSq (diffPacket a b) n :=
    Rat.mul_nonneg
      (Rat.mul_nonneg ht0 (by grind))
      (coherenceSq_nonneg _ n)
  grind

theorem purity_mixPacket_le {a b : Nat -> Rat} {t : Rat}
    {n : Nat} (ht0 : 0 <= t) (ht1 : t <= 1) :
    purity (mixPacket a b t) n
      <= (1 - t) * purity a n + t * purity b n :=
  interpolation_coherence_convex ht0 ht1

theorem interpolation_strict_of_diff {a b : Nat -> Rat}
    {t : Rat} {n i : Nat} (hi : i < n)
    (ht0 : 0 < t) (ht1 : t < 1) (hdi : a i ≠ b i) :
    coherenceSq (mixPacket a b t) n
      < (1 - t) * coherenceSq a n
        + t * coherenceSq b n := by
  have hgap := interpolation_gap_identity a b t n
  have hdiffpos : 0 < coherenceSq (diffPacket a b) n := by
    apply coherenceSq_pos_of_term_ne hi
    unfold diffPacket
    intro hzero
    apply hdi
    grind
  have hpos : 0 < t * (1 - t)
      * coherenceSq (diffPacket a b) n :=
    Rat.mul_pos (Rat.mul_pos ht0 (by grind)) hdiffpos
  grind

theorem interpolation_eq_of_agree {a b : Nat -> Rat}
    {t : Rat} {n : Nat}
    (h : ∀ i, i < n -> a i = b i) :
    coherenceSq (mixPacket a b t) n = coherenceSq a n := by
  have hgap := interpolation_gap_identity a b t n
  have hdiff : coherenceSq (diffPacket a b) n = 0 :=
    coherenceSq_diffPacket_eq_zero_iff.mpr h
  have hbsq : coherenceSq b n = coherenceSq a n :=
    coherenceSq_ext (fun i hi => (h i hi).symm)
  rw [hdiff, hbsq] at hgap
  grind

/-! ## Budgets along the segment -/

/-- Main result: a budget met at both endpoints is met by
every interpolation between them.  Checking endpoints is
therefore sufficient for the whole segment -- and, by the
strictness result above, interior points of a genuinely
mixed packet meet it with room to spare. -/
theorem interpolation_budget_preserved {a b : Nat -> Rat}
    {t budget : Rat} {n : Nat}
    (ht0 : 0 <= t) (ht1 : t <= 1)
    (ha : WithinBudget a n budget)
    (hb : WithinBudget b n budget) :
    WithinBudget (mixPacket a b t) n budget := by
  unfold WithinBudget at ha hb ⊢
  have hconv := interpolation_coherence_convex
    (a := a) (b := b) (n := n) ht0 ht1
  have h1 : (1 - t) * coherenceSq a n
      <= (1 - t) * budget :=
    Rat.mul_le_mul_of_nonneg_left ha (by grind)
  have h2 : t * coherenceSq b n <= t * budget :=
    Rat.mul_le_mul_of_nonneg_left hb ht0
  grind

theorem interpolation_budget_interpolated {a b : Nat -> Rat}
    {t budgetA budgetB : Rat} {n : Nat}
    (ht0 : 0 <= t) (ht1 : t <= 1)
    (ha : WithinBudget a n budgetA)
    (hb : WithinBudget b n budgetB) :
    WithinBudget (mixPacket a b t) n
      ((1 - t) * budgetA + t * budgetB) := by
  unfold WithinBudget at ha hb ⊢
  have hconv := interpolation_coherence_convex
    (a := a) (b := b) (n := n) ht0 ht1
  have h1 : (1 - t) * coherenceSq a n
      <= (1 - t) * budgetA :=
    Rat.mul_le_mul_of_nonneg_left ha (by grind)
  have h2 : t * coherenceSq b n <= t * budgetB :=
    Rat.mul_le_mul_of_nonneg_left hb ht0
  grind

theorem mixPacket_purity_le_one {a b : Nat -> Rat}
    {t : Rat} {n : Nat} (ht0 : 0 <= t) (ht1 : t <= 1)
    (ha : ∀ i, i < n -> 0 <= a i)
    (hb : ∀ i, i < n -> 0 <= b i)
    (hmassa : mass a n = 1) (hmassb : mass b n = 1) :
    purity (mixPacket a b t) n <= 1 :=
  mass_one_purity_le_one
    (mixPacket_nonneg ht0 ht1 ha hb)
    (mass_one_mixPacket hmassa hmassb)

theorem mixPacket_purity_floor {a b : Nat -> Rat}
    {t : Rat} {n : Nat}
    (hmassa : mass a n = 1) (hmassb : mass b n = 1) :
    1 <= (n : Rat) * purity (mixPacket a b t) n :=
  purity_floor_mass_one (mass_one_mixPacket hmassa hmassb)

theorem mixPacket_trunc_commute (a b : Nat -> Rat)
    (t : Rat) (r i : Nat) :
    truncPacket (mixPacket a b t) r i
      = mixPacket (truncPacket a r) (truncPacket b r) t i := by
  by_cases h : i < r
  · simp [mixPacket, truncPacket, h]
  · simp only [mixPacket, truncPacket, h, ite_false]
    grind

theorem truncationGap_mixPacket_le {a b : Nat -> Rat}
    {t : Rat} {r n : Nat} (ht0 : 0 <= t) (ht1 : t <= 1) :
    truncationGap (mixPacket a b t) r n
      <= (1 - t) * truncationGap a r n
        + t * truncationGap b r n := by
  have hdrop : ∀ i,
      droppedPacket (mixPacket a b t) r i
        = mixPacket (droppedPacket a r)
            (droppedPacket b r) t i := by
    intro i
    by_cases h : i < r
    · simp only [mixPacket, droppedPacket, h, ite_true]
      grind
    · simp [mixPacket, droppedPacket, h]
  unfold truncationGap
  have hext : coherenceSq (droppedPacket (mixPacket a b t) r) n
      = coherenceSq
          (mixPacket (droppedPacket a r)
            (droppedPacket b r) t) n :=
    coherenceSq_ext (fun i _ => hdrop i)
  rw [hext]
  exact interpolation_coherence_convex ht0 ht1

theorem diffPacket_self (a : Nat -> Rat) (n : Nat) :
    coherenceSq (diffPacket a a) n = 0 := by
  rw [coherenceSq_diffPacket_eq_zero_iff]
  intro i _
  rfl

theorem diffPacket_swap_sq (a b : Nat -> Rat) (n : Nat) :
    coherenceSq (diffPacket a b) n
      = coherenceSq (diffPacket b a) n := by
  apply sumTo_ext
  intro i _
  unfold diffPacket
  grind

theorem mixPacket_midpoint (a b : Nat -> Rat) (i : Nat) :
    mixPacket a b (1 / 2) i = (a i + b i) / 2 := by
  unfold mixPacket
  grind

theorem coherenceSq_midpoint_le {a b : Nat -> Rat}
    {n : Nat} :
    coherenceSq (mixPacket a b (1 / 2)) n
      <= (coherenceSq a n + coherenceSq b n) / 2 := by
  have h := interpolation_coherence_convex
    (a := a) (b := b) (t := 1 / 2) (n := n)
    (by grind) (by grind)
  grind

end

end LeanPool.PhotonCoherenceCompanion
