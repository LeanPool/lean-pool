/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LightBounceMassFeedback.Basic
public import LeanPool.PreparedStability.Dynamics

/-! # Coupled feedback evolution

Candidate model only. Claims only what Lean proves.
Declared gains `a` (optical estimate pulled toward
the mass estimate) and `b` (mass estimate pulled
toward the optical estimate). No added numbers: gains
and estimates are declared inputs, everything else
falls out of the specified step.

The step is mutual by construction and proved mutual
in effect: at positive gains with disagreeing
estimates, both channels move in the direction of the other,
by exactly their gain times the signed disagreement. The
weighted sum `a * p + b * q` is an exact invariant,
the disagreement is multiplied by exactly `1 - a - b`
per step. If the gain sum is nonzero, both estimates have exact
closed forms around the consensus `(a * p + b * q) / (a + b)`.
Weighted variance around consensus is multiplied by
exactly `(1 - a - b) * (1 - a - b)` per step.
-/

namespace LeanPool.LightBounceMassFeedback

public section

/-! ## The coupled step -/

/-- Mass estimate after one feedback step: pulled
toward the optical estimate by declared gain `b`. -/
@[expose] def stepP (b p q : Rat) : Rat :=
  p + b * (q - p)

/-- Optical estimate after one feedback step: pulled
toward the mass estimate by declared gain `a`. -/
@[expose] def stepQ (a p q : Rat) : Rat :=
  q + a * (p - q)

/-- Consensus width ratio the two channels evolve
toward, at declared gains `a` and `b`. -/
@[expose] def consensus (a b p q : Rat) : Rat :=
  (a * p + b * q) / (a + b)

/-- Disagreement factor per step. -/
@[expose] def factor (a b : Rat) : Rat := 1 - a - b

/-- Coupled evolution of the estimate pair. -/
@[expose] def evolve (a b p q : Rat) (t : Nat) : Rat × Rat :=
  Nat.repeat (fun state => (stepP b state.1 state.2, stepQ a state.1 state.2)) t (p, q)

/-- Weighted variance of the pair around a centre. -/
@[expose] def varOf (a b c p q : Rat) : Rat :=
  a * ((p - c) * (p - c)) + b * ((q - c) * (q - c))

theorem evolve_zero (a b p q : Rat) :
    evolve a b p q 0 = (p, q) := rfl

theorem evolve_succ (a b p q : Rat) (t : Nat) :
    evolve a b p q (t + 1)
      = (stepP b (evolve a b p q t).1
          (evolve a b p q t).2,
         stepQ a (evolve a b p q t).1
          (evolve a b p q t).2) := rfl

/-- Equal gains give the pooled two-site relaxation with parameter twice the gain. -/
theorem evolve_equal_gains_eq_relaxIter (a p q : Rat) (t : Nat) :
    evolve a a p q t = LeanPool.PreparedStability.relaxIter (2 * a) t (p, q) := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [evolve_succ, LeanPool.PreparedStability.relaxIter_succ, ← ih]
    apply Prod.ext
    · rw [LeanPool.PreparedStability.relaxStep_fst]
      simp only [stepP]
      grind
    · rw [LeanPool.PreparedStability.relaxStep_snd]
      simp only [stepQ]
      grind

theorem stepP_sub (b p q : Rat) :
    stepP b p q - p = b * (q - p) := by
  unfold stepP; grind

theorem stepQ_sub (a p q : Rat) :
    stepQ a p q - q = a * (p - q) := by
  unfold stepQ; grind

theorem step_diff (a b p q : Rat) :
    stepP b p q - stepQ a p q
      = factor a b * (p - q) := by
  unfold stepP stepQ factor; grind

theorem step_invariant (a b p q : Rat) :
    a * stepP b p q + b * stepQ a p q
      = a * p + b * q := by
  unfold stepP stepQ; grind

private theorem stepP_mem_interval {lo hi b p q : Rat}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hp : lo ≤ p ∧ p ≤ hi) (hq : lo ≤ q ∧ q ≤ hi) :
    lo ≤ stepP b p q ∧ stepP b p q ≤ hi := by
  have hweight : 0 ≤ 1 - b := by grind
  have hpLower := Rat.mul_le_mul_of_nonneg_left hp.1 hweight
  have hqLower := Rat.mul_le_mul_of_nonneg_left hq.1 hb0
  have hpUpper := Rat.mul_le_mul_of_nonneg_left hp.2 hweight
  have hqUpper := Rat.mul_le_mul_of_nonneg_left hq.2 hb0
  unfold stepP
  constructor <;> grind

/-- With both gains in `[0,1]`, every common interval containing the two initial
estimates contains both estimates at every subsequent time. -/
theorem evolve_preserves_interval {lo hi a b p q : Rat}
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hp : lo ≤ p ∧ p ≤ hi) (hq : lo ≤ q ∧ q ≤ hi) (t : Nat) :
    (lo ≤ (evolve a b p q t).1 ∧ (evolve a b p q t).1 ≤ hi) ∧
      (lo ≤ (evolve a b p q t).2 ∧ (evolve a b p q t).2 ≤ hi) := by
  induction t with
  | zero => exact ⟨hp, hq⟩
  | succ t ih =>
    rw [evolve_succ]
    exact ⟨stepP_mem_interval hb.1 hb.2 ih.1 ih.2,
      stepP_mem_interval ha.1 ha.2 ih.2 ih.1⟩

/-- Preserving nonnegative estimates for every nonnegative input pair is
equivalent to both gains being convex weights. -/
theorem physical_step_iff (a b : Rat) :
    (∀ p q, 0 ≤ p → 0 ≤ q → 0 ≤ stepP b p q ∧ 0 ≤ stepQ a p q) ↔
      (0 ≤ a ∧ a ≤ 1) ∧ (0 ≤ b ∧ b ≤ 1) := by
  constructor
  · intro h
    have h01 := h 0 1 (by grind) (by grind)
    have h10 := h 1 0 (by grind) (by grind)
    unfold stepP stepQ at h01 h10
    exact ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩
  · rintro ⟨ha, hb⟩ p q hp hq
    have h := evolve_preserves_interval (lo := 0) (hi := p + q) ha hb
      ⟨hp, by grind⟩ ⟨hq, by grind⟩ 1
    exact ⟨h.1.1, h.2.1⟩

/-- The signed contraction test can hold even when one physical width becomes negative. -/
theorem signed_stability_can_leave_physical_domain :
    (0 : Rat) < 1 / 4 ∧ (0 : Rat) < 3 / 2 ∧ (1 / 4 + 3 / 2 : Rat) < 2 ∧
      stepP (3 / 2) 1 0 = -1 / 2 := by
  unfold stepP
  grind

theorem stepP_eq_self_iff {b p q : Rat} :
    stepP b p q = p ↔ b = 0 ∨ p = q := by
  unfold stepP
  constructor
  · intro h
    have h2 : b * (q - p) = 0 := by grind
    cases Rat.mul_eq_zero.mp h2 with
    | inl h3 => exact Or.inl h3
    | inr h3 => exact Or.inr (by grind)
  · intro h
    cases h with
    | inl h3 => rw [h3]; grind
    | inr h3 => rw [h3]; grind

theorem stepQ_eq_self_iff {a p q : Rat} :
    stepQ a p q = q ↔ a = 0 ∨ p = q := by
  unfold stepQ
  constructor
  · intro h
    have h2 : a * (p - q) = 0 := by grind
    cases Rat.mul_eq_zero.mp h2 with
    | inl h3 => exact Or.inl h3
    | inr h3 => exact Or.inr (by grind)
  · intro h
    cases h with
    | inl h3 => rw [h3]; grind
    | inr h3 => rw [h3]; grind

theorem stepP_of_agree (b p : Rat) :
    stepP b p p = p := by unfold stepP; grind

theorem stepQ_of_agree (a p : Rat) :
    stepQ a p p = p := by unfold stepQ; grind

theorem consensus_of_agree {a b p : Rat}
    (hab : a + b ≠ 0) : consensus a b p p = p := by
  unfold consensus; grind

theorem consensus_between {a b p q : Rat}
    (ha : 0 < a) (hb : 0 < b) (hpq : p ≤ q) :
    p ≤ consensus a b p q
    ∧ consensus a b p q ≤ q := by
  have hab : a + b ≠ 0 := by grind
  have e1 : consensus a b p q - p
      = b / (a + b) * (q - p) := by
    unfold consensus; grind
  have e2 : q - consensus a b p q
      = a / (a + b) * (q - p) := by
    unfold consensus; grind
  have h1 : 0 ≤ b / (a + b) * (q - p) :=
    Rat.mul_nonneg
      (div_nonneg_of_nonneg_of_pos (by grind)
        (by grind))
      (by grind)
  have h2 : 0 ≤ a / (a + b) * (q - p) :=
    Rat.mul_nonneg
      (div_nonneg_of_nonneg_of_pos (by grind)
        (by grind))
      (by grind)
  constructor <;> grind

theorem p_sub_consensus {a b p q : Rat}
    (hab : a + b ≠ 0) :
    p - consensus a b p q
      = b / (a + b) * (p - q) := by
  unfold consensus; grind

theorem q_sub_consensus {a b p q : Rat}
    (hab : a + b ≠ 0) :
    q - consensus a b p q
      = - (a / (a + b) * (p - q)) := by
  unfold consensus; grind

theorem weighted_centre {a b p q : Rat}
    (hab : a + b ≠ 0) :
    a * (p - consensus a b p q)
      + b * (q - consensus a b p q) = 0 := by
  unfold consensus; grind

/-! ## Iterated evolution -/

theorem evolve_diff (a b p q : Rat) (t : Nat) :
    (evolve a b p q t).1 - (evolve a b p q t).2
      = powR (factor a b) t * (p - q) := by
  induction t with
  | zero => simp [evolve_zero, powR_zero]
  | succ k ih =>
    rw [evolve_succ]
    simp only []
    rw [step_diff, ih, powR_succ]
    grind

theorem evolve_invariant (a b p q : Rat) (t : Nat) :
    a * (evolve a b p q t).1
      + b * (evolve a b p q t).2
      = a * p + b * q := by
  induction t with
  | zero => simp [evolve_zero]
  | succ k ih =>
    rw [evolve_succ]
    simp only []
    rw [step_invariant]
    exact ih

theorem evolve_consensus {a b p q : Rat}
    (t : Nat) :
    consensus a b (evolve a b p q t).1
        (evolve a b p q t).2
      = consensus a b p q := by
  unfold consensus
  rw [evolve_invariant]

theorem evolve_fst_closed {a b p q : Rat}
    (hab : a + b ≠ 0) (t : Nat) :
    (evolve a b p q t).1
      = consensus a b p q
        + b / (a + b)
          * (powR (factor a b) t * (p - q)) := by
  have hdiff := evolve_diff a b p q t
  have hinv := evolve_invariant a b p q t
  unfold consensus
  grind

theorem evolve_snd_closed {a b p q : Rat}
    (hab : a + b ≠ 0) (t : Nat) :
    (evolve a b p q t).2
      = consensus a b p q
        - a / (a + b)
          * (powR (factor a b) t * (p - q)) := by
  have hdiff := evolve_diff a b p q t
  have hinv := evolve_invariant a b p q t
  unfold consensus
  grind

theorem evolve_fst_sub_consensus {a b p q : Rat}
    (hab : a + b ≠ 0) (t : Nat) :
    (evolve a b p q t).1 - consensus a b p q
      = b / (a + b)
        * (powR (factor a b) t * (p - q)) := by
  rw [evolve_fst_closed hab t]; grind

theorem evolve_snd_sub_consensus {a b p q : Rat}
    (hab : a + b ≠ 0) (t : Nat) :
    (evolve a b p q t).2 - consensus a b p q
      = - (a / (a + b)
        * (powR (factor a b) t * (p - q))) := by
  rw [evolve_snd_closed hab t]; grind

theorem evolve_of_agree (a b p : Rat) (t : Nat) :
    evolve a b p p t = (p, p) := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [evolve_succ, ih]
    simp only []
    rw [stepP_of_agree, stepQ_of_agree]

/-! ## Weighted variance -/

theorem varOf_nonneg {a b c p q : Rat}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ varOf a b c p q := by
  unfold varOf
  have h1 := Rat.mul_nonneg ha (sq_nonneg (p - c))
  have h2 := Rat.mul_nonneg hb (sq_nonneg (q - c))
  grind

theorem varOf_step {a b p q : Rat}
    (hab : a + b ≠ 0) :
    varOf a b (consensus a b p q)
        (stepP b p q) (stepQ a p q)
      = factor a b * factor a b
        * varOf a b (consensus a b p q) p q := by
  have hc := weighted_centre hab (p := p) (q := q)
  unfold varOf stepP stepQ factor
  grind

theorem varOf_evolve {a b p q : Rat}
    (hab : a + b ≠ 0) (t : Nat) :
    varOf a b (consensus a b p q)
        (evolve a b p q t).1 (evolve a b p q t).2
      = powR (factor a b * factor a b) t
        * varOf a b (consensus a b p q) p q := by
  induction t with
  | zero => simp [evolve_zero, powR_zero]
  | succ k ih =>
    rw [evolve_succ]
    simp only []
    have hstep := varOf_step (p := (evolve a b p q k).1) (q := (evolve a b p q k).2) hab
    rw [evolve_consensus k] at hstep
    rw [hstep, ih, powR_succ]
    grind

theorem varOf_eq_zero {a b c p q : Rat}
    (ha : 0 < a) (hb : 0 < b) :
    varOf a b c p q = 0 ↔ p = c ∧ q = c := by
  unfold varOf
  constructor
  · intro h
    have h1 : 0 ≤ a * ((p - c) * (p - c)) :=
      Rat.mul_nonneg (by grind) (sq_nonneg _)
    have h2 : 0 ≤ b * ((q - c) * (q - c)) :=
      Rat.mul_nonneg (by grind) (sq_nonneg _)
    have e1 : a * ((p - c) * (p - c)) = 0 := by grind
    have e2 : b * ((q - c) * (q - c)) = 0 := by grind
    have s1 : (p - c) * (p - c) = 0 := by
      cases Rat.mul_eq_zero.mp e1 with
      | inl h3 => grind
      | inr h3 => exact h3
    have s2 : (q - c) * (q - c) = 0 := by
      cases Rat.mul_eq_zero.mp e2 with
      | inl h3 => grind
      | inr h3 => exact h3
    constructor <;> grind
  · intro h
    obtain ⟨h1, h2⟩ := h
    rw [h1, h2]; grind

theorem consensus_variance_pos {a b p q : Rat}
    (ha : 0 < a) (hb : 0 < b) (hpq : p ≠ q) :
    0 < varOf a b (consensus a b p q) p q := by
  refine lt_of_le_of_ne (varOf_nonneg ha.le hb.le) ?_
  intro h
  obtain ⟨hp, hq⟩ := (varOf_eq_zero ha hb).1 h.symm
  exact hpq (hp.trans hq.symm)

/-! ## Main: the step is mutual -/

theorem coupled_step_mutual_effect
    {a b p q : Rat} (ha : 0 < a) (hb : 0 < b)
    (hpq : p ≠ q) :
    stepP b p q ≠ p
    ∧ stepQ a p q ≠ q
    ∧ stepP b p q - p = b * (q - p)
    ∧ stepQ a p q - q = a * (p - q)
    ∧ (p < q → p < stepP b p q ∧ stepQ a p q < q)
    ∧ (q < p → stepP b p q < p ∧ q < stepQ a p q)
    ∧ (stepP b p q = p ↔ b = 0 ∨ p = q)
    ∧ (stepQ a p q = q ↔ a = 0 ∨ p = q) := by
  refine ⟨?_, ?_, stepP_sub b p q, stepQ_sub a p q,
    ?_, ?_, stepP_eq_self_iff, stepQ_eq_self_iff⟩
  · intro h
    rw [stepP_eq_self_iff] at h
    cases h with
    | inl h1 => grind
    | inr h1 => exact hpq h1
  · intro h
    rw [stepQ_eq_self_iff] at h
    cases h with
    | inl h1 => grind
    | inr h1 => exact hpq h1
  · intro h
    have h1 := Rat.mul_pos hb
      (show (0 : Rat) < q - p by grind)
    have h2 := Rat.mul_pos ha
      (show (0 : Rat) < q - p by grind)
    unfold stepP stepQ
    constructor <;> grind
  · intro h
    have h1 := Rat.mul_pos hb
      (show (0 : Rat) < p - q by grind)
    have h2 := Rat.mul_pos ha
      (show (0 : Rat) < p - q by grind)
    unfold stepP stepQ
    constructor <;> grind

/-! ## Main: invariant and disagreement evolution -/

theorem invariant_and_difference_evolution
    {a b p q : Rat} (hab : a + b ≠ 0) (t : Nat) :
    a * (evolve a b p q t).1
        + b * (evolve a b p q t).2
      = a * p + b * q
    ∧ (evolve a b p q t).1 - (evolve a b p q t).2
      = powR (factor a b) t * (p - q)
    ∧ consensus a b (evolve a b p q t).1
          (evolve a b p q t).2
        = consensus a b p q
    ∧ a * (p - consensus a b p q)
        + b * (q - consensus a b p q) = 0 := by
  exact ⟨evolve_invariant a b p q t,
    evolve_diff a b p q t,
    evolve_consensus t,
    weighted_centre hab⟩

/-! ## Main: exact closed forms -/

theorem closed_form_evolution
    {a b p q : Rat} (hab : a + b ≠ 0) (t : Nat) :
    (evolve a b p q t).1
      = consensus a b p q
        + b / (a + b)
          * (powR (factor a b) t * (p - q))
    ∧ (evolve a b p q t).2
      = consensus a b p q
        - a / (a + b)
          * (powR (factor a b) t * (p - q))
    ∧ (evolve a b p q t).1 - consensus a b p q
      = b / (a + b)
        * (powR (factor a b) t * (p - q))
    ∧ (evolve a b p q t).2 - consensus a b p q
      = - (a / (a + b)
        * (powR (factor a b) t * (p - q))) := by
  exact ⟨evolve_fst_closed hab t,
    evolve_snd_closed hab t,
    evolve_fst_sub_consensus hab t,
    evolve_snd_sub_consensus hab t⟩

/-! ## Main: variance dissipation -/

theorem variance_dissipation
    {a b p q : Rat} (ha : 0 < a) (hb : 0 < b)
    (t : Nat) :
    varOf a b (consensus a b p q)
          (evolve a b p q t).1 (evolve a b p q t).2
      = powR (factor a b * factor a b) t
        * varOf a b (consensus a b p q) p q
    ∧ 0 ≤ varOf a b (consensus a b p q) p q
    ∧ (varOf a b (consensus a b p q) p q = 0
        ↔ p = q)
    ∧ (0 < a + b ∧ a + b < 2
        → factor a b * factor a b < 1) := by
  have hab : a + b ≠ 0 := by grind
  refine ⟨varOf_evolve hab t,
    varOf_nonneg (by grind) (by grind), ?_, ?_⟩
  · rw [varOf_eq_zero ha hb]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := h
      grind
    · intro h
      rw [h]
      exact ⟨(consensus_of_agree hab).symm,
        (consensus_of_agree hab).symm⟩
  · intro h
    obtain ⟨h1, h2⟩ := h
    unfold factor
    have e : (1 - a - b) * (1 - a - b) - 1
        = (a + b) * (a + b - 2) := by grind
    have hneg : (a + b) * (a + b - 2) < 0 := by
      have h3 : a + b - 2 < 0 := by grind
      have h4 := Rat.mul_pos h1
        (show (0 : Rat) < 2 - (a + b) by grind)
      grind
    grind

end

end LeanPool.LightBounceMassFeedback
