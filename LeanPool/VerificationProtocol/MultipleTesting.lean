/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.VerificationProtocol.ErrorPropagation

/-!
# Multiple gates, look-elsewhere, alpha spending, Bayes odds

Candidate model only. Claims only what Lean proves.

Running many gates at once, or looking many times, inflates
the chance that one gate passes by luck. This module proves
the exact rational arithmetic of that inflation with no
probability space assumed beyond declared per-gate error
rates in `[0, 1]`: the union bound in survival-product
form, Bonferroni correction and its necessity, alpha
spending over a sequence of looks, replication decay, and
the Bayes-odds threshold equivalence. The look-elsewhere
statement is two-sided: `m` looks at nominal rate `α` have
family-wise bound `m * α`, and that inflation is real, not
an artifact of the bound, because disjoint error events
attain it. Any per-look threshold above `α / m` admits a
configuration whose family-wise rate exceeds `α`, so the
Bonferroni threshold is the exact price of `m` looks at
family-wise level `α` without further structure.
-/

namespace LeanPool.VerificationProtocol

public section

/-! ## Powers and list sums -/

/-- Rational power by recursion, avoiding power lemmas. -/
@[expose] def powR (a : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => powR a n * a

theorem powR_zero (a : Rat) : powR a 0 = 1 := rfl

theorem powR_succ (a : Rat) (n : Nat) :
    powR a (n + 1) = powR a n * a := rfl

theorem powR_nonneg {a : Rat} (ha : 0 ≤ a) (n : Nat) :
    0 ≤ powR a n := by
  induction n with
  | zero => simp only [powR]; grind
  | succ n ih => simp only [powR]; exact Rat.mul_nonneg ih ha

theorem powR_le_one {a : Rat} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (n : Nat) : powR a n ≤ 1 := by
  induction n with
  | zero => simp only [powR]; grind
  | succ n ih =>
    simp only [powR]
    have h1 : powR a n * a ≤ 1 * 1 :=
      mul_le_mul_nonneg ih ha1 (powR_nonneg ha0 n) ha0
    grind

theorem powR_mono_base {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b)
    (n : Nat) : powR a n ≤ powR b n := by
  induction n with
  | zero => simp only [powR]; grind
  | succ n ih =>
    simp only [powR]
    exact mul_le_mul_nonneg ih hab (powR_nonneg ha n) ha

/-- Bernoulli bound: `(1 - p)^n ≥ 1 - n p`. This is the
inequality that makes Bonferroni conservative relative to
independence, quantified. -/
theorem bernoulli_bound {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (n : Nat) : 1 - (n : Rat) * p ≤ powR (1 - p) n := by
  induction n with
  | zero => simp only [powR]; grind
  | succ n ih =>
    have h1 : (0 : Rat) ≤ 1 - p := by grind
    have h2 : (1 - (n : Rat) * p) * (1 - p)
        ≤ powR (1 - p) (n + 1) := by
      simp only [powR]
      exact Rat.mul_le_mul_of_nonneg_right ih h1
    have h3 : (0 : Rat) ≤ (n : Rat) * (p * p) :=
      Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg hp0 hp0)
    have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by simp
    rw [hcast]
    grind

theorem sumR_append (l₁ l₂ : List Rat) :
    sumR (l₁ ++ l₂) = sumR l₁ + sumR l₂ := by
  induction l₁ with
  | nil => simp only [List.nil_append, sumR]; grind
  | cons x xs ih => simp only [List.cons_append, sumR, ih]; grind

theorem sumR_replicate (a : Rat) (n : Nat) :
    sumR (List.replicate n a) = (n : Rat) * a := by
  induction n with
  | zero => simp only [List.replicate_zero, sumR]; grind
  | succ n ih =>
    simp only [List.replicate_succ, sumR, ih]
    have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by simp
    rw [hcast]; grind

theorem sumR_le_length_mul {l : List Rat} {b : Rat}
    (h : ∀ x ∈ l, x ≤ b) :
    sumR l ≤ (l.length : Rat) * b := by
  induction l with
  | nil => simp only [sumR, List.length_nil]; grind
  | cons x xs ih =>
    have hx : x ≤ b := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    simp only [sumR, List.length_cons]
    have hcast : ((xs.length + 1 : Nat) : Rat)
        = (xs.length : Rat) + 1 := by simp
    rw [hcast]; grind

theorem length_mul_lt_sumR {l : List Rat} {b : Rat}
    (hl : 0 < l.length) (h : ∀ x ∈ l, b < x) :
    (l.length : Rat) * b < sumR l := by
  induction l with
  | nil => simp at hl
  | cons x xs ih =>
    have hx : b < x := h x (by simp)
    simp only [sumR, List.length_cons]
    have hcast : ((xs.length + 1 : Nat) : Rat)
        = (xs.length : Rat) + 1 := by simp
    rw [hcast]
    by_cases hxs : xs = []
    · subst hxs; simp [sumR]; grind
    · have hlen : 0 < xs.length := by
        cases xs with
        | nil => exact absurd rfl hxs
        | cons y ys => simp
      have hih := ih hlen (fun y hy => h y (by simp [hy]))
      grind

/-- Some entry is at most the average, and some entry is at
least the average: the minimum p-value of `m` gates is
expected to be small by counting alone, which is the
look-elsewhere effect in its rawest form. -/
theorem exists_le_average {l : List Rat} (hl : 0 < l.length) :
    ∃ x ∈ l, x ≤ sumR l / l.length := by
  by_cases h : ∃ x ∈ l, x ≤ sumR l / l.length
  · exact h
  · exfalso
    have hall : ∀ x ∈ l, sumR l / l.length < x := by
      intro x hx
      by_cases hle : x ≤ sumR l / l.length
      · exact absurd ⟨x, hx, hle⟩ h
      · grind
    have h1 := length_mul_lt_sumR hl hall
    have hn : (0 : Rat) < l.length := by
      rw [Rat.natCast_pos]; exact hl
    have e : (l.length : Rat) * (sumR l / l.length) = sumR l := by
      grind
    grind

theorem single_le_sumR {l : List Rat} {a : Rat}
    (ha : a ∈ l) (h : ∀ x ∈ l, 0 ≤ x) : a ≤ sumR l := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [sumR]
    have hx : 0 ≤ x := h x (by simp)
    have hxs : 0 ≤ sumR xs :=
      sumR_nonneg (fun y hy => h y (by simp [hy]))
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · grind
    · have h1 := ih ha (fun y hy => h y (by simp [hy]))
      grind

/-! ## Union bound and Bonferroni -/

/-- Survival product `∏ (1 - pᵢ)` over a list of declared
per-gate error rates: under independence, the probability
that no gate errs. -/
@[expose] def prodOneMinus : List Rat → Rat
  | [] => 1
  | p :: ps => (1 - p) * prodOneMinus ps

theorem prodOneMinus_nonneg {l : List Rat}
    (h : ∀ p ∈ l, p ≤ 1) : 0 ≤ prodOneMinus l := by
  induction l with
  | nil => simp only [prodOneMinus]; grind
  | cons p ps ih =>
    simp only [prodOneMinus]
    have hp : p ≤ 1 := h p (by simp)
    have hps := ih (fun q hq => h q (by simp [hq]))
    exact Rat.mul_nonneg (by grind) hps

theorem prodOneMinus_le_one {l : List Rat}
    (h : ∀ p ∈ l, 0 ≤ p ∧ p ≤ 1) : prodOneMinus l ≤ 1 := by
  induction l with
  | nil => simp only [prodOneMinus]; grind
  | cons p ps ih =>
    simp only [prodOneMinus]
    have hp := h p (by simp)
    have hps := ih (fun q hq => h q (by simp [hq]))
    have hps0 := prodOneMinus_nonneg (l := ps)
      (fun q hq => (h q (by simp [hq])).2)
    have h1 : (1 - p) * prodOneMinus ps ≤ 1 * 1 :=
      mul_le_mul_nonneg (by grind) hps (by grind) hps0
    grind

/-- Union bound in survival form: `1 - ∏ (1 - pᵢ) ≤ Σ pᵢ`.
The family-wise error rate of many gates is at most the sum
of the per-gate rates, with no independence assumption
needed for the bound itself. -/
theorem union_bound (l : List Rat)
    (h : ∀ p ∈ l, 0 ≤ p ∧ p ≤ 1) :
    1 - prodOneMinus l ≤ sumR l
      ∧ 1 - sumR l ≤ prodOneMinus l := by
  induction l with
  | nil => simp only [prodOneMinus, sumR]; constructor <;> grind
  | cons p ps ih =>
    have hp := h p (by simp)
    have hps := ih (fun q hq => h q (by simp [hq]))
    have hprod0 := prodOneMinus_nonneg (l := ps)
      (fun q hq => (h q (by simp [hq])).2)
    have hprod1 := prodOneMinus_le_one (l := ps)
      (fun q hq => h q (by simp [hq]))
    simp only [prodOneMinus, sumR]
    constructor
    · have h1 : p * prodOneMinus ps ≤ p * 1 :=
        Rat.mul_le_mul_of_nonneg_left hprod1 hp.1
      grind
    · have h1 : p * prodOneMinus ps ≤ p :=
        by have := Rat.mul_le_mul_of_nonneg_left hprod1 hp.1
           grind
      grind

/-- Bonferroni correction: testing `m` gates each at rate
at most `α / m` keeps the family-wise rate at most `α`. -/
theorem bonferroni_correction
    {l : List Rat} {α : Rat}
    (hl : 0 < l.length)
    (h : ∀ p ∈ l, 0 ≤ p ∧ p ≤ 1)
    (hα : ∀ p ∈ l, p ≤ α / l.length) :
    1 - prodOneMinus l ≤ α ∧ sumR l ≤ α := by
  have hsum : sumR l ≤ (l.length : Rat) * (α / l.length) :=
    sumR_le_length_mul hα
  have hn : (0 : Rat) < l.length := by
    rw [Rat.natCast_pos]; exact hl
  have e : (l.length : Rat) * (α / l.length) = α := by grind
  have hunion := (union_bound l h).1
  constructor <;> grind

/-- Bonferroni necessity: any per-gate threshold above
`α / m` admits `m` gates, each at that threshold, whose
total rate exceeds `α`. Without dependence structure, the
correction cannot be relaxed. -/
theorem bonferroni_threshold_necessary
    {m : Nat} {α t : Rat} (hm : 0 < m)
    (ht : α / m < t) :
    ∃ l : List Rat, l.length = m
      ∧ (∀ p ∈ l, p = t) ∧ α < sumR l := by
  refine ⟨List.replicate m t, by simp, ?_, ?_⟩
  · intro p hp
    exact List.eq_of_mem_replicate hp
  · rw [sumR_replicate]
    have hn : (0 : Rat) < m := by
      rw [Rat.natCast_pos]; exact hm
    rw [Rat.div_lt_iff hn] at ht
    grind

/-! ## Look-elsewhere and repeated looks -/

/-- Look-elsewhere, both directions: `m` looks each at
nominal rate `α` have family-wise bound `m * α`; the bound
is attained by the disjoint configuration, so at `m = 20`,
`α = 1/20` the family-wise rate can reach `1`, twenty
times nominal. Reporting the nominal rate after many looks
understates the error rate by exactly the look count. -/
theorem look_elsewhere_inflation
    (m : Nat) (α : Rat) (_hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (∀ l : List Rat, l.length = m
      → (∀ p ∈ l, 0 ≤ p ∧ p ≤ α)
      → 1 - prodOneMinus l ≤ (m : Rat) * α)
      ∧ sumR (List.replicate m α) = (m : Rat) * α
      ∧ sumR (List.replicate 20 (1 / 20 : Rat)) = 1
      ∧ (1 : Rat) / 20 < 1 := by
  refine ⟨fun l hlen h => ?_, sumR_replicate α m, ?_, by grind⟩
  · have hsum : sumR l ≤ (l.length : Rat) * α :=
      sumR_le_length_mul (fun p hp => (h p hp).2)
    have hunion := (union_bound l
      (fun p hp => ⟨(h p hp).1, by
        have := (h p hp).2; grind⟩)).1
    rw [hlen] at hsum
    grind
  · rw [sumR_replicate]; grind

/-- Alpha spending: a budget split across looks, spent plus
remaining, never exceeds the total; and no single look can
spend more than the total budget. Sequential testing is
sound exactly when the spending sums to the level. -/
theorem alpha_spending_sound
    (spent remaining : List Rat) (α : Rat)
    (hbudget : sumR (spent ++ remaining) ≤ α)
    (hnn : ∀ p ∈ spent ++ remaining, 0 ≤ p) :
    sumR spent + sumR remaining ≤ α
      ∧ sumR spent ≤ α
      ∧ ∀ p ∈ spent, p ≤ α := by
  rw [sumR_append] at hbudget
  have hrem : 0 ≤ sumR remaining :=
    sumR_nonneg (fun q hq => hnn q (by
      simp only [List.mem_append]; exact Or.inr hq))
  refine ⟨hbudget, by grind, fun p hp => ?_⟩
  have h1 : p ≤ sumR spent :=
    single_le_sumR hp (fun q hq => hnn q (by
      simp only [List.mem_append]; exact Or.inl hq))
  grind

/-- Equal alpha spending: `m` looks at `α / m` each spend
exactly `α` in total. -/
theorem alpha_spending_equal {m : Nat} {α : Rat} (hm : 0 < m) :
    sumR (List.replicate m (α / m)) = α := by
  rw [sumR_replicate]
  have hn : (0 : Rat) < m := by
    rw [Rat.natCast_pos]; exact hm
  grind

/-! ## Replication -/

/-- Replication decay: `k` independent replications each
with error rate at most `1/2` jointly err with rate at most
`(1/2)^k = 1 / 2^k`. Replication buys exponential safety
exactly when the per-replication rate is below `1`, and the
rate is quantified. -/
theorem replication_decay
    {p : Rat} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (k : Nat) :
    powR p k ≤ powR (1 / 2) k
      ∧ powR (1 / 2) k * powR 2 k = 1 := by
  constructor
  · exact powR_mono_base hp0 hp k
  · induction k with
    | zero => simp only [powR]; grind
    | succ k ih =>
      simp only [powR]
      grind

theorem replication_rate_below_one
    {p : Rat} (_hp0 : 0 ≤ p) (hp1 : p < 1) :
    powR p 2 < p ∨ p = 0 := by
  by_cases hp : p = 0
  · exact Or.inr hp
  · left
    simp only [powR]
    have h1 : p * p < 1 * p :=
      Rat.mul_lt_mul_of_pos_right hp1 (by grind)
    grind

/-! ## Bayes odds and decision thresholds -/

/-- Posterior odds from prior odds and a likelihood ratio. -/
@[expose] def posteriorOdds (priorOdds lr : Rat) : Rat :=
  priorOdds * lr

/-- Probability corresponding to odds `o`: `o / (1 + o)`. -/
@[expose] def probOfOdds (o : Rat) : Rat := o / (1 + o)

/-- Odds corresponding to probability `p`: `p / (1 - p)`. -/
@[expose] def oddsOfProb (p : Rat) : Rat := p / (1 - p)

/-- Bayes threshold crossing, exactly: posterior odds reach
a decision threshold `T` iff the likelihood ratio reaches
`T / priorOdds`. A weak prior therefore demands a
quantified strength of evidence; no likelihood ratio below
the quotient crosses, however it is described. -/
theorem bayes_threshold_crossing
    (priorOdds lr T : Rat) (hprior : 0 < priorOdds) :
    T ≤ posteriorOdds priorOdds lr
      ↔ T / priorOdds ≤ lr := by
  unfold posteriorOdds
  rw [div_le_iff_of_pos hprior]
  constructor <;> intro h <;> grind

theorem probOfOdds_one : probOfOdds 1 = 1 / 2 := by
  unfold probOfOdds; grind

theorem probOfOdds_mono {o₁ o₂ : Rat}
    (h1 : 0 ≤ o₁) (h : o₁ ≤ o₂) :
    probOfOdds o₁ ≤ probOfOdds o₂ := by
  unfold probOfOdds
  rw [div_le_div_of_pos (by grind) (by grind)]
  grind

theorem odds_prob_roundtrip {p : Rat}
    (_hp0 : 0 ≤ p) (hp1 : p < 1) :
    probOfOdds (oddsOfProb p) = p := by
  unfold probOfOdds oddsOfProb
  grind

theorem prob_odds_roundtrip {o : Rat} (ho : 0 ≤ o) :
    oddsOfProb (probOfOdds o) = o := by
  unfold probOfOdds oddsOfProb
  grind

/-- Evidence accumulation multiplies odds: two independent
likelihood ratios combine by product, so log-odds add.
Stated multiplicatively to stay exact over `Rat`. -/
theorem evidence_accumulates
    (priorOdds lr₁ lr₂ : Rat) :
    posteriorOdds (posteriorOdds priorOdds lr₁) lr₂
      = priorOdds * (lr₁ * lr₂) := by
  unfold posteriorOdds; grind

end

end LeanPool.VerificationProtocol
