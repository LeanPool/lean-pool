/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

/-!
# DESI fit protocol: gates, decisions, and when the protocol abstains

Candidate model only. Claims only what is proved here.

This project is about ANALYSIS DESIGN, not about the oscillation
readout itself. The companion project `DesiOscillation` covers the
declared two-frequency readout: beat arithmetic, chi-squared drift,
identifiability, and falsification bands. Nothing here restates
those results. This project formalizes the pre-registered fit
protocol that would have to be fixed BEFORE full-survey data are
unblinded for any future DESI oscillation claim to count as a
prediction rather than a post-hoc fit: unrounded period pinning
requirements (`Pinning`), dataset split decision rules (`Splits`),
penalty selection protocol (`PenaltyProtocol`), blinded epoch
holdout (`Holdout`), and the combined decide-or-abstain rule
(`Protocol`).

Declared inputs, chosen-fit and flagged as such everywhere: the
source fit reports periods `27.8` and `12.6` Gyr at one decimal,
six parameters on eight points. Those numbers enter here only as
the current state of the record the protocol is applied to. No
period, amplitude, or phase is derived here, no DESI data are
entered, no fit is recomputed, and no theorem claims the
oscillation is real.

The protocol vocabulary is three-valued. A gate can `pass`,
`fail`, or be `unknown` (not yet pinned, not yet run, or not
recorded). The decision rule proved below is the whole point:
accept only when every gate passes, reject as soon as any gate
fails, and abstain otherwise. An unknown gate is not a pass, and
abstention is not rejection.

Sources: DESI Collaboration, DESI DR2 Results II, arXiv:2503.14738,
Phys. Rev. D 112, 083515 (2025), and DR2 Results I,
arXiv:2503.14739 (BAO source behind the stated points); Planck
Collaboration 2018, arXiv:1807.06209 (baseline parameters and sound
horizon in the source fit); Joseph Bolle, DESI prediction note,
https://doi.org/10.5281/zenodo.24614099, and main paper,
https://doi.org/10.5281/zenodo.24525538. The Zenodo notes are
CC BY; this Lean code is Apache-2.0. The C19 lattice context for
the wider programme is Greg D. Partin's work, distinct from this
project; no C19 result is used or restated here.
-/

namespace LeanPool.DesiProtocol

public section

/-- Absolute value on `Rat`. -/
@[expose] def absRat (x : Rat) : Rat := if 0 ≤ x then x else -x

theorem absRat_of_nonneg {x : Rat} (h : 0 ≤ x) : absRat x = x := by
  unfold absRat; rw [if_pos h]

theorem absRat_of_neg {x : Rat} (h : ¬ 0 ≤ x) : absRat x = -x := by
  unfold absRat; rw [if_neg h]

theorem absRat_nonneg (x : Rat) : 0 ≤ absRat x := by
  unfold absRat; split <;> linarith

theorem absRat_le_iff {x e : Rat} :
    absRat x ≤ e ↔ -e ≤ x ∧ x ≤ e := by
  unfold absRat
  constructor
  · intro h; split at h <;> constructor <;> linarith
  · intro h; split <;> linarith [h.1, h.2]

theorem absRat_sub_le {x y e : Rat} (h : absRat (x - y) ≤ e) :
    x - y ≤ e ∧ y - x ≤ e := by
  have h' := absRat_le_iff.mp h; constructor <;> linarith

theorem le_absRat (x : Rat) : x ≤ absRat x := by
  unfold absRat; split <;> linarith

theorem neg_le_absRat (x : Rat) : -x ≤ absRat x := by
  unfold absRat; split <;> linarith

/-- Declared reported first period, one decimal, Gyr. Chosen-fit
input from the source fit, not derived. -/
@[expose] def reportedPeriod1 : Rat := 278 / 10

/-- Declared reported second period, one decimal, Gyr. Chosen-fit
input, not derived. -/
@[expose] def reportedPeriod2 : Rat := 126 / 10

/-- Reporting resolution of the declared periods: one decimal. -/
@[expose] def reportResolution : Rat := 1 / 10

/-- Declared number of fitted points in the source fit. -/
@[expose] def declaredPoints : Nat := 8

/-- Declared number of parameters in the two-frequency fit. -/
@[expose] def declaredParams : Nat := 6

theorem declared_dof : declaredPoints - declaredParams = 2 := rfl

theorem declared_params_lt_points :
    declaredParams < declaredPoints := by decide

/-- A protocol gate: passed, failed, or not yet known. `unknown`
covers not pinned, not run, and not recorded; the protocol treats
all three the same way, by abstaining. -/
inductive Gate where
  | pass
  | fail
  | unknown
deriving DecidableEq, Repr

/-- The protocol decision. Abstention is a distinct outcome, not
a soft rejection and not a soft acceptance. -/
inductive Decision where
  | accept
  | reject
  | abstain
deriving DecidableEq, Repr

/-- Combine two gates: failure dominates, then unknown, then
pass. This is the logical AND of a three-valued protocol. -/
@[expose] def combineGate : Gate → Gate → Gate
  | .fail, _ => .fail
  | _, .fail => .fail
  | .unknown, _ => .unknown
  | _, .unknown => .unknown
  | .pass, .pass => .pass

/-- Read a combined gate as a decision. -/
@[expose] def verdictOfGate : Gate → Decision
  | .pass => .accept
  | .fail => .reject
  | .unknown => .abstain

/-- Combine a list of gates, starting from pass. -/
@[expose] def gateList : List Gate → Gate
  | [] => .pass
  | g :: gs => combineGate g (gateList gs)

/-- The protocol decision on a list of gates. -/
@[expose] def decisionOf (gs : List Gate) : Decision :=
  verdictOfGate (gateList gs)

/-- Rank of a gate: fail below unknown below pass. -/
@[expose] def gateRank : Gate → Nat
  | .fail => 0
  | .unknown => 1
  | .pass => 2

/-- Rank of a decision: reject below abstain below accept. -/
@[expose] def decisionRank : Decision → Nat
  | .reject => 0
  | .abstain => 1
  | .accept => 2

theorem combineGate_pass_left (g : Gate) :
    combineGate .pass g = g := by cases g <;> rfl

theorem combineGate_pass_right (g : Gate) :
    combineGate g .pass = g := by cases g <;> rfl

theorem combineGate_fail_left (g : Gate) :
    combineGate .fail g = .fail := by cases g <;> rfl

theorem combineGate_fail_right (g : Gate) :
    combineGate g .fail = .fail := by cases g <;> rfl

theorem combineGate_unknown_pass :
    combineGate .unknown .pass = .unknown := rfl

theorem combineGate_pass_unknown :
    combineGate .pass .unknown = .unknown := rfl

theorem combineGate_comm (a b : Gate) :
    combineGate a b = combineGate b a := by
  cases a <;> cases b <;> rfl

theorem combineGate_assoc (a b c : Gate) :
    combineGate (combineGate a b) c
      = combineGate a (combineGate b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem combineGate_idem (g : Gate) :
    combineGate g g = g := by cases g <;> rfl

theorem combineGate_eq_pass_iff {a b : Gate} :
    combineGate a b = .pass ↔ a = .pass ∧ b = .pass := by
  cases a <;> cases b <;> simp [combineGate]

theorem combineGate_eq_fail_iff {a b : Gate} :
    combineGate a b = .fail ↔ a = .fail ∨ b = .fail := by
  cases a <;> cases b <;> simp [combineGate]

theorem combineGate_eq_unknown_iff {a b : Gate} :
    combineGate a b = .unknown ↔
      (a = .unknown ∨ b = .unknown)
        ∧ a ≠ .fail ∧ b ≠ .fail := by
  cases a <;> cases b <;> simp [combineGate]

theorem gateRank_combine (a b : Gate) :
    gateRank (combineGate a b)
      = min (gateRank a) (gateRank b) := by
  cases a <;> cases b <;> rfl

theorem combineGate_rank_le_left (a b : Gate) :
    gateRank (combineGate a b) ≤ gateRank a := by
  rw [gateRank_combine]; exact Nat.min_le_left _ _

theorem combineGate_rank_le_right (a b : Gate) :
    gateRank (combineGate a b) ≤ gateRank b := by
  rw [gateRank_combine]; exact Nat.min_le_right _ _

/-- Upgrading a gate can never worsen the combined rank:
monotonicity of the three-valued AND. -/
theorem combineGate_mono {a a' b : Gate}
    (h : gateRank a ≤ gateRank a') :
    gateRank (combineGate a b)
      ≤ gateRank (combineGate a' b) := by
  rw [gateRank_combine, gateRank_combine]
  omega

theorem gateList_nil : gateList [] = .pass := rfl

theorem gateList_cons (g : Gate) (gs : List Gate) :
    gateList (g :: gs) = combineGate g (gateList gs) := rfl

theorem gateList_eq_pass_iff {gs : List Gate} :
    gateList gs = .pass ↔ ∀ g ∈ gs, g = .pass := by
  induction gs with
  | nil => simp [gateList]
  | cons g gs ih =>
    rw [gateList_cons, combineGate_eq_pass_iff, ih]
    constructor
    · intro h x hx
      cases hx with
      | head => exact h.1
      | tail _ hx => exact h.2 x hx
    · intro h
      exact ⟨h g (by simp), fun x hx => h x (by simp [hx])⟩

theorem gateList_eq_fail_iff {gs : List Gate} :
    gateList gs = .fail ↔ Gate.fail ∈ gs := by
  induction gs with
  | nil => simp [gateList]
  | cons g gs ih =>
    rw [gateList_cons, combineGate_eq_fail_iff, ih]
    constructor
    · intro h
      cases h with
      | inl h => rw [h]; simp
      | inr h => simp [h]
    · intro h
      simp at h
      cases h with
      | inl h => exact Or.inl h.symm
      | inr h => exact Or.inr h

theorem gateList_eq_unknown_iff {gs : List Gate} :
    gateList gs = .unknown ↔
      Gate.unknown ∈ gs ∧ Gate.fail ∉ gs := by
  induction gs with
  | nil => simp [gateList]
  | cons g gs ih =>
    rw [gateList_cons, combineGate_eq_unknown_iff, ih]
    constructor
    · intro h
      obtain ⟨hunk, hnf, hnfgs⟩ := h
      have hfailgs : Gate.fail ∉ gs :=
        fun hm => hnfgs (gateList_eq_fail_iff.mpr hm)
      constructor
      · cases hunk with
        | inl h => rw [h]; simp
        | inr h => simp [h.1]
      · intro hmem
        simp at hmem
        cases hmem with
        | inl h => exact hnf h.symm
        | inr h => exact hfailgs h
    · intro h
      obtain ⟨hunk, hnf⟩ := h
      simp only [List.mem_cons] at hunk hnf
      push Not at hnf
      refine ⟨?_, fun hf => hnf.1 hf.symm,
        fun hf => hnf.2 (gateList_eq_fail_iff.mp hf)⟩
      cases hunk with
      | inl h => exact Or.inl h.symm
      | inr h => exact Or.inr ⟨h, hnf.2⟩

/-- MAIN. The protocol accepts iff every gate passes. One unknown
gate, however good the rest, blocks acceptance. -/
theorem decisionOf_accept_iff {gs : List Gate} :
    decisionOf gs = .accept ↔ ∀ g ∈ gs, g = .pass := by
  have key : ∀ g : Gate, verdictOfGate g = .accept
      ↔ g = .pass := by
    intro g; cases g <;> simp [verdictOfGate]
  unfold decisionOf
  rw [key]
  exact gateList_eq_pass_iff
theorem decisionOf_reject_iff {gs : List Gate} :
    decisionOf gs = .reject ↔ Gate.fail ∈ gs := by
  have key : ∀ g : Gate, verdictOfGate g = .reject
      ↔ g = .fail := by
    intro g; cases g <;> simp [verdictOfGate]
  unfold decisionOf
  rw [key]
  exact gateList_eq_fail_iff
theorem decisionOf_abstain_iff {gs : List Gate} :
    decisionOf gs = .abstain ↔
      Gate.unknown ∈ gs ∧ Gate.fail ∉ gs := by
  have key : ∀ g : Gate, verdictOfGate g = .abstain
      ↔ g = .unknown := by
    intro g; cases g <;> simp [verdictOfGate]
  unfold decisionOf
  rw [key]
  exact gateList_eq_unknown_iff
theorem decisionOf_nil : decisionOf [] = .accept := rfl

/-- An empty protocol accepts vacuously: a protocol with no gates
decides nothing. Gates must exist for acceptance to mean anything. -/
theorem decisionOf_all_pass {gs : List Gate}
    (h : ∀ g ∈ gs, g = .pass) : decisionOf gs = .accept :=
  decisionOf_accept_iff.mpr h

theorem decisionOf_unknown_blocks {gs : List Gate}
    (h : Gate.unknown ∈ gs) : decisionOf gs ≠ .accept := by
  intro hacc
  have := decisionOf_accept_iff.mp hacc Gate.unknown h
  simp at this

theorem decisionOf_fail_rejects {gs : List Gate}
    (h : Gate.fail ∈ gs) : decisionOf gs = .reject :=
  decisionOf_reject_iff.mpr h

theorem decisionOf_no_fail_no_reject {gs : List Gate}
    (h : Gate.fail ∉ gs) : decisionOf gs ≠ .reject := by
  intro hr; exact h (decisionOf_reject_iff.mp hr)

theorem abstain_ne_reject : Decision.abstain ≠ .reject := by decide

theorem abstain_ne_accept : Decision.abstain ≠ .accept := by decide

/-- A margin decision on a score: accept only below threshold
minus margin, reject only at or above threshold plus margin,
abstain in between. The margin is the protocol's pre-registered
indifference zone. -/
@[expose] def marginDecision (score threshold margin : Rat) :
    Decision :=
  if score ≤ threshold - margin then .accept
  else if threshold + margin ≤ score then .reject
  else .abstain

theorem marginDecision_accept_iff {s t m : Rat} :
    marginDecision s t m = .accept ↔ s ≤ t - m := by
  unfold marginDecision
  by_cases h : s ≤ t - m
  · rw [if_pos h]; simp [h]
  · rw [if_neg h]
    by_cases h2 : t + m ≤ s
    · rw [if_pos h2]; simp [h]
    · rw [if_neg h2]; simp [h]

theorem marginDecision_reject_iff {s t m : Rat} (hm : 0 < m) :
    marginDecision s t m = .reject ↔ t + m ≤ s := by
  unfold marginDecision
  by_cases h : s ≤ t - m
  · rw [if_pos h]
    constructor
    · intro hcon; simp at hcon
    · intro hle; linarith
  · rw [if_neg h]
    by_cases h2 : t + m ≤ s
    · rw [if_pos h2]; simp [h2]
    · rw [if_neg h2]; simp [h2]

theorem marginDecision_abstain_iff {s t m : Rat} (hm : 0 ≤ m) :
    marginDecision s t m = .abstain ↔ t - m < s ∧ s < t + m := by
  unfold marginDecision
  by_cases h : s ≤ t - m
  · rw [if_pos h]
    constructor
    · intro hcon; simp at hcon
    · intro hlt; linarith [hlt.1]
  · rw [if_neg h]
    by_cases h2 : t + m ≤ s
    · rw [if_pos h2]
      constructor
      · intro hcon; simp at hcon
      · intro hlt; linarith [hlt.2]
    · rw [if_neg h2]
      constructor
      · intro _; constructor <;> linarith
      · intro _; rfl

/-- MAIN. The abstention zone of a margin decision has width
exactly twice the margin, and its endpoints are decided, not
abstained: the zone is the open interval around the threshold. -/
theorem marginDecision_zone_width {t m : Rat} (hm : 0 < m) :
    marginDecision (t - m) t m = .accept
      ∧ marginDecision (t + m) t m = .reject
      ∧ marginDecision t t m = .abstain
      ∧ (t + m) - (t - m) = 2 * m := by
  refine ⟨?_, ?_, ?_, by ring⟩
  · rw [marginDecision_accept_iff]
  · rw [marginDecision_reject_iff hm]
  · rw [marginDecision_abstain_iff (le_of_lt hm)]
    constructor <;> linarith

theorem marginDecision_zero_margin {s t : Rat} :
    marginDecision s t 0 ≠ .abstain := by
  intro h
  have h' := (marginDecision_abstain_iff (le_refl 0)).mp h
  linarith [h'.1, h'.2]

/-- Widening the margin can only move accept toward abstain,
never toward reject: a bigger indifference zone is conservative
in both directions. -/
theorem marginDecision_widen_accept {s t m m' : Rat}
    (hmm : m ≤ m') (h : marginDecision s t m' = .accept) :
    marginDecision s t m = .accept := by
  rw [marginDecision_accept_iff] at h ⊢; linarith

theorem marginDecision_widen_reject {s t m m' : Rat}
    (hm : 0 ≤ m) (hmm : m ≤ m')
    (h : marginDecision s t m' = .reject) :
    marginDecision s t m = .reject := by
  unfold marginDecision at h ⊢
  by_cases h1 : s ≤ t - m'
  · rw [if_pos h1] at h; simp at h
  · rw [if_neg h1] at h
    by_cases h2 : t + m' ≤ s
    · have hs1 : ¬ s ≤ t - m := by linarith
      have hs2 : t + m ≤ s := by linarith
      rw [if_neg hs1, if_pos hs2]
    · rw [if_neg h2] at h; simp at h

theorem marginDecision_mono_score {s s' t m : Rat} (_hm : 0 ≤ m)
    (h : s ≤ s') :
    decisionRank (marginDecision s' t m)
      ≤ decisionRank (marginDecision s t m) := by
  by_cases h1 : s' ≤ t - m
  · have hs : s ≤ t - m := le_trans h h1
    simp [marginDecision, h1, hs, decisionRank]
  · by_cases h2 : t + m ≤ s'
    · by_cases h3 : s ≤ t - m
      · simp [marginDecision, h1, h2, h3, decisionRank]
      · by_cases h4 : t + m ≤ s <;>
          simp [marginDecision, h1, h2, h3, h4, decisionRank]
    · have hs : ¬ t + m ≤ s := fun hle => h2 (le_trans hle h)
      by_cases h3 : s ≤ t - m <;>
        simp [marginDecision, h1, h2, h3, hs, decisionRank]

/-- Stability: if the score is known only up to uncertainty `u`
and it sits at least `u` inside the accept zone, every score in
the uncertainty band still accepts. Margin must cover drift. -/
theorem marginDecision_stable_accept {s s' t m u : Rat}
    (hu : absRat (s' - s) ≤ u) (h : s ≤ t - m - u) :
    marginDecision s' t m = .accept := by
  rw [marginDecision_accept_iff]
  have h' := (absRat_sub_le hu).1
  linarith

theorem marginDecision_stable_reject {s s' t m u : Rat}
    (hm : 0 < m) (hu : absRat (s' - s) ≤ u)
    (h : t + m + u ≤ s) :
    marginDecision s' t m = .reject := by
  rw [marginDecision_reject_iff hm]
  have h' := (absRat_sub_le hu).2
  linarith

/-- Pre-registration is a time order: an item counts as
pre-registered only if it was pinned strictly before the data it
governs were unblinded. Times are abstract natural stamps. -/
@[expose] def pinnedBefore (pinTime unblindTime : Nat) : Prop :=
  pinTime < unblindTime

theorem pinnedBefore_irrefl (t : Nat) : ¬ pinnedBefore t t :=
  Nat.lt_irrefl t

theorem pinnedBefore_trans {a b c : Nat}
    (hab : pinnedBefore a b) (hbc : pinnedBefore b c) :
    pinnedBefore a c := Nat.lt_trans hab hbc

/-- Retroactive pinning is impossible by definition of the order:
a pin stamped at or after unblinding is not pre-registered, no
matter what value it carries. -/
theorem not_pinnedBefore_of_le {pinTime unblindTime : Nat}
    (h : unblindTime ≤ pinTime) :
    ¬ pinnedBefore pinTime unblindTime := by
  unfold pinnedBefore; omega

theorem pinnedBefore_deadline {pinTime deadline unblindTime : Nat}
    (h1 : pinTime ≤ deadline) (h2 : deadline < unblindTime) :
    pinnedBefore pinTime unblindTime := by
  unfold pinnedBefore; omega

end

end LeanPool.DesiProtocol
