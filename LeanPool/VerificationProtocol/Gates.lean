/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.VerificationProtocol.MultipleTesting

/-!
# Gate ledger composition and the declared verification audit

Candidate model only. Claims only what Lean proves.

The verification paper's rule is a status discipline: PASS
means checked, OPEN means not proven yet, FIT means numbers
were chosen to hit a target, FAIL means tested and did not
hold. This module formalizes that discipline as a ledger
algebra with sound composition: a ledger passes as a whole
exactly when every entry passes, one open, fit, or failed
entry blocks the whole, and counts of the four statuses
exhaust the ledger. It then audits the declared ledger of
Joseph Bolle, "Verification of the Superfluid Bubble
Universe Framework", https://doi.org/10.5281/zenodo.24611128
(CC BY background record, distinct from this Apache-2.0
Lean source): six passed checks, seven open gates, five
failure-ledger entries, and the exact rational arithmetic
of the declared numbers. The audit conclusion is the
paper's own: passed checks are real and the proof is not
closed, because the ledger contains open gates.

The C19 lattice count in one declared check is Greg D.
Partin's construction (one center, six face neighbors,
twelve edge neighbors); Partin is credited distinctly and
is not a coauthor of this project. No open gate is closed
here, and no declared number is derived from the framework.
-/

namespace LeanPool.VerificationProtocol

public section

/-! ## Gate statuses and ledger composition -/

/-- The four statuses of the verification discipline. They
are distinct by construction: a fit is not a pass, and an
open gate is not a pass, however encouraging either looks. -/
inductive GateStatus where
  | pass
  | openGate
  | fit
  | fail
deriving DecidableEq, Repr

/-- A ledger passes as a whole when every entry passes. -/
@[expose] def allPass : List GateStatus → Prop
  | [] => True
  | s :: ss => s = GateStatus.pass ∧ allPass ss

/-- Count of entries with a given status. -/
@[expose] def countStatus (s : GateStatus) :
    List GateStatus → Nat
  | [] => 0
  | x :: xs => (if x = s then 1 else 0) + countStatus s xs

theorem fit_ne_pass : GateStatus.fit ≠ GateStatus.pass := by
  intro h; cases h

theorem openGate_ne_pass :
    GateStatus.openGate ≠ GateStatus.pass := by
  intro h; cases h

theorem fail_ne_pass : GateStatus.fail ≠ GateStatus.pass := by
  intro h; cases h

theorem allPass_nil : allPass [] := trivial

theorem allPass_cons {s : GateStatus} {ss : List GateStatus} :
    allPass (s :: ss)
      ↔ s = GateStatus.pass ∧ allPass ss :=
  Iff.rfl

theorem allPass_append (l₁ l₂ : List GateStatus) :
    allPass (l₁ ++ l₂) ↔ allPass l₁ ∧ allPass l₂ := by
  induction l₁ with
  | nil => simp [allPass]
  | cons s ss ih =>
    simp only [List.cons_append, allPass, ih]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩

theorem allPass_mem {l : List GateStatus}
    (h : allPass l) : ∀ s ∈ l, s = GateStatus.pass := by
  induction l with
  | nil => intro s hs; simp at hs
  | cons x xs ih =>
    intro s hs
    simp only [allPass] at h
    simp only [List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact h.1
    · exact ih h.2 s hs

/-- One non-pass entry blocks the whole ledger. This is the
soundness direction of gate composition: there is no
averaging, weighting, or majority rule in the discipline
under which six passes outvote one open gate. -/
theorem mem_ne_pass_blocks {l : List GateStatus}
    {s : GateStatus} (hs : s ∈ l)
    (hne : s ≠ GateStatus.pass) : ¬ allPass l :=
  fun h => hne (allPass_mem h s hs)

theorem countStatus_le_length (s : GateStatus)
    (l : List GateStatus) :
    countStatus s l ≤ l.length := by
  induction l with
  | nil => simp [countStatus]
  | cons x xs ih =>
    simp only [countStatus, List.length_cons]
    split <;> omega

/-- The four status counts exhaust any ledger: every gate
is counted exactly once, so no gate can be quietly dropped
from the accounting. -/
theorem status_counts_exhaust (l : List GateStatus) :
    countStatus GateStatus.pass l
      + countStatus GateStatus.openGate l
      + countStatus GateStatus.fit l
      + countStatus GateStatus.fail l
      = l.length := by
  induction l with
  | nil => simp [countStatus]
  | cons x xs ih =>
    cases x <;> simp [countStatus] <;> omega

theorem countStatus_append (s : GateStatus)
    (l₁ l₂ : List GateStatus) :
    countStatus s (l₁ ++ l₂)
      = countStatus s l₁ + countStatus s l₂ := by
  induction l₁ with
  | nil => simp [countStatus]
  | cons x xs ih =>
    simp only [List.cons_append, countStatus, ih]
    split <;> omega

/-- Gate composition soundness, collected: a concatenated
ledger passes exactly when both parts pass, any single
non-pass entry blocks the whole, and the four status counts
exhaust every ledger. Composition neither creates nor
destroys a pass, and no entry escapes the accounting. -/
theorem gate_composition_soundness
    (l₁ l₂ : List GateStatus) :
    (allPass (l₁ ++ l₂) ↔ allPass l₁ ∧ allPass l₂)
      ∧ (∀ (l : List GateStatus) (s : GateStatus),
          s ∈ l → s ≠ GateStatus.pass → ¬ allPass l)
      ∧ countStatus GateStatus.pass (l₁ ++ l₂)
          + countStatus GateStatus.openGate (l₁ ++ l₂)
          + countStatus GateStatus.fit (l₁ ++ l₂)
          + countStatus GateStatus.fail (l₁ ++ l₂)
          = (l₁ ++ l₂).length :=
  ⟨allPass_append l₁ l₂,
    fun _l _s hs hne => mem_ne_pass_blocks hs hne,
    status_counts_exhaust (l₁ ++ l₂)⟩

/-! ## Locked versus post-hoc thresholds, holdout -/

/-- A threshold chosen after seeing the observation, set to
the observed z-score, always passes. Post-hoc threshold
choice is therefore not a test; the threshold must be
locked before the comparison, as the protocol requires. -/
theorem posthoc_threshold_always_passes
    {pred obs sigma : Rat} (hs : 0 < sigma) :
    Passes pred obs sigma (zScore pred obs sigma) :=
  (critical_threshold pred obs sigma hs).1

/-- A locked threshold can fail, at an explicitly exhibited
observation one declared uncertainty beyond the pass
interval. The contrast with the post-hoc statement is the
whole content of pre-registration. -/
theorem locked_threshold_can_fail
    {pred sigma k : Rat} (hs : 0 < sigma) :
    Fails pred (pred + k * sigma + sigma) sigma k := by
  unfold Fails discrepancy
  have e : pred + k * sigma + sigma - pred
      = (k + 1) * sigma := by grind
  rw [e]
  by_cases hk : 0 ≤ k + 1
  · rw [absRat_of_nonneg
      (Rat.mul_nonneg hk (Rat.le_of_lt hs))]
    have h1 : (k + 1) * sigma = k * sigma + sigma := by grind
    grind
  · have h1 : absRat ((k + 1) * sigma)
        = -(k + 1) * sigma := by
      rw [absRat_mul, absRat_of_neg hk,
        absRat_of_nonneg (Rat.le_of_lt hs)]
    rw [h1]
    have h2 : k * sigma < -(k + 1) * sigma := by
      have h3 : -(k + 1) * sigma - k * sigma
          = -(2 * k + 1) * sigma := by grind
      have h4 : (0 : Rat) < -(2 * k + 1) := by grind
      have h5 := Rat.mul_pos h4 hs
      grind
    exact h2

theorem countAbove_append (t : Rat) (l₁ l₂ : List Rat) :
    countAbove t (l₁ ++ l₂)
      = countAbove t l₁ + countAbove t l₂ := by
  induction l₁ with
  | nil => simp [countAbove]
  | cons x xs ih =>
    simp only [List.cons_append, countAbove, ih]
    split <;> omega

/-- Holdout fence: a threshold rule can have zero counts
above threshold on a training list and every entry above
threshold on a holdout list. Performance on the list used
to choose the rule therefore bounds nothing about a fresh
list; the fresh list is the test. -/
theorem holdout_fence :
    ∃ t : Rat, ∃ train test : List Rat,
      countAbove t train = 0
        ∧ countAbove t test = test.length
        ∧ 0 < test.length := by
  refine ⟨0, [-1, -2, -3], [1, 2, 3], ?_, ?_, by simp⟩ <;>
    simp [countAbove] <;> grind

/-! ## The declared ledger of the verification paper -/

/-- Passed checks declared in the verification paper,
section 4: DESI fit reproduced, density scale, lattice
dispersion, density sectors in Python, density sectors in
Lean, field-equations consistency. Names only; the checks
themselves are the paper's, cited not re-derived. -/
@[expose] def passedGateNames : List String :=
  ["DESI fit reproduced", "superfluid density scale",
   "lattice dispersion reproduced",
   "density sectors in Python", "density sectors in Lean",
   "field equations consistency"]

/-- Open gates declared in the verification paper,
section 5. -/
@[expose] def openGateNames : List String :=
  ["rho_crit derivation", "scale bridge",
   "sigma and healing length", "DESI periods", "muon test",
   "momentum conservation", "meniscus degradation"]

/-- Failure ledger declared in the verification paper,
section 6, with statuses: four failures and one fit. -/
@[expose] def failureLedger : List (String × GateStatus) :=
  [("SDSS peculiar-velocity proxy", GateStatus.fail),
   ("global CF4 scan", GateStatus.fail),
   ("static action-picked mode", GateStatus.fail),
   ("prism and bubble scans", GateStatus.fit),
   ("pushback healing scan", GateStatus.fail)]

/-- The full declared ledger: passed checks, open gates,
and the failure ledger, in the paper's order. -/
@[expose] def declaredLedger : List (String × GateStatus) :=
  passedGateNames.map (fun n => (n, GateStatus.pass))
    ++ openGateNames.map (fun n => (n, GateStatus.openGate))
    ++ failureLedger

/-- Statuses of the declared ledger. -/
@[expose] def declaredStatuses : List GateStatus :=
  declaredLedger.map Prod.snd

theorem declared_counts :
    passedGateNames.length = 6
      ∧ openGateNames.length = 7
      ∧ failureLedger.length = 5
      ∧ declaredLedger.length = 18 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [declaredLedger, passedGateNames, openGateNames,
    failureLedger]

theorem declared_status_counts :
    countStatus GateStatus.pass declaredStatuses = 6
      ∧ countStatus GateStatus.openGate declaredStatuses = 7
      ∧ countStatus GateStatus.fit declaredStatuses = 1
      ∧ countStatus GateStatus.fail declaredStatuses = 4 := by
  decide

/-- Gate composition applied to the declared ledger: the
passed sub-ledger passes as a whole, the full ledger does
not, and the obstruction is exactly the open, fit, and
failed entries. Six passes do not close seven open gates.
This is the paper's conclusion, as a theorem about its
declared statuses. -/
theorem gate_composition_declared_ledger :
    allPass (passedGateNames.map
        (fun _ => GateStatus.pass))
      ∧ ¬ allPass declaredStatuses
      ∧ countStatus GateStatus.pass declaredStatuses = 6
      ∧ countStatus GateStatus.openGate declaredStatuses = 7
      ∧ declaredStatuses.length = 18 := by
  refine ⟨?_, ?_, declared_status_counts.1,
    declared_status_counts.2.1, ?_⟩
  · simp [passedGateNames, allPass]
  · apply mem_ne_pass_blocks (s := GateStatus.openGate)
    · decide
    · exact openGate_ne_pass
  · decide

/-! ## Declared-number audit -/

/-- Declared DESI chi-squared values from the verification
paper, section 4.1, as exact hundredths: superfluid model
3.78, comparison model 5.08, LCDM 11.38. The ordering and
gaps are exact arithmetic over the declared rounded values;
the fit itself, its periods, and its phases are not
re-derived here and remain as the paper states them. -/
theorem declared_chi2_ordering :
    (378 : Rat) / 100 < 508 / 100
      ∧ (508 : Rat) / 100 < 1138 / 100
      ∧ (508 : Rat) / 100 - 378 / 100 = 130 / 100
      ∧ (1138 : Rat) / 100 - 378 / 100 = 760 / 100 := by
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- Declared density scale check, section 4.2, in units of
`10^-28 kg/m^3`: framework value 95, Friedmann check 92.
Relative discrepancy is exactly `3 / 95`, under 4 percent.
A scale check at this precision cannot distinguish values
within that band, which is the paper's stated limit. -/
theorem declared_density_scale :
    discrepancy 95 92 = 3
      ∧ discrepancy 95 92 / 95 = 3 / 95
      ∧ (3 : Rat) / 95 < 1 / 25
      ∧ (3 : Rat) / 95 < 1 / 20 := by
  refine ⟨?_, ?_, by grind, by grind⟩
  · unfold discrepancy; simp [absRat]; grind
  · unfold discrepancy; simp [absRat]; grind

/-- Declared lattice dispersion check, section 4.3:
lattice energy 0.520685, continuum 0.520693, in millionths.
The exact relative discrepancy is `8 / 520693`, which is
above the paper's rounded "0.0015 percent" figure and below
0.0016 percent. The rounded percent in the paper is
therefore a rounding, and the exact fraction is the
statement that should be quoted. The lattice foundation is
Greg D. Partin's construction, credited distinctly. -/
theorem declared_dispersion_exact :
    discrepancy 520693 520685 = 8
      ∧ discrepancy 520693 520685 / 520693 = 8 / 520693
      ∧ (15 : Rat) / 1000000 < 8 / 520693
      ∧ (8 : Rat) / 520693 < 16 / 1000000 := by
  refine ⟨?_, ?_, by grind, by grind⟩
  · unfold discrepancy; simp [absRat]; grind
  · unfold discrepancy; simp [absRat]; grind

/-- C19 shell count, section 3: one center, six face
neighbors, twelve edge neighbors, total nineteen, with
exact shell fractions. Greg D. Partin's lattice; the count
is cited, and no sector or density result is derived from
it here. -/
theorem declared_c19_count :
    1 + 6 + 12 = 19
      ∧ (6 : Rat) / 19 + 12 / 19 + 1 / 19 = 1
      ∧ (10 : Rat) / 19 * 19 = 10 := by
  refine ⟨rfl, by grind, by grind⟩

/-- Declared open-gate arithmetic, sections 5.1 and 6:
`S_c = 190` is the target, the static action-picked mode
lands in `[46, 48]`, so the gap is at least 142; the
critical ratio `x_c = 10 / 19` and the declared densities
`rho_s = 95`, `rho_crit = 50` in units of `10^-28 kg/m^3`
stand in ratio `19 / 10`. These are the declared inputs
whose derivation is the open gate, stated exactly. -/
theorem declared_open_gate_arithmetic
    {s : Rat} (_h1 : 46 ≤ s) (h2 : s ≤ 48) :
    142 ≤ 190 - s
      ∧ (95 : Rat) / 50 = 19 / 10
      ∧ (50 : Rat) / 95 = 10 / 19 := by
  refine ⟨by grind, by grind, by grind⟩

/-- Declared failure-ledger arithmetic, section 6: the
SDSS proxy median 23.55 against shuffle null 23.43 differs
by exactly 0.12, a relative difference under 1 percent,
which is why the proxy fails as evidence: the null produces
the same scale. -/
theorem declared_sdss_null_gap :
    discrepancy (2355 / 100) (2343 / 100) = 12 / 100
      ∧ (12 : Rat) / 2355 < 1 / 100 := by
  constructor
  · unfold discrepancy; simp [absRat]; grind
  · grind

/-- Scale-bridge anchor arithmetic, sections 4.5 and 5.2:
a conversion factor taking lattice mass 19 to the electron
anchor `511 / 1000` MeV exists and is unique, namely
`511 / 19000`. Existence by fitting the anchor is exactly
what the open gate forbids counting as derivation: the
factor must come from lattice observables, not from the
anchor it is meant to predict. -/
theorem scale_bridge_anchor_fitting :
    (∃ c : Rat, c * 19 = 511 / 1000)
      ∧ (∀ c : Rat, c * 19 = 511 / 1000 → c = 511 / 19000)
      ∧ (511 : Rat) / 19000 * 19 = 511 / 1000 := by
  refine ⟨⟨511 / 19000, by grind⟩, fun c hc => by grind,
    by grind⟩

/-- Capstone audit of the declared ledger: six passed
checks with exact declared-number arithmetic, seven open
gates blocking whole-ledger pass, one fit and four failures
counted, and the exact dispersion fraction correcting the
rounded percent. Passed checks are separated from open
gates, and the proof is not closed. Candidate framework
only; no open gate is closed by this audit. -/
theorem declared_ledger_audit :
    countStatus GateStatus.pass declaredStatuses = 6
      ∧ countStatus GateStatus.openGate declaredStatuses = 7
      ∧ countStatus GateStatus.fit declaredStatuses = 1
      ∧ countStatus GateStatus.fail declaredStatuses = 4
      ∧ ¬ allPass declaredStatuses
      ∧ (378 : Rat) / 100 < 508 / 100
      ∧ discrepancy 95 92 / 95 = 3 / 95
      ∧ discrepancy 520693 520685 / 520693 = 8 / 520693
      ∧ 1 + 6 + 12 = 19 := by
  refine ⟨declared_status_counts.1,
    declared_status_counts.2.1,
    declared_status_counts.2.2.1,
    declared_status_counts.2.2.2,
    gate_composition_declared_ledger.2.1,
    declared_chi2_ordering.1, declared_density_scale.2.1,
    declared_dispersion_exact.2.1, declared_c19_count.1⟩

end

end LeanPool.VerificationProtocol
