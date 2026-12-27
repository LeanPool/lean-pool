/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedEnvelopeGap.Gap
public import LeanPool.PreparedStability.Chain
public import LeanPool.PreparedStability.PhaseSeparation

/-!
# Prepared lower-bound gap: finite chains stay strictly above

Candidate only. Claims only what is proved below.
Lean core only, no Mathlib.

Every finite rational profile at mean density `361` has
chain energy strictly above the stated strict lower-bound
line value, and above that line raised by
`61202 / (4 * 19^8)` per site, at every nonnegative
coupling: the site deficits exceed the raise everywhere
and the coupling is nonnegative. The line is not the
envelope and no optimal bound is claimed. The coupled
pair comparison is proved at arbitrary displacement using
the existing `coupledDelta` and `kappaCrit` comparison
from merged `PreparedStability`; the fixed pair `87`,
`635` is its displacement-`274` specialization. The
integer displacements `±274` minimize the tilted
uncoupled profile; no optimum at nonzero coupling is
claimed. Uniformity sits above the stated line by an
exact pinned amount.

C19 input is Greg D. Partin's published action, credited
distinctly; he is not a coauthor and no C19Core theorem is
imported. Preparation existence, full C19 stability, and
any measured bounce remain open.
-/

namespace LeanPool.PreparedEnvelopeGap

public section

open LeanPool.PreparedStability

/-- Sum of site deficits to the stated strict lower-bound
line over a profile. -/
@[expose] def deficitSum (S0 : Rat) : List Rat → Rat
  | [] => 0
  | x :: xs =>
      (compF S0 x - lowerBoundLine S0 x) + deficitSum S0 xs

theorem deficitSum_nil (S0 : Rat) :
    deficitSum S0 [] = 0 := rfl

theorem deficitSum_cons (S0 x : Rat) (xs : List Rat) :
    deficitSum S0 (x :: xs)
      = (compF S0 x - lowerBoundLine S0 x)
        + deficitSum S0 xs := rfl

theorem deficitSum_nonneg (S0 : Rat) :
    ∀ xs : List Rat, 0 ≤ deficitSum S0 xs := by
  intro xs
  induction xs with
  | nil => simp [deficitSum]
  | cons x xs ih =>
      rw [deficitSum_cons]
      have h := (lower_bound_line_strict S0 x).1
      grind

theorem deficitSum_pos (S0 : Rat) :
    ∀ xs : List Rat, xs ≠ [] → 0 < deficitSum S0 xs := by
  intro xs
  induction xs with
  | nil => intro h; exact absurd rfl h
  | cons x xs ih =>
      intro _
      rw [deficitSum_cons]
      have h := (lower_bound_line_strict S0 x).1
      have hnn := deficitSum_nonneg S0 xs
      grind

theorem deficitSum_gt_length_raise (S0 : Rat) :
    ∀ xs : List Rat, xs ≠ [] →
      (xs.length : Rat) * (61202 / (4 * 19 ^ 8))
        < deficitSum S0 xs := by
  intro xs
  induction xs with
  | nil => intro h; exact absurd rfl h
  | cons x xs ih =>
      intro _
      rw [deficitSum_cons]
      have hx := (lower_bound_line_strict S0 x).2.1
      have hdefx := (lower_bound_line_deficit S0 x).1
      have hlen : ((x :: xs).length : Rat)
          = (xs.length : Rat) + 1 := by simp
      rw [hlen]
      by_cases hxs : xs = []
      · subst hxs
        simp [deficitSum]
        grind
      · have hrest := ih hxs
        grind

theorem lowerBoundLine_eq (S0 y : Rat) :
    lowerBoundLine S0 y
      = lowerBoundLine S0 361 - 361 / 2 * (y - 361) := by
  simp only [lowerBoundLine]
  grind

theorem stabLocal_eq_line_add_deficit (S0 : Rat) :
    ∀ xs : List Rat,
      stabLocal S0 xs
        = (xs.length : Rat) * lowerBoundLine S0 361
          - 361 / 2 * stabDevSum 361 xs
          + deficitSum S0 xs := by
  intro xs
  induction xs with
  | nil =>
      simp only [stabLocal, stabDevSum, deficitSum,
        List.length_nil, Rat.natCast_ofNat]
      grind
  | cons x xs ih =>
      rw [stabLocal_cons, deficitSum_cons, ih]
      have hdev : stabDevSum 361 (x :: xs)
          = (x - 361) + stabDevSum 361 xs := rfl
      rw [hdev]
      have hline := lowerBoundLine_eq S0 x
      have hlen : ((x :: xs).length : Rat)
          = (xs.length : Rat) + 1 := by
        simp
      rw [hlen]
      grind

/-! ## Main results -/

/-- Chain energy exact decomposition: at mean density
`361` the finite-chain energy is the stated strict lower-bound line value
times length, plus the exact site deficit sum, plus the
coupling. No term is dropped or estimated. -/
theorem chain_energy_decomposition (S0 kappa : Rat)
    (xs : List Rat) (hmean : stabDevSum 361 xs = 0) :
    stabChainEnergy S0 kappa xs
      = (xs.length : Rat) * lowerBoundLine S0 361
        + deficitSum S0 xs
        + stabCoupling kappa xs
    ∧ stabLocal S0 xs
      = (xs.length : Rat) * lowerBoundLine S0 361
        + deficitSum S0 xs := by
  have hlocal := stabLocal_eq_line_add_deficit S0 xs
  rw [hmean] at hlocal
  constructor
  · unfold stabChainEnergy
    grind
  · grind

/-- Finite chains stay strictly above the stated strict
lower-bound line, and above that line raised by
`61202 / (4 * 19^8)` per site: every nonempty rational
profile at mean `361`, at every nonnegative coupling, has
chain energy strictly above both values. The line is not
the envelope and no optimal bound is claimed. -/
theorem chain_strict_above_lower_bound (S0 kappa : Rat)
    (xs : List Rat) (hne : xs ≠ [])
    (hmean : stabDevSum 361 xs = 0)
    (hkappa : 0 ≤ kappa) :
    (xs.length : Rat) * lowerBoundLine S0 361
      < stabChainEnergy S0 kappa xs
    ∧ (xs.length : Rat)
        * (lowerBoundLine S0 361 + 61202 / (4 * 19 ^ 8))
      < stabChainEnergy S0 kappa xs
    ∧ 0 < deficitSum S0 xs
    ∧ 0 ≤ stabCoupling kappa xs := by
  have hdecomp :=
    (chain_energy_decomposition S0 kappa xs hmean).1
  have hdef := deficitSum_pos S0 xs hne
  have hraise := deficitSum_gt_length_raise S0 xs hne
  have hcoup : 0 ≤ stabCoupling kappa xs :=
    stabCoupling_nonneg hkappa xs
  refine ⟨by grind, by grind, hdef, hcoup⟩

/-- Coupled pair at arbitrary displacement: the split pair
`361 + d`, `361 - d` differs from the uniform pair by
exactly the existing `coupledDelta` comparison from merged
`PreparedStability`, equivalently
`2 * tiltProfile (d^2) + 2 * kappa * d^2`. For `d ≠ 0` it
beats uniformity exactly below `kappaCrit 361 d`, ties
exactly there, with
`kappaCrit 361 d = 1 / 4 - (d^2)^2 / (4 * 19^8)`. The
fixed pair `87`, `635` is the displacement-`274`
specialization, beating uniformity exactly below coupling
`11347157265 / 67934252164`. The displacements `±274`
minimize the tilted uncoupled profile; this comparison
does not identify an optimum at nonzero coupling. -/
theorem coupled_pair_displacement_threshold
    (S0 kappa d : Rat) :
    stabChainEnergy S0 kappa [361 + d, 361 - d]
        - stabChainEnergy S0 kappa [361, 361]
      = coupledDelta kappa S0 361 d
    ∧ stabChainEnergy S0 kappa [361 + d, 361 - d]
        - stabChainEnergy S0 kappa [361, 361]
      = 2 * tiltProfile (d ^ 2) + 2 * kappa * (d * d)
    ∧ (d ≠ 0 →
        (stabChainEnergy S0 kappa [361 + d, 361 - d]
            < stabChainEnergy S0 kappa [361, 361]
          ↔ kappa < kappaCrit 361 d))
    ∧ (d ≠ 0 →
        (stabChainEnergy S0 kappa [361 + d, 361 - d]
            = stabChainEnergy S0 kappa [361, 361]
          ↔ kappa = kappaCrit 361 d))
    ∧ kappaCrit 361 d
        = 1 / 4 - (d * d) ^ 2 / (4 * 19 ^ 8)
    ∧ stabChainEnergy S0 kappa [87, 635]
        - stabChainEnergy S0 kappa [361, 361]
      = 2 * tiltProfile (274 ^ 2) + 150152 * kappa
    ∧ (stabChainEnergy S0 kappa [87, 635]
        < stabChainEnergy S0 kappa [361, 361]
        ↔ kappa < 11347157265 / 67934252164)
    ∧ (stabChainEnergy S0 kappa [87, 635]
        = stabChainEnergy S0 kappa [361, 361]
        ↔ kappa = 11347157265 / 67934252164) := by
  have hpair := stabChainEnergy_pair S0 kappa (361 + d) (361 - d)
  have hunif := stabChainEnergy_pair S0 kappa 361 361
  have hsplit := splitDelta_361 S0 d
  have hdiff : stabChainEnergy S0 kappa [361 + d, 361 - d]
        - stabChainEnergy S0 kappa [361, 361]
      = coupledDelta kappa S0 361 d := by
    unfold coupledDelta splitDelta
    grind
  have htilt : stabChainEnergy S0 kappa [361 + d, 361 - d]
        - stabChainEnergy S0 kappa [361, 361]
      = 2 * tiltProfile (d ^ 2) + 2 * kappa * (d * d) := by
    rw [hdiff]
    unfold coupledDelta
    rw [hsplit]
    simp [tiltProfile]
    grind
  have hcrit : kappaCrit 361 d
      = 1 / 4 - (d * d) ^ 2 / (4 * 19 ^ 8) :=
    kappaCrit_361 d
  have h87pair := stabChainEnergy_pair S0 kappa 87 635
  have hprof := integer_pair_profile S0
  have h87diff : stabChainEnergy S0 kappa [87, 635]
        - stabChainEnergy S0 kappa [361, 361]
      = 2 * tiltProfile (274 ^ 2) + 150152 * kappa := by
    grind
  have htilt274 : tiltProfile (274 ^ 2)
      = -212974794706785 / 16983563041 := by
    simp [tiltProfile]
    grind
  refine ⟨hdiff, htilt, ?_, ?_, hcrit, h87diff, ?_, ?_⟩
  · intro hd
    constructor
    · intro h
      have hneg : coupledDelta kappa S0 361 d < 0 := by
        grind
      exact (coupledDelta_neg_iff hd).mp hneg
    · intro h
      have hneg : coupledDelta kappa S0 361 d < 0 :=
        (coupledDelta_neg_iff hd).mpr h
      grind
  · intro hd
    constructor
    · intro h
      have hz : coupledDelta kappa S0 361 d = 0 := by
        grind
      exact (coupledDelta_eq_zero_iff hd).mp hz
    · intro h
      have hz : coupledDelta kappa S0 361 d = 0 :=
        (coupledDelta_eq_zero_iff hd).mpr h
      grind
  · constructor <;> intro h <;> grind
  · constructor <;> intro h <;> grind

/-- Uniform pair gap: the uniform pair sits above the
stated strict lower-bound line by exactly twice the
zero-displacement deficit, a pinned large amount, while
the integer pair deficit sum is below `1 / 3`. The line
is not optimal; these are exact deficits to that line. -/
theorem uniform_pair_gap (S0 : Rat) :
    stabChainEnergy S0 0 [361, 361]
        - 2 * lowerBoundLine S0 361
      = 2 * (425954957222521 / 33967126082)
    ∧ deficitSum S0 [87, 635] < 1 / 3
    ∧ 0 < deficitSum S0 [87, 635]
    ∧ deficitSum S0 [87, 635]
        < stabChainEnergy S0 0 [361, 361]
          - 2 * lowerBoundLine S0 361 := by
  have hunif := stabChainEnergy_pair S0 0 361 361
  have hdef361 := (lower_bound_line_deficit S0 361).1
  simp [deficitProfile] at hdef361
  have hpair := integer_pair_deficit S0
  have hsum : deficitSum S0 [87, 635]
      = (compF S0 87 - lowerBoundLine S0 87)
        + (compF S0 635 - lowerBoundLine S0 635) := by
    simp [deficitSum]
    grind
  refine ⟨by grind, by grind, by grind, by grind⟩
