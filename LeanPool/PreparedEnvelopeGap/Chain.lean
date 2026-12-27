/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedEnvelopeGap.Gap
public import LeanPool.PreparedStability.Chain

/-!
# Prepared envelope gap: finite chains stay strictly above

Candidate only. Claims only what is proved below.
Lean core only, no Mathlib.

Every finite rational profile at mean density `361` has
chain energy strictly above the envelope line value, at
every nonnegative coupling: the site deficits are
positive everywhere and the coupling is nonnegative.
The envelope is an infimum over rational profiles, never
a minimum. The explicit integer pair `87`, `635` beats
the uniform pair exactly below coupling
`11347157265 / 67934252164`, ties there, and loses above,
while its deficit to the envelope line stays below
`1 / 3` in total. Uniformity sits far above the line by
an exact pinned amount.

C19 input is Greg D. Partin's published action, credited
distinctly; he is not a coauthor and no C19Core theorem is
imported. Preparation existence, full C19 stability, and
any measured bounce remain open.
-/

namespace LeanPool.PreparedEnvelopeGap

public section

open LeanPool.PreparedStability

/-- Sum of site envelope deficits over a profile. -/
@[expose] def deficitSum (S0 : Rat) : List Rat → Rat
  | [] => 0
  | x :: xs =>
      (compF S0 x - envelopeLine S0 x) + deficitSum S0 xs

theorem deficitSum_nil (S0 : Rat) :
    deficitSum S0 [] = 0 := rfl

theorem deficitSum_cons (S0 x : Rat) (xs : List Rat) :
    deficitSum S0 (x :: xs)
      = (compF S0 x - envelopeLine S0 x)
        + deficitSum S0 xs := rfl

theorem deficitSum_nonneg (S0 : Rat) :
    ∀ xs : List Rat, 0 ≤ deficitSum S0 xs := by
  intro xs
  induction xs with
  | nil => simp [deficitSum]
  | cons x xs ih =>
      rw [deficitSum_cons]
      have h := (envelope_line_strict S0 x).1
      grind

theorem deficitSum_pos (S0 : Rat) :
    ∀ xs : List Rat, xs ≠ [] → 0 < deficitSum S0 xs := by
  intro xs
  induction xs with
  | nil => intro h; exact absurd rfl h
  | cons x xs ih =>
      intro _
      rw [deficitSum_cons]
      have h := (envelope_line_strict S0 x).1
      have hnn := deficitSum_nonneg S0 xs
      grind

theorem envelopeLine_eq (S0 y : Rat) :
    envelopeLine S0 y
      = envelopeLine S0 361 - 361 / 2 * (y - 361) := by
  simp only [envelopeLine]
  grind

theorem stabLocal_eq_line_add_deficit (S0 : Rat) :
    ∀ xs : List Rat,
      stabLocal S0 xs
        = (xs.length : Rat) * envelopeLine S0 361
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
      have hline := envelopeLine_eq S0 x
      have hlen : ((x :: xs).length : Rat)
          = (xs.length : Rat) + 1 := by
        simp
      rw [hlen]
      grind

/-! ## Main results -/

/-- Chain energy exact decomposition: at mean density
`361` the finite-chain energy is the envelope line value
times length, plus the exact site deficit sum, plus the
coupling. No term is dropped or estimated. -/
theorem chain_energy_decomposition (S0 kappa : Rat)
    (xs : List Rat) (hmean : stabDevSum 361 xs = 0) :
    stabChainEnergy S0 kappa xs
      = (xs.length : Rat) * envelopeLine S0 361
        + deficitSum S0 xs
        + stabCoupling kappa xs
    ∧ stabLocal S0 xs
      = (xs.length : Rat) * envelopeLine S0 361
        + deficitSum S0 xs := by
  have hlocal := stabLocal_eq_line_add_deficit S0 xs
  rw [hmean] at hlocal
  constructor
  · unfold stabChainEnergy
    grind
  · grind

/-- Finite chains stay strictly above the envelope: every
nonempty rational profile at mean `361`, at every
nonnegative coupling, has chain energy strictly above
the envelope line value. The envelope is not attained by
any finite rational profile. -/
theorem chain_strict_above_envelope (S0 kappa : Rat)
    (xs : List Rat) (hne : xs ≠ [])
    (hmean : stabDevSum 361 xs = 0)
    (hkappa : 0 ≤ kappa) :
    (xs.length : Rat) * envelopeLine S0 361
      < stabChainEnergy S0 kappa xs
    ∧ 0 < deficitSum S0 xs
    ∧ 0 ≤ stabCoupling kappa xs := by
  have hdecomp :=
    (chain_energy_decomposition S0 kappa xs hmean).1
  have hdef := deficitSum_pos S0 xs hne
  have hcoup : 0 ≤ stabCoupling kappa xs :=
    stabCoupling_nonneg hkappa xs
  refine ⟨by grind, hdef, hcoup⟩

/-- Integer pair chain threshold: the pair `87`, `635`
beats the uniform pair `361`, `361` exactly below
coupling `11347157265 / 67934252164`, ties exactly there,
and loses above. The energy difference is exact:
twice the tilted profile plus `150152 * kappa`. -/
theorem integer_pair_chain_threshold (S0 kappa : Rat) :
    stabChainEnergy S0 kappa [87, 635]
        - stabChainEnergy S0 kappa [361, 361]
      = 2 * tiltProfile (274 ^ 2) + 150152 * kappa
    ∧ (stabChainEnergy S0 kappa [87, 635]
        < stabChainEnergy S0 kappa [361, 361]
        ↔ kappa < 11347157265 / 67934252164)
    ∧ (stabChainEnergy S0 kappa [87, 635]
        = stabChainEnergy S0 kappa [361, 361]
        ↔ kappa = 11347157265 / 67934252164) := by
  have hpair := stabChainEnergy_pair S0 kappa 87 635
  have hunif := stabChainEnergy_pair S0 kappa 361 361
  have hprof := integer_pair_profile S0
  have htilt : tiltProfile (274 ^ 2)
      = -212974794706785 / 16983563041 := by
    simp [tiltProfile]
    grind
  have hdiff : stabChainEnergy S0 kappa [87, 635]
        - stabChainEnergy S0 kappa [361, 361]
      = 2 * tiltProfile (274 ^ 2) + 150152 * kappa := by
    grind
  refine ⟨hdiff, ?_, ?_⟩ <;> constructor <;> intro h
  · grind
  · grind
  · grind
  · grind

/-- Uniform pair gap: the uniform pair sits above the
envelope line by exactly twice the zero-displacement
deficit, a pinned large amount, while the integer pair
deficit sum is below `1 / 3`. Phase separation toward the
integer pair closes almost all of the uniform gap, and
the remaining gap is positive and explicit. -/
theorem uniform_pair_gap (S0 : Rat) :
    stabChainEnergy S0 0 [361, 361]
        - 2 * envelopeLine S0 361
      = 2 * (425954957222521 / 33967126082)
    ∧ deficitSum S0 [87, 635] < 1 / 3
    ∧ 0 < deficitSum S0 [87, 635]
    ∧ deficitSum S0 [87, 635]
        < stabChainEnergy S0 0 [361, 361]
          - 2 * envelopeLine S0 361 := by
  have hunif := stabChainEnergy_pair S0 0 361 361
  have hdef361 := (envelope_line_deficit S0 361).1
  simp [deficitProfile] at hdef361
  have hpair := integer_pair_deficit S0
  have hsum : deficitSum S0 [87, 635]
      = (compF S0 87 - envelopeLine S0 87)
        + (compF S0 635 - envelopeLine S0 635) := by
    simp [deficitSum]
    grind
  refine ⟨by grind, by grind, by grind, by grind⟩
