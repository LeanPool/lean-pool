/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DefectBoundState.Localization

/-!
# Defect bound state: falsification and capstone

Candidate model only. Claims only what Lean proves.

Kill criteria, each a theorem: a pure on-site bound mode with a weak
defect `-t ≤ d ≤ t`, with energy in the band, with sign pattern
mismatched to the defect sign, with non-constant amplitude ratio, or a
second bound energy at the same defect each refute the specified model.
Anti-fitting is also a theorem: every nonzero rational decay rate in `(-1, 1)` is
explained by some defect strength `d = -t / r`, so observing
localization alone is no evidence; the defect strength must be fixed
independently of the observed decay before existence counts.
Identifiability runs the other way too: the decay rate determines the
defect strength and energy exactly, so the model is fully exposed to
measurement of any two of `d`, `r`, `E`.
-/

namespace LeanPool.DefectBoundState

public section

/-- Identifiability: a pure on-site bound mode's
decay factor determines the defect strength,
`d = -t / r`, and hence the energy. No parameter
is left to absorb a mismatch. -/
theorem defect_of_decay {a d t E A r : Rat}
    (ht : 0 < t) (hmode : IsBoundMode a d t t E A r) :
    d = -t / r ∧ E = a + d + t * t / d := by
  have hchar := (bound_mode_characterization
    a d t t E A r (by grind : t ≠ 0)).1 hmode
  have hlin : d * r + t = 0 :=
    pure_relation_iff.1 hchar.2.2.2.2.2
  have hr : r ≠ 0 := hchar.2.2.2.1
  have hstrong : d < -t ∨ t < d :=
    (pure_onsite_existence_iff a d t ht).1
      ⟨E, A, r, hmode⟩
  have hd : d ≠ 0 := by
    rcases hstrong with h | h <;> grind
  refine ⟨by grind, ?_⟩
  rw [hchar.2.2.2.2.1]
  exact pure_energy_eq hd hchar.2.2.2.2.2

/-- Constant-ratio test in cross-multiplied form:
`u 2 * u 0 = u 1 * u 1` for the ansatz. A profile
violating this at the first three sites is not a
geometric mode at any parameters. -/
theorem ansatz_ratio_test (A r : Rat) :
    ansatz A r 2 * ansatz A r 0
      = ansatz A r 1 * ansatz A r 1 := by
  unfold ansatz
  grind

/-- Main: falsification kill criteria and
anti-fitting. For `t > 0`: every pure on-site bound
mode has a strong defect, energy outside the band,
and sign pattern locked to the defect sign; a weak
defect binds nothing; and every nonzero rational decay rate in `(-1, 1)` is fitted by the defect strength
`d = -t / r`, so localization by itself, with `d`
chosen after seeing `r`, is evidence for nothing. -/
theorem falsification_kill_criteria :
    ∀ a d t : Rat, 0 < t →
      (∀ E A r : Rat, IsBoundMode a d t t E A r →
          (d < -t ∨ t < d)
            ∧ ¬ (a - 2 * t ≤ E ∧ E ≤ a + 2 * t)
            ∧ (0 < d → r < 0)
            ∧ (d < 0 → 0 < r)
            ∧ ansatz A r 2 * ansatz A r 0
              = ansatz A r 1 * ansatz A r 1)
        ∧ (-t ≤ d → d ≤ t →
            ¬ ∃ E A r : Rat, IsBoundMode a d t t E A r)
        ∧ (∀ r : Rat, -1 < r → r < 1 → r ≠ 0 →
            ∃ d' E : Rat,
              IsBoundMode a d' t t E 1 r ∧ d' = -t / r)
        ∧ (∀ E₁ A₁ r₁ E₂ A₂ r₂ : Rat,
            IsBoundMode a d t t E₁ A₁ r₁ →
            IsBoundMode a d t t E₂ A₂ r₂ →
            r₁ = r₂ ∧ E₁ = E₂) := by
  intro a d t ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E A r hmode
    have hstrong : d < -t ∨ t < d :=
      (pure_onsite_existence_iff a d t ht).1
        ⟨E, A, r, hmode⟩
    have hband := no_bound_in_band a d t t E A r ht hmode
    have hsign := sign_regimes a d t E A r ht hmode
    refine ⟨hstrong, ?_, hsign.2.2.1, hsign.2.2.2,
      ansatz_ratio_test A r⟩
    rcases hband.1 with h | h <;> grind
  · intro h1 h2
    exact (no_bound_weak_defect a d t ht h1 h2).1
  · intro r h1 h2 hr
    refine ⟨-t / r, a + (-t / r) + t * t / (-t / r), ?_,
      rfl⟩
    have hstrong : (-t / r) < -t ∨ t < (-t / r) := by
      by_cases hrpos : 0 < r
      · left
        rw [Rat.div_lt_iff hrpos]
        have hmul := Rat.mul_lt_mul_of_pos_left h2 ht
        grind
      · right
        have hrneg : r < 0 := by grind
        have heq : -t / r = t / (-r) := by grind
        rw [heq, Rat.lt_div_iff (by grind : (0 : Rat) < -r)]
        have hmul := Rat.mul_lt_mul_of_pos_left
          (show -r < 1 by grind) ht
        grind
    have hmode := (pure_onsite_explicit a (-t / r) t ht
      hstrong).1
    have hrw : -t / (-t / r) = r := by grind
    rw [hrw] at hmode
    exact hmode
  · intro E₁ A₁ r₁ E₂ A₂ r₂ h1 h2
    have h := pure_onsite_uniqueness a d t E₁ A₁ r₁
      E₂ A₂ r₂ ht h1 h2
    exact ⟨h.1, h.2.1⟩

/-- Worked example, repulsive: `a = 0`, `t = 1`,
`d = 2` gives alternating mode `r = -1 / 2` at
energy `5 / 2`, above the band `[-2, 2]`, defect
weight `3 / 4`, inverse participation ratio `3 / 5`,
localization length bound `1 / 3`. -/
theorem example_repulsive :
    IsBoundMode 0 2 1 1 (5 / 2) 1 (-1 / 2)
      ∧ defectWeight (-1 / 2) = 3 / 4
      ∧ ipr (-1 / 2) = 3 / 5
      ∧ ((-1 / 2) * (-1 / 2))
          / (1 - (-1 / 2) * (-1 / 2)) = 1 / 3 := by
  have h := (pure_onsite_explicit 0 2 1
    (by grind) (by grind)).1
  refine ⟨?_, by unfold defectWeight; grind,
    by unfold ipr; grind, by grind⟩
  have heq : (0 + 2 + 1 * 1 / 2 : Rat) = 5 / 2 := by grind
  rw [← heq]
  exact h

/-- Worked example, attractive: `a = 0`, `t = 1`,
`d = -2` gives monotone mode `r = 1 / 2` at energy
`-5 / 2`, below the band. -/
theorem example_attractive :
    IsBoundMode 0 (-2) 1 1 (-5 / 2) 1 (1 / 2) := by
  have h := (pure_onsite_explicit 0 (-2) 1
    (by grind) (by grind)).1
  have heq : (0 + -2 + 1 * 1 / -2 : Rat) = -5 / 2 := by
    grind
  have hrw : (-1 : Rat) / -2 = 1 / 2 := by grind
  rw [← heq, ← hrw]
  exact h

/-- Main: capstone. The specified chain with one
defect: pure on-site bound mode exists iff the
defect is strong, is then unique with decay factor
`-t / d` and energy `a + d + t^2 / d`, lies outside
the band on the side fixed by the defect sign,
normalizes to `A^2 / (1 - r^2)` with tail fraction
`(r^2)^N` outside radius `N` and mean position at
most `r^2 / (1 - r^2)`, and every nonzero rational decay rate in `(-1, 1)` is
fitted by some defect strength, so the defect must
be fixed independently for existence to count as
evidence. Candidate model only; the parameters are
declared, not derived. -/
theorem capstone_defect_bound_state :
    ∀ a d t : Rat, 0 < t →
      ((∃ E A r : Rat, IsBoundMode a d t t E A r)
          ↔ (d < -t ∨ t < d))
        ∧ (t < d →
            IsBoundMode a d t t (a + d + t * t / d) 1
                (-t / d)
              ∧ a + 2 * t < a + d + t * t / d)
        ∧ (d < -t →
            IsBoundMode a d t t (a + d + t * t / d) 1
                (-t / d)
              ∧ a + d + t * t / d < a - 2 * t)
        ∧ (∀ A r : Rat, A ≠ 0 → -1 < r → r < 1 →
            ∀ N : Nat,
              energyWithin A r N + energyTail A r N
                  = totalEnergy A r
                ∧ energyTail A r N / totalEnergy A r
                  = (r * r) ^ N
                ∧ finiteMean (r * r) (N + 1)
                  ≤ (r * r) / (1 - r * r))
        ∧ (∀ r : Rat, -1 < r → r < 1 → r ≠ 0 →
            ∃ d' E : Rat,
              IsBoundMode a d' t t E 1 r ∧ d' = -t / r) := by
  intro a d t ht
  refine ⟨pure_onsite_existence_iff a d t ht, ?_, ?_,
    ?_, ?_⟩
  · intro hd
    have hmode := (pure_onsite_explicit a d t ht
      (Or.inr hd)).1
    refine ⟨hmode, ?_⟩
    have hsign := sign_regimes a d t _ 1 (-t / d) ht hmode
    exact (hsign.1 hd).2.2
  · intro hd
    have hmode := (pure_onsite_explicit a d t ht
      (Or.inl hd)).1
    refine ⟨hmode, ?_⟩
    have hsign := sign_regimes a d t _ 1 (-t / d) ht hmode
    exact (hsign.2.1 hd).2.2
  · intro A r hA h1 h2 N
    have hnorm := normalization_total A r hA h1 h2 N
    have hq := sq_lt_one_of_mem h1 h2
    exact ⟨hnorm.1, hnorm.2.1,
      finiteMean_le hq.1 hq.2 N⟩
  · intro r h1 h2 hr
    exact (falsification_kill_criteria a d t ht).2.2.1
      r h1 h2 hr

end

end LeanPool.DefectBoundState
