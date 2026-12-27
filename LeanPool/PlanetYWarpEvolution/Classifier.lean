/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PlanetYWarpEvolution.Attainment

/-!
# Planet Y warp evolution: classifier filtering

Candidate only. No discovery claim. Claims only what
Lean proves.

The static record's warning was sample definition:
on independently classified samples the warp reading
falls from `2.714` sigma to tier readings `1.978`,
`1.608`, `1.156`, `0.63`, `0.329`, every one below
the `2` sigma candidate floor. This module makes
classifier tightening a specified evolution of its
own: one filter step multiplies a significance
reading by a declared retention factor `c`, iterated
exactly. The closed form is `c ^ t * sigma`; a
reading already below the floor, filtered further
with `c` in `[0, 1]`, never re-attains the floor at
any later time. Filtering cannot manufacture
significance it has already removed.

Fence, part of every statement: the declared tier
readings come from an SBDynT-like classifier that is
not official SBDynT (3 heuristic clones, 0.5 Myr,
against 90 covariance clones, 10 Myr), only `13` of
`46` Table 1 objects pass its strict tier, and
mismatch runs both ways. Nothing here refutes the
paper; official SBDynT on the current catalog plus
Rubin growth is the decisive replication. The filter
retention `c` is a declared model input, not a
measured property of any real classifier.
-/

namespace LeanPool.PlanetYWarpEvolution

public section

/-- One classifier filter step: a significance reading
scaled by declared retention `c`. -/
@[expose] def filterStep (c sigma : Rat) : Rat := c * sigma

/-- Iterated classifier filtering. -/
@[expose] def filterEvolve (c sigma : Rat) : Nat → Rat
  | 0 => sigma
  | t + 1 => filterStep c (filterEvolve c sigma t)

theorem filterEvolve_zero (c sigma : Rat) :
    filterEvolve c sigma 0 = sigma := rfl

theorem filterEvolve_succ (c sigma : Rat) (t : Nat) :
    filterEvolve c sigma (t + 1) =
      c * filterEvolve c sigma t := rfl

theorem filterEvolve_closed_form (c sigma : Rat)
    (t : Nat) :
    filterEvolve c sigma t = powR c t * sigma := by
  induction t with
  | zero => rw [filterEvolve_zero, powR_zero]; grind
  | succ t ih =>
    rw [filterEvolve_succ, ih, powR_succ]; grind

theorem filterEvolve_nonneg {c sigma : Rat}
    (hc : 0 ≤ c) (hs : 0 ≤ sigma) (t : Nat) :
    0 ≤ filterEvolve c sigma t := by
  rw [filterEvolve_closed_form]
  exact Rat.mul_nonneg (powR_nonneg hc t) hs

theorem filterEvolve_le_of_retention {c sigma : Rat}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hs : 0 ≤ sigma)
    (t : Nat) : filterEvolve c sigma t ≤ sigma := by
  rw [filterEvolve_closed_form]
  have hpow := powR_le_one hc0 hc1 t
  have hmul := Rat.mul_le_mul_of_nonneg_right hpow hs
  grind

theorem filterEvolve_step_le {c sigma : Rat}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hs : 0 ≤ sigma)
    (t : Nat) :
    filterEvolve c sigma (t + 1) ≤
      filterEvolve c sigma t := by
  rw [filterEvolve_succ]
  have hnn := filterEvolve_nonneg hc0 hs t
  have hmul := Rat.mul_le_mul_of_nonneg_right hc1 hnn
  grind

/-- **Main 12: classifier filter closed form.** After
`t` filter steps at declared retention `c` a reading
`sigma` becomes exactly `c ^ t * sigma`; for `c` in
`[0, 1]` and non-negative `sigma` the reading never
grows, never goes negative, and decreases (weakly)
at every step; floor attainment after `t` steps is
exactly the inequality `2 ≤ c ^ t * sigma`. -/
theorem classifier_filter_closed_form {c sigma : Rat}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hs : 0 ≤ sigma)
    (t : Nat) :
    filterEvolve c sigma t = powR c t * sigma ∧
      filterEvolve c sigma t ≤ sigma ∧
      0 ≤ filterEvolve c sigma t ∧
      filterEvolve c sigma (t + 1) ≤
        filterEvolve c sigma t ∧
      (floorSigma ≤ filterEvolve c sigma t ↔
        floorSigma ≤ powR c t * sigma) :=
  ⟨filterEvolve_closed_form c sigma t,
    filterEvolve_le_of_retention hc0 hc1 hs t,
    filterEvolve_nonneg hc0 hs t,
    filterEvolve_step_le hc0 hc1 hs t, by
      rw [filterEvolve_closed_form]⟩

/-- Declared tier chain, tightening: each successive
declared reading is strictly below the previous, and
the whole chain after the reproduction sits below
the candidate floor. -/
theorem tierSigma_chain :
    tierSigma 5 < tierSigma 4 ∧
      tierSigma 4 < tierSigma 3 ∧
      tierSigma 3 < tierSigma 2 ∧
      tierSigma 2 < tierSigma 1 ∧
      tierSigma 1 < tierSigma 0 ∧
      tierSigma 1 < floorSigma ∧
      tierSigma 0 = declaredSigma := by
  unfold tierSigma floorSigma declaredSigma
  grind

theorem tierSigma_succ_lt_floor (t : Nat) :
    tierSigma (t + 1) < floorSigma := by
  cases t with
  | zero => unfold tierSigma floorSigma; grind
  | succ t =>
    cases t with
    | zero => unfold tierSigma floorSigma; grind
    | succ t =>
      cases t with
      | zero => unfold tierSigma floorSigma; grind
      | succ t =>
        cases t with
        | zero => unfold tierSigma floorSigma; grind
        | succ t =>
          cases t with
          | zero => unfold tierSigma floorSigma; grind
          | succ t =>
            show tierSigma (t + 6) < floorSigma
            have h : t + 6 = 5 + (t + 1) := by omega
            rw [h, tierSigma_succ_five]
            unfold floorSigma; grind

theorem tierSigma_nonneg (t : Nat) :
    0 ≤ tierSigma t := by
  cases t with
  | zero => unfold tierSigma; grind
  | succ t =>
    cases t with
    | zero => unfold tierSigma; grind
    | succ t =>
      cases t with
      | zero => unfold tierSigma; grind
      | succ t =>
        cases t with
        | zero => unfold tierSigma; grind
        | succ t =>
          cases t with
          | zero => unfold tierSigma; grind
          | succ t =>
            show 0 ≤ tierSigma (t + 5)
            have h : t + 5 = 5 + t := by omega
            rw [h, tierSigma_succ_five]; grind

/-- Strict tier retention against the reproduction:
the strict reading is under `13%` of the reproduction
reading, in exact declared arithmetic. -/
theorem strict_tier_retention :
    tierSigma 5 < (13 / 100) * tierSigma 0 ∧
      tierSigma 4 < (1 / 4) * tierSigma 0 ∧
      tierSigma 1 < (3 / 4) * tierSigma 0 := by
  unfold tierSigma; grind

/-- **Main 13: classifier no-reattainment.** A
reading already below the candidate floor, filtered
further at any retention in `[0, 1]`, stays below
the floor at every later time: filtering never
re-attains what it removed. Every declared
independent tier is already below the floor, so no
declared tier re-attains candidate level under
further filtering, at any retention in `[0, 1]` and
any number of steps. This is a statement about the
declared readings and the declared filter, fenced by
the classifier-mismatch record in the module header;
it does not refute the paper. -/
theorem classifier_no_reattainment {c sigma : Rat}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hs : 0 ≤ sigma)
    (hbelow : sigma < floorSigma) (t : Nat) :
    filterEvolve c sigma t < floorSigma ∧
      tierSigma (t + 1) < floorSigma ∧
      filterEvolve c (tierSigma (t + 1)) t <
        floorSigma := by
  have hle := filterEvolve_le_of_retention hc0 hc1 hs t
  have htier := tierSigma_succ_lt_floor t
  have htier_nn := tierSigma_nonneg (t + 1)
  have hle2 := filterEvolve_le_of_retention hc0 hc1
    htier_nn t
  exact ⟨by grind, htier, by grind⟩

end

end LeanPool.PlanetYWarpEvolution
