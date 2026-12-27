/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.OrbitalDecayInterface.Basic
public import LeanPool.OrbitalDecayInterface.Evolution

/-! # Orbital decay interface: regimes

Step regimes exact; joint scaling of scale and width
leaves rate and lifetime invariant; half-scale rate halves
and lifetime doubles; hesitance saturates below one and
rate stays positive at every width.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known orbital
decay relations and the specified dynamics.
No values are assigned and no data is invented.
Greg D. Partin's C19 foundation is credited
distinctly in the card and formalization; Partin
is not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. Exact `Rat` throughout;
no root or floating point.
-/

namespace LeanPool.OrbitalDecayInterface

public section


theorem rate_scaling {k H sigma t : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (ht : 0 < t) :
    rate k (t * H) (t * sigma) = rate k H sigma := by
  unfold rate; rw [soft_scaling hH hs ht]

theorem lifetime_scaling {q k H sigma t : Rat} (hk : 0 < k)
    (hH : 0 < H) (ht : 0 < t) :
    lifetime q k (t * H) (t * sigma) = lifetime q k H sigma := by
  unfold lifetime
  have e1 : t ≠ 0 := by grind
  have e2 : k ≠ 0 := by grind
  have e3 : H ≠ 0 := by grind
  grind

/-- Main: step regimes exact. -/
theorem step_regimes {q0 k H sigma : Rat}
    (_hq : 0 < q0) (hk : 0 < k) (hH : 0 < H) (hs : 0 < sigma) :
    (∀ n : Nat, quarticIter q0 k H sigma (n + 1)
        = quarticIter q0 k H sigma n - rate k H sigma)
    ∧ (∀ n : Nat, quarticIter q0 k H sigma (n + 1)
        < quarticIter q0 k H sigma n)
    ∧ (∀ n : Nat, quarticIter q0 k H 0 n = sharpIter q0 k n)
    ∧ rate k H H = k / 2
    ∧ lifetime q0 k H H = 2 * sharpLifetime q0 k
    ∧ hesitance H sigma < 1
    ∧ 0 < rate k H sigma := by
  exact ⟨quarticIter_succ,
    fun n => quarticIter_step_lt hk hH (by grind) n,
    fun n => quarticIter_zero_width hH n,
    rate_half_scale hH, lifetime_double_scale hk hH,
    hesitance_lt_one hH (by grind), rate_pos hk hH (by grind)⟩

/-- Main: width and scaling regimes exact. -/
theorem width_scaling_regimes {q k H sigma t : Rat}
    (hq : 0 < q) (hk : 0 < k) (hH : 0 < H) (hs : 0 < sigma)
    (ht : 0 < t) :
    rate k (t * H) (t * sigma) = rate k H sigma
    ∧ lifetime q k (t * H) (t * sigma) = lifetime q k H sigma
    ∧ soft (t * H) (t * sigma) = soft H sigma
    ∧ hesitance (t * H) (t * sigma) = hesitance H sigma
    ∧ hesitance H sigma < 1
    ∧ rate k H sigma < sharpRate k
    ∧ sharpLifetime q k < lifetime q k H sigma := by
  exact ⟨rate_scaling hH (by grind) ht, lifetime_scaling hk hH ht,
    soft_scaling hH (by grind) ht, hesitance_scaling hH (by grind) ht,
    hesitance_lt_one hH (by grind), rate_lt_sharp hk hH hs,
    lifetime_gt_sharp hq hk hH hs⟩

