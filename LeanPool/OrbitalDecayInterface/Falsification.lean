/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.OrbitalDecayInterface.Basic
public import LeanPool.OrbitalDecayInterface.Evolution

/-! # Orbital decay interface: obstructions and kill criteria

A single decay rate cannot split coefficient, scale, and
width; a single lifetime cannot return width; the
two-coefficient ratio cannot return width; equal rate
hides the split. Kill criteria are exact: wider slower,
rate below sharp, lifetime above sharp, gap growing
linearly, invariant product fixed. Mismatch kills, no
refit. Concrete pairs in obstruction proofs are witnesses
inside the relations, not physical values.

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


/-- Main: obstructions proved, not hidden. -/
theorem degeneracy_obstruction :
    (¬ ∃ f : Rat → Rat, ∀ k H sigma : Rat,
        0 < k → 0 < H → 0 ≤ sigma → f (rate k H sigma) = sigma)
    ∧ (¬ ∃ f : Rat → Rat, ∀ q k H sigma : Rat,
        0 < q → 0 < k → 0 < H → 0 ≤ sigma
        → f (lifetime q k H sigma) = sigma)
    ∧ (¬ ∃ f : Rat → Rat, ∀ k1 k2 H sigma : Rat,
        0 < k1 → 0 < k2 → 0 < H → 0 ≤ sigma
        → f (rate k1 H sigma / rate k2 H sigma) = sigma)
    ∧ (∃ k1 k2 H s1 s2 : Rat, s1 ≠ s2
        ∧ rate k1 H s1 = rate k2 H s2) := by
  refine ⟨fun ⟨f, hf⟩ => ?_, fun ⟨f, hf⟩ => ?_,
    fun ⟨f, hf⟩ => ?_, ⟨2, 1, 1, 1, 0, by grind, ?_⟩⟩
  · have h1 := hf 2 1 1 (by grind) (by grind) (by grind)
    have h2 := hf 1 1 0 (by grind) (by grind) (by grind)
    have e1 : rate 2 1 1 = 1 := by
      unfold rate soft; grind
    have e2 : rate 1 1 0 = 1 := by
      unfold rate soft; grind
    rw [e1] at h1; rw [e2] at h2; grind
  · have h1 := hf 1 1 1 1 (by grind) (by grind) (by grind) (by grind)
    have h2 := hf 2 1 1 0 (by grind) (by grind) (by grind) (by grind)
    have e1 : lifetime 1 1 1 1 = 2 := by unfold lifetime; grind
    have e2 : lifetime 2 1 1 0 = 2 := by unfold lifetime; grind
    rw [e1] at h1; rw [e2] at h2; grind
  · have h1 := hf 2 1 1 1 (by grind) (by grind) (by grind) (by grind)
    have h2 := hf 2 1 2 2 (by grind) (by grind) (by grind) (by grind)
    have e1 : rate 2 1 1 / rate 1 1 1 = 2 := by
      unfold rate soft; grind
    have e2 : rate 2 2 2 / rate 1 2 2 = 2 := by
      unfold rate soft; grind
    rw [e1] at h1; rw [e2] at h2; grind
  · unfold rate soft; grind

/-- Main: kill criteria exact. -/
theorem falsification_kill_criteria {q0 k H s1 s2 : Rat}
    (hq : 0 < q0) (hk : 0 < k) (hH : 0 < H) (hs1 : 0 < s1)
    (hs : s1 < s2) :
    rate k H s2 < rate k H s1
    ∧ rate k H s1 < sharpRate k
    ∧ sharpLifetime q0 k < lifetime q0 k H s1
    ∧ lifetime q0 k H s1 < lifetime q0 k H s2
    ∧ hesitance H s1 < hesitance H s2
    ∧ (∀ n : Nat, quarticIter q0 k H s1 n - sharpIter q0 k n
        = (n : Rat) * (k * hesitance H s1))
    ∧ rate k H s1 * lifetime q0 k H s1 = q0 := by
  exact ⟨rate_anti_width hk hH (by grind) hs,
    rate_lt_sharp hk hH hs1, lifetime_gt_sharp hq hk hH hs1,
    lifetime_mono_width hq hk hH (by grind) hs,
    hesitance_mono_width hH (by grind) hs,
    fun n => quartic_gap hH (by grind) n,
    rate_mul_lifetime hk hH (by grind)⟩

/-- Main: capstone. Candidate only. -/
theorem capstone_orbital_decay_interface {q0 k H sigma : Rat}
    (hq : 0 < q0) (hk : 0 < k) (hH : 0 < H) (hs : 0 < sigma) :
    rate k H sigma < sharpRate k
    ∧ sharpLifetime q0 k < lifetime q0 k H sigma
    ∧ rate k H sigma * lifetime q0 k H sigma = q0
    ∧ recoveredSigma k H (rate k H sigma) = sigma
    ∧ (∃ n : Nat, quarticIter q0 k H sigma n ≤ 0)
    ∧ (∀ n : Nat, 0 < quarticIter q0 k H sigma n
        ↔ (n : Rat) < lifetime q0 k H sigma) := by
  exact ⟨rate_lt_sharp hk hH hs, lifetime_gt_sharp hq hk hH hs,
    rate_mul_lifetime hk hH (by grind),
    recoveredSigma_rate hk hH (by grind),
    quartic_crossing hk hH (by grind),
    fun n => quarticIter_pos_iff hq hk hH (by grind) n⟩

