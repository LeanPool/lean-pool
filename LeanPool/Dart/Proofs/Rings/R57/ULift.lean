/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# `BooleanWitness`: `R57 = ∏_{n ∈ ℕ} 𝔽₂` in an arbitrary universe

The universe-polymorphic copy `BooleanWitness : Type u := ULift (ℕ → ZMod 2)` of DaRT's `R57`,
with its basic facts: it is Boolean and not Noetherian.
-/

@[expose] public section

universe u

namespace DartLean

/-- DaRT's `R57` (`∏_{n ∈ ℕ} 𝔽₂`, the countable product of copies of `𝔽₂`) in an arbitrary
universe: a Boolean ring that is *not* Noetherian, Artinian, local, or a domain.  The standing
witness for `not_MP11_of_boolean_witness` (`DartLean/Slop/Framework/LocalMetaProperty.lean`).  It
    is
spelled `ULift (ℕ → ZMod 2)` rather than `ULift R57`, so that the `Pi` ring structure is visible
to unification (`R57` is a non-reducible `def`). -/
abbrev BooleanWitness : Type u := ULift.{u} (ℕ → ZMod 2)

/-- `BooleanWitness` is Boolean: idempotency is checked coordinatewise in `ZMod 2`. -/
theorem BooleanWitness.boolean (a : BooleanWitness.{u}) : a * a = a := by
  refine ULift.ext (funext fun n => ?_)
  change a.down n * a.down n = a.down n
  revert n
  intro n
  generalize a.down n = x
  revert x
  decide

/-- The ideal of functions `ℕ → 𝔽₂` supported in `[0, n)`.  The strictly increasing chain that
shows `BooleanWitness` is not Noetherian. -/
def booleanWitnessIdeal (n : ℕ) : Ideal (ℕ → ZMod 2) where
  carrier := {f | ∀ i, n ≤ i → f i = 0}
  add_mem' hf hg i hi := by simp [hf i hi, hg i hi]
  zero_mem' _ _ := rfl
  smul_mem' _ _ hf i hi := by simp [hf i hi]

/-- **`BooleanWitness` is not Noetherian.**  `booleanWitnessIdeal` is a strictly increasing chain
of ideals: `Pi.single n 1` lies in the `(n+1)`-st but not the `n`-th.

Together with `not_MP11_of_boolean_witness` (`DartLean/Slop/Framework/LocalMetaProperty.lean`) this
refutes `MP11` for every property implying Noetherianness — Noetherian itself (`PROP_000064`),
Artinian (`PROP_000063`, via Akizuki–Hopkins), regular (`PROP_000116`), and the whole
    `IsNoetherianRing`-conjoining family —
since a *field* satisfies all of them while every stalk of a Boolean ring is a field. -/
theorem not_isNoetherianRing_booleanWitness : ¬ IsNoetherianRing BooleanWitness.{u} := by
  intro h
  have h' : IsNoetherianRing (ℕ → ZMod 2) :=
    isNoetherianRing_of_ringEquiv _ (ULift.ringEquiv (R := ℕ → ZMod 2))
  have hmono : Monotone booleanWitnessIdeal :=
    fun m n hmn f hf i hi => hf i (le_trans hmn hi)
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr h' ⟨booleanWitnessIdeal, hmono⟩
  have heq : booleanWitnessIdeal N = booleanWitnessIdeal (N + 1) := hN (N + 1) (Nat.le_succ N)
  have h1 : (Pi.single N (1 : ZMod 2)) ∈ booleanWitnessIdeal (N + 1) := by
    intro i hi
    have hne : N ≠ i := by omega
    simp [hne]
  have h2 := (heq ▸ h1 : (Pi.single N (1 : ZMod 2)) ∈ booleanWitnessIdeal N) N le_rfl
  simp at h2

end DartLean
