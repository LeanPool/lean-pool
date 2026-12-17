/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200InnerMachine

/-! # Costed legal carry enumeration at the native physical cut -/

@[expose] public section

namespace C200.Coding.InnerScan
open C200.Coding U3 Finset
variable {L k : ℕ}

/-- Test one scalar using exactly the signed integer pairs actually visited;
this permissive implementation does not rely on early success for its bound. -/
def markedScalar (J : ℕ) (g₁ g₂ x : G L) : Bool × ℕ :=
  anyScan (fun ab : ℤ × ℤ => decide ((ab.1 : G L) * g₁ + (ab.2 : G L) * g₂ = x))
    ((offsets J).flatMap fun a => (offsets J).map fun b => (a, b))

/-- There are exactly (2J+1)^2 scalar trials; the answer is exactly the
physical two-coefficient admissibility predicate. -/
theorem markedScalar_spec (J : ℕ) (g₁ g₂ x : G L) :
    markedScalar J g₁ g₂ x = (scalarAllowed J g₁ g₂ x, (2 * J + 1) ^ 2) :=
  by
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    rw [markedScalar, (anyScan_spec ..).1]
    simp [scalarAllowed]
  · rw [markedScalar, (anyScan_spec ..).2]
    simp [List.length_flatMap, offsets, pow_two, Function.comp_def]

/-- For an exact native vector, test every coordinate and retain both the
decision and the sum of physical scalar trials. -/
def markedVector (J : ℕ) (g₁ g₂ : G L) (v : Bundle L k) : Bool × ℕ :=
  let rows := (List.finRange (k + 1)).map fun i => markedScalar J g₁ g₂ (v i)
  (rows.all Prod.fst, (rows.map Prod.snd).sum)

/-- Each native-vector admissibility check costs exactly K times the scalar
trial count and agrees with the actual per-coordinate product restriction. -/
theorem markedVector_spec (J : ℕ) (g₁ g₂ : G L) (v : Bundle L k) :
    markedVector J g₁ g₂ v =
      ((List.finRange (k + 1)).all (fun i => scalarAllowed J g₁ g₂ (v i)),
        (k + 1) * (2 * J + 1) ^ 2) :=
  by simp [markedVector, markedScalar_spec, List.all_map, List.map_map, Function.comp_def]

/-- Gather a general filtered list and the trial count, without charging for
rejected native vectors twice. -/
def filterMeter {X : Type*} (p : X → Bool × ℕ) : List X → List X × ℕ
  | [] => ([], 0)
  | x :: xs =>
    let ph := p x
    let prev := filterMeter p xs
    (if ph.1 then x :: prev.1 else prev.1, ph.2 + prev.2)

/-- For a uniform per-candidate cost, the returned list equals ordinary filtering
in the same order, and the count is that cost times the full traversal length. -/
theorem filterMeter_spec {X : Type*} (p : X → Bool × ℕ) (q : X → Bool) (t : ℕ)
    (h : ∀ x, p x = (q x, t)) (xs : List X) :
    filterMeter p xs = (xs.filter q, xs.length * t) := by
  induction xs with
  | nil => simp [filterMeter]
  | cons x xs ih => simp [filterMeter, h, ih, List.filter_cons, Nat.add_mul, Nat.add_comm]

/-- Construct the exact carry list from the *full* native array, with an explicit
number of modular two-weight predicates including all unsuccessful candidates. -/
def runCarries (k J : ℕ) (g₁ g₂ : G L) : List (Bundle L k) × ℕ :=
  filterMeter (markedVector J g₁ g₂)
    ((List.finRange (nativeAlphabet L k).size).map (nativeAlphabet L k).label)

/-- The exact physical array's carry-preparation effort is polynomial whenever
the supplied manuscript radius J=d², at the logarithmic block length. -/
theorem runCarries_spec (J : ℕ) (g₁ g₂ : G L) :
    runCarries k J g₁ g₂ =
      (carryList k J g₁ g₂, (nativeAlphabet L k).size * ((k + 1) * (2 * J + 1) ^ 2)) :=
  by
  unfold runCarries
  rw [filterMeter_spec _ _ _ (markedVector_spec J g₁ g₂)]
  simp [carryList]

end C200.Coding.InnerScan
