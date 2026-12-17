/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200GreedyMeter

/-! # Native block preprocessor with paid inner-table and selection traversals -/

@[expose] public section

namespace C200.Coding.InnerScan
open C200.Coding U3 Finset
variable {L k R m : ℕ} {X : Type*} [Fintype X]

/-- Homogeneous integer-operation counters by stage. They have intentionally
not been identified with bit operations on arbitrarily long integers. -/
structure Counts where
  /-- Multiply-accumulates for exact dyadic joint convolution. -/
  mac : ℕ
  /-- Integer powers compared during bisection of the kept-list cap. -/
  cap : ℕ
  /-- Integer-mass comparisons and address equalities in packed fiber setup. -/
  rank : ℕ
  /-- Tests of signed linear combinations of two actual carry coefficients. -/
  carry : ℕ
  /-- Stored bitmap queries during all displacement rows. -/
  rival : ℕ
  /-- Rival-cell fetches during the greedy address selection. -/
  greedy : ℕ
  /-- Indexed numerator visits during the final exact retention pass. -/
  expurgate : ℕ

/-- Evaluate the costed algorithms and retain precisely their computed
working buffers. Neither native joint nor any conditional decision is supplied. -/
def measuredBuild (L k m : ℕ) (a : Fin R → X → ℕ) (e : X → ℤ) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (num den J : ℕ) (g₁ g₂ : G L) : Tables L k m × Counts :=
  let A := nativeAlphabet L k
  let dp := countedDP A R a (scalarShift blank read e) L
  let n := fun v => dp.1[A.index v]
  let cap := Resource.firstPower den (2 ^ (num * L)) (num * L) 0 (2 ^ (num * L))
  let b := runBitmap n cap.1
  let hs := runCarries k J g₁ g₂
  let w := runRivals n b.1 hs.1
  let N := fun z => w.1[addr z]
  let c := markedBook L N (2 * m)
  let kept := keepMeter N (fun i : Fin (2 * m) => c.1[i])
  (⟨hs.1, b.1, w.1, c.1, kept.1⟩, ⟨dp.2, cap.2, b.2, hs.2, w.2, c.2, kept.2⟩)

/-- Every buffer returned by the metered run is the one used by the verified
inner-code theorem, down to the exact order of carries and addresses. -/
theorem measuredBuild_same (a : Fin R → X → ℕ) (e : X → ℤ) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (num den J : ℕ) (g₁ g₂ : G L) :
    (measuredBuild L k m a e blank read num den J g₁ g₂).1 =
      build L k m a e blank read num den J g₁ g₂ :=
  by
  have wr (n : Bundle L k → ℕ) (b : Vector Bool (nativeAlphabet L k).size)
    (hs : List (Bundle L k)) :
    (runRivals n b hs).1 =
      Vector.ofFn (fun i : Fin (2 ^ L) => rivalNumerator n (lookup b) hs (i.val : G L)) :=
    by apply Vector.ext; intro i hi; simp [runRivals, calcRival_spec]
  simp only [measuredBuild, build, nativeNumerators, Resource.exactCap, (runBitmap_spec ..).1,
    runCarries_spec, wr, markedBook_spec, keepMeter_spec]

/-- All seven actual stage counters are controlled; the field-symbol count m
is explicit. The next substitution is L=geom(M,d), J=d² and m=2^w. -/
theorem measuredBuild_counts (a : Fin R → X → ℕ) (e : X → ℤ) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (num den J : ℕ) (g₁ g₂ : G L) :
    let out := (measuredBuild L k m a e blank read num den J g₁ g₂).2
    let S := (nativeAlphabet L k).size
    out.mac = L * (R * (S * Fintype.card X)) ∧
      out.cap ≤ num * L ∧
        out.rank ≤ S * ((2 ^ L) ^ 2 + 2 ^ L) ∧
          out.carry = S * ((k + 1) * (2 * J + 1) ^ 2) ∧
            out.rival ≤ (2 ^ L) * S ^ 3 ∧
              out.greedy = bookOps (2 ^ L) (2 * m) ∧ out.expurgate = 2 ^ L + (2 * m) ^ 2 :=
  by
  intro out S
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [out, measuredBuild, counted_dp_eq, S]
  · apply Resource.firstPower_comparisons
  · apply (runBitmap_spec ..).2
  · simp [out, measuredBuild, runCarries_spec, S]
  · change (runRivals _ _ (runCarries _ J g₁ g₂).1).2 ≤ _
    rw [runCarries_spec]; apply (runRivals_spec ..).2
  · simp [out, measuredBuild, markedBook_spec]
  · simp [out, measuredBuild, keepMeter_spec]

end C200.Coding.InnerScan
