/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200CircuitNative

/-! # The metered binary DP is actually used by the original code constructor -/

@[expose] public section

namespace C200.Coding.InnerBits
open Resource InnerScan Finset U3 Polynomial

/-- Complete the frozen deterministic codebook from an already materialized
native joint-numerator array. All geometric carry, order and tie rules remain intact. -/
def downstream (L k m num den d : ℕ) (raw : Vector ℕ (nativeAlphabet L k).size)
    (g₁ g₂ : G L) : Tables L k m :=
  let n := fun v => raw[(nativeAlphabet L k).index v]
  let cap := Resource.firstPower den (2 ^ (num * L)) (num * L) 0 (2 ^ (num * L))
  let b := runBitmap n cap.1
  let hs := runCarries k (d ^ 2) g₁ g₂
  let w := runRivals n b.1 hs.1
  let N := fun z => w.1[InnerScan.addr z]
  let c := markedBook L N (2 * m)
  let kept := keepMeter N (fun i : Fin (2 * m) => c.1[i])
  ⟨hs.1, b.1, w.1, c.1, kept.1⟩

/-- A new physical codebook constructed directly from cold Gaussian inputs
and the budgeted Boolean joint-table circuit. The counter here counts only DP
data-arithmetic gates, not address/outer or thermal processing. -/
def bitInner {R k : ℕ} (L b m : ℕ) (name : Fin R → ℕ → Box) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (num den d : ℕ) (g₁ g₂ : G L) : Tables L k m × ℕ :=
  let run := nativeBitDP L b name blank read
  (downstream L k m num den d (run.1.map value) g₁ g₂, run.2)

/-- Equality includes every individual bit of the lookup bitmap, all marked
centers, retained indices and carry order; it transfers every raw-message guarantee. -/
theorem bitInner_same {R k L : ℕ} (b m : ℕ) (name : Fin R → ℕ → Box) (u T : Fin R → ℝ)
    (valid : ∀ j, (name j b).Valid (u j) (T j) ((1 / 2 : ℚ) ^ b))
    (lo : ∀ j, 0 < (name j b).cold) (hi : ∀ j, 0 < (name j b).hot) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (num den d : ℕ) (g₁ g₂ : G L) :
    (bitInner L b m name blank read num den d g₁ g₂).1 =
      (memoMachine L k m name b blank read num den d g₁ g₂).1 :=
  by
  obtain ⟨spec, _⟩ := native_bitDP_exact L b name u T valid lo hi blank read
  have eq :
    (nativeBitDP L b name blank read).1.map value =
      numDP (nativeAlphabet L k) R (memoTicks name b) (scalarShift blank read site) L :=
    by
    apply Vector.ext; intro i hi
    simpa using (spec ⟨i, hi⟩).1
  simp only [bitInner, eq, memoMachine, measuredBuild, counted_dp_eq, downstream]

/-- A genuine polynomial, over naturals, for running the native DP bit
arithmetic in original depth D. All P, M, K, R are fixed manuscript parameters. -/
noncomputable def dpPolynomial (M prec k R : ℕ) : ℕ[X] :=
  let n : ℕ[X] := (2 * (X + 1)) ^ M
  let s : ℕ[X] := (2 * (X + 1)) ^ (M * (k + 1))
  let b : ℕ[X] := 2 * (C prec * n)
  let h := b + n * (C R * b) + 1
  n * (C R * (s * ((2 * b + 1) * (h * (6 * (3 * h) + 1) + 6 * (3 * h) + h + 1))))

/-- The meter attached to the exact codebook's actual convolution implementation
is bounded by a fixed polynomial in D, with no unit-cost integer multiply or
hidden enumeration of all length-D rotor configurations. -/
theorem bitInner_poly {R k : ℕ} (D M prec m : ℕ) (name : Fin R → ℕ → Box) (u T : Fin R → ℝ)
    (valid :
      ∀ j,
        (name j (2 * (prec * geom M D))).Valid (u j) (T j)
          ((1 / 2 : ℚ) ^ (2 * (prec * geom M D))))
    (lo : ∀ j, 0 < (name j (2 * (prec * geom M D))).cold)
    (hi : ∀ j, 0 < (name j (2 * (prec * geom M D))).hot) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (num den : ℕ) (g₁ g₂ : G (geom M D)) :
    (bitInner (geom M D) (2 * (prec * geom M D)) m name blank read num den D g₁ g₂).2 ≤
      (dpPolynomial M prec k R).eval D :=
  by
  let L := geom M D
  let n := (2 * (D + 1)) ^ M
  let s := (2 * (D + 1)) ^ (M * (k + 1))
  have small : L ≤ n :=
    (Nat.lt_two_pow_self.le).trans
      (by simpa [n, L, nativeAlphabet] using full_state_bound M D 0)
  have states : (nativeAlphabet L k).size ≤ s := full_state_bound M D k
  have next := (native_bitDP_exact L (2 * (prec * L)) name u T valid lo hi blank read).2
  apply next.trans
  simp only [macPrice, jointWidth, dpPolynomial, eq_natCast, eval_mul, eval_pow, eval_ofNat,
    eval_add, eval_X, eval_one, eval_natCast, Nat.cast_id]
  dsimp only [L, n, s] at small states
  dsimp only [L]
  gcongr

end C200.Coding.InnerBits
