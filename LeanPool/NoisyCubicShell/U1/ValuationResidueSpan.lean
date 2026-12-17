/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.ShellCoefficients
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.CharP.Frobenius

/-! # Valuation Residue Span -/

@[expose] public section

namespace U1.Chi
open Finset
noncomputable section

variable {K : Type*} [Field K]

/-- The additive logarithm of a multiplicative discrete valuation, with the conventional
reversed sign relative to a prime multiplicity. -/
def valLog (v : Valuation K (WithZero (Multiplicative ℤ))) (x : K) : ℤ :=
  WithZero.log (v x)

theorem valLog_mul (v : Valuation K (WithZero (Multiplicative ℤ))) {x y : K} (hx : x ≠ 0)
    (hy : y ≠ 0) : valLog v (x * y) = valLog v x + valLog v y :=
  by
  unfold valLog
  rw [map_mul, WithZero.log_mul (by simpa using hx) (by simpa using hy)]

theorem valLog_pow (v : Valuation K (WithZero (Multiplicative ℤ))) (x : K) (n : ℕ) :
    valLog v (x ^ n) = (n : ℤ) * valLog v x :=
  by
  unfold valLog
  rw [map_pow, WithZero.log_pow, nsmul_eq_mul]

/-- Distinct valuation residues force independence over a scalar subfield whose
nonzero elements have valuations divisible by the modulus. This is the low-residue
dimension argument, not a combinatorial bound on the number of shell tickets. -/
theorem valuation_residues_linearIndependent (F : Subfield K)
    (v : Valuation K (WithZero (Multiplicative ℤ))) (d : ℤ)
    (hScalar : ∀ a : F, a ≠ 0 → d ∣ valLog v (a : K)) {I : Type*} (x : I → K)
    (hx : ∀ i, x i ≠ 0) (hSep : Pairwise fun i j => valLog v (x i) % d ≠ valLog v (x j) % d) :
    LinearIndependent F x := by
  classical
  apply linearIndependent_iff'.2
  intro S c hsum i hi
  by_contra hn
  let g : I → K := fun j => (c j : K) * x j
  have hsum' : ∑ j ∈ S, g j = 0 := by simpa [g, Subfield.smul_def] using hsum
  have hni : v (g i) ≠ 0 := by
    exact (map_ne_zero v).2 (mul_ne_zero (by exact_mod_cast hn) (hx i))
  obtain ⟨j, hj, k, hk, hjk, hvj, hvk, hEq⟩ :=
    v.exists_map_eq_of_map_sum_eq_zero hi hni (by rw [hsum', map_zero])
  have hJ : c j ≠ 0 := by intro e; apply hvj; simp [g, e]
  have hK : c k ≠ 0 := by intro e; apply hvk; simp [g, e]
  have he := congrArg WithZero.log hEq
  change valLog v ((c j : K) * x j) = valLog v ((c k : K) * x k) at he
  rw [valLog_mul v (by exact_mod_cast hJ) (hx j),
    valLog_mul v (by exact_mod_cast hK) (hx k)] at he
  obtain ⟨j', hj'⟩ := hScalar (c j) hJ
  obtain ⟨k', hk'⟩ := hScalar (c k) hK
  rw [hj', hk'] at he
  apply hSep hjk
  apply Int.modEq_iff_dvd.mpr
  use j' - k'
  linarith [show d * (j' - k') = d * j' - d * k' by ring]

/-- Exact Frobenius image subfield of the dyadic two-scale construction. -/
def frobeniusSubfield [CharP K 2] (n : ℕ) : Subfield K :=
  (iterateFrobenius K 2 n).fieldRange

theorem frobeniusSubfield_valLog_dvd [CharP K 2]
    (v : Valuation K (WithZero (Multiplicative ℤ))) (n : ℕ)
    (a : frobeniusSubfield (K := K) n) : ((2 : ℕ) ^ n : ℤ) ∣ valLog v (a : K) :=
  by
  obtain ⟨x, h⟩ := RingHom.mem_fieldRange.mp a.property
  change x ^ ((2 : ℕ) ^ n) = (a : K) at h
  rw [← h, valLog_pow]
  exact dvd_mul_right _ _

theorem dyadic_residues_linearIndependent [CharP K 2]
    (v : Valuation K (WithZero (Multiplicative ℤ))) (n : ℕ) {I : Type*} (x : I → K)
    (hx : ∀ i, x i ≠ 0)
    (hSep :
      Pairwise fun i j =>
        valLog v (x i) % ((2 : ℕ) ^ n : ℤ) ≠ valLog v (x j) % ((2 : ℕ) ^ n : ℤ)) :
    LinearIndependent (frobeniusSubfield (K := K) n) x :=
  valuation_residues_linearIndependent _ v _ (fun a _ => frobeniusSubfield_valLog_dvd v n a) x
    hx hSep

end
end U1.Chi
