/-
Copyright (c) 2026 Guanghao Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guanghao Li
-/
module

public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RamificationInertia.Basic

/-!
# The fundamental identity over a finite set of primes

Mathlib's `Ideal.sum_ramification_inertia_eq_finrank` states the fundamental identity
`∑ e · f = [L : K]` for `Ideal.ramificationIdx` and `Ideal.inertiaDeg`, summed over the subtype
`p.primesOver S`.  The rest of this development sums over the finite set
`IsDedekindDomain.primesOverFinset`, so this file transports the identity to that form and
records the resulting bound `e ≤ [L : K]` for a single prime.  It also compares the ramification
index with the largest exponent `n` such that `p S ≤ P ^ n`.
-/

@[expose] public section

open Module

namespace Ideal

section Exponent

variable {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain S] [Algebra R S]
  (p : Ideal R) (P : Ideal S) [P.IsPrime] [P.LiesOver p]

private theorem finiteMultiplicity_map (hmap : p.map (algebraMap R S) ≠ ⊥) :
    FiniteMultiplicity P (p.map (algebraMap R S)) :=
  have hP : P ≠ ⊥ := ne_bot_of_le_ne_bot hmap (map_le_of_le_comap (P.over_def p).le)
  FiniteMultiplicity.of_prime_left (prime_of_isPrime hP inferInstance) hmap

/-- An exponent `n` with `p S ≤ P ^ n` is at most the ramification index of `P`. -/
theorem le_ramificationIdx_of_map_le_pow (hmap : p.map (algebraMap R S) ≠ ⊥) {n : ℕ}
    (hn : p.map (algebraMap R S) ≤ P ^ n) : n ≤ P.ramificationIdx R := by
  rw [IsDedekindDomain.ramificationIdx_eq_multiplicity p P hmap]
  exact (finiteMultiplicity_map p P hmap).le_multiplicity_of_pow_dvd (dvd_iff_le.mpr hn)

/-- For a prime `P` over `p` in a Dedekind domain, the largest exponent `n` with `p S ≤ P ^ n` is
the ramification index of `P`. -/
theorem sSup_map_le_pow_eq_ramificationIdx (hmap : p.map (algebraMap R S) ≠ ⊥) :
    sSup {n : ℕ | p.map (algebraMap R S) ≤ P ^ n} = P.ramificationIdx R := by
  rw [IsDedekindDomain.ramificationIdx_eq_multiplicity p P hmap]
  simp_rw [← dvd_iff_le, (finiteMultiplicity_map p P hmap).pow_dvd_iff_le_multiplicity]
  exact csSup_Iic

end Exponent

variable {R S : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
  (K L : Type*) [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
  [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L] [IsScalarTower R S L]
  [IsScalarTower R K L]

/-- The fundamental identity `∑ e · f = [L : K]` for the ramification index and
inertia degree, summed over the finite set of primes above a nonzero maximal ideal `p`. -/
theorem sum_ramificationIdx'_mul_inertiaDeg' {p : Ideal R} [p.IsMaximal] (hp0 : p ≠ ⊥) :
    ∑ P ∈ IsDedekindDomain.primesOverFinset p S, P.ramificationIdx R * P.inertiaDeg R =
      finrank K L := by
  classical
  rw [IsFractionRing.finrank_eq R K S L, ← sum_ramification_inertia_eq_finrank p S,
    Finset.sum_subtype (IsDedekindDomain.primesOverFinset p S)
      (fun P => IsDedekindDomain.mem_primesOverFinset_iff hp0 S (P := P))]

/-- The ramification index of a prime above a nonzero maximal ideal is bounded by
the degree of the extension of fraction fields. -/
theorem ramificationIdx'_le_finrank {p : Ideal R} [p.IsMaximal] (hp0 : p ≠ ⊥) (P : Ideal S)
    [hP₁ : P.IsPrime] [hP₂ : P.LiesOver p] : P.ramificationIdx R ≤ finrank K L := by
  classical
  have hP : P ∈ IsDedekindDomain.primesOverFinset p S :=
    (IsDedekindDomain.mem_primesOverFinset_iff hp0 S).mpr ⟨hP₁, hP₂⟩
  rw [← sum_ramificationIdx'_mul_inertiaDeg' (S := S) K L hp0, ← Finset.add_sum_erase _ _ hP]
  exact le_trans (Nat.le_mul_of_pos_right _ (P.inertiaDeg_pos R)) (Nat.le_add_right _ _)

end Ideal
