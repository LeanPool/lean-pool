/-
Copyright (c) 2023 Hu Yongle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hu Yongle
-/
module

public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Measurability.Init

/-!
# LeanPool.Neukirch.ExtensionOfDedekindDomains

Imported Lean Pool material for `LeanPool.Neukirch.ExtensionOfDedekindDomains`.
-/

@[expose] public section

open IsDedekindDomain Algebra UniqueFactorizationMonoid Ideal.IsDedekindDomain Multiset
  Module

attribute [local instance] Ideal.Quotient.field

namespace Ideal

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
variable [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]

/-- In a Dedekind domain, the largest exponent `n` with `I ≤ P ^ n` is the multiplicity of the
prime `P` in `I`. -/
theorem sSup_le_pow_eq_multiplicity [IsDedekindDomain S] {I P : Ideal S} [hP : P.IsPrime]
    (hP0 : P ≠ ⊥) (hI : I ≠ ⊥) : sSup {n : ℕ | I ≤ P ^ n} = multiplicity P I := by
  have hfinite : FiniteMultiplicity P I :=
    FiniteMultiplicity.of_prime_left (prime_of_isPrime hP0 hP) hI
  simp_rw [← dvd_iff_le, hfinite.pow_dvd_iff_le_multiplicity]
  exact csSup_Iic

/-- Multiplicativity of `Ideal.ramificationIdx` in a tower of Dedekind domains, for primes lying
over each other. -/
theorem ramificationIdx_algebra_tower_of_liesOver [IsDedekindDomain S] [IsDedekindDomain T]
    (p : Ideal R) (P : Ideal S) (Q : Ideal T) [P.IsPrime] [Q.IsPrime] [P.LiesOver p]
    [Q.LiesOver P] (hf0 : map (algebraMap R S) p ≠ ⊥) (hfg : map (algebraMap R T) p ≠ ⊥) :
    Q.ramificationIdx R = P.ramificationIdx R * Q.ramificationIdx S := by
  have : Q.LiesOver p := LiesOver.trans Q P p
  have hQ0 : Q ≠ ⊥ := ne_bot_of_le_ne_bot hfg (map_le_of_le_comap (Q.over_def p).le)
  rw [ramificationIdx_eq_multiplicity p Q hfg, IsScalarTower.algebraMap_eq R S T, ← map_map,
    multiplicity_map_eq_ramificationIdx_mul P Q hQ0, ← ramificationIdx_eq_multiplicity p P hf0,
    mul_comm]

/-- Multiplicativity of the ramification index in a tower of Dedekind domains, stated with the
hypotheses used by the Hilbert ramification development. The ideal `p` need not lie under `P`, so
the ramification index of `P` over `p` is written as the largest `n` with `p S ≤ P ^ n`. -/
theorem ramificationIdx_algebra_tower_of_eq [IsDedekindDomain S] [IsDedekindDomain T]
    {p : Ideal R} {P : Ideal S} {Q : Ideal T} [hpm : IsPrime P] [hqm : IsPrime Q]
    (hf0 : map (algebraMap R S) p ≠ ⊥) (hg0 : map (algebraMap S T) P ≠ ⊥)
    (hfg : map (algebraMap R T) p ≠ ⊥) (hp0 : P ≠ ⊥) (hq0 : Q ≠ 0)
    (hg : P = comap (algebraMap S T) Q) :
    sSup {n : ℕ | map (algebraMap R T) p ≤ Q ^ n} =
      sSup {n : ℕ | map (algebraMap R S) p ≤ P ^ n} *
        sSup {n : ℕ | map (algebraMap S T) P ≤ Q ^ n} := by
  have : Q.LiesOver P := ⟨hg⟩
  rw [sSup_le_pow_eq_multiplicity hq0 hfg, sSup_le_pow_eq_multiplicity hp0 hf0,
    sSup_le_pow_eq_multiplicity hq0 hg0, IsScalarTower.algebraMap_eq R S T, ← map_map,
    multiplicity_map_eq_ramificationIdx_mul P Q hq0, ← ramificationIdx_eq_multiplicity P Q hg0,
    mul_comm]

/-- The quotient-dimension tower law retains the former inertia-degree formula even when the
ideal upstairs is not prime, where the residue-field inertia degree is zero. -/
theorem quotient_finrank_algebra_tower_of_eq {p : Ideal R} {P : Ideal S} {I : Ideal T}
    [IsMaximal p] [IsMaximal P] (hp : p = comap (algebraMap R S) P)
    (hP : P = comap (algebraMap S T) I) :
    let : P.LiesOver p := ⟨hp⟩
    let : I.LiesOver P := ⟨hP⟩
    let : I.LiesOver p := LiesOver.trans I P p
    Module.finrank (R ⧸ p) (T ⧸ I) =
      Module.finrank (R ⧸ p) (S ⧸ P) * Module.finrank (S ⧸ P) (T ⧸ I) := by
  let : P.LiesOver p := ⟨hp⟩
  let : I.LiesOver P := ⟨hP⟩
  let : I.LiesOver p := LiesOver.trans I P p
  let : IsScalarTower (R ⧸ p) (S ⧸ P) (T ⧸ I) :=
    IsScalarTower.of_algebraMap_eq fun x => Quot.inductionOn x fun r => by
      change Ideal.Quotient.mk I (algebraMap R T r) =
        Ideal.Quotient.mk I (algebraMap S T (algebraMap R S r))
      rw [IsScalarTower.algebraMap_apply R S T]
  exact (Module.finrank_mul_finrank (R ⧸ p) (S ⧸ P) (T ⧸ I)).symm

variable (R) in
/-- Multiplicativity of the inertia degree in a tower of Dedekind domains, stated with the
hypotheses used by the Hilbert ramification development. -/
theorem inertiaDeg_algebra_tower_of_eq {P : Ideal S} {I : Ideal T}
    (hP : P = comap (algebraMap S T) I) : I.inertiaDeg R =
    P.inertiaDeg R * I.inertiaDeg S :=
  letI : I.LiesOver P := ⟨hP⟩
  inertiaDeg_tower P I

/-- The decomposition of a prime in a tower is `Nonsplit` when there is a unique prime above. -/
class Nonsplit {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : Ideal R) : Prop where
  /-- There is at most one maximal ideal lying over `p`. -/
  nonsplit : ∀ P : Ideal S, P.IsMaximal → p = comap f P →
    ∀ Q : Ideal S, Q.IsMaximal → p = comap f Q → P = Q

end Ideal
