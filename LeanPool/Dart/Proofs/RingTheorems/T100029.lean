/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Radicals.PrimeRadical
public import LeanPool.Dart.Proofs.RingProperties.P11.Def

/-! # Database of Ring Theory logic entry 100029 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- **A ring is semiprime iff its prime radical vanishes** (Lam, *A First Course in Noncommutative
Rings*, Definition (10.13) and Proposition (10.16)(1) ↔ (2), pp. 158–159).  This is the content of
`T100029` below, stated for the `TwoSidedIdeal` rather than for its carrier.

* `→` is the cheap direction: if `a * R * a = 0` then `SNil a 1`, so `mem_of_snil` puts `a` in
  every prime two-sided ideal, i.e. in `primeRadical R = ⊥`.  No m-systems needed.
* `←` is Lam (10.10) + (10.11)(1) ⟹ (3): it runs the m-system construction of
  `exists_isMSystem_of_semiprime` (`DartLean/Slop/Radicals/MSystem.lean`), Zorn for a prime
    disjoint from
  it, and a second Zorn to drop to a minimal prime. -/
theorem primeRadical_eq_bot_iff_P11 : primeRadical R = ⊥ ↔ P11 R := by
  dsimp only [P11]
  constructor
  · intro h a ha
    have hmem : a ∈ primeRadical R :=
      mem_primeRadical.mpr fun P hP => mem_of_snil hP 1 a (fun r => ha r)
    rw [h] at hmem
    simpa using hmem
  · intro h
    refine le_antisymm (fun x hx => ?_) bot_le
    have hzero : x = 0 :=
      eq_zero_of_semiprime_of_mem_minimalPrimes h fun Q hQ => mem_primeRadical.mp hx Q hQ.1
    simpa using hzero

/-- *"ring is semiprime `<==>` has prime radical `$\{0\}$`."*

**Why it is worth adding.** No rule anywhere in DaRT's base mentions `SUBSET_000011` (prime
radical), and the column has three rows in the whole database against 104 for the Jacobson radical.
140 rings are recorded semiprime and exactly one of them carries a prime-radical row, so the rule
fills **139 new cells** with no clashes.

**Citation — searched for, and found; this is *not* a definitional unfolding.**  DaRT words
`PROP_000011` as *"no nonzero nilpotent right ideals"* and `SUBSET_000011` as *"the intersection of
all prime ideals"*, two visibly different statements; the passage between them is Lam's
(10.16) (1) ↔ (2) ↔ (3) ↔ (4), resting on (10.9) (the elementwise `aRa ⊆ 𝔞 → a ∈ 𝔞` form used as
`P11`'s Lean definition), (10.10) (every n-system contains an m-system through any of its points)
and (10.13) (`Nil_* R` is the intersection of the primes).  `CITE.yaml` therefore points at
`PUB_000002` (= Lam, *A First Course in Noncommutative Rings*, already DaRT's own publication
record) rather than carrying `citation: []`.

Concretely, the `←` direction below is Lam (10.10)+(10.11)(1)⟹(3) — it needs the m-system
construction of `exists_isMSystem_of_semiprime` (`DartLean/Slop/Radicals/MSystem.lean`, Lam
    (10.16)'s
Proposition 10.16 / Lemma 10.10 argument), Zorn for a prime disjoint from it, and a second Zorn to
drop to a minimal prime.  That is a genuine theorem, not a restatement.

**Strengthening.** Already stated as the natural `↔` (`variety: 1`, matching `LOG_000482`/`485`),
so there is nothing left to strengthen: both readings — "semiprime ⟹ radical is `{0}`" and
"radical is `{0}` ⟹ semiprime" — are proved.  Note the `→` direction is the cheap one
(`mem_of_snil` at depth `1`: `a * R * a = 0` puts `a` in every prime) and needs no m-systems.

**Sides.** `P11` is a `SymmetricRingProperty` and `primeRadical` is an intersection of *two-sided*
ideals, so no sidedness question arises; the DaRT row is `symmetric: true`, matching.

Stated on the *carrier*, so that the two sides are literally DaRT's own atoms:
`ring_subset_deduced("$\{0\}$",11)` on the left and `ring_deduced("has",0,11)` on the right, read
as an `↔` because the row is `variety: 1`. -/
@[dart_ring_theorem]
theorem T100029 : (primeRadical R : Set R) = {0} ↔ P11 R := by
  have hbot : ((⊥ : TwoSidedIdeal R) : Set R) = {0} := by
    ext x
    simp
  rw [← primeRadical_eq_bot_iff_P11, ← hbot, SetLike.coe_set_eq]

end DartLean
