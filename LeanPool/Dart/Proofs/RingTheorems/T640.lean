/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Socle.MarkovMaxPICore
public import LeanPool.Dart.Proofs.Regular.FisherSniderPrimeFactors

/-! # `T640` — semiprime PI ring: right max ring ↔ strongly π-regular

**Citation** (DaRT `CITE_000745`, for `LOG_000640`): Y. Hirano, *On rings over which
each module has a maximal submodule*, Comm. Algebra **26** (1998) 3435–3445, **Theorem 1**, p. 3439:
a left max ring whose primitive factor rings are Artinian and whose factors by minimal primes have
bounded index is strongly π-regular; p. 3435 notes that PI rings have both properties.  The row is
its left–right mirror.

The semiprime equivalence `T640_semiprime` is V. T. Markov, *On B-rings with a polynomial
identity*, Trudy Sem. Petrovsk. **7** (1981) 232–238; Engl. transl. J. Soviet Math. **31** (1985)
3238–3242, **Theorem 1.5**, (1) ↔ (6): for a semiprime PI ring, right max ↔ `aᵐ ∈ aᵐ⁺¹R` with a
uniform `m`.  Also stated as A. A. Tuganbaev, *Rings Close to Regular*, Kluwer (2002), Exercise
26.15(2).

**Proof.**  `⟹`: a right max ring satisfies Markov's condition (4) (centres of semiprime images
are von Neumann regular; no PI needed, `MarkovMaxPI.centerRegularQuot_of_P148_right`), and (4)
gives strong π-regularity (`MarkovMaxPICore.coreSPR`, Markov Lemma 2.7).  `←`: strong
π-regularity gives (4) (`centerRegularQuot_of_P45`), and (4) gives right max
(`MarkovMaxPICore.coreMax`, Markov Lemma 2.5, applied to `Rᵐᵒᵖ`).  The core replaces Markov's
Azumaya/Artin–Procesi step (Lemma 2.4) by Rowen's theorem and Formanek central coordinates.

**Generalization.**  None in the statement.  The proof also gives left max, i.e. all of
`P148.right`, `P148.left`, `P45`, `P46` are equivalent for semiprime PI rings
(`MarkovMaxPI.P148_right_iff_left_of_semiprime_of_core`, `T100101`).  The `⟹` direction
holds without semiprimeness (`T640`, DART `LOG_000640`). -/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

/-- **T640_semiprime**: a semiprime (`PROP_000011`) PI (`PROP_000051`) ring is a right max ring
(`PROP_000148` right) iff it is strongly π-regular (`PROP_000045`). -/
theorem T640_semiprime :
    P51 R ∧ P11 R ∧ P148.right R ↔ P51 R ∧ P11 R ∧ P45 R :=
  and_congr_right_iff.mpr fun hPI => and_congr_right_iff.mpr fun hsp =>
    MarkovMaxPI.P148_right_iff_P45_of_core MarkovMaxPICore.coreMax MarkovMaxPICore.coreSPR hsp
    hPI

/-- DART `LOG_000640`: a PI (`PROP_000051`) right max ring
(`PROP_000148` right) is strongly π-regular (`PROP_000045`) — no semiprimeness needed.  Cited to
Hirano 1998, Theorem 1 (see the module docstring).

Proof: each prime factor `R ⧸ P` is prime (hence semiprime, `T29`), PI (`P51.P51_of_surjective`)
    and
right max (`MarkovMaxPI.P148_right_of_surjective`), so strongly π-regular by `T640_semiprime`;
    then
J. W. Fisher and R. L. Snider, *On the von Neumann regularity of rings with regular prime factor
rings*, Pacific J. Math. **54** (1974) 135–144, **Theorem 2.1** (also
Tuganbaev, *Rings Close to Regular*, Theorem 23.2) lifts strong π-regularity from all prime
factors to `R` (`FisherSnider.P45_of_forall_isPrimeIdeal`).  The converse fails without
semiprimeness (e.g. `k[x₁, x₂, …]/(xᵢ²)`: commutative, zero-dimensional, but its nil
maximal ideal is not T-nilpotent), so this is one direction only. -/
@[dart_ring_theorem]
theorem T640 :
    P51 R ∧ P148.right R → P45 R :=
  fun ⟨hPI, hmax⟩ => by
  refine FisherSnider.P45_of_forall_isPrimeIdeal fun P hP => ?_
  obtain ⟨_, h9⟩ := MarkovMaxPI.quotient_of_isPrimeIdeal hP
  exact ((and_congr_right_iff.mp (and_congr_right_iff.mp T640_semiprime (P51.P51_of_surjective _
    P.ringCon.mk'_surjective hPI)) (T29 h9))).mp
    (MarkovMaxPI.P148_right_of_surjective _ P.ringCon.mk'_surjective hmax)

/-- Left–right mirror of `T640` (`LOG_000640` is `symmetric: false`): a PI left max
ring is strongly π-regular. -/
theorem T640_of_P51_left (hPI : P51 R) (hmax : P148.left R) : P45 R := by
  refine (SymmetricRingProperty.symmetric_iff' R P45).mpr ((fun _x0 _x1 => T640 (R := Rᵐᵒᵖ)
    ⟨_x0, _x1⟩)
    ((SymmetricRingProperty.symmetric_iff' R P51).mp hPI) ?_)
  exact P148.well_defined (RingEquiv.opOp R) hmax

end DartLean
