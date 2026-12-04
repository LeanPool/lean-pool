/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P24.Def
public import LeanPool.Dart.RingProperties.P78.Def
public import LeanPool.Dart.Proofs.RingProperties.P101.Def
public import LeanPool.Dart.Proofs.ChainConditions.PFSemilocal
public import LeanPool.Dart.Proofs.QuasiFrobenius.PFRing

/-! # Database of Ring Theory logic entry 000086 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000086`: *"ring is pseudo-Frobenius on the right `<==>` ring is essential socle on
the right **and** ring is self-injective on the right **and** ring is semilocal."*

`PROP_000078` (pseudo-Frobenius), `PROP_000101` (essential socle) and `PROP_000080`
(self-injective) all carry DART side code `3` ("on the right") and are recorded
`symmetric: false`, so each is spelled `.left` per this repo's left-handed convention
(the rule is stated uniformly on one side, so mirroring every occurrence at once is exactly
DART's statement read in a mirror). `PROP_000024` (semilocal) has side code `0` and is a
`SymmetricRingProperty`, so it appears unsuffixed.

Unfolded, `P78.left R` is `Module.Injective R R ∧ P103.left R` (left self-injective and finitely
cogenerated as a left module over itself), so the content of the rule is:

* `⟹` *essential socle*: `essSocle_of_finitelyCogenerated`
    (`DartLean/Slop/Modules/FinitelyCogenerated.lean`);
* `⟹` *semilocal*: a left self-injective finitely cogenerated ring is **semiperfect**
  (`isSemiperfectRing_of_injective_of_finitelyCogenerated`, Nicholson's theorem in
  `DartLean/Slop/QuasiFrobenius/PFRing.lean`), and semiperfect rings are semilocal by definition
  (`isSemisimpleRing_quotient_jacobson_iff_isArtinianRing`);
* `←` semilocal makes `R` orthogonally finite, so left self-injectivity gives **finite left
  uniform dimension** (`hasFiniteUniformDimension_of_injective_of_semilocal`), whence `Soc(_R R)`
  is finitely generated (`fg_socle_of_hasFiniteUniformDimension`); a finitely generated
  *essential* socle is exactly finite cogeneration — that is `T212` (Anderson–Fuller, *Rings and
  Categories of Modules*, 10.7).

**Fidelity to DART.** Nicholson–Yousif, *Quasi-Frobenius Rings*, CUP 2003, Theorem 1.56
(Azumaya–Kato–Osofsky–Utumi), condition (4) reads *self-injective + **semiperfect** + essential
socle*, which looks stronger than DART's "semilocal".  DART is nevertheless right, and Lam says so
in as many words: *Lectures on Modules and Rings*, GTM 189, (19.25)(5) states the condition as
"`R` is right self-injective, **semiperfect (or just semilocal)**, and `Soc(R_R) ⊆ᵉ R_R`".  The
reason is that under left self-injectivity `R` is semiregular by Utumi's theorem
(`isSemiregularRing_of_injective`), hence semipotent, so idempotents lift modulo `J(R)`
(`idempotentsLiftModJacobson_of_isSemipotentRing`) and semilocal upgrades to semiperfect for free.
This file never uses that upgrade — the `←` direction only needs semilocality, via orthogonal
finiteness. (Original source:
Osofsky, *A generalization of quasi-Frobenius rings*, J. Algebra **4** (1966) 373–387.) -/
@[dart_ring_theorem]
theorem T86 : P78.left R ↔ P101.left R ∧ P80.left R ∧ P24 R := by
  dsimp only [P78, P80, RingProperty.left, SymmetricRingProperty.coe_apply]
  constructor
  · rintro ⟨hsi, hfc⟩
    refine ⟨essSocle_of_finitelyCogenerated hfc, hsi, ?_⟩
    -- `R` is semiperfect (Nicholson), and a semiperfect ring is semilocal.
    exact isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mp
      (isSemiperfectRing_of_injective_of_finitelyCogenerated hsi hfc).1
  · rintro ⟨hess, hsi, hsl⟩
    refine ⟨hsi, ?_⟩
    -- Semilocal + self-injective bounds the uniform dimension, hence bounds the socle …
    have hfg : (Ring.socle R).FG :=
      fg_socle_of_hasFiniteUniformDimension
        (hasFiniteUniformDimension_of_injective_of_semilocal hsi hsl)
    -- … and a finitely generated essential socle is exactly finite cogeneration (`T212`).
    exact T212.mpr ⟨hess, hfg⟩

end DartLean
