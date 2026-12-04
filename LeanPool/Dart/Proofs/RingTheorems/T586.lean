/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.QuasiFrobenius.Frobenius
public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.Proofs.RingProperties.P19.Def
public import LeanPool.Dart.Proofs.RingTheorems.T581

/-! # Database of Ring Theory logic entry 000586 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000586`: "ring is local AND ring is quasi-Frobenius ===> ring is subdirectly
irreducible".

Raw DART: `hyps = ring_deduced("has",0,23) AND ring_deduced("has",0,19)`,
`concs = ring_deduced("has",0,178)`. All three properties (`P23` local, `P19` quasi-Frobenius,
`P178` subdirectly irreducible) are `SymmetricRingProperty`s (side code `0`), so this is
`P23 R ∧ P19 R → P178 R` with no sidedness bookkeeping.

## Chain

The bridge lemma is **already formalized**: `T581` (`LOG_000581`, in
`DartLean/Slop/RingTheorems/T581.lean`) proves `P101.left R ∧ P98.left R → P178 R`, i.e.
essential socle + simple socle together imply subdirectly irreducible. So it suffices to produce
both socle facts for a local quasi-Frobenius ring:

* `P19 R` unfolds to `P64.left R ∧ P80.left R` (Noetherian + self-injective); combined with
  Hopkins–Levitzki this is left Artinian (`isArtinianRing_of_P19`, already in
  `DartLean/Slop/RingProperties/P19/Def.lean`), which alone gives **essential** socle
  (`isEssential_socle_of_isArtinianRing`, added to `DartLean/Slop/Socle/Socle.lean` for `T250`
  — DCC alone makes every nonzero left ideal contain a minimal one, hence meet the socle).
* Local + Artinian + self-injective (`P80.left R = Module.Injective R R`, `P19`'s second
  conjunct directly) gives **simple** socle: `1` is then a primitive idempotent, so `_R R` is an
  injective indecomposable, hence uniform, hence its (unique, essential-in-itself) simple
  submodule *is* the socle (`isSimpleModule_socle_of_isLocalRing`, already in
  `DartLean/Slop/QuasiFrobenius/Frobenius.lean`, developed there for the Frobenius-ring socle
    isomorphism). -/
@[dart_ring_theorem]
theorem T586 : P23 R ∧ P19 R → P178 R := by
  rintro ⟨hlocal, hqf⟩
  have : IsLocalRing R := hlocal
  have hart : IsArtinianRing R := isArtinianRing_of_P19 hqf
  have hinj : Module.Injective R R := hqf.2
  exact T581 ⟨isEssential_socle_of_isArtinianRing R, isSimpleModule_socle_of_isLocalRing R hinj⟩

end DartLean
