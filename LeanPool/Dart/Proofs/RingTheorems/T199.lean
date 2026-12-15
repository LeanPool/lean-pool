/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P89.Def
public import LeanPool.Dart.Proofs.RingProperties.P106.Def
public import LeanPool.Dart.Proofs.RingProperties.P83.Def
public import LeanPool.Dart.Proofs.RingProperties.P19.Def
public import LeanPool.Dart.Proofs.QuasiFrobenius.INQuasiFrobenius

/-! # Database of Ring Theory logic entry 000199 -/

@[expose] public section

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- DART `LOG_000199`: *"ring is ACC annihilator on the right AND ring is Ikeda-Nakayama on the
left and right AND ring is co-Hopfian on the right ===> ring is quasi-Frobenius."*

Side codes, transcribed literally: `PROP_000089` (ACC annihilator) and `PROP_000083` (co-Hopfian)
both carry side code `3` ("on the right"), hence `P89.right R` / `P83.right R`; `PROP_000106`
(Ikeda–Nakayama) carries side code `1` (**L&R**), hence the conjunction; `PROP_000019`
(quasi-Frobenius) is symmetric.

**Provenance.**  The rule is Camillo–Nicholson–Yousif, *Ikeda–Nakayama rings*, J. Algebra **226**
(2000), **Corollary 14** (DART's `CITE_000037`), reproduced verbatim as Nicholson–Yousif,
*Quasi-Frobenius Rings*, Cambridge Tracts 158 (2003), **Corollary 6.40**: *"Suppose that `R` is a
left and right IN ring with ACC on right annihilators in which monomorphisms `R_R → R_R` are epic.
Then `R` is quasi-Frobenius."*  "Monomorphisms `R_R → R_R` are epic" is exactly DART's right
co-Hopfian condition `P83.right R`, which unfolds to `∀ x, r(x) = 0 → IsUnit x`.  So the
three-hypothesis form is a real, published theorem and DART records it correctly; no extra
hypothesis is needed.  (The co-Hopfian hypothesis is not decorative: `ℤ` is a commutative
Noetherian two-sided IN ring with ACC on annihilators that is not quasi-Frobenius — N&Y, remark
after Theorem 6.39.)

The proof below is N&Y's own two-step proof of Corollary 6.40:

1. `IkedaNakayama.p82_left_of_IN_of_p89_right_of_p83_right` — **fully proved**: N&Y Theorem 4.27
   (`DartLean/Slop/CSContinuous/QuasiContinuousSemiperfect.lean`) makes `R` a semiperfect ring with
   `J ⊆ Z_r`, and the Mewborn–Winton lemma makes `J` nilpotent, so `R` is semiprimary and in
   particular **left perfect**;
2. `IkedaNakayama.p19_of_p82_left_of_IN` — Theorem 6.39, (5) ⟹ (1), the result shared with
   `T198`, whose chain-condition half `IkedaNakayama.isArtinianRing_of_p82_left_of_IN` is proved
   from N&Y Lemma 4.11 (4) (`DartLean/Slop/QuasiFrobenius/NakayamaKasch.lean`) and N&Y Lemma 6.28 +
   Corollary 6.27 (`DartLean/Slop/Injectivity/AB5Star.lean`).

Both live in `DartLean/Slop/QuasiFrobenius/INQuasiFrobenius.lean`, and both rules are axiom-clean.
-/
@[dart_ring_theorem]
theorem T199 : P89.right R ∧ (P106.left R ∧ P106.right R) ∧ P83.right R → P19 R := by
  rintro ⟨hacc, ⟨hINl, hINr⟩, hcoH⟩
  exact IkedaNakayama.p19_of_p82_left_of_IN
    (IkedaNakayama.p82_left_of_IN_of_p89_right_of_p83_right hINl hINr hacc hcoH) hINl hINr

end DartLean
