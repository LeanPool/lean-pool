/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P167.Def
public import LeanPool.Dart.Proofs.RingProperties.P168.Def
public import LeanPool.Dart.Proofs.Valuation.FGCStructure

/-! # Database of Ring Theory logic entry 000504 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000504`: *"ring is torch `===>` ring is FGC."*

`PROP_000167` ⟹ `PROP_000168`, both side code `0`, both `commutative_only` and `symmetric`,
so the commutativity witness is passed straight through and no sidedness is involved.

**Mathematical content.**  This is the third and deepest case of the Vámos–Brandal–Wiegand
classification of FGC rings (Vámos, *The decomposition of finitely generated modules and
fractionally self-injective rings*, J. London Math. Soc. (2) **16** (1977), Theorems A and B;
Shores–Wiegand, J. Algebra **32** (1974), DART's own citation, is where the ring class was
discovered).  The proof is assembled from three shared modules:

* `DartLean/Slop/Modules/VamosFGC.lean` — Vámos's Theorem A, (ii) ⟹ (i): FGC follows from the
  *faithful-summand* property (his Lemma 11) for every quotient `R ⧸ I`;
* `DartLean/Slop/Valuation/Torch.lean` — the torch case of Lemma 11: `P` is a waist, so the zero
    ideal is
  irreducible and the total quotient ring `Q(R)` is local, Bézout, hence a valuation ring, and it
  is a localization of an `R_m`, hence almost maximal (Gill's Lemma 2,
  `DartLean/Slop/Valuation/GillLocalization.lean`) and — not being a domain, as `P ≠ 0` is
    nilpotent —
  maximal (Gill's Proposition 1), so self-injective;
* the *waist* dichotomy splits the quotients of `R`: `I ⊆ P` gives another torch ring, and
  `P ⊆ I` gives a quotient of the `h`-local domain `R ⧸ P`, handled by the `h`-local
  decomposition (`DartLean/Slop/CommutativeAlgebra/HLocal.lean`) plus Kaplansky's theorem
  (`DartLean/Slop/Valuation/Kaplansky.lean`) — the same route as `T503`. -/
@[dart_ring_theorem]
theorem T504 : P167 R → P168 R := by
  rintro ⟨hcomm, hnotlocal, ⟨P, hP, hPmin, hP0, hPuni, hPh⟩, hbez, hlocR⟩
  refine ⟨hcomm, ?_⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsBezout R := hbez
  have hloc : ∀ (m : Ideal R) (hm : m.IsMaximal),
      letI : m.IsPrime := hm.isPrime
      IsAlmostMaximalValuation (Localization.AtPrime m) := by
    intro m hm
    let : m.IsPrime := hm.isPrime
    exact DartLean.Torch.IsAlmostMaximalValuationRing.isAlmostMaximalValuation (hlocR m hm)
  exact Torch.isFGCRing hP hPmin hPuni hP0 hPh.2 hloc

end DartLean
