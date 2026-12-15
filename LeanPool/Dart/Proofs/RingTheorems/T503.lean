/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P68.Def
public import LeanPool.Dart.Proofs.Completion.AlmostMaximalDomain
public import LeanPool.Dart.Proofs.Valuation.Prufer
public import LeanPool.Dart.Proofs.Modules.VamosFGC
public import LeanPool.Dart.Proofs.RingProperties.P168.Def
public import LeanPool.Dart.Proofs.RingProperties.P169.Def
public import LeanPool.Dart.Proofs.RingTheorems.T294
public import LeanPool.Dart.Proofs.RingTheorems.T532

/-! # Database of Ring Theory logic entry 000503 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000503`: *"ring is almost maximal domain AND ring is Bezout domain on the left or
right `===>` ring is FGC."*

`P68` (Bézout domain) is a plain `RingProperty` carrying DART side code `4`
("on the left or right"), formalized here per repo convention as `P68.left R ∨ P68.right R`.
`P169` (almost maximal domain) and `P168` (FGC) are `commutative_only`
`SymmetricRingProperty`s; since `P169` already forces commutativity, the disjunction collapses
(for a commutative ring `P68.left R ↔ P68.right R`), so the sidedness is harmless.

**Mathematical content.** This is the "almost maximal Bézout domain" case of the
Warfield–Brandal–Wiegand classification of FGC rings (Brandal, *Commutative rings whose finitely
generated modules decompose*, LNM 723; Matlis, *Decomposable modules*, Trans. AMS 125 (1966),
Theorem 5.7).  `Vamos.isFGCRing_of_isHLocal` consumes the *`h`-local + locally almost maximal
valuation* form of the hypothesis, and is assembled from two shared modules:

* `DartLean/Slop/Modules/VamosFGC.lean` — Vámos's reduction of "FGC" to the one-step statement
that every
  quotient `R ⧸ I` has the *faithful-summand* property (Theorem A, (ii) ⟹ (i)), together with
  that property for Bézout domains (the case `I = 0`) and its closure under finite products;
* `DartLean/Slop/Valuation/Kaplansky.lean` — Kaplansky's theorem that an almost maximal valuation
    ring is
  FGC, which supplies the property for the local pieces `R_m ⧸ I R_m`.

The two are glued by the `h`-local decomposition `R ⧸ I ≅ ∏_{m ⊇ I} R_m ⧸ I R_m` of
`DartLean/Slop/CommutativeAlgebra/HLocal.lean`, in `Vamos.hasFaithfulSummand_quotient_of_isHLocal`.

**Where the hypothesis now comes from.**  `P169` is Brandal's "almost maximal ring + domain"
(see its docstring), so neither
`h`-locality nor the shape of the localizations is given for free any more; both are recovered
here, and the Bézout hypothesis — previously only used for Vámos's `I = 0` case — now also does
the work of making the localizations *valuation* rings:

* `isHLocal_of_isLinearlyCompact_quotient` gives `IsHLocal R` (Brandal 2.9, "⟹");
* `valuationRing_localization_atPrime` (fed by `T294.projective_span_singleton`, which makes a
  Bézout domain Prüfer) makes each `R_m` a valuation ring, i.e. supplies `P76.left`;
* `isLinearlyCompact_localization_quotient` makes every `R_m ⧸ K`, `K ≠ 0`, linearly compact,
  which totality upgrades to `CongruenceSolvable` via `congruenceSolvable_of_linearlyCompact`.

Together those three are exactly `IsAlmostMaximalValuation (Localization.AtPrime m)`.
-/
@[dart_ring_theorem]
theorem T503 : P169 R ∧ (P68.left R ∨ P68.right R) → P168 R := by
  rintro ⟨⟨hcomm, hdom, hcomm', hq⟩, hbez⟩
  refine ⟨hcomm, ?_⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have _ : IsDomain R := hdom
  have _ : IsBezout R := by
    rcases hbez with ⟨_, hb⟩ | ⟨_, hb⟩
    · exact hb
    · exact IsBezout.of_bijective (RingEquiv.toOpposite R).symm.toRingHom
        (RingEquiv.toOpposite R).symm.bijective
  -- Almost maximality, in the linear-compactness form the machinery below wants.
  have hlc : ∀ I : Ideal R, I ≠ ⊥ → IsLinearlyCompact (R ⧸ I) (R ⧸ I) := fun I hI ↦
    (p170_left_iff_isLinearlyCompact (R ⧸ I)).mp (hq I hI).2
  have hhl : IsHLocal R := isHLocal_of_isLinearlyCompact_quotient hlc
  -- A Bézout domain is Prüfer, so every `R_m` is a valuation ring.
  have hproj : ∀ I : Ideal R, I.FG → Module.Projective R I := by
    intro I hI
    obtain ⟨a, ha⟩ := (IsBezout.isPrincipal_of_FG I hI).principal
    rw [ha]
    exact T294.projective_span_singleton a
  refine Vamos.isFGCRing_of_isHLocal hhl (fun m hm ↦ ?_)
  let _ : m.IsPrime := hm.isPrime
  have _ : IsDomain (Localization.AtPrime m) :=
    IsLocalization.isDomain_localization m.primeCompl_le_nonZeroDivisors
  have _ : ValuationRing (Localization.AtPrime m) := valuationRing_localization_atPrime hproj m
  have htot : ∀ I J : Ideal (Localization.AtPrime m), I ≤ J ∨ J ≤ I :=
    ideal_total_of_preValuationRing inferInstance
  refine ⟨htot, fun K hK ↦ ?_⟩
  exact congruenceSolvable_of_linearlyCompact (ideal_total_quotient htot K)
    ((p170_left_iff_isLinearlyCompact _).mpr
      (isLinearlyCompact_localization_quotient hhl hlc m hm K hK))

end DartLean
