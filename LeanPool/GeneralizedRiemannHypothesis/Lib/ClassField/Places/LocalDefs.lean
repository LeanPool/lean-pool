/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
public import LeanPool.GeneralizedRiemannHypothesis.Lib.ClassField.GaloisCohomology.CyclicClass
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.Analysis.OstrowskiTaussky

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

Part of: Local class field theory: invariant of the Brauer group, Artin map, norms, tame symbol
(known result; see Lib.ClassField.Local.ArtinMapAtPlace).

Part of: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols, Herbrand quotient
(known result; see Lib.ClassField.GaloisCohomology.CyclicNorm).

This file: Definitions: uniformiser, order, cyclotomic character, local invariant, local Artin map,
chosen place. -/

@[expose] public section

namespace GRH

noncomputable section

open NumberField Units


variable {Γ K Ω} [Group Γ] [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω] (A :
  ValuationSubring Ω) [TopologicalSpace Γ]

/-- The element π of K is a uniformiser for A: an x in K has A-valuation below 1 exactly when
its valuation is at most that of π. -/
def IsUniformiser π := ∀ x, valuationVia K A x < 1 ↔ valuationVia K A x ≤ valuationVia K A π

/-- For a subgroup H of Γ, the intermediate field of Ω/K consisting of the elements fixed by H. -/
abbrev fixedFieldOf [IsProGalois Γ K Ω] (H : Subgroup Γ) : IntermediateField K Ω :=
  FixedPoints.intermediateField H

section

variable (Ω) [IsTopologicalGroup Γ] (χ : QZChar Γ)

/-- The cyclotomic character modulo N: the homomorphism Γ → (ℤ/N)^× giving the action of Γ on
the N-th roots of unity in Ω. -/
def cycCharMod N [NeZero N] [HasEnoughRootsOfUnity Ω N] := (modularCyclotomicCharacter
  Ω (HasEnoughRootsOfUnity.natCard_rootsOfUnity Ω N)).comp (MulSemiringAction.toRingAut Γ Ω)

/-- A continuous character χ : Γ → ℚ/ℤ as a group homomorphism to ℚ/ℤ written multiplicatively. -/
def QZChar.toHom := MonoidHom.mk' (Multiplicative.ofAdd <| χ.val ·) χ.property.2

/-- The kernel of a continuous character χ : Γ → ℚ/ℤ, as a subgroup of Γ. -/
abbrev QZChar.ker := (toHom χ).ker

/-- The homomorphism induced by the continuous character χ on the topological abelianisation of
Γ, with values in ℚ/ℤ written multiplicatively. -/
def QZChar.abelianLift : TopologicalAbelianization Γ →* Multiplicative QZ := QuotientGroup.lift _
  (toHom χ) (closure_minimal (Group.Abelianization.commutator_le_ker _)
    ⟨χ.property.1.isOpen_preimage {0}ᶜ ⟨⟩⟩)

variable (Γ)

/-- The homomorphism from K^× to the Γ-invariants of Ω^× (both written additively) induced by
the map K → Ω. -/
def DiscreteUnits.ofBase [SMulCommClass Γ K Ω] : Additive Kˣ →+ (@unitsRep Γ Ω _ _ _).invariants :=
  .codRestrict (map (algebraMap K Ω)).toAdditive _ fun _ _ ↦ ext (smul_algebraMap ..)

variable (K) {Ω}

/-- The number of elements of the residue field of the valuation ring of K induced by A (zero if
infinite). -/
abbrev residueCard := Nat.card (IsLocalRing.ResidueField (valRingBelow K A))

/-- The order normalised on K: a chosen additive f : Ω^× → ℚ with n f(x) = a exactly when x^n
and π^a have equal valuation, for uniformisers π of K. -/
def ordRat := Classical.epsilon fun f : DiscreteUnits Ω →+ ℚ ↦ ∀ π : Kˣ, IsUniformiser A π.val →
  ∀ x (n : ℕ) (a : ℤ), A.valuation x.toMul ^ n = valuationVia K A π ^ a ↔ n * f x = a

/-- Property of an additive b: ℚ/ℤ → H²(Γ, Ω^×): it is injective, and (χ, w) = n·b(χ(φ)) for
unramified χ, Frobenius φ and invariant w of integer order n. -/
def IsClassOfInv (b : QZ →+ H2 (@unitsRep Γ Ω _ _ _)) := (⇑b).Injective ∧ ∀ χ,
  (∀ g ∈ inertiaGroup Γ A, χ.val g = 0) → ∀ φ, IsFrob A (residueCard K A) φ → ∀ w (n : ℤ),
  ordRat K A w.val = n → cyclicClass _ χ w = n • b (χ.val φ)

/-- A chosen additive map ℚ/ℤ → H²(Γ, Ω^×) with the property `IsClassOfInv`; for a local field it
sends r to the class of invariant r. -/
def classOfInv := Classical.epsilon (IsClassOfInv Γ K A)

/-- The homomorphism f : L^× → Γ^ab satisfies χ(f x) = −inv(δχ ∪ x) for all characters χ and all
x, inv the local invariant; for L = K, the local Artin map. -/
def IsLocalArtin {L} [Field L] [Algebra L Ω] [SMulCommClass Γ L Ω] (f :
  Lˣ →* TopologicalAbelianization Γ) := ∀ χ x, classOfInv Γ K A
  (QZChar.abelianLift χ (f x)).toAdd = -cyclicClass _ χ (DiscreteUnits.ofBase _ Ω (.ofMul x))

end

variable (Γ) [IsProGalois Γ K Ω] [NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

/-- The local Artin map at v: a chosen homomorphism from K_v^× to the abelianised decomposition
group of A with χ(Art x) = −inv(χ, x) for all χ and x ∈ K^×. -/
def localArtin := Classical.epsilon fun f : (v.adicCompletion K)ˣ →* _ ↦
  IsLocalArtin (decompGroup Γ A) (fixedFieldOf (decompGroup Γ A)) A
    (f.comp (map (algebraMap K _).toMonoidHom))

/-- For a finite prime v of the number field K, a chosen valuation subring of Ω lying over v. -/
def placeOver [Algebra K GRH.Ω] : ClosurePlace := Classical.epsilon (IsPlaceOver · v)

end

end GRH
