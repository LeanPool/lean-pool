/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P67.Def
public import LeanPool.Dart.Proofs.RingProperties.P166.Def
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import LeanPool.Dart.RingProperties.P76.Def

/-! ### Auxiliary predicates for `PROP_000167` ("torch")

DART's definition of a torch chains four other properties: uniserial (`PROP_000076`),
maximal valuation ring (`PROP_000164`), almost maximal valuation ring (`PROP_000165`) and
h-local domain (`PROP_000166`). Bezout (`P67`) and h-local (`P166`'s `IsHLocal`) are
imported; the other two are restated locally in the `Torch` namespace. -/

@[expose] public section

universe u

namespace DartLean



namespace Torch

/-- `PROP_000076` for a commutative ring: the ideals are linearly ordered. (Same predicate
as `P76.left`, restated here to keep this file self-contained.) -/
def IsUniserial (A : Type u) [CommRing A] : Prop := ∀ I J : Ideal A, I ≤ J ∨ J ≤ I

/-- The congruence half of `PROP_000164` ("maximal valuation ring"): every pairwise
soluble system of congruences `x ≡ r i mod J i` has a simultaneous solution. Pairwise
solubility of the `i`-th and `j`-th congruence is exactly `r i - r j ∈ J i ⊔ J j`. -/
def IsMaximalCongruence (A : Type u) [CommRing A] : Prop :=
  ∀ (ι : Type u) (r : ι → A) (J : ι → Ideal A),
    (∀ i j, r i - r j ∈ J i ⊔ J j) → ∃ x : A, ∀ i, x - r i ∈ J i

/-- `PROP_000164`, "maximal valuation ring": a commutative uniserial ring in which every
pairwise soluble system of congruences has a simultaneous solution. -/
def IsMaximalValuationRing (A : Type u) [CommRing A] : Prop :=
  IsUniserial A ∧ IsMaximalCongruence A

/-- `PROP_000165`, "almost maximal valuation ring": a commutative uniserial ring `A` such
that `A ⧸ I` is a maximal valuation ring for every nonzero ideal `I`. -/
def IsAlmostMaximalValuationRing (A : Type u) [CommRing A] : Prop :=
  IsUniserial A ∧ ∀ I : Ideal A, I ≠ ⊥ → IsMaximalValuationRing (A ⧸ I)

/-- `PROP_000166`, "h-local domain": a commutative domain in which every nonzero ideal is
contained in only finitely many maximal ideals and every nonzero prime is contained in a
unique maximal ideal — i.e. `P166`'s predicate verbatim.

`IsHLocal` restricts the finiteness clause to ideals that are additionally `≠ ⊤` (DART says
"nontrivial ideal", the literature says "nonzero ideal"), but that is the same condition:
no maximal ideal contains `⊤`, so the `I = ⊤` instance is vacuous. See `isHLocal_iff` and
`IsHLocal.finite_maximal` in `P166/Def.lean` for the unrestricted form. -/
def IsHLocalDomain (A : Type u) [CommRing A] : Prop := IsDomain A ∧ IsHLocal A

section Transfer

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The localizations at corresponding primes are isomorphic. -/
noncomputable def localizationAtPrimeEquiv (φ : R ≃+* S) (Q : Ideal S) [Q.IsPrime]
    [(Q.comap (φ : R →+* S)).IsPrime] :
    Localization.AtPrime (Q.comap (φ : R →+* S)) ≃+* Localization.AtPrime Q :=
  IsLocalization.ringEquivOfRingEquiv (M := (Q.comap (φ : R →+* S)).primeCompl) _ _ φ
    (RingEquiv.map_primeCompl_comap_eq φ Q)

end Transfer

/-- `PROP_000167`'s five conditions, for a commutative ring `R`:

1. `R` is not local;
2. `R` has a unique minimal prime `P` (i.e. a prime contained in every prime) which is
   nonzero and uniserial as an `R`-module — the `R`-submodules of `↥P` are exactly the
   ideals of `R` contained in `P`, so "uniserial module" is spelled out as: any two ideals
   below `P` are comparable;
3. `R ⧸ P` is an h-local domain;
4. `R` is Bezout (`IsBezout R`, which is `P67.left R`);
5. `R` localized at every maximal ideal is an almost maximal valuation ring. -/
def IsTorch (R : Type u) [CommRing R] : Prop :=
  ¬ IsLocalRing R ∧
  (∃ P : Ideal R, P.IsPrime ∧ (∀ Q : Ideal R, Q.IsPrime → P ≤ Q) ∧ P ≠ ⊥ ∧
      (∀ I J : Ideal R, I ≤ P → J ≤ P → I ≤ J ∨ J ≤ I) ∧ IsHLocalDomain (R ⧸ P)) ∧
  IsBezout R ∧
  ∀ M : Ideal R, ∀ _ : M.IsMaximal, IsAlmostMaximalValuationRing (Localization.AtPrime M)

end Torch

section

universe v v' w

namespace Torch

/-- Heterogeneous transfer of `Torch.IsUniserial` along a ring isomorphism; `IsUniserial A`
unfolds definitionally to `P76`'s raw predicate, so this is `DartLean.P76.transfer`. -/
theorem IsUniserial.of_ringEquiv' {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (h : IsUniserial R) : IsUniserial S :=
  DartLean.P76.transfer φ h

/-- Heterogeneous transfer of `Torch.IsMaximalCongruence` along a ring isomorphism `φ : R ≃+* S`,
where `R` and `S` may live in different universes. Same shrinking argument as
`DartLean.CongruenceSolvable.of_ringEquiv'`. -/
theorem IsMaximalCongruence.of_ringEquiv' {R : Type v} {S : Type v'} [CommRing R] [CommRing S]
    (φ : R ≃+* S) (h : IsMaximalCongruence R) : IsMaximalCongruence S := by
  intro ι r J hpair
  let f : ι → Ideal R × R := fun i => (Ideal.comap (φ : R →+* S) (J i), φ.symm (r i))
  have hpair' : ∀ p q : Set.range f, p.val.2 - q.val.2 ∈ p.val.1 ⊔ q.val.1 := by
    intro p q
    choose g hg using fun t : Set.range f => t.property
    have hfg : f (g p) = p.val := hg p
    have hfg' : f (g q) = q.val := hg q
    have hsup : Ideal.comap (φ : R →+* S) (J (g p) ⊔ J (g q))
        = Ideal.comap (φ : R →+* S) (J (g p)) ⊔ Ideal.comap (φ : R →+* S) (J (g q)) :=
      φ.idealComapOrderIso.map_sup (J (g p)) (J (g q))
    have hmem : φ.symm (r (g p)) - φ.symm (r (g q)) ∈
        Ideal.comap (φ : R →+* S) (J (g p) ⊔ J (g q)) := by
      rw [Ideal.mem_comap]
      simpa using hpair (g p) (g q)
    rw [hsup] at hmem
    rwa [show p.val.2 = φ.symm (r (g p)) from (congrArg Prod.snd hfg).symm,
      show q.val.2 = φ.symm (r (g q)) from (congrArg Prod.snd hfg').symm,
      show p.val.1 = Ideal.comap (φ : R →+* S) (J (g p)) from (congrArg Prod.fst hfg).symm,
      show q.val.1 = Ideal.comap (φ : R →+* S) (J (g q)) from (congrArg Prod.fst hfg').symm]
  obtain ⟨x₀, hx₀⟩ := h (Set.range f) (fun p => p.val.2) (fun p => p.val.1) hpair'
  refine ⟨φ x₀, fun i => ?_⟩
  have hmemi : x₀ - (⟨f i, ⟨i, rfl⟩⟩ : Set.range f).val.2 ∈ (⟨f i, ⟨i, rfl⟩⟩ : Set.range f).val.1 :=
    hx₀ ⟨f i, ⟨i, rfl⟩⟩
  have hmem : x₀ - φ.symm (r i) ∈ Ideal.comap (φ : R →+* S) (J i) := hmemi
  rw [Ideal.mem_comap] at hmem
  simpa using hmem

/-- Heterogeneous transfer of `Torch.IsMaximalValuationRing`. -/
theorem IsMaximalValuationRing.of_ringEquiv' {R : Type v} {S : Type v'} [CommRing R] [CommRing S]
    (φ : R ≃+* S) (h : IsMaximalValuationRing R) : IsMaximalValuationRing S :=
  ⟨IsUniserial.of_ringEquiv' φ h.1, IsMaximalCongruence.of_ringEquiv' φ h.2⟩

theorem comap_ne_bot' {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S) {I : Ideal S}
    (hI : I ≠ ⊥) : I.comap (φ : R →+* S) ≠ ⊥ := by
  intro hbot
  apply hI
  have := congrArg (Ideal.map (φ : R →+* S)) hbot
  rwa [Ideal.map_comap_of_surjective (φ : R →+* S) φ.surjective, Ideal.map_bot] at this

/-- Heterogeneous transfer of `Torch.IsAlmostMaximalValuationRing`, without pinning `R` and `S`
to a shared universe (same argument as `IsAlmostMaximalValuationRing.of_ringEquiv`). -/
theorem IsAlmostMaximalValuationRing.of_ringEquiv' {R S : Type*} [CommRing R] [CommRing S]
    (φ : R ≃+* S) (h : IsAlmostMaximalValuationRing R) : IsAlmostMaximalValuationRing S := by
  refine ⟨IsUniserial.of_ringEquiv' φ h.1, fun I hI ↦ ?_⟩
  exact IsMaximalValuationRing.of_ringEquiv'
    (Ideal.quotientEquiv (I.comap (φ : R →+* S)) I φ
      (Ideal.map_comap_of_surjective (φ : R →+* S) φ.surjective I).symm)
    (h.2 _ (comap_ne_bot' φ hI))

/-- Heterogeneous transfer of `Torch.IsHLocalDomain`. -/
theorem IsHLocalDomain.of_ringEquiv' {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (h : IsHLocalDomain R) : IsHLocalDomain S :=
  ⟨φ.isDomain_iff.mp h.1, h.2.of_ringEquiv' φ⟩

/-- Heterogeneous restatement of `Torch.localizationAtPrimeEquiv`. -/
noncomputable def localizationAtPrimeEquiv' {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (Q : Ideal S) [Q.IsPrime] [(Q.comap (φ : R →+* S)).IsPrime] :
    Localization.AtPrime (Q.comap (φ : R →+* S)) ≃+* Localization.AtPrime Q :=
  IsLocalization.ringEquivOfRingEquiv (M := (Q.comap (φ : R →+* S)).primeCompl) _ _ φ
    (RingEquiv.map_primeCompl_comap_eq φ Q)

/-- Heterogeneous transfer of `Torch.IsTorch` along a ring isomorphism `φ : R ≃+* S`, without
pinning `R` and `S` to a shared universe. -/
theorem IsTorch.of_ringEquiv' {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (h : IsTorch R) : IsTorch S := by
  obtain ⟨hloc, ⟨P, hPp, hPmin, hP0, hPuni, hPh⟩, hbez, hlocal⟩ := h
  refine ⟨?_, ⟨P.map (φ : R →+* S), ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro hS
    have : IsLocalRing S := hS
    have : Nontrivial R := φ.toEquiv.nontrivial
    exact hloc (IsLocalRing.of_surjective' (φ.symm : S →+* R) φ.symm.surjective)
  · exact Ideal.map_isPrime_of_equiv (φ : R ≃+* S) (I := P)
  · intro Q hQ
    have hQ' : (Q.comap (φ : R →+* S)).IsPrime := Ideal.comap_isPrime _ _
    exact Ideal.map_le_iff_le_comap.mpr (hPmin _ hQ')
  · intro hbot
    apply hP0
    have := congrArg (Ideal.comap (φ : R →+* S)) hbot
    rwa [Ideal.comap_map_of_bijective (φ : R →+* S) φ.bijective,
      Ideal.comap_bot_of_injective (φ : R →+* S) φ.injective] at this
  · intro I J hI hJ
    have hI' : I.comap (φ : R →+* S) ≤ P := by
      rw [← Ideal.comap_map_of_bijective (φ : R →+* S) φ.bijective (I := P)]
      exact Ideal.comap_mono hI
    have hJ' : J.comap (φ : R →+* S) ≤ P := by
      rw [← Ideal.comap_map_of_bijective (φ : R →+* S) φ.bijective (I := P)]
      exact Ideal.comap_mono hJ
    rcases hPuni _ _ hI' hJ' with hle | hle
    · exact Or.inl ((Ideal.comap_le_comap_iff_of_surjective
        (φ : R →+* S) φ.surjective I J).mp hle)
    · exact Or.inr ((Ideal.comap_le_comap_iff_of_surjective
        (φ : R →+* S) φ.surjective J I).mp hle)
  · exact IsHLocalDomain.of_ringEquiv' (Ideal.quotientEquiv P (P.map (φ : R →+* S)) φ rfl) hPh
  · exact IsBezout.of_bijective (φ : R →+* S) φ.bijective
  · intro M hM
    have hMm : M.IsMaximal := hM
    have hMc : (M.comap (φ : R →+* S)).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective (φ : R →+* S) φ.surjective
    have hMcp : (M.comap (φ : R →+* S)).IsPrime := hMc.isPrime
    exact IsAlmostMaximalValuationRing.of_ringEquiv' (localizationAtPrimeEquiv' φ M)
      (hlocal _ hMc)

end Torch

/-- `PROP_000167`, "torch". DART marks it `commutative_only` and `symmetric`, so
commutativity is wrapped existentially and the symmetry comes from
`SymmetricRingProperty.ofCommRingProperty`. -/
@[dart_property]
def P167 : SymmetricRingProperty := .ofCommRingProperty
  Torch.IsTorch
  DartLean.Torch.IsTorch.of_ringEquiv'

/-- `P167` is invariant under `ULift`. -/
theorem P167.ulift_iff : RingPropertyULifts.{v, w} P167 P167 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hc, hp⟩
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcR : IsMulCommutative R := ULift.ringEquiv.toMulEquiv.surjective.isMulCommutative
    let : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcR, DartLean.Torch.IsTorch.of_ringEquiv' ULift.ringEquiv hp⟩
  · rintro ⟨hc, hp⟩
    let : CommRing R := IsMulCommutative.instCommRing
    have hcU : IsMulCommutative (ULift.{w} R) :=
      ULift.ringEquiv.symm.toMulEquiv.surjective.isMulCommutative
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcU, DartLean.Torch.IsTorch.of_ringEquiv' ULift.ringEquiv.symm hp⟩

end

end DartLean
