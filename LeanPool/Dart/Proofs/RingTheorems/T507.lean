/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.RingProperties.P64.Def
public import LeanPool.Dart.RingProperties.P8.Def
public import LeanPool.Dart.Proofs.Completion.AlmostMaximalDomain
public import LeanPool.Dart.Proofs.RingProperties.P169.Def
public import LeanPool.Dart.Proofs.RingTheorems.T532
public import LeanPool.Dart.Proofs.Dimension.ClassicalKrullDimension
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.DedekindDomain.Dvr

/-! # T507: a Dedekind domain is an almost maximal domain

Dedekind domain is almost maximal domain: Artinian + linearly ordered ideals ⟹ CongruenceSolvable,
Krull dim ≤ 1 finiteness.
-/

@[expose] public section

universe u

namespace DartLean

section Comm

variable {R : Type u} [CommRing R]

/-- Over a ring whose ideal lattice is linearly ordered *and* Artinian, every pairwise-solvable
system of congruences is solvable: the family `b : ι → Ideal A` has a **least** member `b i₀`
(DCC gives a minimal one, totality upgrades minimal to least), and then `x = r i₀` solves the
whole system, because `r i₀ - r i ∈ b i₀ + b i = b i` by the pairwise solution of `{i₀, i}`.

Compare `congruenceSolvable_of_linearlyCompact` (`T532`), which needs the same totality but
takes linear compactness as input; here the Artinian hypothesis replaces it, and no finite
subsystem bookkeeping is required. -/
theorem congruenceSolvable_of_isArtinianRing_of_total {A : Type u} [CommRing A]
    [IsArtinianRing A] (htot : ∀ I J : Ideal A, I ≤ J ∨ J ≤ I) : CongruenceSolvable A := by
  intro ι b r hpair
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, fun i => (hι.false i).elim⟩
  obtain ⟨J₀, ⟨i₀, rfl⟩, hmin⟩ :=
    (wellFounded_lt (α := Ideal A)).has_min (Set.range b) ⟨b (Classical.arbitrary ι), ⟨_, rfl⟩⟩
  have hle : ∀ i, b i₀ ≤ b i := by
    intro i
    rcases htot (b i₀) (b i) with h | h
    · exact h
    · exact (lt_or_eq_of_le h).elim (fun hlt => absurd hlt (hmin _ ⟨i, rfl⟩)) fun heq => heq.ge
  refine ⟨r i₀, fun i => ?_⟩
  obtain ⟨x, hx₀, hxi⟩ := hpair i₀ i
  have hrw : r i₀ - r i = -(x - r i₀) + (x - r i) := by rw [neg_sub, sub_add_sub_cancel]
  rw [hrw]
  exact add_mem (neg_mem (hle i hx₀)) hxi

/-- In a Noetherian domain of Krull dimension `≤ 1`, the quotient by a nonzero ideal is Artinian:
every prime minimal over `I ≠ ⊥` is itself nonzero, hence maximal, so `A ⧸ I` has Krull dimension
`0` (`Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal`) and Hopkins–Levitzki
(`IsNoetherianRing.isArtinianRing_of_krullDimLE_zero`) applies. -/
theorem isArtinianRing_quotient_of_krullDimLE_one {A : Type u} [CommRing A] [IsNoetherianRing A]
    [NoZeroDivisors A] [Ring.KrullDimLE 1 A] {I : Ideal A} (hI : I ≠ ⊥) :
    IsArtinianRing (A ⧸ I) := by
  have : Ring.KrullDimLE 0 (A ⧸ I) :=
    Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.mpr fun J hJ =>
      hJ.1.1.isMaximal_of_ne_bot fun h0 => hI (le_bot_iff.mp (h0 ▸ hJ.1.2))
  exact IsNoetherianRing.isArtinianRing_of_krullDimLE_zero

/-- Same hypotheses: a nonzero ideal of a Noetherian domain of Krull dimension `≤ 1` lies in only
finitely many maximal ideals, since `m ↦ Ideal.map (Quotient.mk I) m` embeds those maximal ideals
into the maximal ideals of the Artinian ring `A ⧸ I` (`IsArtinianRing.setOfPred_isMaximal_finite`),
with `Ideal.comap` as a retraction. This is `IsHLocal`'s finiteness clause. -/
theorem finite_setOf_isMaximal_ge_of_krullDimLE_one {A : Type u} [CommRing A] [IsNoetherianRing A]
    [NoZeroDivisors A] [Ring.KrullDimLE 1 A] {I : Ideal A} (hI : I ≠ ⊥) :
    {m : Ideal A | m.IsMaximal ∧ I ≤ m}.Finite :=
  haveI : IsArtinianRing (A ⧸ I) := isArtinianRing_quotient_of_krullDimLE_one hI
  finite_setOf_isMaximal_ge_of_quotient I (IsArtinianRing.setOfPred_isMaximal_finite _)

/-- A discrete valuation ring is an almost maximal valuation ring (`P165`'s predicate): its
ideals are linearly ordered because it is a `PreValuationRing`, and each quotient by a nonzero
ideal is a *finite* chain of ideals — Artinian by
`isArtinianRing_quotient_of_krullDimLE_one` — hence congruence-solvable. -/
theorem isAlmostMaximalValuation_of_isDiscreteValuationRing (A : Type u) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] : IsAlmostMaximalValuation A := by
  have htot : ∀ I J : Ideal A, I ≤ J ∨ J ≤ I := ideal_total_of_preValuationRing inferInstance
  refine ⟨htot, fun I hI => ?_⟩
  have : IsArtinianRing (A ⧸ I) := isArtinianRing_quotient_of_krullDimLE_one hI
  exact congruenceSolvable_of_isArtinianRing_of_total (ideal_total_quotient htot I)

/-- A field is an almost maximal valuation ring, vacuously: its only ideals are `⊥` and `⊤`, so
the lattice is a chain and the only nonzero ideal is `⊤`, whose quotient is the zero ring. -/
theorem isAlmostMaximalValuation_of_isField {A : Type u} [CommRing A] (h : IsField A) :
    IsAlmostMaximalValuation A := by
  let _ : Field A := h.toField
  refine ⟨fun I J => I.eq_bot_or_top.elim (fun hI => Or.inl (hI ▸ bot_le))
      fun hI => Or.inr (hI ▸ le_top), fun I hI => ?_⟩
  have : Subsingleton (A ⧸ I) :=
    Ideal.Quotient.subsingleton_iff.mpr (I.eq_bot_or_top.resolve_left hI)
  exact fun ι b r _ => ⟨0, fun i => by
    rw [show (0 : A ⧸ I) - r i = 0 from Subsingleton.elim _ _]; exact zero_mem _⟩

/-- **`LOG_000507` with `= 1` weakened to `≤ 1`.**

A commutative Noetherian domain of Krull dimension `≤ 1` is an almost maximal domain (`P169`):
for `I ≠ 0` the quotient `R ⧸ I` is Artinian
(`isArtinianRing_quotient_of_krullDimLE_one`), and an Artinian ring is linearly compact
(`isLinearlyCompact_of_isArtinianRing`), which is exactly `P174`'s "maximal ring" clause.

Note what is *not* needed: normality.  Normality is what would make every localization an almost
maximal *valuation* ring, a strictly stronger condition — see
`almostMaximalValuation_localization_of_isIntegrallyClosed` below. -/
theorem T507_of_ringKrullDim_le_one (hnoeth : IsNoetherianRing R) (hdom : IsDomain R)
    (hd : ringKrullDim R ≤ 1) : P169 R := by
  have _ : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hd
  have _ := hnoeth
  have _ := hdom
  refine ⟨inferInstance, hdom, inferInstance, fun I hI ↦ ⟨inferInstance, ?_⟩⟩
  have _ : IsArtinianRing (R ⧸ I) := isArtinianRing_quotient_of_krullDimLE_one hI
  exact (p170_left_iff_isLinearlyCompact (R ⧸ I)).mpr isLinearlyCompact_of_isArtinianRing

/-- **Normality upgrades `T507` to almost maximal *valuation* localizations.**

For a Noetherian normal domain of Krull dimension `≤ 1` — i.e. a Dedekind domain in Mathlib's
convention, which admits fields — every `Localization.AtPrime m` is an almost maximal *valuation*
ring.  Without integral closedness this fails (`R89_not_isAlmostMaximalValuation_localization`),
although such a ring is still an almost maximal domain (`P169`).

* `IsDedekindDomain R` is assembled from the hypotheses exactly as in `T512`.
* For `m ≠ ⊥` maximal, `Localization.AtPrime m` is a DVR
  (`IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain`), hence an almost maximal
  valuation ring by `isAlmostMaximalValuation_of_isDiscreteValuationRing`.  The remaining case
  `m = ⊥` occurs only when `R` is a field (`Ring.isField_iff_maximal_bot`), where
  `Ideal.primeCompl ⊥` consists of units and `IsLocalization.atUnits` identifies
  `Localization.AtPrime ⊥` with `R` itself.

Dimension `≥ 2` breaks it: `ℚ[X, Y]` is a Noetherian normal domain, but `(X)` and `(Y)` remain
incomparable in `Localization.AtPrime (X, Y)`.  Not formalized. -/
theorem almostMaximalValuation_localization_of_isIntegrallyClosed (hnoeth : IsNoetherianRing R)
    (hdom : IsDomain R) (hic : IsIntegrallyClosed R) (hd : ringKrullDim R ≤ 1)
    (m : Ideal R) (hm : m.IsMaximal) :
    letI : m.IsPrime := hm.isPrime
    IsAlmostMaximalValuation (Localization.AtPrime m) := by
  have hKD : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hd
  have hdim1 : Ring.DimensionLEOne R :=
    ⟨fun hp0 hpp => Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hKD _ hp0 hpp⟩
  have hded : IsDedekindDomain R :=
    (isDedekindDomain_iff R (FractionRing R)).mpr
      ⟨hdom, hnoeth, hdim1, (isIntegrallyClosed_iff (FractionRing R)).mp hic⟩
  have hmp : m.IsPrime := hm.isPrime
  by_cases hm0 : m = ⊥
  · subst hm0
    have hfield : IsField R := Ring.isField_iff_maximal_bot.mpr hm
    have H : Ideal.primeCompl (⊥ : Ideal R) ≤ IsUnit.submonoid R := fun x hx =>
      isUnit_iff_exists_inv.mpr (hfield.mul_inv_cancel (by simpa using hx))
    exact DartLean.IsAlmostMaximalValuation.of_ringEquiv'
      (IsLocalization.atUnits R (Ideal.primeCompl (⊥ : Ideal R))
        (S := Localization.AtPrime (⊥ : Ideal R)) H).toRingEquiv
      (isAlmostMaximalValuation_of_isField hfield)
  · have : IsDiscreteValuationRing (Localization.AtPrime m) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hm0 _
    exact isAlmostMaximalValuation_of_isDiscreteValuationRing _

/-- `T507` over `[CommRing R]`, with Mathlib's `ringKrullDim`.

**The rule is true exactly as recorded** — all the work is in `T507_of_ringKrullDim_le_one`,
which additionally weakens `ringKrullDim R = 1` to `≤ 1`.

**Hypothesis audit:**

* `ringKrullDim R = 1` **can be weakened to `≤ 1`** — proved, as
  `T507_of_ringKrullDim_le_one`.  The dimension-`0` case is `R` a field, where the only nonzero
  ideal is `⊤` and its quotient is the zero ring, vacuously linearly compact.
* Noetherianness is **not** droppable: `ℤBar`, the ring of all algebraic integers, is an integrally
  closed Bézout domain of Krull dimension `1` in which `2` lies in infinitely many maximal
  ideals, so `ℤBar ⧸ (2)` is not semilocal and hence not linearly compact
  (`finite_setOf_isMaximal_of_isLinearlyCompact`).  Not formalized.
* `P1` (commutative) is carried as an explicit conjunct only to mirror DART's `hyps` literally;
  it is supplied by the ambient `[CommRing R]`. -/
theorem T507_comm :
    (P1 R ∧ (P64.left R ∨ P64.right R) ∧ P8 R ∧ ringKrullDim R = 1) → P169 R := by
  rintro ⟨hcomm, hnoeth, hdom, hd⟩
  exact T507_of_ringKrullDim_le_one
    (hnoeth.elim id fun h =>
      (RingProperty.left_iff_right_of_isMulCommutative (P := P64) hcomm).mpr h)
    hdom hd.le

end Comm

section Ring

variable {R : Type u} [Ring R]

/-- DART `LOG_000507`: *"ring is commutative AND ring is Noetherian on the left or right AND
ring is domain AND has Krull dimension (classical) 1 `===>` ring is almost maximal domain."*

Stated over `[Ring R]` with `ringClassicalKrullDim`, DART's classical Krull dimension. The ring is
commutative by `P1`; there `ringClassicalKrullDim` is Mathlib's `ringKrullDim`
(`ringClassicalKrullDim_eq_ringKrullDim`), which reduces this to `T507_comm`. -/
@[dart_ring_theorem]
theorem T507 :
    (P1 R ∧ (P64.left R ∨ P64.right R) ∧ P8 R ∧ ringClassicalKrullDim R = 1) → P169 R := by
  rintro ⟨hcomm, hnoeth, hdom, hd⟩
  let : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  exact T507_comm
    ⟨hcomm, hnoeth, hdom, (ringClassicalKrullDim_eq_ringKrullDim R).symm.trans hd⟩

end Ring

end DartLean
