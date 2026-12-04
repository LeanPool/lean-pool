/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P3.Def
public import LeanPool.Dart.RingProperties.P64.Def
public import LeanPool.Dart.Proofs.RingProperties.P9.Def
public import LeanPool.Dart.Proofs.RingProperties.P75.Def
public import LeanPool.Dart.Proofs.ChainConditions.Goldie
public import LeanPool.Dart.Proofs.Socle.VRing

/-! # Database of Ring Theory logic entry 000409 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- **Goldie's regular element theorem, in the form `T409` needs it.**

*If `R` is prime and left Noetherian, then every nonzero two-sided ideal `I` contains a
left-regular element* (an element `c` with `x * c = 0 → x = 0`).

This is the mirror of the step Michler & Villamayor take in the proof of their Lemma 3.1
(J. Algebra **25** (1973) 185-201, p. 189): *"Each two-sided ideal `A ≠ 0` of `Rᵢ` is an essential
right ideal of `Rᵢ`. By Theorem 3.9 of [7] there exists a regular element `c` of `Rᵢ` in `A`."*
Their `[7]` is A. W. Goldie, *Semi-prime rings with maximum conditions*, Proc. London Math. Soc.
**10** (1960) 201-220.

Both halves now live in `DartLean/Slop/ChainConditions/Goldie.lean`:

* `DartLean.Goldie.isEssential_of_prime` — in a prime ring a nonzero two-sided ideal is essential
  as a left ideal;
* `DartLean.Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing` — **Goldie's
  theorem**: in a semiprime left Goldie (here: left Noetherian) ring an essential left ideal
  contains a regular element.  Note the conclusion delivers a *two-sidedly* regular `c`; only the
  left half is used here. -/
private theorem exists_leftRegular_mem_of_prime_isNoetherian
    (hnoeth : IsNoetherianRing R)
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    {I : TwoSidedIdeal R} {a : R} (haI : a ∈ I) (ha0 : a ≠ 0) :
    ∃ c ∈ I, ∀ x : R, x * c = 0 → x = 0 := by
  have hIne : TwoSidedIdeal.asIdeal I ≠ ⊥ := fun h =>
    ha0 (by simpa [h] using TwoSidedIdeal.mem_asIdeal.mpr haI)
  have hess : IsEssential (TwoSidedIdeal.asIdeal I) :=
    Goldie.isEssential_of_prime hprime
      (fun b hb r => TwoSidedIdeal.mem_asIdeal.mpr
        (I.mul_mem_right _ _ (TwoSidedIdeal.mem_asIdeal.mp hb))) hIne
  obtain ⟨c, hcI, hcreg⟩ :=
    Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing
      (Goldie.semiprime_of_prime hprime) hnoeth hess
  exact ⟨c, TwoSidedIdeal.mem_asIdeal.mp hcI, hcreg.2⟩

/-- DART `LOG_000409`: *"ring is Noetherian on the right AND ring is V ring on the right AND ring
is prime `===>` ring is simple."*

**Citation.** DART's own chain is `LOG_000409 → CITE_000025 → PUB_000015`, i.e. C. Faith,
*Lectures on Injective Modules and Quotient Rings* (Springer LNM 49), **p. 130** — *not*
Michler–Villamayor, which earlier versions of this file asserted. The mathematics below follows
G. Michler and O. Villamayor, *On rings whose simple modules are injective*, J. Algebra **25**
(1973) 185–201: Corollary 2.2 (every one-sided ideal of a V ring is idempotent), Lemma 2.3(a)
(`R = R c R` for regular `c`) and Lemma 3.1 (the Goldie step), all mirrored to the left.

**Sidedness.** `P64` (Noetherian) and `P75` (V ring) both carry DART side code `3` ("on the
right"), mirrored consistently to `.left`.  `P9` (prime) and `P3` (simple) are
`SymmetricRingProperty`s.

**Extra hypothesis `[Nontrivial R]` (DART discrepancy).**  The rule as stated in DART is *false
for the zero ring*.  `P9` as formalized (`∀ a b, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0`) holds
vacuously in `R = 0`, as do `P64` and `P75`; but `P3 = IsSimpleRing R` requires
`IsSimpleOrder (TwoSidedIdeal R)`, which entails `⊥ ≠ ⊤` and hence `Nontrivial R`.  The usual
textbook definition of a *prime ring* excludes the zero ring, so the discrepancy is in DART's
(and this repo's) `PROP_000009`, not in the rule's mathematics.

`[Nontrivial R]` is the only added hypothesis (see above).
The Goldie step is `DartLean/Slop/ChainConditions/Goldie.lean`; the V-ring input and the passage
    from a regular
element to simplicity are Michler-Villamayor 2.2/2.3(a) in `DartLean/Slop/Socle/VRing.lean`. -/
@[dart_ring_theorem]
theorem T409 [Nontrivial R] : P64.left R ∧ P75.left R ∧ P9 R → P3 R := by
  dsimp [P64, P75, P9, P3, RingProperty.left]
  rintro ⟨hnoeth, hV, hprime⟩
  refine ⟨⟨fun I => ?_⟩⟩
  rcases eq_or_ne I ⊥ with h | h
  · exact Or.inl h
  refine Or.inr ?_
  -- `I ≠ ⊥` gives a nonzero element.
  obtain ⟨a, haI, ha0⟩ : ∃ a ∈ I, a ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (TwoSidedIdeal.ext fun x => ⟨fun hx => by simpa using hc x hx, fun hx => by
      simpa using (by simpa using hx : x = 0) ▸ I.zero_mem⟩)
  -- Goldie: `I` contains a left-regular element.
  obtain ⟨c, hcI, hcreg⟩ :=
    exists_leftRegular_mem_of_prime_isNoetherian hnoeth hprime haI ha0
  -- Michler–Villamayor 2.3(a), mirrored: `1 ∈ I`.
  have h1 : (1 : R) ∈ TwoSidedIdeal.asIdeal I :=
    one_mem_of_leftRegular_of_vRing hV
      (fun x hx r => TwoSidedIdeal.mem_asIdeal.mpr
        (I.mul_mem_right x r (TwoSidedIdeal.mem_asIdeal.mp hx)))
      (TwoSidedIdeal.mem_asIdeal.mpr hcI) hcreg
  exact I.eq_top (TwoSidedIdeal.mem_asIdeal.mp h1)

end DartLean
