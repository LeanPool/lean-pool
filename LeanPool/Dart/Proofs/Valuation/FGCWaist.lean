/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Valuation.GillLocalFGC
public import LeanPool.Dart.Proofs.Valuation.FGCDecomposition
public import LeanPool.Dart.Proofs.ChainConditions.GoldieDimension
public import LeanPool.Dart.Proofs.CommutativeAlgebra.HLocal
public import LeanPool.Dart.Proofs.RingProperties.P167.Def

/-! # Waists, `h`-locality, and the local structure of an FGC ring

Kernel 2 of the FGC classification (`IsFGCFactor.of_isFGCRing_of_unique_minimalPrime`), together
with the two published inputs it needs — **Vámos's Lemmas 9 and 12**.

* `IsFGCRing.isAlmostMaximalValuation_localization` — **Shores–Wiegand, Corollary 1.2**: every
  localization of an FGC ring is an almost maximal valuation ring.  This is now unconditional:
  it is `isFGCRing_of_isLocalization` composed with Gill's theorem
  (`isAlmostMaximalValuation_of_isFGCRing`, `DartLean/Slop/Valuation/GillLocalFGC.lean`).
* `Torch.isAlmostMaximalValuationRing_of_isAlmostMaximalValuation` — the converse of
  `Torch.IsAlmostMaximalValuationRing.isAlmostMaximalValuation`, so `PROP_000165` and
  `PROP_000167`'s local clause say literally the same thing.
* `IsFGCRing.le_or_ge_of_isPrime_le_maximal` — **Shores–Wiegand, Lemma 3.1** (= Stephenson,
  *Modules whose lattice of submodules is distributive*, Proc. LMS **28** (1974), Prop. 2.1): in
  an arithmetical ring a prime contained in the Jacobson radical is a **waist**.
* `IsFGCRing.finite_maximal_of_ne_bot` — clause (c) of "almost maximal Bézout domain": a nonzero
  ideal of an FGC domain lies in only finitely many maximal ideals.  This is exactly how
  Brandal–Wiegand 1978 (p. 199) derive it, from kernel 1 applied to `A ⧸ J`.
* `IsFGCRing.isHLocal_of_isDomain` — an FGC domain is `h`-local.
* `IsFGCRing.le_total_of_le_minimalPrime` — **Vámos, Lemma 9** (p. 214): an FGC ring with a unique
  minimal prime has Goldie dimension `1`, so that minimal prime is uniserial.  Proved in the
  `UniformFGC` namespace below (see the section header there).
* `IsFGCRing.existsUnique_maximal_of_isDomain` — **Vámos, Lemma 12** (p. 218): a nonzero prime of
  an FGC domain lies in a unique maximal ideal.  Proved from Lemma 9 by localizing at
  `A ∖ (M ∪ N)`, where `P` *does* sit in the Jacobson radical.
-/

@[expose] public section

universe u

namespace DartLean



section Localization

/-- **Shores–Wiegand, *Rings whose finitely generated modules are direct sums of cyclics*,
J. Algebra **32** (1974), Corollary 1.2**: every localization of an FGC ring at a prime is an
almost maximal valuation ring.

Shores–Wiegand quote Gill for this; the repository now has Gill's theorem
(`isAlmostMaximalValuation_of_isFGCRing`), so this is unconditional. -/
theorem IsFGCRing.isAlmostMaximalValuation_localization {A : Type u} [CommRing A]
    (hA : IsFGCRing A) (m : Ideal A) [m.IsPrime] :
    IsAlmostMaximalValuation (Localization.AtPrime m) :=
  isAlmostMaximalValuation_of_isFGCRing
    (isFGCRing_of_isLocalization hA m.primeCompl (Localization.AtPrime m))

end Localization

namespace Torch

/-- The two spellings of "pairwise solvable" agree: `r i - r j ∈ b i ⊔ b j` produces a common
solution of the `i`-th and `j`-th congruence, namely `r i - p` for `r i - r j = p + q`. -/
theorem _root_.DartLean.CongruenceSolvable.isMaximalCongruence {A : Type u} [CommRing A]
    (h : CongruenceSolvable A) : IsMaximalCongruence A := by
  intro ι r J hpair
  refine h ι J r fun i j => ?_
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp (hpair i j)
  refine ⟨r i - p, ?_, ?_⟩
  · rw [sub_sub_cancel_left]
    exact neg_mem hp
  · have hrw : r i - p - r j = q := by rw [sub_right_comm, ← hpq]; ring
    rw [hrw]
    exact hq

/-- Uniseriality passes to quotients. -/
theorem IsUniserial.quotient {A : Type u} [CommRing A] (h : IsUniserial A) (I : Ideal A) :
    IsUniserial (A ⧸ I) := by
  intro J K
  rcases h (J.comap (Ideal.Quotient.mk I)) (K.comap (Ideal.Quotient.mk I)) with hle | hle
  · exact Or.inl ((Ideal.comap_le_comap_iff_of_surjective _
      Ideal.Quotient.mk_surjective J K).mp hle)
  · exact Or.inr ((Ideal.comap_le_comap_iff_of_surjective _
      Ideal.Quotient.mk_surjective K J).mp hle)

/-- The converse of `IsAlmostMaximalValuationRing.isAlmostMaximalValuation`: `PROP_000165` and
`PROP_000167`'s "almost maximal valuation ring" clause are the same condition. -/
theorem isAlmostMaximalValuationRing_of_isAlmostMaximalValuation {A : Type u} [CommRing A]
    (h : IsAlmostMaximalValuation A) : IsAlmostMaximalValuationRing A :=
  ⟨h.1, fun I hI => ⟨IsUniserial.quotient h.1 I, (h.2 I hI).isMaximalCongruence⟩⟩

end Torch

section Waist

variable {A : Type u} [CommRing A]

/-- **Shores–Wiegand, Lemma 3.1** (= Stephenson, Proc. LMS **28** (1974), Proposition 2.1): in an
arithmetical ring, a prime ideal contained in the Jacobson radical is a **waist** — it is
comparable with every ideal.

Stated for an FGC ring, whose localizations at maximal ideals are valuation rings
(`ideal_total_of_isFGCRing` applied to `isFGCRing_of_isLocalization`).  The proof is
Shores–Wiegand's: given `x ∈ I \ P`, at every maximal `m` the element `x` stays outside `P A_m`
(because `P` is prime and disjoint from `A \ m`), so the valuation ring `A_m` forces
`P A_m ≤ x A_m`; hence `P ≤ (x)` locally and so globally. -/
theorem IsFGCRing.le_or_ge_of_isPrime_le_maximal (hA : IsFGCRing A) {P : Ideal A}
    (hP : P.IsPrime) (hPJ : ∀ m : Ideal A, m.IsMaximal → P ≤ m) (I : Ideal A) :
    P ≤ I ∨ I ≤ P := by
  classical
  by_cases hIP : I ≤ P
  · exact Or.inr hIP
  refine Or.inl ?_
  obtain ⟨x, hxI, hxP⟩ := IsConcreteLE.not_le_iff_exists.mp hIP
  have hsub : P ≤ Ideal.span ({x} : Set A) := by
    intro p hp
    refine mem_of_forall_mem_satAt fun m hm _ => ?_
    have : m.IsPrime := hm.isPrime
    set L := Localization.AtPrime m with hL
    have hdisj : Disjoint ((m.primeCompl : Submonoid A) : Set A) (P : Set A) :=
      Set.disjoint_left.mpr fun a ha haP => ha (hPJ m hm haP)
    have hxPL : algebraMap A L x ∉ P.map (algebraMap A L) := by
      intro hc
      have hcomap : (P.map (algebraMap A L)).comap (algebraMap A L) = P :=
        IsLocalization.under_map_of_isPrime_disjoint m.primeCompl L hP hdisj
      exact hxP (hcomap ▸ (Ideal.mem_comap.mpr hc))
    have hLfgc : IsFGCRing L := isFGCRing_of_isLocalization hA m.primeCompl L
    rcases ideal_total_of_isFGCRing hLfgc (P.map (algebraMap A L))
        (Ideal.span ({algebraMap A L x} : Set L)) with hle | hle
    · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hle (Ideal.mem_map_of_mem _ hp))
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.mk'_surjective m.primeCompl (S := L) c
      -- `p / 1 = (a / s) * (x / 1)`, so `s * p` and `a * x` agree after clearing a denominator
      have hspec : IsLocalization.mk' L a s * algebraMap A L (s : A) = algebraMap A L a :=
        IsLocalization.mk'_spec L a s
      have heq : algebraMap A L ((s : A) * p) = algebraMap A L (a * x) := by
        rw [← hs] at hc
        rw [map_mul, map_mul, ← hc, ← hspec]
        ring
      obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists m.primeCompl L).mp heq
      refine ⟨(t : A) * (s : A), ?_, ?_⟩
      · intro hmem
        rcases (hm.isPrime).mem_or_mem hmem with h | h
        · exact t.property h
        · exact s.property h
      · rw [mul_assoc, ht, ← mul_assoc]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self x)
    · exact absurd (hle (Ideal.mem_span_singleton_self _)) hxPL
  exact hsub.trans (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxI))

end Waist

/-! ## Vámos's Lemma 9: an FGC ring with a unique minimal prime has Goldie dimension `1`

The development below is a complete, self-contained formalisation of Vámos, *The decomposition of
finitely generated modules and fractionally self-injective rings*, J. LMS (2) **16** (1977),
**Lemma 9** (p. 214).  It is kept in this file because it consumes
`IsFGCRing.le_or_ge_of_isPrime_le_maximal` above and is consumed by
`IsFGCRing.le_total_of_le_minimalPrime` below.

The structure follows Vámos, with two simplifications that avoid injective hulls and the total
quotient ring entirely:

* `UniformFGC.eq_zero_of_span_inf_eq_bot` reduces "Goldie dimension `1`" to a *single* Zorn step:
  a maximal ideal `L ≤ P` avoiding two given elements `x`, `y` with `A x ∩ A y = 0` and containing
  `𝔪₁x + 𝔪₂y`.  In `A ⧸ L` the socle is literally two simple modules `A/𝔪₁`, `A/𝔪₂`, and it is
  essential because `P` is a waist.  This replaces Vámos's appeal to the general theory of
  finite-dimensional modules ("a suitable factor module has an essential socle of dimension `n`").
* `UniformFGC.isUniformSubmodule_top_satKer` proves `dim (A ⧸ K_𝔪) = 1` by clearing denominators
  in the valuation ring `A_𝔪`, rather than through `A_𝔪 = (A/K_𝔪)*` and self-injectivity.

`UniformFGC.no_two_simples` then localises at `A ∖ (𝔪₁ ∪ 𝔪₂)` to reach the semilocal situation of
`UniformFGC.semilocal_core`, which is Vámos's argument verbatim: `K₁ ∩ K₂ = 0`,
`Ann K_i ⊆ 𝔪₁ ∩ 𝔪₂`, and a finitely generated `F` with `β(A) ⊊ F ⊊ A/K₁ ⊕ A/K₂` is forced by FGC
and `dim = 2` to be a sum of at most two cyclics, which a short computation shows is impossible.
-/

namespace UniformFGC

variable {A : Type u} [CommRing A]

/-- The elements of `A` annihilated by some element of the submonoid `S`: the kernel of the
localization map `A → S⁻¹A`. -/
def satKer (S : Submonoid A) : Ideal A where
  carrier := {r : A | ∃ s ∈ S, s * r = 0}
  zero_mem' := ⟨1, S.one_mem, mul_zero 1⟩
  add_mem' := by
    rintro a b ⟨s, hs, ha⟩ ⟨t, ht, hb⟩
    refine ⟨s * t, S.mul_mem hs ht, ?_⟩
    have : s * t * (a + b) = t * (s * a) + s * (t * b) := by ring
    rw [this, ha, hb]; ring
  smul_mem' := by
    rintro c a ⟨s, hs, ha⟩
    refine ⟨s, hs, ?_⟩
    have : s * (c • a) = c * (s * a) := by rw [smul_eq_mul]; ring
    rw [this, ha, mul_zero]

theorem mem_satKer {S : Submonoid A} {r : A} : r ∈ satKer S ↔ ∃ s ∈ S, s * r = 0 := Iff.rfl

theorem satKer_ne_top {m : Ideal A} [hm : m.IsPrime] : satKer m.primeCompl ≠ ⊤ := by
  intro hc
  obtain ⟨s, hs, hs0⟩ := mem_satKer.mp (hc ▸ Submodule.mem_top (x := (1 : A)))
  rw [mul_one] at hs0
  exact hs (hs0 ▸ m.zero_mem)

/-- In an FGC ring, two elements surviving in `A_m` have a common multiple that survives. -/
theorem exists_mem_inf_notMem_satKer (hA : IsFGCRing A) (m : Ideal A) [hm : m.IsPrime]
    {r s : A} (hr : r ∉ satKer m.primeCompl) (hs : s ∉ satKer m.primeCompl) :
    ∃ z : A, z ∈ Ideal.span ({r} : Set A) ∧ z ∈ Ideal.span ({s} : Set A) ∧
      z ∉ satKer m.primeCompl := by
  classical
  set L := Localization.AtPrime m with hLdef
  have hLfgc : IsFGCRing L := isFGCRing_of_isLocalization hA m.primeCompl L
  have key : ∀ a b : A, a ∉ satKer m.primeCompl →
      Ideal.span ({algebraMap A L a} : Set L) ≤ Ideal.span ({algebraMap A L b} : Set L) →
      ∃ z : A, z ∈ Ideal.span ({a} : Set A) ∧ z ∈ Ideal.span ({b} : Set A) ∧
        z ∉ satKer m.primeCompl := by
    intro a b ha hle
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp (hle (Ideal.mem_span_singleton_self _))
    obtain ⟨⟨c, d⟩, hcd⟩ := IsLocalization.mk'_surjective m.primeCompl (S := L) w
    have hspec : IsLocalization.mk' L c d * algebraMap A L (d : A) = algebraMap A L c :=
      IsLocalization.mk'_spec L c d
    have heq : algebraMap A L ((d : A) * a) = algebraMap A L (c * b) := by
      rw [map_mul, map_mul, ← hw, ← hcd, ← hspec]; ring
    obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists m.primeCompl L).mp heq
    refine ⟨(t : A) * ((d : A) * a), Ideal.mem_span_singleton'.mpr ⟨(t : A) * (d : A), by ring⟩,
      Ideal.mem_span_singleton'.mpr ⟨(t : A) * c, by rw [ht]; ring⟩, ?_⟩
    rintro ⟨e, he, hez⟩
    refine ha ⟨e * (t : A) * (d : A), ?_, ?_⟩
    · exact m.primeCompl.mul_mem (m.primeCompl.mul_mem he t.property) d.property
    · rw [← hez]; ring
  rcases ideal_total_of_isFGCRing hLfgc (Ideal.span ({algebraMap A L r} : Set L))
      (Ideal.span ({algebraMap A L s} : Set L)) with h | h
  · exact key r s hr h
  · obtain ⟨z, h1, h2, h3⟩ := key s r hs h
    exact ⟨z, h2, h1, h3⟩

/-- `A ⧸ K_m` is a **uniform** `A`-module: it embeds in the valuation ring `A_m`, and denominators
can be cleared. -/
theorem isUniformSubmodule_top_satKer (hA : IsFGCRing A) (m : Ideal A) [hm : m.IsPrime] :
    IsUniformSubmodule (⊤ : Submodule A (A ⧸ satKer m.primeCompl)) := by
  constructor
  · intro hc
    have h1 : (Submodule.Quotient.mk (p := satKer m.primeCompl) (1 : A)) = 0 := by
      have := hc ▸ (Submodule.mem_top (x := Submodule.Quotient.mk (p := satKer m.primeCompl) 1))
      simpa using this
    rw [Submodule.Quotient.mk_eq_zero] at h1
    exact satKer_ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  · intro X Y _ _ hX hY
    obtain ⟨ξ, hξX, hξ0⟩ := (Submodule.ne_bot_iff _).mp hX
    obtain ⟨η, hηY, hη0⟩ := (Submodule.ne_bot_iff _).mp hY
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ η
    rw [Ne, Submodule.Quotient.mk_eq_zero] at hξ0 hη0
    obtain ⟨z, hzr, hzs, hz0⟩ := exists_mem_inf_notMem_satKer hA m hξ0 hη0
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hzr
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hzs
    refine (Submodule.ne_bot_iff _).mpr
      ⟨Submodule.Quotient.mk (p := satKer m.primeCompl) z, ⟨?_, ?_⟩, ?_⟩
    · rw [← ha]
      have : Submodule.Quotient.mk (p := satKer m.primeCompl) (a * r)
          = a • Submodule.Quotient.mk (p := satKer m.primeCompl) r := rfl
      rw [this]
      exact X.smul_mem a hξX
    · rw [← hb]
      have : Submodule.Quotient.mk (p := satKer m.primeCompl) (b * s)
          = b • Submodule.Quotient.mk (p := satKer m.primeCompl) s := rfl
      rw [this]
      exact Y.smul_mem b hηY
    · rw [Ne, Submodule.Quotient.mk_eq_zero]
      exact hz0

theorem isUniformSum_one_top_satKer (hA : IsFGCRing A) (m : Ideal A) [hm : m.IsPrime] :
    IsUniformSum 1 (⊤ : Submodule A (A ⧸ satKer m.primeCompl)) :=
  ⟨⊤, ⊥, isUniformSubmodule_top_satKer hA m, rfl, disjoint_bot_right, (sup_bot_eq _).symm⟩

theorem hasFiniteUniformDimension_satKer (hA : IsFGCRing A) (m : Ideal A) [hm : m.IsPrime] :
    HasFiniteUniformDimension A (A ⧸ satKer m.primeCompl) :=
  hasFiniteUniformDimension_of_isUniformSum (isUniformSum_one_top_satKer hA m) isEssential_top

theorem udim_satKer (hA : IsFGCRing A) (m : Ideal A) [hm : m.IsPrime] :
    udim A (A ⧸ satKer m.primeCompl) = 1 :=
  udim_eq_of_isUniformSum (isUniformSum_one_top_satKer hA m) isEssential_top

/-- **FGC in uniform dimension `≤ 2`**: a finitely generated submodule of a module with no three
independent nonzero submodules is the direct sum of at most two cyclic submodules. -/
theorem exists_two_gens (hA : IsFGCRing A) {B : Type u} [AddCommGroup B] [Module A B]
    (hno3 : ¬ HasIndepChain 3 (⊤ : Submodule A B)) {F : Submodule A B} (hF : F.FG) :
    ∃ f₁ f₂ : B, F = Submodule.span A ({f₁} : Set B) ⊔ Submodule.span A ({f₂} : Set B) ∧
      Disjoint (Submodule.span A ({f₁} : Set B)) (Submodule.span A ({f₂} : Set B)) := by
  classical
  obtain ⟨ι, a, hind, hsup⟩ := hA.exists_span_decomposition F hF
  set C : ι → Submodule A B := fun i => Submodule.span A ({a i} : Set B) with hC
  have hle : ∀ {k l : ι}, k ≠ l → C k ≤ ⨆ j, ⨆ _ : j ≠ l, C j := by
    intro k l hkl
    exact le_iSup₂_of_le (f := fun j (_ : j ≠ l) => C j) k hkl le_rfl
  have h3 : ∀ i j k : ι, j ≠ i → k ≠ i → k ≠ j → C i ≠ ⊥ → C j ≠ ⊥ → C k ≠ ⊥ → False := by
    intro i j k hji hki hkj hi hj hk
    refine hno3 ⟨C i, C j ⊔ C k, hi, le_top, le_top, (hind i).mono_right
      (sup_le (hle hji) (hle hki)), ⟨C j, C k, hj, le_sup_left, le_sup_right,
        (hind j).mono_right (hle hkj), hasIndepChain_one_iff.mpr hk⟩⟩
  by_cases h0 : ∀ i, C i = ⊥
  · refine ⟨0, 0, ?_, by simp⟩
    rw [← hsup]
    simp only [hC] at h0 ⊢
    rw [iSup_congr h0]
    simp
  push Not at h0
  obtain ⟨i, hi⟩ := h0
  by_cases h1 : ∀ j, j ≠ i → C j = ⊥
  · refine ⟨a i, 0, ?_, by simp⟩
    rw [← hsup]
    simp only [Submodule.span_zero_singleton, sup_bot_eq]
    refine le_antisymm (iSup_le fun k => ?_) (le_iSup C i)
    by_cases hki : k = i
    · subst hki; exact le_rfl
    · rw [show C k = ⊥ from h1 k hki]; exact bot_le
  push Not at h1
  obtain ⟨j, hji, hj⟩ := h1
  have h2 : ∀ k, k ≠ i → k ≠ j → C k = ⊥ := by
    intro k hki hkj
    by_contra hk
    exact h3 i j k hji hki hkj hi hj hk
  refine ⟨a i, a j, ?_, (hind i).mono_right (hle hji)⟩
  rw [← hsup]
  refine le_antisymm (iSup_le fun k => ?_) (sup_le (le_iSup C i) (le_iSup C j))
  by_cases hki : k = i
  · subst hki; exact le_sup_left
  by_cases hkj : k = j
  · subst hkj; exact le_sup_right
  · rw [show C k = ⊥ from h2 k hki hkj]; exact bot_le

section General

variable {B : Type u} [AddCommGroup B] [Module A B]

/-- The annihilator ideal of a single element. -/
def annOf (A : Type u) [CommRing A] {B : Type u} [AddCommGroup B] [Module A B] (f : B) : Ideal A :=
  LinearMap.ker (LinearMap.toSpanSingleton A B f)

theorem mem_annOf {f : B} {c : A} : c ∈ annOf A f ↔ c • f = 0 := Iff.rfl

theorem span_singleton_ne_bot_iff {f : B} : Submodule.span A ({f} : Set B) ≠ ⊥ ↔ f ≠ 0 := by
  rw [Ne, Ne, Submodule.span_singleton_eq_bot]

/-- With no three independent nonzero submodules around, either half of a nontrivial direct sum
is uniform. -/
theorem isUniformSubmodule_of_no_three (hno3 : ¬ HasIndepChain 3 (⊤ : Submodule A B))
    {X Y : Submodule A B} (hd : Disjoint X Y) (hX : X ≠ ⊥) (hY : Y ≠ ⊥) :
    IsUniformSubmodule X :=
  ⟨hX, fun V W hV hW hV0 hW0 hc => hno3
    ⟨Y, V ⊔ W, hY, le_top, le_top, hd.symm.mono_right (sup_le (hV.trans le_rfl) (hW.trans le_rfl)),
      ⟨V, W, hV0, le_sup_left, le_sup_right, disjoint_iff.mpr hc,
        hasIndepChain_one_iff.mpr hW0⟩⟩⟩

/-- A cyclic module that is uniform has an **irreducible** annihilator. -/
theorem annOf_eq_of_isUniformSubmodule {f : B}
    (hu : IsUniformSubmodule (Submodule.span A ({f} : Set B))) {X Y : Ideal A}
    (hXY : annOf A f = X ⊓ Y) : annOf A f = X ∨ annOf A f = Y := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hX, hY⟩ := hcon
  have hleX : annOf A f ≤ X := hXY ▸ inf_le_left
  have hleY : annOf A f ≤ Y := hXY ▸ inf_le_right
  obtain ⟨x, hxX, hxI⟩ := IsConcreteLE.not_le_iff_exists.mp
    (fun hc : X ≤ annOf A f => hX (le_antisymm hleX hc))
  obtain ⟨y, hyY, hyI⟩ := IsConcreteLE.not_le_iff_exists.mp
    (fun hc : Y ≤ annOf A f => hY (le_antisymm hleY hc))
  have hmaple : ∀ Z : Ideal A,
      Submodule.map (LinearMap.toSpanSingleton A B f) Z ≤ Submodule.span A ({f} : Set B) := by
    intro Z
    rw [Submodule.map_le_iff_le_comap]
    intro z _
    exact Submodule.mem_span_singleton.mpr ⟨z, rfl⟩
  refine hu.2 (Submodule.map (LinearMap.toSpanSingleton A B f) X)
    (Submodule.map (LinearMap.toSpanSingleton A B f) Y) (hmaple X) (hmaple Y) ?_ ?_ ?_
  · intro hc
    refine hxI (mem_annOf.mpr ?_)
    have hmem : x • f ∈ Submodule.map (LinearMap.toSpanSingleton A B f) X :=
      Submodule.mem_map.mpr ⟨x, hxX, rfl⟩
    rw [hc, Submodule.mem_bot] at hmem
    exact hmem
  · intro hc
    refine hyI (mem_annOf.mpr ?_)
    have hmem : y • f ∈ Submodule.map (LinearMap.toSpanSingleton A B f) Y :=
      Submodule.mem_map.mpr ⟨y, hyY, rfl⟩
    rw [hc, Submodule.mem_bot] at hmem
    exact hmem
  · refine le_bot_iff.mp fun v hv => ?_
    obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.mp hv
    obtain ⟨a, haX, rfl⟩ := Submodule.mem_map.mp hv1
    obtain ⟨b, hbY, hab⟩ := Submodule.mem_map.mp hv2
    have hab' : b • f = a • f := hab
    have hsub : a - b ∈ annOf A f := by
      rw [mem_annOf, sub_smul, hab', sub_self]
    have haY : a ∈ Y := by
      have hrw : a = b + (a - b) := by ring
      rw [hrw]
      exact Y.add_mem hbY (hleY hsub)
    have hfin : a ∈ annOf A f := hXY ▸ Submodule.mem_inf.mpr ⟨haX, haY⟩
    rw [Submodule.mem_bot]
    exact mem_annOf.mp hfin

end General

section Semilocal

/-- A nonzero multiple of an element with maximal annihilator generates the element. -/
private theorem mem_ideal_of_mul_mem_of_maximal_annihilator (M : Ideal A)
    (hM : M.IsMaximal) (v : A) (hv : ∀ c : A, c * v = 0 ↔ c ∈ M)
    (c : A) (hc : c ∉ M) (X : Ideal A) (hcX : c * v ∈ X) : v ∈ X := by
  by_cases htop : M ⊔ Ideal.span ({c} : Set A) = ⊤
  · obtain ⟨m, hm, y, hy, hmy⟩ :=
      Submodule.mem_sup.mp (htop ▸ Submodule.mem_top (x := (1 : A)))
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hy
    have h1 : m * v = 0 := (hv m).mpr hm
    have hrw : t * (c * v) = v := by
      calc t * (c * v) = (t * c) * v := by ring
        _ = y * v := by rw [ht]
        _ = (m + y) * v - m * v := by ring
        _ = 1 * v - 0 := by rw [hmy, h1]
        _ = v := by ring
    rw [← hrw]
    exact X.mul_mem_left t hcX
  · refine absurd ?_ hc
    have heq : M = M ⊔ Ideal.span ({c} : Set A) := hM.eq_of_le htop le_sup_left
    rw [heq]
    exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self c)

/-- An annihilator of a localization kernel lies in the localization prime and in the
annihilator of any nonzero simple generator in the kernel. -/
private theorem annihilator_kernel_mem {P M M' K : Ideal A}
    (hwaist : ∀ I : Ideal A, P ≤ I ∨ I ≤ P)
    (hPM : P ≤ M) (hMp : M.IsPrime)
    (hKmem : ∀ r : A, r ∈ K ↔ ∃ s : A, s ∉ M ∧ s * r = 0) (hKle : K ≤ P)
    {v : A} (hv0 : v ≠ 0) (hvK : v ∈ K) (hvann : ∀ c : A, c * v = 0 ↔ c ∈ M')
    (z : A) (hz : ∀ k : A, k ∈ K → z * k = 0) : z ∈ M ∧ z ∈ M' := by
  refine ⟨?_, (hvann z).mp (hz v hvK)⟩
  by_contra hzM
  apply hv0
  have hzP : z ∉ P := fun h => hzM (hPM h)
  have hPz : P ≤ Ideal.span ({z} : Set A) :=
    (hwaist _).resolve_right fun hc => hzP (hc (Ideal.mem_span_singleton_self z))
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hPz (hKle hvK))
  obtain ⟨s, hs, hsv⟩ := (hKmem v).mp hvK
  have hcK : c ∈ K := (hKmem c).mpr ⟨s * z, fun hcon => (hMp.mem_or_mem hcon).elim hs hzM,
    by
      rw [mul_assoc, mul_comm z c, hc, hsv]⟩
  rw [← hc, mul_comm]
  exact hz c hcK

/-- A faithful cyclic module is not uniform if the two simple ideals have zero intersection. -/
private theorem annOf_ne_bot_of_uniform {B : Type u} [AddCommGroup B] [Module A B]
    {u₁ u₂ : A} (hu₁0 : u₁ ≠ 0) (hu₂0 : u₂ ≠ 0)
    (hu12 : ∀ c d : A, c * u₁ = d * u₂ → c * u₁ = 0)
    (g : B) (hun : IsUniformSubmodule (Submodule.span A ({g} : Set B))) :
    annOf A g ≠ ⊥ := by
  intro hcon
  have hz : ∀ c : A, c • g = 0 → c = 0 := by
    intro c hcg
    have : c ∈ annOf A g := mem_annOf.mpr hcg
    rw [hcon, Submodule.mem_bot] at this
    exact this
  refine hun.2 (Submodule.span A ({u₁ • g} : Set _)) (Submodule.span A ({u₂ • g} : Set _))
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self g))))
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self g))))
    (span_singleton_ne_bot_iff.mpr fun h => hu₁0 (hz u₁ h))
    (span_singleton_ne_bot_iff.mpr fun h => hu₂0 (hz u₂ h)) ?_
  refine le_bot_iff.mp fun v hv => ?_
  obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.mp hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv1
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hv2
  have hcd : (c * u₁ - d * u₂) • g = 0 := by
    rw [sub_smul, ← smul_smul, ← smul_smul, hd, sub_self]
  have heq : c * u₁ = d * u₂ := sub_eq_zero.mp (hz _ hcd)
  rw [Submodule.mem_bot, smul_smul, hu12 c d heq, zero_smul]

/-- A nonzero annihilator meets the essential socle and contains one of its simple generators. -/
private theorem mem_annOf_or_of_essential_socle {B : Type u} [AddCommGroup B] [Module A B]
    {M₁ M₂ : Ideal A} (hM₁ : M₁.IsMaximal) (hM₂ : M₂.IsMaximal)
    {u₁ u₂ σ : A} (hu₁ : ∀ c : A, c * u₁ = 0 ↔ c ∈ M₁)
    (hu₂ : ∀ c : A, c * u₂ = 0 ↔ c ∈ M₂) (hσ1 : σ ∉ M₁) (hσ2 : σ ∈ M₂)
    (hess : ∀ z : A, z ≠ 0 → ∃ c : A, c * z ≠ 0 ∧
      c * z ∈ Ideal.span ({u₁} : Set A) ⊔ Ideal.span ({u₂} : Set A))
    (g : B) (hg : annOf A g ≠ ⊥) : u₁ ∈ annOf A g ∨ u₂ ∈ annOf A g := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hg
  obtain ⟨c, hcv0, hcv⟩ := hess v hv0
  have hcvI : c * v ∈ annOf A g := by
    rw [mem_annOf, mul_smul, mem_annOf.mp hv, smul_zero]
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp hcv
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hp
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hq
  by_cases ha : a * u₁ = 0
  · right
    have hb0 : b * u₂ ≠ 0 := by
      rw [← hpq, ha, zero_add] at hcv0
      exact hcv0
    have hbM : b ∉ M₂ := fun hcon => hb0 ((hu₂ b).mpr hcon)
    refine mem_ideal_of_mul_mem_of_maximal_annihilator M₂ hM₂ u₂ hu₂ b hbM (annOf A g) ?_
    rw [← hpq, ha, zero_add] at hcvI
    exact hcvI
  · left
    have haM : a ∉ M₁ := fun hcon => ha ((hu₁ a).mpr hcon)
    have hσa : σ * a ∉ M₁ := fun hcon => (hM₁.isPrime.mem_or_mem hcon).elim hσ1 haM
    refine mem_ideal_of_mul_mem_of_maximal_annihilator M₁ hM₁ u₁ hu₁ (σ * a) hσa (annOf A g) ?_
    have hrw : (σ * a) * u₁ = σ * (c * v) := by
      rw [← hpq]
      have h2 : σ * (a * u₁ + b * u₂) = (σ * a) * u₁ + b * (σ * u₂) := by ring
      rw [h2, (hu₂ σ).mpr hσ2, mul_zero, add_zero]
    rw [hrw]
    exact (annOf A g).mul_mem_left σ hcvI

/-- If the two uniform cyclic summands eliminate distinct simple factors, they generate the
whole product of the two localization quotients. -/
private theorem eq_top_of_distinct_socle_annihilators
    {M₁ M₂ K₁ K₂ : Ideal A} (hM₁ : M₁.IsMaximal) (hM₂ : M₂.IsMaximal)
    (htwo : ∀ z : A, z ∉ M₁ → z ∉ M₂ → IsUnit z)
    (hK₁₁ : K₁ ≤ M₁) (hK₁₂ : K₁ ≤ M₂) (hK₂₁ : K₂ ≤ M₁) (hK₂₂ : K₂ ≤ M₂)
    (hKinf : ∀ r : A, r ∈ K₁ → r ∈ K₂ → r = 0)
    (hannK₁ : ∀ z : A, (∀ k : A, k ∈ K₁ → z * k = 0) → z ∈ M₁ ∧ z ∈ M₂)
    (hannK₂ : ∀ z : A, (∀ k : A, k ∈ K₂ → z * k = 0) → z ∈ M₂ ∧ z ∈ M₁)
    {u₁ u₂ : A} (hu₁0 : u₁ ≠ 0) (hu₂0 : u₂ ≠ 0) (hu₁K₂ : u₁ ∈ K₂) (hu₂K₁ : u₂ ∈ K₁)
    {F : Submodule A ((A ⧸ K₁) × (A ⧸ K₂))} (hβ1F : (K₁.mkQ 1, K₂.mkQ 1) ∈ F)
    {g₁ g₂ : (A ⧸ K₁) × (A ⧸ K₂)}
    (hFg : F = Submodule.span A ({g₁} : Set _) ⊔ Submodule.span A ({g₂} : Set _))
    (hAnn0 : annOf A g₁ ⊓ annOf A g₂ = ⊥)
    (hun1 : IsUniformSubmodule (Submodule.span A ({g₁} : Set _)))
    (hun2 : IsUniformSubmodule (Submodule.span A ({g₂} : Set _)))
    (hu₁g : u₁ ∈ annOf A g₁) (hu₂g : u₂ ∈ annOf A g₂) : F = ⊤ := by
  have hmk₁ : ∀ r : A, K₁.mkQ r = 0 ↔ r ∈ K₁ := fun r => by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hmk₂ : ∀ r : A, K₂.mkQ r = 0 ↔ r ∈ K₂ := fun r => by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hsm₁ (c r : A) : c • K₁.mkQ r = K₁.mkQ (c * r) := by
    rw [← map_smul, smul_eq_mul]
  have hsm₂ (c r : A) : c • K₂.mkQ r = K₂.mkQ (c * r) := by
    rw [← map_smul, smul_eq_mul]
  have hsmp (c p q : A) :
      c • ((K₁.mkQ p, K₂.mkQ q) : (A ⧸ K₁) × (A ⧸ K₂)) = (K₁.mkQ (c * p), K₂.mkQ (c * q)) := by
    rw [Prod.smul_mk, hsm₁, hsm₂]
  have hu₂ng : u₂ ∉ annOf A g₁ := by
    intro hcon
    have hm : u₂ ∈ annOf A g₁ ⊓ annOf A g₂ := Submodule.mem_inf.mpr ⟨hcon, hu₂g⟩
    rw [hAnn0, Submodule.mem_bot] at hm
    exact hu₂0 hm
  have hu₁ng : u₁ ∉ annOf A g₂ := by
    intro hcon
    have hm : u₁ ∈ annOf A g₁ ⊓ annOf A g₂ := Submodule.mem_inf.mpr ⟨hu₁g, hcon⟩
    rw [hAnn0, Submodule.mem_bot] at hm
    exact hu₁0 hm
  obtain ⟨r, s, hrs⟩ : ∃ r s : A, g₁ = (K₁.mkQ r, K₂.mkQ s) := by
    obtain ⟨r, hr⟩ := K₁.mkQ_surjective g₁.1
    obtain ⟨s, hs⟩ := K₂.mkQ_surjective g₁.2
    exact ⟨r, s, by rw [hr, hs]⟩
  obtain ⟨r', s', hrs'⟩ : ∃ r s : A, g₂ = (K₁.mkQ r, K₂.mkQ s) := by
    obtain ⟨r, hr⟩ := K₁.mkQ_surjective g₂.1
    obtain ⟨s, hs⟩ := K₂.mkQ_surjective g₂.2
    exact ⟨r, s, by rw [hr, hs]⟩
  have hcolon : ∀ p q : A, annOf A ((K₁.mkQ p, K₂.mkQ q) : (A ⧸ K₁) × (A ⧸ K₂)) =
      Submodule.comap (LinearMap.toSpanSingleton A A p) K₁ ⊓
        Submodule.comap (LinearMap.toSpanSingleton A A q) K₂ := by
    intro p q
    ext c
    rw [mem_annOf, hsmp, Prod.mk_eq_zero, Submodule.mem_inf, Submodule.mem_comap,
      Submodule.mem_comap, LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply,
      smul_eq_mul, smul_eq_mul, hmk₁, hmk₂]
  have hu₂mem : ∀ p : A, u₂ ∈ Submodule.comap (LinearMap.toSpanSingleton A A p) K₁ := by
    intro p
    rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul]
    exact K₁.mul_mem_right p hu₂K₁
  have hu₁mem : ∀ p : A, u₁ ∈ Submodule.comap (LinearMap.toSpanSingleton A A p) K₂ := by
    intro p
    rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul]
    exact K₂.mul_mem_right p hu₁K₂
  have hKle₁ : ∀ p : A, K₁ ≤ Submodule.comap (LinearMap.toSpanSingleton A A p) K₁ := by
    intro p k hk
    rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul]
    exact K₁.mul_mem_right p hk
  have hKle₂ : ∀ p : A, K₂ ≤ Submodule.comap (LinearMap.toSpanSingleton A A p) K₂ := by
    intro p k hk
    rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul]
    exact K₂.mul_mem_right p hk
  have hann1 : annOf A g₁ = Submodule.comap (LinearMap.toSpanSingleton A A r) K₁ ⊓
      Submodule.comap (LinearMap.toSpanSingleton A A s) K₂ := by rw [hrs]; exact hcolon r s
  have hann2 : annOf A g₂ = Submodule.comap (LinearMap.toSpanSingleton A A r') K₁ ⊓
      Submodule.comap (LinearMap.toSpanSingleton A A s') K₂ := by rw [hrs']; exact hcolon r' s'
  have hI : annOf A g₁ = Submodule.comap (LinearMap.toSpanSingleton A A s) K₂ := by
    rcases annOf_eq_of_isUniformSubmodule hun1 hann1 with h | h
    · exact absurd (by rw [h]; exact hu₂mem r) hu₂ng
    · exact h
  have hJ : annOf A g₂ = Submodule.comap (LinearMap.toSpanSingleton A A r') K₁ := by
    rcases annOf_eq_of_isUniformSubmodule hun2 hann2 with h | h
    · exact h
    · exact absurd (by rw [h]; exact hu₁mem s') hu₁ng
  have hrM : r ∈ M₂ ∧ r ∈ M₁ := by
    refine hannK₂ r fun k hk => ?_
    have h1 : k ∈ annOf A g₁ := by rw [hI]; exact hKle₂ s hk
    rw [hann1, Submodule.mem_inf] at h1
    have h2 : k * r ∈ K₁ := by
      have h := h1.1
      rwa [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul] at h
    rw [mul_comm]
    exact hKinf (k * r) h2 (K₂.mul_mem_right r hk)
  have hs'M : s' ∈ M₁ ∧ s' ∈ M₂ := by
    refine hannK₁ s' fun k hk => ?_
    have h1 : k ∈ annOf A g₂ := by rw [hJ]; exact hKle₁ r' hk
    rw [hann2, Submodule.mem_inf] at h1
    have h2 : k * s' ∈ K₂ := by
      have h := h1.2
      rwa [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul] at h
    rw [mul_comm]
    exact hKinf (k * s') (K₁.mul_mem_right s' hk) h2
  have hβ1 : (K₁.mkQ 1, K₂.mkQ 1) ∈
      Submodule.span A ({g₁} : Set _) ⊔ Submodule.span A ({g₂} : Set _) := by
    rw [← hFg]; exact hβ1F
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp hβ1
  obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.mp hp
  obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.mp hq
  rw [hrs, hrs', hsmp, hsmp, Prod.mk_add_mk, Prod.mk.injEq] at hpq
  have hc₁ : (1 : A) - (x * r + y * r') ∈ K₁ := by
    rw [← hmk₁, map_sub, map_add, hpq.1, sub_self]
  have hc₂ : (1 : A) - (x * s + y * s') ∈ K₂ := by
    rw [← hmk₂, map_sub, map_add, hpq.2, sub_self]
  have notMem_of_sub_add_mem (M : Ideal A) (hM : M ≠ ⊤) {v w : A}
      (hsub : 1 - (v + w) ∈ M) (hv : v ∈ M) : w ∉ M := by
    intro hw
    have h := M.add_mem hsub (M.add_mem hv hw)
    rw [sub_add_cancel] at h
    exact hM ((Ideal.eq_top_iff_one _).mpr h)
  have hr'1 : r' ∉ M₁ := fun h => notMem_of_sub_add_mem M₁ hM₁.ne_top (hK₁₁ hc₁)
    (M₁.mul_mem_left x hrM.2) (M₁.mul_mem_left y h)
  have hr'2 : r' ∉ M₂ := fun h => notMem_of_sub_add_mem M₂ hM₂.ne_top (hK₁₂ hc₁)
    (M₂.mul_mem_left x hrM.1) (M₂.mul_mem_left y h)
  have hsu1 : s ∉ M₁ := fun h => notMem_of_sub_add_mem M₁ hM₁.ne_top
    (by rw [add_comm (y * s')]; exact hK₂₁ hc₂) (M₁.mul_mem_left y hs'M.1) (M₁.mul_mem_left x h)
  have hsu2 : s ∉ M₂ := fun h => notMem_of_sub_add_mem M₂ hM₂.ne_top
    (by rw [add_comm (y * s')]; exact hK₂₂ hc₂) (M₂.mul_mem_left y hs'M.2) (M₂.mul_mem_left x h)
  have hg₁F : g₁ ∈ F := by
    rw [hFg]; exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self g₁)
  have hg₂F : g₂ ∈ F := by
    rw [hFg]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self g₂)
  have det_notMem (M : Ideal A) (hM : M.IsPrime) (hr : r ∈ M)
      (hr' : r' ∉ M) (hs : s ∉ M) : r' * s - r * s' ∉ M := by
    intro h
    have hproduct := M.add_mem h (M.mul_mem_right s' hr)
    rw [sub_add_cancel] at hproduct
    exact (hM.mem_or_mem hproduct).elim hr' hs
  have hv : IsUnit (r' * s - r * s') :=
    htwo _ (det_notMem M₁ hM₁.isPrime hrM.2 hr'1 hsu1) (det_notMem M₂ hM₂.isPrime hrM.1 hr'2 hsu2)
  have hv' : IsUnit (s' * r - s * r') := by
    simpa only [neg_sub, mul_comm] using hv.neg
  have hzero1 : ((0 : A ⧸ K₁), K₂.mkQ (r' * s - r * s')) ∈ F := by
    have heq : r' • g₁ - r • g₂ = ((0 : A ⧸ K₁), K₂.mkQ (r' * s - r * s')) := by
      rw [hrs, hrs', hsmp, hsmp, Prod.mk_sub_mk, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · rw [← map_sub, mul_comm r' r, sub_self, map_zero]
      · rw [← map_sub]
    rw [← heq]
    exact F.sub_mem (F.smul_mem r' hg₁F) (F.smul_mem r hg₂F)
  have hzero2 : (K₁.mkQ (s' * r - s * r'), (0 : A ⧸ K₂)) ∈ F := by
    have heq : s' • g₁ - s • g₂ = (K₁.mkQ (s' * r - s * r'), (0 : A ⧸ K₂)) := by
      rw [hrs, hrs', hsmp, hsmp, Prod.mk_sub_mk, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · rw [← map_sub]
      · rw [← map_sub, mul_comm s' s, sub_self, map_zero]
    rw [← heq]
    exact F.sub_mem (F.smul_mem s' hg₁F) (F.smul_mem s hg₂F)
  obtain ⟨v₀, hv₀⟩ := hv.exists_left_inv
  obtain ⟨v₁, hv₁⟩ := hv'.exists_left_inv
  have hunit1 : ((0 : A ⧸ K₁), K₂.mkQ (1 : A)) ∈ F := by
    have h := F.smul_mem v₀ hzero1
    rwa [Prod.smul_mk, smul_zero, hsm₂, hv₀] at h
  have hunit2 : (K₁.mkQ (1 : A), (0 : A ⧸ K₂)) ∈ F := by
    have h := F.smul_mem v₁ hzero2
    rwa [Prod.smul_mk, smul_zero, hsm₁, hv₁] at h
  refine Submodule.eq_top_iff'.mpr fun z => ?_
  obtain ⟨a, ha⟩ := K₁.mkQ_surjective z.1
  obtain ⟨b, hb⟩ := K₂.mkQ_surjective z.2
  have hz : z = a • (K₁.mkQ (1 : A), (0 : A ⧸ K₂)) + b • ((0 : A ⧸ K₁), K₂.mkQ (1 : A)) := by
    rw [Prod.smul_mk, Prod.smul_mk, smul_zero, smul_zero, hsm₁, hsm₂, Prod.mk_add_mk,
      add_zero, zero_add, mul_one, mul_one, ha, hb]
  rw [hz]
  exact F.add_mem (F.smul_mem a hunit2) (F.smul_mem b hunit1)

/-- **The heart of Vámos's Lemma 9** (*The decomposition of finitely generated modules and
fractionally self-injective rings*, J. LMS (2) **16** (1977), p. 214): there is no FGC ring with a
unique minimal prime ideal, exactly two maximal ideals `M₁ ≠ M₂`, and an essential socle
`A/M₁ ⊕ A/M₂`. -/
theorem semilocal_core (hA : IsFGCRing A) {P : Ideal A} (hP : P.IsPrime)
    (hmin : ∀ Q : Ideal A, Q.IsPrime → P ≤ Q)
    {M₁ M₂ : Ideal A} (hM₁ : M₁.IsMaximal) (hM₂ : M₂.IsMaximal) (hMne : M₁ ≠ M₂)
    (htwo : ∀ z : A, z ∉ M₁ → z ∉ M₂ → IsUnit z)
    {u₁ u₂ : A} (hu₁ : ∀ c : A, c * u₁ = 0 ↔ c ∈ M₁) (hu₂ : ∀ c : A, c * u₂ = 0 ↔ c ∈ M₂)
    (hess : ∀ z : A, z ≠ 0 → ∃ c : A, c * z ≠ 0 ∧
      c * z ∈ Ideal.span ({u₁} : Set A) ⊔ Ideal.span ({u₂} : Set A)) :
    False := by
  classical
  have hM₁p : M₁.IsPrime := hM₁.isPrime
  have hM₂p : M₂.IsPrime := hM₂.isPrime
  -- ### elementary consequences of the hypotheses
  have hu₁0 : u₁ ≠ 0 := fun h =>
    hM₁.ne_top ((Ideal.eq_top_iff_one _).mpr ((hu₁ 1).mp (by rw [h, mul_zero])))
  have hu₂0 : u₂ ≠ 0 := fun h =>
    hM₂.ne_top ((Ideal.eq_top_iff_one _).mpr ((hu₂ 1).mp (by rw [h, mul_zero])))
  have hnle12 : ¬ M₁ ≤ M₂ := fun h => hMne (hM₁.eq_of_le hM₂.ne_top h)
  have hnle21 : ¬ M₂ ≤ M₁ := fun h => hMne (hM₂.eq_of_le hM₁.ne_top h).symm
  obtain ⟨σ, hσ2, hσ1⟩ := IsConcreteLE.not_le_iff_exists.mp hnle21
  obtain ⟨τ, hτ1, hτ2⟩ := IsConcreteLE.not_le_iff_exists.mp hnle12
  have hPM₁ : P ≤ M₁ := hmin M₁ hM₁p
  have hPM₂ : P ≤ M₂ := hmin M₂ hM₂p
  have hwaist : ∀ I : Ideal A, P ≤ I ∨ I ≤ P :=
    hA.le_or_ge_of_isPrime_le_maximal hP fun m hm => hmin m hm.isPrime
  -- the two simple submodules meet in zero
  have hu12 : ∀ c d : A, c * u₁ = d * u₂ → c * u₁ = 0 := by
    intro c d h
    have h1 : (σ * c) * u₁ = 0 := by
      have h2 : (σ * c) * u₁ = σ * (d * u₂) := by rw [mul_assoc, h]
      rw [h2, show σ * (d * u₂) = d * (σ * u₂) by ring, (hu₂ σ).mpr hσ2, mul_zero]
    rcases hM₁p.mem_or_mem ((hu₁ (σ * c)).mp h1) with h' | h'
    · exact absurd h' hσ1
    · exact (hu₁ c).mpr h'
  -- ### the two localization kernels
  obtain ⟨K₁, hK₁mem⟩ : ∃ K : Ideal A, ∀ r : A, r ∈ K ↔ ∃ s : A, s ∉ M₁ ∧ s * r = 0 :=
    ⟨satKer M₁.primeCompl, fun _ => Iff.rfl⟩
  obtain ⟨K₂, hK₂mem⟩ : ∃ K : Ideal A, ∀ r : A, r ∈ K ↔ ∃ s : A, s ∉ M₂ ∧ s * r = 0 :=
    ⟨satKer M₂.primeCompl, fun _ => Iff.rfl⟩
  have hK₁eq : K₁ = satKer M₁.primeCompl := Ideal.ext fun r => (hK₁mem r).trans Iff.rfl
  have hK₂eq : K₂ = satKer M₂.primeCompl := Ideal.ext fun r => (hK₂mem r).trans Iff.rfl
  have hK₁P : K₁ ≤ P := by
    intro r hr
    obtain ⟨s, hs, hsr⟩ := (hK₁mem r).mp hr
    exact (hP.mem_or_mem (show s * r ∈ P by rw [hsr]; exact P.zero_mem)).resolve_left
      fun h => hs (hPM₁ h)
  have hK₂P : K₂ ≤ P := by
    intro r hr
    obtain ⟨s, hs, hsr⟩ := (hK₂mem r).mp hr
    exact (hP.mem_or_mem (show s * r ∈ P by rw [hsr]; exact P.zero_mem)).resolve_left
      fun h => hs (hPM₂ h)
  have hu₂K₁ : u₂ ∈ K₁ := (hK₁mem u₂).mpr ⟨σ, hσ1, (hu₂ σ).mpr hσ2⟩
  have hu₁K₂ : u₁ ∈ K₂ := (hK₂mem u₁).mpr ⟨τ, hτ2, (hu₁ τ).mpr hτ1⟩
  have hKinf : ∀ r : A, r ∈ K₁ → r ∈ K₂ → r = 0 := by
    intro r hr1 hr2
    obtain ⟨s, hs, hsr⟩ := (hK₁mem r).mp hr1
    obtain ⟨t, ht, htr⟩ := (hK₂mem r).mp hr2
    by_cases hs2 : s ∈ M₂
    · by_cases ht1 : t ∈ M₁
      · have hunit : IsUnit (s + t) :=
          htwo _ (fun hc => hs ((Submodule.add_mem_iff_left M₁ ht1).mp hc))
            (fun hc => ht ((Submodule.add_mem_iff_right M₂ hs2).mp hc))
        exact hunit.mul_right_eq_zero.mp (by rw [add_mul, hsr, htr, add_zero])
      · exact (htwo t ht1 ht).mul_right_eq_zero.mp htr
    · exact (htwo s hs hs2).mul_right_eq_zero.mp hsr
  -- The annihilator of either kernel lies in both maximal ideals.
  have hannK₁ : ∀ z : A, (∀ k : A, k ∈ K₁ → z * k = 0) → z ∈ M₁ ∧ z ∈ M₂ :=
    annihilator_kernel_mem hwaist hPM₁ hM₁p hK₁mem hK₁P hu₂0 hu₂K₁ hu₂
  have hannK₂ : ∀ z : A, (∀ k : A, k ∈ K₂ → z * k = 0) → z ∈ M₂ ∧ z ∈ M₁ :=
    annihilator_kernel_mem hwaist hPM₂ hM₂p hK₂mem hK₂P hu₁0 hu₁K₂ hu₁
  -- ### the module `B = A/K₁ ⊕ A/K₂` has uniform dimension `2`
  have hfin1 : HasFiniteUniformDimension A (A ⧸ K₁) := by
    rw [hK₁eq]; exact hasFiniteUniformDimension_satKer hA M₁
  have hfin2 : HasFiniteUniformDimension A (A ⧸ K₂) := by
    rw [hK₂eq]; exact hasFiniteUniformDimension_satKer hA M₂
  have hd1 : udim A (A ⧸ K₁) = 1 := by rw [hK₁eq]; exact udim_satKer hA M₁
  have hd2 : udim A (A ⧸ K₂) = 1 := by rw [hK₂eq]; exact udim_satKer hA M₂
  have hno3 : ¬ HasIndepChain 3 (⊤ : Submodule A ((A ⧸ K₁) × (A ⧸ K₂))) := by
    intro h
    have hle := hasIndepChain_le_udim h
    rw [udim_prod hfin1 hfin2, hd1, hd2] at hle
    norm_num at hle
  -- ### the embedding `β : A ↪ B`
  have hmk₁ : ∀ r : A, K₁.mkQ r = 0 ↔ r ∈ K₁ := fun r => by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hmk₂ : ∀ r : A, K₂.mkQ r = 0 ↔ r ∈ K₂ := fun r => by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hsm₁ : ∀ c r : A, c • K₁.mkQ r = K₁.mkQ (c * r) := fun c r => by
    rw [← map_smul, smul_eq_mul]
  have hsm₂ : ∀ c r : A, c • K₂.mkQ r = K₂.mkQ (c * r) := fun c r => by
    rw [← map_smul, smul_eq_mul]
  have hsmp : ∀ (c p q : A),
      c • ((K₁.mkQ p, K₂.mkQ q) : (A ⧸ K₁) × (A ⧸ K₂)) = (K₁.mkQ (c * p), K₂.mkQ (c * q)) := by
    intro c p q
    rw [Prod.smul_mk, hsm₁, hsm₂]
  set β : A →ₗ[A] (A ⧸ K₁) × (A ⧸ K₂) := (K₁.mkQ).prod (K₂.mkQ) with hβdef
  have hβapply : ∀ r : A, β r = (K₁.mkQ r, K₂.mkQ r) := fun _ => rfl
  have hβinj : Function.Injective β := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    rw [hβapply, Prod.mk_eq_zero] at hr
    exact hKinf r ((hmk₁ r).mp hr.1) ((hmk₂ r).mp hr.2)
  have hβsmul : ∀ r : A, β r = r • β 1 := fun r => by rw [← map_smul, smul_eq_mul, mul_one]
  -- ### a finitely generated submodule strictly between `β A` and `B`
  obtain ⟨w₀, hw₀M₁, hw₀K⟩ : ∃ v : A, v ∈ M₁ ∧ v ∉ K₁ ⊔ K₂ := by
    by_contra hc
    push Not at hc
    exact hnle12 fun x hx => hPM₂ (sup_le hK₁P hK₂P (hc x hx))
  set w : (A ⧸ K₁) × (A ⧸ K₂) := (K₁.mkQ w₀, 0) with hwdef
  set F : Submodule A ((A ⧸ K₁) × (A ⧸ K₂)) := Submodule.span A ({β 1, w} : Set _) with hFdef
  have hβ1F : β 1 ∈ F := Submodule.subset_span (by simp)
  have hwF : w ∈ F := Submodule.subset_span (by simp)
  have hFfg : F.FG := Submodule.fg_span (Set.toFinite _)
  have hAnnF : ∀ c : A, (∀ x ∈ F, c • x = 0) → c = 0 := by
    intro c hc
    have h1 := hc (β 1) hβ1F
    rw [← hβsmul] at h1
    exact hβinj (h1.trans (map_zero β).symm)
  have hwnotβ : ∀ r : A, β r ≠ w := by
    intro r hr
    rw [hβapply, hwdef, Prod.mk.injEq] at hr
    have h2 : r ∈ K₂ := (hmk₂ r).mp hr.2
    have h1 : r - w₀ ∈ K₁ := by
      rw [← hmk₁, map_sub, hr.1, sub_self]
    refine hw₀K ?_
    have : w₀ = r - (r - w₀) := by ring
    rw [this]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right h2) (Submodule.mem_sup_left h1)
  have hFne_top : F ≠ ⊤ := by
    intro hc
    have hmem : ((0 : A ⧸ K₁), K₂.mkQ (1 : A)) ∈ F := by rw [hc]; exact Submodule.mem_top
    rw [hFdef] at hmem
    obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.mp hmem
    rw [hβapply, hwdef, hsmp, Prod.smul_mk, hsm₁, smul_zero, Prod.mk_add_mk, Prod.mk.injEq] at hxy
    have hk₁ : x * 1 + y * w₀ ∈ K₁ := by rw [← hmk₁, map_add]; exact hxy.1
    have hk₂ : x * 1 - 1 ∈ K₂ := by
      rw [← hmk₂, map_sub]
      simpa using sub_eq_zero.mpr (by simpa using hxy.2)
    refine hM₁.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
    have hrw : (1 : A) = (x * 1 + y * w₀) - y * w₀ - (x * 1 - 1) := by ring
    rw [hrw]
    exact M₁.sub_mem (M₁.sub_mem (hPM₁ (hK₁P hk₁)) (M₁.mul_mem_left y hw₀M₁))
      (hPM₁ (hK₂P hk₂))
  -- ### decompose `F` into at most two cyclics
  obtain ⟨f₁, f₂, hFeq, hFdisj⟩ := exists_two_gens hA hno3 hFfg
  have hcyc : ∀ f : (A ⧸ K₁) × (A ⧸ K₂), F = Submodule.span A ({f} : Set _) → False := by
    intro f hf
    have hβ1 : β 1 ∈ Submodule.span A ({f} : Set _) := by rw [← hf]; exact hβ1F
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hβ1
    have hnzd : ∀ c : A, c * a = 0 → c = 0 := by
      intro c hca
      have h0 : β c = 0 := by rw [hβsmul c, ← ha, smul_smul, hca, zero_smul]
      exact hβinj (h0.trans (map_zero β).symm)
    have ha1 : a ∉ M₁ := fun hc => hu₁0 (hnzd u₁ (by rw [mul_comm]; exact (hu₁ a).mpr hc))
    have ha2 : a ∉ M₂ := fun hc => hu₂0 (hnzd u₂ (by rw [mul_comm]; exact (hu₂ a).mpr hc))
    obtain ⟨v, hv⟩ := (htwo a ha1 ha2).exists_left_inv
    have hfβ : f = β v := by rw [hβsmul v, ← ha, smul_smul, hv, one_smul]
    have hw' : w ∈ Submodule.span A ({f} : Set _) := by rw [← hf]; exact hwF
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw'
    refine hwnotβ (c * v) ?_
    rw [← hc, hfβ, ← map_smul, smul_eq_mul]
  by_cases hf₁0 : f₁ = 0
  · exact hcyc f₂ (by rw [hFeq, hf₁0, Submodule.span_zero_singleton, bot_sup_eq])
  by_cases hf₂0 : f₂ = 0
  · exact hcyc f₁ (by rw [hFeq, hf₂0, Submodule.span_zero_singleton, sup_bot_eq])
  have hs₁ : Submodule.span A ({f₁} : Set _) ≠ ⊥ := span_singleton_ne_bot_iff.mpr hf₁0
  have hs₂ : Submodule.span A ({f₂} : Set _) ≠ ⊥ := span_singleton_ne_bot_iff.mpr hf₂0
  have huni₁ := isUniformSubmodule_of_no_three hno3 hFdisj hs₁ hs₂
  have huni₂ := isUniformSubmodule_of_no_three hno3 hFdisj.symm hs₂ hs₁
  -- ### the annihilators of the two summands
  have hAnnpair : ∀ g₁ g₂ : (A ⧸ K₁) × (A ⧸ K₂),
      F = Submodule.span A ({g₁} : Set _) ⊔ Submodule.span A ({g₂} : Set _) →
      annOf A g₁ ⊓ annOf A g₂ = ⊥ := by
    intro g₁ g₂ hFg
    refine le_bot_iff.mp fun c hc => ?_
    obtain ⟨hc1, hc2⟩ := Submodule.mem_inf.mp hc
    rw [Submodule.mem_bot]
    refine hAnnF c fun x hx => ?_
    rw [hFg] at hx
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hp
    obtain ⟨e, rfl⟩ := Submodule.mem_span_singleton.mp hq
    rw [smul_add, smul_smul, smul_smul, mul_comm c d, mul_comm c e, ← smul_smul, ← smul_smul,
      mem_annOf.mp hc1, mem_annOf.mp hc2, smul_zero, smul_zero, add_zero]
  have hnebot := annOf_ne_bot_of_uniform (B := (A ⧸ K₁) × (A ⧸ K₂)) hu₁0 hu₂0 hu12
  have hcontains := mem_annOf_or_of_essential_socle (B := (A ⧸ K₁) × (A ⧸ K₂))
    hM₁ hM₂ hu₁ hu₂ hσ1 hσ2 hess
  -- If the annihilators contain distinct simple ideals, the two summands span the product.
  have hmain (g₁ g₂ : (A ⧸ K₁) × (A ⧸ K₂))
      (hFg : F = Submodule.span A ({g₁} : Set _) ⊔ Submodule.span A ({g₂} : Set _))
      (hun1 : IsUniformSubmodule (Submodule.span A ({g₁} : Set _)))
      (hun2 : IsUniformSubmodule (Submodule.span A ({g₂} : Set _)))
      (hu₁g : u₁ ∈ annOf A g₁) (hu₂g : u₂ ∈ annOf A g₂) : False :=
    hFne_top (eq_top_of_distinct_socle_annihilators hM₁ hM₂ htwo
      (hK₁P.trans hPM₁) (hK₁P.trans hPM₂) (hK₂P.trans hPM₁) (hK₂P.trans hPM₂)
      hKinf hannK₁ hannK₂ hu₁0 hu₂0 hu₁K₂ hu₂K₁
      hβ1F hFg (hAnnpair g₁ g₂ hFg) hun1 hun2 hu₁g hu₂g)
  rcases hcontains f₁ (hnebot f₁ huni₁) with h1 | h1
  · rcases hcontains f₂ (hnebot f₂ huni₂) with h2 | h2
    · have hm : u₁ ∈ annOf A f₁ ⊓ annOf A f₂ := Submodule.mem_inf.mpr ⟨h1, h2⟩
      rw [hAnnpair f₁ f₂ hFeq, Submodule.mem_bot] at hm
      exact hu₁0 hm
    · exact hmain f₁ f₂ hFeq huni₁ huni₂ h1 h2
  · rcases hcontains f₂ (hnebot f₂ huni₂) with h2 | h2
    · exact hmain f₂ f₁ (by rw [hFeq, sup_comm]) huni₂ huni₁ h2 h1
    · have hm : u₂ ∈ annOf A f₁ ⊓ annOf A f₂ := Submodule.mem_inf.mpr ⟨h1, h2⟩
      rw [hAnnpair f₁ f₂ hFeq, Submodule.mem_bot] at hm
      exact hu₂0 hm

end Semilocal

section Localize

/-- **Vámos's Lemma 9, socle form**: an FGC ring with a unique minimal prime cannot have an
essential socle consisting of two non-isomorphic simple modules.  The extra hypothesis of
`semilocal_core` — that `M₁` and `M₂` are the *only* maximal ideals — is arranged by localizing at
`A ∖ (M₁ ∪ M₂)`. -/
theorem no_two_simples (hA : IsFGCRing A) {P : Ideal A} (hP : P.IsPrime)
    (hmin : ∀ Q : Ideal A, Q.IsPrime → P ≤ Q)
    {M₁ M₂ : Ideal A} (hM₁ : M₁.IsMaximal) (hM₂ : M₂.IsMaximal) (hMne : M₁ ≠ M₂)
    {u₁ u₂ : A} (hu₁ : ∀ c : A, c * u₁ = 0 ↔ c ∈ M₁) (hu₂ : ∀ c : A, c * u₂ = 0 ↔ c ∈ M₂)
    (hess : ∀ z : A, z ≠ 0 → ∃ c : A, c * z ≠ 0 ∧
      c * z ∈ Ideal.span ({u₁} : Set A) ⊔ Ideal.span ({u₂} : Set A)) :
    False := by
  classical
  have hM₁p : M₁.IsPrime := hM₁.isPrime
  have hM₂p : M₂.IsPrime := hM₂.isPrime
  have hnle12 : ¬ M₁ ≤ M₂ := fun h => hMne (hM₁.eq_of_le hM₂.ne_top h)
  have hnle21 : ¬ M₂ ≤ M₁ := fun h => hMne (hM₂.eq_of_le hM₁.ne_top h).symm
  obtain ⟨σ, hσ2, hσ1⟩ := IsConcreteLE.not_le_iff_exists.mp hnle21
  obtain ⟨τ, hτ1, hτ2⟩ := IsConcreteLE.not_le_iff_exists.mp hnle12
  have hPM₁ : P ≤ M₁ := hmin M₁ hM₁p
  have hPM₂ : P ≤ M₂ := hmin M₂ hM₂p
  set S : Submonoid A := M₁.primeCompl ⊓ M₂.primeCompl with hSdef
  have hmemS : ∀ x : A, x ∈ S ↔ (x ∉ M₁ ∧ x ∉ M₂) := fun x => Submonoid.mem_inf
  set L := Localization S with hLdef
  set f : A →+* L := algebraMap A L with hfdef
  have hLfgc : IsFGCRing L := isFGCRing_of_isLocalization hA S L
  have hdisj : ∀ M : Ideal A, M ≤ M₁ ∨ M ≤ M₂ → Disjoint (S : Set A) (M : Set A) := by
    intro M hM
    refine Set.disjoint_left.mpr fun a ha haM => ?_
    rcases hM with h | h
    · exact ((hmemS a).mp ha).1 (h haM)
    · exact ((hmemS a).mp ha).2 (h haM)
  have hcomap : ∀ M : Ideal A, M.IsPrime → (M ≤ M₁ ∨ M ≤ M₂) →
      (M.map f).comap f = M := fun M hMp hM =>
    IsLocalization.under_map_of_isPrime_disjoint S L hMp (hdisj M hM)
  have hmemmap : ∀ (M : Ideal A), M.IsPrime → (M ≤ M₁ ∨ M ≤ M₂) → ∀ r : A,
      f r ∈ M.map f ↔ r ∈ M := by
    intro M hMp hM r
    constructor
    · intro hr
      have := hcomap M hMp hM
      rw [← this]
      exact Ideal.mem_comap.mpr hr
    · intro hr
      exact Ideal.mem_map_of_mem _ hr
  have hprimemap : ∀ M : Ideal A, M.IsPrime → (M ≤ M₁ ∨ M ≤ M₂) → (M.map f).IsPrime :=
    fun M hMp hM => IsLocalization.isPrime_of_isPrime_disjoint S L M hMp (hdisj M hM)
  have hp₁ : (M₁.map f).IsPrime := hprimemap M₁ hM₁p (Or.inl le_rfl)
  have hp₂ : (M₂.map f).IsPrime := hprimemap M₂ hM₂p (Or.inr le_rfl)
  -- every element outside both `M₁ L` and `M₂ L` is a unit
  have htwoL : ∀ z : L, z ∉ M₁.map f → z ∉ M₂.map f → IsUnit z := by
    intro z hz1 hz2
    obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.mk'_surjective S z
    have hzt : z * f (t : A) = f a := by rw [← hat]; exact IsLocalization.mk'_spec L a t
    have ht₁ : f (t : A) ∉ M₁.map f := fun hc =>
      ((hmemS (t : A)).mp t.property).1 ((hmemmap M₁ hM₁p (Or.inl le_rfl) _).mp hc)
    have ht₂ : f (t : A) ∉ M₂.map f := fun hc =>
      ((hmemS (t : A)).mp t.property).2 ((hmemmap M₂ hM₂p (Or.inr le_rfl) _).mp hc)
    have ha₁ : a ∉ M₁ := by
      intro hc
      refine hz1 ?_
      have hfa : f a ∈ M₁.map f := Ideal.mem_map_of_mem _ hc
      rw [← hzt] at hfa
      exact (hp₁.mem_or_mem hfa).resolve_right ht₁
    have ha₂ : a ∉ M₂ := by
      intro hc
      refine hz2 ?_
      have hfa : f a ∈ M₂.map f := Ideal.mem_map_of_mem _ hc
      rw [← hzt] at hfa
      exact (hp₂.mem_or_mem hfa).resolve_right ht₂
    have hunita : IsUnit (f a) := IsLocalization.map_units L ⟨a, (hmemS a).mpr ⟨ha₁, ha₂⟩⟩
    rw [← hzt] at hunita
    exact isUnit_of_mul_isUnit_left hunita
  -- and therefore `M₁ L`, `M₂ L` are the maximal ideals of `L`
  have hmaxL : ∀ (M M' : Ideal A), M.IsPrime → M'.IsPrime → (M' ≤ M₁ ∨ M' ≤ M₂) →
      (M.map f).IsPrime → ¬ M ≤ M' →
      (∀ z : L, z ∉ M.map f → z ∉ M'.map f → IsUnit z) → (M.map f).IsMaximal := by
    intro M M' hMp hM'p hM'le hMpL hnle hunits
    obtain ⟨v, hvM, hvM'⟩ := IsConcreteLE.not_le_iff_exists.mp hnle
    refine Ideal.isMaximal_iff.mpr ⟨fun hc => hMpL.ne_top ((Ideal.eq_top_iff_one _).mpr hc), ?_⟩
    intro J x hJ hx hxJ
    by_cases hx' : x ∈ M'.map f
    · have hfv : f v ∈ M.map f := Ideal.mem_map_of_mem _ hvM
      have hfv' : f v ∉ M'.map f := fun hc => hvM' ((hmemmap M' hM'p hM'le _).mp hc)
      have hunit : IsUnit (x + f v) :=
        hunits _ (fun hc => hx ((Submodule.add_mem_iff_left _ hfv).mp hc))
          (fun hc => hfv' ((Submodule.add_mem_iff_right _ hx').mp hc))
      have hmem : x + f v ∈ J := J.add_mem hxJ (hJ hfv)
      exact (Ideal.eq_top_iff_one J).mp (Ideal.eq_top_of_isUnit_mem J hmem hunit)
    · have hunit : IsUnit x := hunits x hx hx'
      exact (Ideal.eq_top_iff_one J).mp (Ideal.eq_top_of_isUnit_mem J hxJ hunit)
  have hmax₁ : (M₁.map f).IsMaximal :=
    hmaxL M₁ M₂ hM₁p hM₂p (Or.inr le_rfl) hp₁ hnle12 htwoL
  have hmax₂ : (M₂.map f).IsMaximal :=
    hmaxL M₂ M₁ hM₂p hM₁p (Or.inl le_rfl) hp₂ hnle21 fun z h1 h2 => htwoL z h2 h1
  have hMneL : M₁.map f ≠ M₂.map f := fun hc =>
    hMne (by rw [← hcomap M₁ hM₁p (Or.inl le_rfl), hc, hcomap M₂ hM₂p (Or.inr le_rfl)])
  -- annihilators are transported
  have hannL : ∀ (M : Ideal A) (v : A), M.IsPrime → (M ≤ M₁ ∨ M ≤ M₂) →
      (∀ c : A, c * v = 0 ↔ c ∈ M) → ∀ c : L, c * f v = 0 ↔ c ∈ M.map f := by
    intro M v hMp hMle hv c
    have hSM : ∀ x : A, x ∈ S → x ∉ M := by
      intro x hx
      rcases hMle with hle | hle
      · exact fun hcon => ((hmemS x).mp hx).1 (hle hcon)
      · exact fun hcon => ((hmemS x).mp hx).2 (hle hcon)
    constructor
    · intro hc
      obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.mk'_surjective S c
      have hct : c * f (t : A) = f a := by rw [← hat]; exact IsLocalization.mk'_spec L a t
      have h0 : f (a * v) = 0 := by
        rw [map_mul, ← hct, show c * f (t : A) * f v = c * f v * f (t : A) by ring, hc, zero_mul]
      obtain ⟨w, hw⟩ := (IsLocalization.eq_iff_exists S L).mp (by rw [h0, map_zero] :
        f (a * v) = f 0)
      have hwa : ((w : A) * a) * v = 0 := by rw [mul_assoc]; simpa using hw
      have haM : a ∈ M := (hMp.mem_or_mem ((hv _).mp hwa)).resolve_left (hSM (w : A) w.property)
      have hcft : c * f (t : A) ∈ M.map f := by rw [hct]; exact Ideal.mem_map_of_mem _ haM
      obtain ⟨y, hy⟩ := (IsLocalization.map_units L t).exists_left_inv
      have hrw : c = c * f (t : A) * y := by
        rw [mul_assoc, mul_comm (f (t : A)) y, hy, mul_one]
      rw [hrw]
      exact (M.map f).mul_mem_right y hcft
    · intro hc
      have hle : M.map f ≤ annOf L (f v) := by
        rw [Ideal.map_le_iff_le_comap]
        intro m hm
        rw [Ideal.mem_comap]
        exact mem_annOf.mpr (by rw [smul_eq_mul, ← map_mul, (hv m).mpr hm, map_zero])
      have := mem_annOf.mp (hle hc)
      rwa [smul_eq_mul] at this
  -- essentiality of the socle is transported
  have hessL : ∀ z : L, z ≠ 0 → ∃ c : L, c * z ≠ 0 ∧
      c * z ∈ Ideal.span ({f u₁} : Set L) ⊔ Ideal.span ({f u₂} : Set L) := by
    intro z hz
    obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.mk'_surjective S z
    have hzt : z * f (t : A) = f a := by rw [← hat]; exact IsLocalization.mk'_spec L a t
    have ha0 : a ≠ 0 := by
      intro h
      refine hz ?_
      rw [h, map_zero] at hzt
      exact (IsLocalization.map_units L t).mul_left_eq_zero.mp hzt
    obtain ⟨c, hc0, hc⟩ := hess a ha0
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp hc
    obtain ⟨α, rfl⟩ := Ideal.mem_span_singleton'.mp hp
    obtain ⟨γ, rfl⟩ := Ideal.mem_span_singleton'.mp hq
    have hval : f c * f (t : A) * z = f (c * a) := by
      rw [map_mul, show f c * f (t : A) * z = f c * (z * f (t : A)) by ring, hzt]
    refine ⟨f c * f (t : A), ?_, ?_⟩
    · rw [hval]
      intro h0
      obtain ⟨w, hw⟩ := (IsLocalization.eq_iff_exists S L).mp (by rw [h0, map_zero] :
        f (c * a) = f 0)
      have hw' : (w : A) * (α * u₁ + γ * u₂) = 0 := by rw [hpq]; simpa using hw
      have h1 : α * u₁ = 0 := by
        have hz1 : (σ * ((w : A) * α)) * u₁ = 0 := by
          have hexp : (σ * ((w : A) * α)) * u₁
              = σ * ((w : A) * (α * u₁ + γ * u₂)) - ((w : A) * γ) * (σ * u₂) := by ring
          rw [hexp, hw', (hu₂ σ).mpr hσ2]
          ring
        rcases hM₁p.mem_or_mem ((hu₁ _).mp hz1) with h | h
        · exact absurd h hσ1
        · rcases hM₁p.mem_or_mem h with h' | h'
          · exact absurd h' ((hmemS (w : A)).mp w.property).1
          · exact (hu₁ α).mpr h'
      have h2 : γ * u₂ = 0 := by
        have hz2 : (τ * ((w : A) * γ)) * u₂ = 0 := by
          have hexp : (τ * ((w : A) * γ)) * u₂
              = τ * ((w : A) * (α * u₁ + γ * u₂)) - ((w : A) * α) * (τ * u₁) := by ring
          rw [hexp, hw', (hu₁ τ).mpr hτ1]
          ring
        rcases hM₂p.mem_or_mem ((hu₂ _).mp hz2) with h | h
        · exact absurd h hτ2
        · rcases hM₂p.mem_or_mem h with h' | h'
          · exact absurd h' ((hmemS (w : A)).mp w.property).2
          · exact (hu₂ γ).mpr h'
      rw [← hpq, h1, h2, add_zero] at hc0
      exact hc0 rfl
    · rw [hval, ← hpq, map_add, map_mul, map_mul]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Ideal.mem_span_singleton'.mpr ⟨f α, rfl⟩))
        (Submodule.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨f γ, rfl⟩))
  -- the unique minimal prime is transported
  have hPL : (P.map f).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint S L P hP (hdisj P (Or.inl hPM₁))
  have hminL : ∀ Q : Ideal L, Q.IsPrime → P.map f ≤ Q := by
    intro Q hQ
    have := hQ
    exact Ideal.map_le_iff_le_comap.mpr (hmin (Q.comap f) (Ideal.comap_isPrime f Q))
  exact semilocal_core hLfgc hPL hminL hmax₁ hmax₂ hMneL htwoL
    (hannL M₁ u₁ hM₁p (Or.inl le_rfl) hu₁) (hannL M₂ u₂ hM₂p (Or.inr le_rfl) hu₂) hessL

end Localize

section Reduction

/-- **Vámos's Lemma 9** (J. LMS (2) **16** (1977), Lemma 9, p. 214): an FGC ring with a unique
minimal prime ideal `P` has Goldie dimension `1`.  Stated in the form used downstream: two ideals
inside `P` cannot meet in `0` unless one of them is zero.

The proof cuts `A` down to a quotient whose socle is exactly two simple modules, and then invokes
`no_two_simples`. -/
theorem eq_zero_of_span_inf_eq_bot (hA : IsFGCRing A) {P : Ideal A} (hP : P.IsPrime)
    (hmin : ∀ Q : Ideal A, Q.IsPrime → P ≤ Q) {x y : A} (hx : x ∈ P) (hy : y ∈ P)
    (hxy : Ideal.span ({x} : Set A) ⊓ Ideal.span ({y} : Set A) = ⊥) (hx0 : x ≠ 0) : y = 0 := by
  classical
  by_contra hy0
  have := hP
  have hwaist : ∀ I : Ideal A, P ≤ I ∨ I ≤ P :=
    hA.le_or_ge_of_isPrime_le_maximal hP fun m hm => hmin m hm.isPrime
  have hne_top : ∀ v : A, v ≠ 0 → annOf A v ≠ ⊤ := by
    intro v hv hc
    exact hv (by
      have h1 : (1 : A) ∈ annOf A v := by rw [hc]; exact Submodule.mem_top
      simpa using mem_annOf.mp h1)
  obtain ⟨m₁, hm₁, hm₁le⟩ := Ideal.exists_le_maximal _ (hne_top x hx0)
  obtain ⟨m₂, hm₂, hm₂le⟩ := Ideal.exists_le_maximal _ (hne_top y hy0)
  have hm₁mem : ∀ c : A, c * x = 0 → c ∈ m₁ := fun c hc =>
    hm₁le (mem_annOf.mpr (by rw [smul_eq_mul]; exact hc))
  have hm₂mem : ∀ c : A, c * y = 0 → c ∈ m₂ := fun c hc =>
    hm₂le (mem_annOf.mpr (by rw [smul_eq_mul]; exact hc))
  -- the two maximal ideals are distinct, since `A_{m}` is a valuation ring
  have hmne : m₁ ≠ m₂ := by
    rintro rfl
    have := hm₁.isPrime
    have hxK : x ∉ satKer m₁.primeCompl := by
      rintro ⟨s, hs, hsx⟩
      exact hs (hm₁mem s hsx)
    have hyK : y ∉ satKer m₁.primeCompl := by
      rintro ⟨s, hs, hsy⟩
      exact hs (hm₂mem s hsy)
    obtain ⟨z, hz1, hz2, hz0⟩ := exists_mem_inf_notMem_satKer hA m₁ hxK hyK
    refine hz0 ?_
    have hzb : z ∈ Ideal.span ({x} : Set A) ⊓ Ideal.span ({y} : Set A) :=
      Submodule.mem_inf.mpr ⟨hz1, hz2⟩
    rw [hxy, Submodule.mem_bot] at hzb
    rw [hzb]
    exact (satKer _).zero_mem
  -- the ideal to be killed
  set L₀ : Ideal A := Submodule.map (LinearMap.toSpanSingleton A A x) m₁ ⊔
    Submodule.map (LinearMap.toSpanSingleton A A y) m₂ with hL₀def
  have hmemMx : ∀ (c : A), c ∈ m₁ → c * x ∈ L₀ :=
    fun c hc => Submodule.mem_sup_left (Submodule.mem_map.mpr ⟨c, hc, rfl⟩)
  have hmemMy : ∀ (c : A), c ∈ m₂ → c * y ∈ L₀ :=
    fun c hc => Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨c, hc, rfl⟩)
  have hL₀P : L₀ ≤ P := by
    refine sup_le ?_ ?_ <;> rintro _ ⟨c, -, rfl⟩
    · exact P.mul_mem_left c hx
    · exact P.mul_mem_left c hy
  have hsplit : ∀ a b c d : A, a * x + b * y = c * x + d * y → (a - c) * x = 0 := by
    intro a b c d h
    have hmem : (a - c) * x ∈ Ideal.span ({x} : Set A) ⊓ Ideal.span ({y} : Set A) := by
      refine Submodule.mem_inf.mpr ⟨Ideal.mem_span_singleton'.mpr ⟨a - c, rfl⟩,
        Ideal.mem_span_singleton'.mpr ⟨d - b, ?_⟩⟩
      linear_combination -h
    rw [hxy, Submodule.mem_bot] at hmem
    exact hmem
  have hxL₀ : x ∉ L₀ := by
    intro hc
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp hc
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hp
    obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp hq
    rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, smul_eq_mul,
      smul_eq_mul] at hpq
    have h1 : (1 - a) * x = 0 := hsplit 1 0 a b (by rw [hpq]; ring)
    exact hm₁.ne_top ((Ideal.eq_top_iff_one _).mpr
      (by simpa using m₁.add_mem (hm₁mem _ h1) ha))
  have hyL₀ : y ∉ L₀ := by
    intro hc
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp hc
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hp
    obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp hq
    rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, smul_eq_mul,
      smul_eq_mul] at hpq
    have h1 : (0 - a) * x = 0 := hsplit 0 1 a b (by rw [hpq]; ring)
    have hax : a * x = 0 := by linear_combination -h1
    have h2 : (1 - b) * y = 0 := by linear_combination -hpq + hax
    exact hm₂.ne_top ((Ideal.eq_top_iff_one _).mpr
      (by simpa using m₂.add_mem (hm₂mem _ h2) hb))
  -- ### Zorn: kill as much as possible without killing `x` or `y`
  obtain ⟨Lm, -, hLmmax⟩ : ∃ D : Ideal A, L₀ ≤ D ∧
      Maximal (· ∈ {D : Ideal A | L₀ ≤ D ∧ D ≤ P ∧ x ∉ D ∧ y ∉ D}) D := by
    refine zorn_le_nonempty₀ _ (fun ch hchsub hchain w hw => ?_) L₀ ⟨le_rfl, hL₀P, hxL₀, hyL₀⟩
    refine ⟨sSup ch, ?_, fun z hz => le_sSup hz⟩
    rw [Set.mem_ofPred_eq]
    refine ⟨(hchsub hw).1.trans (le_sSup hw), sSup_le fun J hJ => (hchsub hJ).2.1, ?_, ?_⟩
    · intro hcon
      obtain ⟨J, hJ, hxJ⟩ :=
        (Submodule.mem_sSup_of_directed (z := x) ⟨w, hw⟩ hchain.directedOn).1 hcon
      exact (hchsub hJ).2.2.1 hxJ
    · intro hcon
      obtain ⟨J, hJ, hyJ⟩ :=
        (Submodule.mem_sSup_of_directed (z := y) ⟨w, hw⟩ hchain.directedOn).1 hcon
      exact (hchsub hJ).2.2.2 hyJ
  obtain ⟨hL₀Lm, hLmP, hxLm, hyLm⟩ := hLmmax.1
  -- ### pass to `A ⧸ Lm`
  set π : A →+* A ⧸ Lm := Ideal.Quotient.mk Lm with hπdef
  have hsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker π = Lm := Ideal.mk_ker
  have hLmm₁ : Lm ≤ m₁ := hLmP.trans (hmin m₁ hm₁.isPrime)
  have hLmm₂ : Lm ≤ m₂ := hLmP.trans (hmin m₂ hm₂.isPrime)
  have : m₁.IsMaximal := hm₁
  have : m₂.IsMaximal := hm₂
  have hmax₁ : (m₁.map π).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le hsurj (by rw [hker]; exact hLmm₁)
  have hmax₂ : (m₂.map π).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le hsurj (by rw [hker]; exact hLmm₂)
  have hPq : (P.map π).IsPrime :=
    Ideal.map_isPrime_of_surjective hsurj (by rw [hker]; exact hLmP)
  have hminq : ∀ Q : Ideal (A ⧸ Lm), Q.IsPrime → P.map π ≤ Q := by
    intro Q hQ
    have := hQ
    exact Ideal.map_le_iff_le_comap.mpr (hmin (Q.comap π) (Ideal.comap_isPrime π Q))
  have hker0 : Ideal.comap π (⊥ : Ideal (A ⧸ Lm)) = Lm := hker
  have hcomapm : ∀ m : Ideal A, Lm ≤ m → (m.map π).comap π = m := by
    intro m hm
    rw [Ideal.comap_map_of_surjective π hsurj, hker0, sup_eq_left.mpr hm]
  have hmemm : ∀ (m : Ideal A), Lm ≤ m → ∀ a : A, π a ∈ m.map π ↔ a ∈ m := by
    intro m hm a
    refine ⟨fun h => ?_, fun h => Ideal.mem_map_of_mem _ h⟩
    rw [← hcomapm m hm]
    exact Ideal.mem_comap.mpr h
  have hmneq : m₁.map π ≠ m₂.map π := fun hc =>
    hmne (by rw [← hcomapm m₁ hLmm₁, hc, hcomapm m₂ hLmm₂])
  have hπx0 : π x ≠ 0 := fun h => hxLm (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hπy0 : π y ≠ 0 := fun h => hyLm (Ideal.Quotient.eq_zero_iff_mem.mp h)
  -- the annihilators of `π x` and `π y` are the two maximal ideals
  have hannq : ∀ (m : Ideal A) (v : A), m.IsMaximal → Lm ≤ m → v ∉ Lm →
      (∀ e : A, e ∈ m → e * v ∈ Lm) → ∀ c : A ⧸ Lm, c * π v = 0 ↔ c ∈ m.map π := by
    intro m v hm hmle hvLm hmv c
    obtain ⟨a, rfl⟩ := hsurj c
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, hmemm m hmle a]
    refine ⟨fun hav => ?_, fun ham => hmv a ham⟩
    by_contra ham
    have htop : m ⊔ Ideal.span ({a} : Set A) = ⊤ := by
      by_contra hnt
      refine ham ?_
      have heq : m = m ⊔ Ideal.span ({a} : Set A) := hm.eq_of_le hnt le_sup_left
      rw [heq]
      exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self a)
    obtain ⟨mm, hmm, z, hz, hmz⟩ :=
      Submodule.mem_sup.mp (htop ▸ Submodule.mem_top (x := (1 : A)))
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hz
    refine hvLm ?_
    have hvrw : v = mm * v + t * (a * v) := by
      calc v = (mm + z) * v := by rw [hmz, one_mul]
        _ = mm * v + z * v := by ring
        _ = mm * v + t * (a * v) := by rw [← ht]; ring
    rw [hvrw]
    exact Lm.add_mem (hmv mm hmm) (Lm.mul_mem_left t hav)
  have hu₁q := hannq m₁ x hm₁ hLmm₁ hxLm (fun c hc => hL₀Lm (hmemMx c hc))
  have hu₂q := hannq m₂ y hm₂ hLmm₂ hyLm (fun c hc => hL₀Lm (hmemMy c hc))
  -- essentiality of the socle
  have hwaistq : ∀ I : Ideal (A ⧸ Lm), P.map π ≤ I ∨ I ≤ P.map π :=
    (hA.quotient Lm).le_or_ge_of_isPrime_le_maximal hPq fun m hm => hminq m hm.isPrime
  have hessq : ∀ z : A ⧸ Lm, z ≠ 0 → ∃ c : A ⧸ Lm, c * z ≠ 0 ∧
      c * z ∈ Ideal.span ({π x} : Set (A ⧸ Lm)) ⊔ Ideal.span ({π y} : Set (A ⧸ Lm)) := by
    intro z hz
    obtain ⟨c₁, hc₁0, hc₁P⟩ : ∃ c : A ⧸ Lm, c * z ≠ 0 ∧ c * z ∈ P.map π := by
      rcases hwaistq (Ideal.span ({z} : Set (A ⧸ Lm))) with h | h
      · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_map_of_mem π hx))
        exact ⟨c, by rw [hc]; exact hπx0, by rw [hc]; exact Ideal.mem_map_of_mem π hx⟩
      · exact ⟨1, by rwa [one_mul], by
          rw [one_mul]; exact h (Ideal.mem_span_singleton_self z)⟩
    obtain ⟨v, hvP, hv⟩ := (Ideal.mem_map_iff_of_surjective π hsurj).mp hc₁P
    have hvLm : v ∉ Lm := fun hc => hc₁0 (by
      rw [← hv]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hc)
    have hxy' : x ∈ Lm ⊔ Ideal.span ({v} : Set A) ∨ y ∈ Lm ⊔ Ideal.span ({v} : Set A) := by
      by_contra hcon
      push Not at hcon
      refine hvLm (hLmmax.2 ?_ le_sup_left
        (Submodule.mem_sup_right (Ideal.mem_span_singleton_self v)))
      exact ⟨hL₀Lm.trans le_sup_left,
        sup_le hLmP (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hvP)), hcon.1, hcon.2⟩
    have hkey : ∀ u : A, u ∈ Lm ⊔ Ideal.span ({v} : Set A) →
        ∃ d : A ⧸ Lm, d * (c₁ * z) = π u := by
      intro u hu
      obtain ⟨l, hl, e, he, hle⟩ := Submodule.mem_sup.mp hu
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp he
      refine ⟨π d, ?_⟩
      rw [← hv, ← map_mul, ← hle, ← hd, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hl, zero_add]
    rcases hxy' with h | h
    · obtain ⟨d, hd⟩ := hkey x h
      refine ⟨d * c₁, ?_, ?_⟩
      · rw [mul_assoc, hd]; exact hπx0
      · rw [mul_assoc, hd]
        exact Submodule.mem_sup_left (Ideal.mem_span_singleton_self _)
    · obtain ⟨d, hd⟩ := hkey y h
      refine ⟨d * c₁, ?_, ?_⟩
      · rw [mul_assoc, hd]; exact hπy0
      · rw [mul_assoc, hd]
        exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)
  exact no_two_simples (hA.quotient Lm) hPq hminq hmax₁ hmax₂ hmneq hu₁q hu₂q hessq

/-- **Goldie dimension `1`, unrestricted**: over an FGC ring with a unique minimal prime, any two
nonzero ideals meet.  `eq_zero_of_span_inf_eq_bot` gives this for elements of `P`; the waist
property of `P` pushes an arbitrary nonzero ideal into `P`. -/
theorem inf_ne_bot_of_unique_minimalPrime (hA : IsFGCRing A) {P : Ideal A} (hP : P.IsPrime)
    (hmin : ∀ Q : Ideal A, Q.IsPrime → P ≤ Q) {I J : Ideal A} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    I ⊓ J ≠ ⊥ := by
  intro hc
  have hwaist : ∀ K : Ideal A, P ≤ K ∨ K ≤ P :=
    hA.le_or_ge_of_isPrime_le_maximal hP fun m hm => hmin m hm.isPrime
  by_cases hP0 : P = ⊥
  · subst hP0
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff I).mp hI
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff J).mp hJ
    have hxy : x * y ∈ I ⊓ J :=
      Submodule.mem_inf.mpr ⟨I.mul_mem_right y hx, J.mul_mem_left x hy⟩
    rw [hc] at hxy
    rcases hP.mem_or_mem hxy with h | h
    · exact hx0 ((Submodule.mem_bot A).mp h)
    · exact hy0 ((Submodule.mem_bot A).mp h)
  · have hpush : ∀ K : Ideal A, K ≠ ⊥ → ∃ v : A, v ∈ K ∧ v ∈ P ∧ v ≠ 0 := by
      intro K hK
      rcases hwaist K with h | h
      · obtain ⟨v, hvP, hv0⟩ := (Submodule.ne_bot_iff P).mp hP0
        exact ⟨v, h hvP, hvP, hv0⟩
      · obtain ⟨v, hvK, hv0⟩ := (Submodule.ne_bot_iff K).mp hK
        exact ⟨v, hvK, h hvK, hv0⟩
    obtain ⟨x, hxI, hxP, hx0⟩ := hpush I hI
    obtain ⟨y, hyJ, hyP, hy0⟩ := hpush J hJ
    have hspan : Ideal.span ({x} : Set A) ⊓ Ideal.span ({y} : Set A) = ⊥ := by
      refine le_bot_iff.mp fun v hv => ?_
      obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.mp hv
      have hvIJ : v ∈ I ⊓ J := Submodule.mem_inf.mpr
        ⟨Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxI) hv1,
          Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hyJ) hv2⟩
      rw [hc] at hvIJ
      exact hvIJ
    exact hy0 (eq_zero_of_span_inf_eq_bot hA hP hmin hxP hyP hspan hx0)

/-- **Vámos, Lemma 12, first half** (p. 218): in an FGC ring, a prime ideal `P` contained in the
Jacobson radical is **uniserial** — the ideals inside it are totally ordered.

This is *not* the same as `IsFGCRing.le_total_of_le_minimalPrime`: `P` need not be minimal.  Vámos's
argument: primes inside `P` are waists, hence totally ordered, hence for `N ≤ P` the ring `A ⧸ N`
has a unique minimal prime; Lemma 9 then forbids two nonzero ideals of `A ⧸ N` from meeting in
`0`. -/
theorem le_total_of_le_jacobson_prime (hA : IsFGCRing A) {P : Ideal A} (hP : P.IsPrime)
    (hPJ : ∀ m : Ideal A, m.IsMaximal → P ≤ m) (I J : Ideal A) (hI : I ≤ P) :
    I ≤ J ∨ J ≤ I := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  obtain ⟨x, hxI, hxJ⟩ := IsConcreteLE.not_le_iff_exists.mp h1
  obtain ⟨y, hyJ, hyI⟩ := IsConcreteLE.not_le_iff_exists.mp h2
  have := hP
  set N : Ideal A := I ⊓ J with hNdef
  have hNP : N ≤ P := le_trans inf_le_left hI
  have hwaistP : ∀ K : Ideal A, P ≤ K ∨ K ≤ P :=
    hA.le_or_ge_of_isPrime_le_maximal hP hPJ
  -- every minimal prime over `N` lies inside `P`, hence is itself a waist
  have hqP : ∀ q : Ideal A, q ∈ N.minimalPrimes → q ≤ P := by
    intro q hq
    rcases hwaistP q with h | h
    · exact hq.2 ⟨hP, hNP⟩ h
    · exact h
  have hqwaist : ∀ q : Ideal A, q ∈ N.minimalPrimes → ∀ K : Ideal A, q ≤ K ∨ K ≤ q := by
    intro q hq
    exact hA.le_or_ge_of_isPrime_le_maximal hq.1.1 fun m hm => (hqP q hq).trans (hPJ m hm)
  have huniq : ∀ q q' : Ideal A, q ∈ N.minimalPrimes → q' ∈ N.minimalPrimes → q = q' := by
    intro q q' hq hq'
    rcases hqwaist q hq q' with h | h
    · exact le_antisymm h (hq'.2 hq.1 h)
    · exact le_antisymm (hq.2 hq'.1 h) h
  -- pick the minimal prime and pass to `A ⧸ N`
  obtain ⟨m₀, hm₀, hm₀le⟩ := Ideal.exists_le_maximal N (fun hc => hP.ne_top (le_antisymm le_top
    (hc ▸ hNP)))
  have := hm₀.isPrime
  obtain ⟨p, hp, -⟩ := Ideal.exists_minimalPrimes_le hm₀le
  set π : A →+* A ⧸ N := Ideal.Quotient.mk N with hπdef
  have hsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have := hp.1.1
  have hPq : (p.map π).IsPrime :=
    Ideal.map_isPrime_of_surjective hsurj (by rw [hπdef, Ideal.mk_ker]; exact hp.1.2)
  have hminq : ∀ Q : Ideal (A ⧸ N), Q.IsPrime → p.map π ≤ Q := by
    intro Q hQ
    have := hQ
    have hcp : (Q.comap π).IsPrime := Ideal.comap_isPrime π Q
    have hNQ : N ≤ Q.comap π := by
      intro v hv
      exact Ideal.mem_comap.mpr (by rw [Ideal.Quotient.eq_zero_iff_mem.mpr hv]; exact Q.zero_mem)
    obtain ⟨p', hp', hp'le⟩ := Ideal.exists_minimalPrimes_le hNQ
    rw [huniq p p' hp hp']
    exact Ideal.map_le_iff_le_comap.mpr hp'le
  -- the images of `I` and `J` are nonzero and meet in zero
  have hIq : I.map π ≠ ⊥ := by
    intro hcon
    refine hxJ ?_
    have hmem : π x ∈ I.map π := Ideal.mem_map_of_mem π hxI
    rw [hcon, Submodule.mem_bot] at hmem
    exact (Submodule.mem_inf.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmem)).2
  have hJq : J.map π ≠ ⊥ := by
    intro hcon
    refine hyI ?_
    have hmem : π y ∈ J.map π := Ideal.mem_map_of_mem π hyJ
    rw [hcon, Submodule.mem_bot] at hmem
    exact (Submodule.mem_inf.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmem)).1
  refine inf_ne_bot_of_unique_minimalPrime (hA.quotient N) hPq hminq hIq hJq ?_
  refine le_bot_iff.mp fun v hv => ?_
  obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.mp hv
  obtain ⟨a, haI, ha⟩ := (Ideal.mem_map_iff_of_surjective π hsurj).mp hv1
  obtain ⟨b, hbJ, hb⟩ := (Ideal.mem_map_iff_of_surjective π hsurj).mp hv2
  have hsub : a - b ∈ N := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ha, hb, sub_self]
  have haJ : a ∈ J := by
    have hrw : a = b + (a - b) := by ring
    rw [hrw]
    exact J.add_mem hbJ (Submodule.mem_inf.mp hsub).2
  rw [Submodule.mem_bot, ← ha]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_inf.mpr ⟨haI, haJ⟩)

end Reduction

end UniformFGC

/-! ## Vámos's Lemmas 9 and 12, and their consequences for FGC domains -/

section Vamos

variable {A : Type u} [CommRing A]


/-- **The last step of Vámos's Lemma 12** (p. 217), isolated and proved: in a *domain*, a nonzero
**uniserial** ideal `P` cannot lie in two distinct maximal ideals.

For `0 ≠ x ∈ P`, the ideals `M x` and `N x` both sit below `P`, hence are comparable; cancelling
`x` (legitimate in a domain) gives `M ≤ N` or `N ≤ M`, and maximality finishes.  Vámos's own
sentence is "`M_i x ≠ R x` since `R` is a domain, but `M₁ x` and `M₂ x` are not comparable since
`R x / M_i x` is simple" — the same cancellation, stated contrapositively.

Together with `IsFGCRing.le_or_ge_of_isPrime_le_maximal` this reduces
`IsFGCRing.existsUnique_maximal_of_isDomain` to Vámos's Lemma 9: it remains only to know that `P`
is uniserial after localizing at `A \ (M ∪ N)`, where `P` *does* lie in the Jacobson radical. -/
theorem le_total_of_le_total_below [IsDomain A] {P : Ideal A} (hP0 : P ≠ ⊥)
    (huni : ∀ I J : Ideal A, I ≤ P → I ≤ J ∨ J ≤ I) (M N : Ideal A) :
    M ≤ N ∨ N ≤ M := by
  obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  set φ : A →ₗ[A] A := LinearMap.toSpanSingleton A A x with hφ
  have hφ_apply : ∀ k : A, φ k = k * x := fun k => rfl
  have hmapP : ∀ K : Ideal A, Submodule.map φ K ≤ P := by
    intro K y hy
    obtain ⟨k, -, rfl⟩ := Submodule.mem_map.mp hy
    rw [hφ_apply]
    exact P.mul_mem_left k hxP
  have hcancel : ∀ K K' : Ideal A, Submodule.map φ K ≤ Submodule.map φ K' → K ≤ K' := by
    intro K K' h k hk
    obtain ⟨k', hk', hkk⟩ := Submodule.mem_map.mp (h (Submodule.mem_map_of_mem hk))
    rw [hφ_apply, hφ_apply] at hkk
    exact mul_right_cancel₀ hx0 hkk ▸ hk'
  exact (huni _ _ (hmapP M)).imp (hcancel M N) (hcancel N M)

/-- Consequently a domain with a nonzero uniserial ideal has **exactly one** maximal ideal. -/
theorem eq_of_isMaximal_of_le_total_below [IsDomain A] {P : Ideal A} (hP0 : P ≠ ⊥)
    (huni : ∀ I J : Ideal A, I ≤ P → I ≤ J ∨ J ≤ I)
    {M N : Ideal A} (hM : M.IsMaximal) (hN : N.IsMaximal) : M = N :=
  (le_total_of_le_total_below hP0 huni M N).elim (hM.eq_of_le hN.ne_top)
    fun h => (hN.eq_of_le hM.ne_top h).symm

/-- **Vámos, *The decomposition of finitely generated modules and fractionally self-injective
rings*, J. LMS (2) **16** (1977), Lemma 12** (p. 217), for the FGC case; equivalently
**S. Wiegand, *Semilocal domains whose finitely generated modules are direct sums of cyclics*,
Proc. AMS **50** (1975) 73–76, Theorem**: a nonzero prime ideal of an
FGC domain is contained in a **unique** maximal ideal.

(Shores–Wiegand's own Proposition 3.3 proves this for *CF*-rings, which is a different — a
priori stronger — hypothesis than FGC; that is exactly why S. Wiegand's paper exists.)

The proof is Vámos's: localize at `S = A ∖ (M ∪ N)`.  There `P S⁻¹A` is a nonzero prime inside
the Jacobson radical, so `UniformFGC.le_total_of_le_jacobson_prime` (Lemma 9 applied to the
quotients `S⁻¹A ⧸ (I ⊓ J)`) makes it uniserial, and `le_total_of_le_total_below` then makes the
whole ideal lattice of `S⁻¹A` a chain — so `M S⁻¹A` and `N S⁻¹A` are comparable, and contracting
gives `M ≤ N` or `N ≤ M`. -/
theorem IsFGCRing.existsUnique_maximal_of_isDomain [IsDomain A] (hA : IsFGCRing A) {P : Ideal A}
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) : ∃! m : Ideal A, m.IsMaximal ∧ P ≤ m := by
  classical
  obtain ⟨M, hM, hPM⟩ := Ideal.exists_le_maximal P hP.ne_top
  refine ⟨M, ⟨hM, hPM⟩, ?_⟩
  rintro N ⟨hN, hPN⟩
  by_contra hNM
  have hMp := hM.isPrime
  have hNp := hN.isPrime
  -- localize at `A ∖ (M ∪ N)`
  set S : Submonoid A := M.primeCompl ⊓ N.primeCompl with hSdef
  have hmemS : ∀ x : A, x ∈ S ↔ (x ∉ M ∧ x ∉ N) := fun _ => Submonoid.mem_inf
  have hS0 : S ≤ nonZeroDivisors A := fun s hs =>
    mem_nonZeroDivisors_of_ne_zero fun h => ((hmemS s).mp hs).1 (h ▸ M.zero_mem)
  set L := Localization S with hLdef
  set f : A →+* L := algebraMap A L with hfdef
  have : IsDomain L := IsLocalization.isDomain_of_le_nonZeroDivisors L hS0
  have hfinj : Function.Injective f := IsLocalization.injective L hS0
  have hLfgc : IsFGCRing L := isFGCRing_of_isLocalization hA S L
  have hdisj : ∀ K : Ideal A, (K ≤ M ∨ K ≤ N) → Disjoint (S : Set A) (K : Set A) := by
    intro K hK
    refine Set.disjoint_left.mpr fun a ha haK => ?_
    rcases hK with h | h
    · exact ((hmemS a).mp ha).1 (h haK)
    · exact ((hmemS a).mp ha).2 (h haK)
  have hcomap : ∀ K : Ideal A, K.IsPrime → (K ≤ M ∨ K ≤ N) → (K.map f).comap f = K :=
    fun K hKp hK => IsLocalization.under_map_of_isPrime_disjoint S L hKp (hdisj K hK)
  have hmemmap : ∀ K : Ideal A, K.IsPrime → (K ≤ M ∨ K ≤ N) → ∀ r : A,
      f r ∈ K.map f ↔ r ∈ K := by
    intro K hKp hK r
    refine ⟨fun h => ?_, fun h => Ideal.mem_map_of_mem _ h⟩
    rw [← hcomap K hKp hK]
    exact Ideal.mem_comap.mpr h
  have hpM : (M.map f).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint S L M hMp (hdisj M (Or.inl le_rfl))
  have hpN : (N.map f).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint S L N hNp (hdisj N (Or.inr le_rfl))
  have htwoL : ∀ z : L, z ∉ M.map f → z ∉ N.map f → IsUnit z := by
    intro z hz1 hz2
    obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.mk'_surjective S z
    have hzt : z * f (t : A) = f a := by rw [← hat]; exact IsLocalization.mk'_spec L a t
    have ht₁ : f (t : A) ∉ M.map f := fun hc =>
      ((hmemS (t : A)).mp t.property).1 ((hmemmap M hMp (Or.inl le_rfl) _).mp hc)
    have ht₂ : f (t : A) ∉ N.map f := fun hc =>
      ((hmemS (t : A)).mp t.property).2 ((hmemmap N hNp (Or.inr le_rfl) _).mp hc)
    have ha₁ : a ∉ M := by
      intro hc
      refine hz1 ?_
      have hfa : f a ∈ M.map f := Ideal.mem_map_of_mem _ hc
      rw [← hzt] at hfa
      exact (hpM.mem_or_mem hfa).resolve_right ht₁
    have ha₂ : a ∉ N := by
      intro hc
      refine hz2 ?_
      have hfa : f a ∈ N.map f := Ideal.mem_map_of_mem _ hc
      rw [← hzt] at hfa
      exact (hpN.mem_or_mem hfa).resolve_right ht₂
    have hunita : IsUnit (f a) := IsLocalization.map_units L ⟨a, (hmemS a).mpr ⟨ha₁, ha₂⟩⟩
    rw [← hzt] at hunita
    exact isUnit_of_mul_isUnit_left hunita
  -- `P L` is a nonzero prime inside the Jacobson radical of `L`
  have hPL : (P.map f).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint S L P hP (hdisj P (Or.inl hPM))
  have hPL0 : P.map f ≠ ⊥ := by
    obtain ⟨z, hzP, hz0⟩ := (Submodule.ne_bot_iff P).mp hP0
    intro hc
    have hmem : f z ∈ P.map f := Ideal.mem_map_of_mem f hzP
    rw [hc, Submodule.mem_bot] at hmem
    exact hz0 (hfinj (by rw [hmem, map_zero]))
  have hPLM : P.map f ≤ M.map f := Ideal.map_mono hPM
  have hPLN : P.map f ≤ N.map f := Ideal.map_mono hPN
  have hPLJ : ∀ m : Ideal L, m.IsMaximal → P.map f ≤ m := by
    intro m hm
    by_contra hcon
    obtain ⟨z, hzP, hzm⟩ := IsConcreteLE.not_le_iff_exists.mp hcon
    have htop : m ⊔ Ideal.span ({z} : Set L) = ⊤ := by
      by_contra hnt
      refine hzm ?_
      have heq : m = m ⊔ Ideal.span ({z} : Set L) := hm.eq_of_le hnt le_sup_left
      rw [heq]
      exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self z)
    obtain ⟨w, hw, v, hv, hwv⟩ :=
      Submodule.mem_sup.mp (htop ▸ Submodule.mem_top (x := (1 : L)))
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hv
    have htz : t * z ∈ P.map f := (P.map f).mul_mem_left t hzP
    have hwu : IsUnit w := by
      refine htwoL w (fun hc => hpM.ne_top ((Ideal.eq_top_iff_one _).mpr ?_))
        (fun hc => hpN.ne_top ((Ideal.eq_top_iff_one _).mpr ?_))
      · rw [← hwv, ← ht]
        exact (M.map f).add_mem hc (hPLM htz)
      · rw [← hwv, ← ht]
        exact (N.map f).add_mem hc (hPLN htz)
    exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m hw hwu)
  -- Lemma 9 makes `P L` uniserial, and then all ideals of `L` are comparable
  have huni := UniformFGC.le_total_of_le_jacobson_prime hLfgc hPL hPLJ
  refine hNM ?_
  rcases le_total_of_le_total_below hPL0 huni (M.map f) (N.map f) with h | h
  · have hMN : M ≤ N := fun a ha =>
      (hmemmap N hNp (Or.inr le_rfl) a).mp (h ((hmemmap M hMp (Or.inl le_rfl) a).mpr ha))
    exact (hM.eq_of_le hN.ne_top hMN).symm
  · have hNMle : N ≤ M := fun a ha =>
      (hmemmap M hMp (Or.inl le_rfl) a).mp (h ((hmemmap N hNp (Or.inr le_rfl) a).mpr ha))
    exact hN.eq_of_le hM.ne_top hNMle

/-- **Vámos, Lemma 9** (p. 214) in the form used here: the unique minimal prime of an FGC ring is
**uniserial** as a module, i.e. the ideals contained in it are totally ordered.

Vámos proves that an FGC ring with a unique minimal prime has Goldie dimension `1`; uniseriality
of `P` is the immediate consequence (if `I, J ≤ P` were incomparable then `A ⧸ (I ⊓ J)` would
still have a unique minimal prime but Goldie dimension `> 1`). -/
theorem IsFGCRing.le_total_of_le_minimalPrime (hA : IsFGCRing A) {P : Ideal A}
    (hP : P.IsPrime) (hmin : ∀ Q : Ideal A, Q.IsPrime → P ≤ Q) (I J : Ideal A)
    (hI : I ≤ P) (hJ : J ≤ P) : I ≤ J ∨ J ≤ I := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  obtain ⟨x, hxI, hxJ⟩ := IsConcreteLE.not_le_iff_exists.mp h1
  obtain ⟨y, hyJ, hyI⟩ := IsConcreteLE.not_le_iff_exists.mp h2
  have := hP
  set N : Ideal A := I ⊓ J with hNdef
  set π : A →+* A ⧸ N := Ideal.Quotient.mk N with hπdef
  have hsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hNP : N ≤ P := le_trans inf_le_left hI
  have hPq : (P.map π).IsPrime :=
    Ideal.map_isPrime_of_surjective hsurj (by rw [hπdef, Ideal.mk_ker]; exact hNP)
  have hminq : ∀ Q : Ideal (A ⧸ N), Q.IsPrime → P.map π ≤ Q := by
    intro Q hQ
    have := hQ
    exact Ideal.map_le_iff_le_comap.mpr (hmin (Q.comap π) (Ideal.comap_isPrime π Q))
  have hπx0 : π x ≠ 0 := fun h =>
    hxJ (Submodule.mem_inf.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)).2
  have hπy0 : π y ≠ 0 := fun h =>
    hyI (Submodule.mem_inf.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)).1
  have hinf : Ideal.span ({π x} : Set (A ⧸ N)) ⊓ Ideal.span ({π y} : Set (A ⧸ N)) = ⊥ := by
    refine le_bot_iff.mp fun v hv => ?_
    obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.mp hv
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hv1
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hv2
    obtain ⟨a', rfl⟩ := hsurj a
    obtain ⟨b', rfl⟩ := hsurj b
    rw [← map_mul] at ha hb
    have hsub : a' * x - b' * y ∈ N := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ha, hb, sub_self]
    have hbyI : b' * y ∈ I := by
      have hrw : b' * y = a' * x - (a' * x - b' * y) := by ring
      rw [hrw]
      exact I.sub_mem (I.mul_mem_left a' hxI) ((Submodule.mem_inf.mp hsub).1)
    have hbyN : b' * y ∈ N := Submodule.mem_inf.mpr ⟨hbyI, J.mul_mem_left b' hyJ⟩
    rw [Submodule.mem_bot, ← hb]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hbyN
  exact hπy0 (UniformFGC.eq_zero_of_span_inf_eq_bot (hA.quotient N) hPq hminq
    (Ideal.mem_map_of_mem π (hI hxI)) (Ideal.mem_map_of_mem π (hJ hyJ)) hinf hπx0)

end Vamos

/-! ## `h`-locality of an FGC domain -/

section HLocalDomain

variable {A : Type u} [CommRing A]

/-- **Clause (c) of "almost maximal Bézout domain"** (Brandal–Wiegand 1978, p. 199): a nonzero
ideal of an FGC domain is contained in only finitely many maximal ideals.

This is kernel 1 (`IsFGCRing.finite_minimalPrimes`) applied to `A ⧸ J`, together with Vámos's
Lemma 12: the minimal primes over `J` are finite in number, each is nonzero, hence each lies in a
unique maximal ideal, and every maximal ideal over `J` contains one of them. -/
theorem IsFGCRing.finite_maximal_of_ne_bot [IsDomain A] (hA : IsFGCRing A) {J : Ideal A}
    (hJ : J ≠ ⊥) : {m : Ideal A | m.IsMaximal ∧ J ≤ m}.Finite := by
  classical
  have hfin : J.minimalPrimes.Finite := by
    rw [Ideal.minimalPrimes_eq_comap]
    exact Set.Finite.image _ (hA.quotient J).finite_minimalPrimes
  have hex : ∀ m : Ideal A, m.IsMaximal → J ≤ m → ∃ p, p ∈ J.minimalPrimes ∧ p ≤ m := by
    intro m hm hJm
    have := hm.isPrime
    exact Ideal.exists_minimalPrimes_le hJm
  choose! g hg1 hg2 using hex
  refine Set.Finite.of_finite_image (f := g) (hfin.subset ?_) ?_
  · rintro _ ⟨m, hm, rfl⟩
    exact hg1 m hm.1 hm.2
  · intro m hm m' hm' hff
    have hp : g m ∈ J.minimalPrimes := hg1 m hm.1 hm.2
    have h0 : g m ≠ ⊥ := fun hc => hJ (le_bot_iff.mp (hc ▸ hp.1.2))
    obtain ⟨M₀, -, huniq⟩ := hA.existsUnique_maximal_of_isDomain hp.1.1 h0
    rw [huniq m ⟨hm.1, hg2 m hm.1 hm.2⟩,
      huniq m' ⟨hm'.1, (le_of_eq hff).trans (hg2 m' hm'.1 hm'.2)⟩]

/-- **An FGC domain is `h`-local** (`PROP_000166`): clause (b) is Vámos's Lemma 12 and clause (c)
is kernel 1. -/
theorem IsFGCRing.isHLocal_of_isDomain [IsDomain A] (hA : IsFGCRing A) : IsHLocal A :=
  ⟨fun _ hI _ => hA.finite_maximal_of_ne_bot hI,
    fun _ hP hP0 => hA.existsUnique_maximal_of_isDomain hP hP0⟩

/-- **An FGC domain is an almost maximal Bézout domain**: every proper quotient is linearly
compact.  Brandal LNM 723 Theorem 2.9 (`isLinearlyCompact_quotient_of_isHLocal'`) applied to
`h`-locality plus Gill's theorem at each maximal ideal. -/
theorem IsFGCRing.isLinearlyCompact_quotient_of_isDomain [IsDomain A] (hA : IsFGCRing A)
    {I : Ideal A} (hI : I ≠ ⊥) : IsLinearlyCompact (A ⧸ I) (A ⧸ I) :=
  isLinearlyCompact_quotient_of_isHLocal' hA.isHLocal_of_isDomain
    (fun m hm => by
      have : m.IsPrime := hm.isPrime
      exact hA.isAlmostMaximalValuation_localization m) hI

end HLocalDomain

end DartLean
