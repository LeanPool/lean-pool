/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.ChainConditions.LocalIdempotents
public import LeanPool.Dart.Proofs.Injectivity.OrthogonalFinite
public import LeanPool.Dart.Proofs.Injectivity.OsofskyCounting
public import LeanPool.Dart.Proofs.Socle.OsofskySimpleClasses
public import LeanPool.Dart.Proofs.RingProperties.P81.Def
public import LeanPool.Dart.Proofs.RingTheorems.T115
public import LeanPool.Dart.Proofs.RingTheorems.T212
public import LeanPool.Dart.Proofs.RingTheorems.T278
public import LeanPool.Dart.RingProperties.P78.Def
public import LeanPool.Dart.Proofs.Modules.QuotientModuleBridge

/-! # Pseudo-Frobenius rings: the Osofsky core

DART's `PROP_000078` ("pseudo-Frobenius") is formalized in `DartLean/RingProperties/P78/Def.lean`
as `P78 = P80.left ∧ P103.left`, i.e. **left self-injective and finitely cogenerated** — which is
condition (3) of the Azumaya–Kato–Osofsky–Utumi theorem (Nicholson–Yousif, *Quasi-Frobenius
Rings*, CUP 2003, Theorem 1.56; Lam, *Lectures on Modules and Rings*, (19.25); Osofsky, *A
generalization of quasi-Frobenius rings*, J. Algebra **4** (1966) 373–387, Theorem 1).

This file collects the shared core of the PF rules `T82`, `T84`, `T86`, `T87`.  Everything is
left-handed, per this repo's convention.

## What is proved here

* **Self-injective ⟹ semiregular ⟹ `I₀`** (`isSemiregularRing_of_injective`,
  `isSemipotentRing_of_injective`) — Utumi's theorem, routed through
  `DartLean/Slop/CSContinuous/Continuous.lean` (C1 + C2 ⟹ semiregular).
* **Self-injective + finitely cogenerated ⟹ semiperfect**
  (`isSemiperfectRing_of_injective_of_finitelyCogenerated`), with the explicit principal
  indecomposable decomposition `1 = ∑ eᵢ` into primitive idempotents with maximal `topKernel`
  (`exists_completeOrthogonalIdempotents_of_injective_of_finitelyCogenerated`).
* **Self-injective + finitely cogenerated ⟹ `R` contains an injective hull of every simple left
  module** (`exists_isEssentialIn_span_singleton_of_isSimpleModule`) — Osofsky's Lemma 1
  criterion for `_R R` to be a cogenerator — and hence **⟹ left Kasch**
  (`kasch_of_injective_of_finitelyCogenerated`).  This is the Nakayama-permutation counting
  argument of `DartLean/Slop/Injectivity/NakayamaPermutation.lean` with "left Artinian"
weakened to "finitely
  cogenerated".
* **Bass's uniqueness of projective covers** in the form "isomorphic tops ⟹ isomorphic principal
  indecomposables" (`nonempty_linearEquiv_span_of_nonempty_quotTopKernel_equiv`), the converse of
  `nonempty_quotSmulTop_equiv_of_linearEquiv`.
* **Self-injective + Kasch + finite uniform dimension ⟹ finitely cogenerated**
  (`finitelyCogenerated_of_injective_of_kasch_of_hasFiniteUniformDimension`).

* **Osofsky's finiteness theorem** (`hasFiniteUniformDimension_of_injective_of_kasch`): *a left
  self-injective left Kasch ring has finite left uniform dimension* — the whole content of
  Osofsky 1966, proof of Theorem 1, and hence `finitelyCogenerated_of_injective_of_kasch` and
  `T84` outright.  See below.

## Osofsky's finiteness theorem: how it is proved here

The set-theoretic and counting halves live in

* `DartLean/Slop/Framework/UltrafilterCardinality.lean` — `#α < #(Ultrafilter α)` for infinite
    `α`, which
  **replaces Tarski's almost-disjoint family lemma** (Osofsky's Lemma 6) outright;
* `DartLean/Slop/Socle/BooleanCentralIdempotents.lean` — a copy of `𝒫 ι` inside the central
    idempotents
  of a ring forces more than `#ι` pairwise non-isomorphic simple modules;
* `DartLean/Slop/Socle/HomogeneousCentralCover.lean` — Osofsky's Lemmas 7–8: in a semiprime, left
  nonsingular, left CS ring the homogeneous parts of the socle have central covers forming such a
  Boolean algebra;
* `DartLean/Slop/Injectivity/OsofskyCounting.lean` — the same with `Q = R ⧸ J(R)` for left
    self-injective `R`,
  packaged as `exists_maximal_separating_quotient_jacobson_of_injective`.

The `R`/`R ⧸ J(R)` bookkeeping that connects that machine to the Kasch hypothesis is

* `DartLean/Slop/Modules/QuotientModuleBridge.lean` — an `R ⧸ J`-module is an `R`-module with the
    *same*
  submodule lattice and the *same* linear maps (`isSimpleModule_quotient_iff`,
  `LinearEquiv.quotientOfRestrictScalars`);
* `DartLean/Slop/Socle/OsofskySimpleClasses.lean` — `SimpleClass R`, the type of isomorphism
    classes of
  simple left `R`-modules, and `quotTopKernelEquivSpanQuotient`, the identification
  `R ⧸ topKernel R e ≃ₗ[R] (R ⧸ J(R)) ē` of the top of `R e` with a principal left ideal of the
  radical quotient.

Given those, the proof below runs in seven steps: Kasch + CS gives every isomorphism class of
simple modules an injective hull `R g` inside `R` with `g` a *local* idempotent
(`exists_isLocalIdempotent_isEssentialIn_of_isSimpleModule`), so `(R ⧸ J) gBar` is a minimal left
ideal of `R ⧸ J`; Bass's uniqueness of projective covers makes `[U] ↦ [R g_U / J g_U]` injective
on `SimpleClass R`, which is exactly pairwise non-isomorphism of that family of minimal left
ideals; the counting argument then produces a maximal left ideal of `R ⧸ J` for *every*
ultrafilter on `SimpleClass R`, pairwise separated by central elements, and pulling those back to
`R` embeds `Ultrafilter (SimpleClass R)` into `SimpleClass R` — so `SimpleClass R` is **finite**.
Finiteness makes the injective self-map surjective, i.e. every simple module is a summand of
`R ⧸ J(R)`, whence `R ⧸ J(R)` is **semisimple**; that forbids infinite orthogonal families of
idempotents, and `OrthogonalFinite.hasFiniteUniformDimension_of_orthogonallyFinite` finishes.
-/

@[expose] public section

namespace DartLean

universe u

variable {R : Type u} [Ring R]



section SelfInjective

/-- **Utumi's theorem**, self-injective form: a left self-injective ring is semiregular. -/
theorem isSemiregularRing_of_injective (hinj : Module.Injective R R) : IsSemiregularRing R :=
  isSemiregularRing_of_isCSRing_of_isC2 (isCSRing_of_injective hinj)
    (DartLean.isC2Ring_of_injective' hinj)

/-- A semiregular ring is semipotent (`I₀`). -/
theorem isSemipotentRing_of_isSemiregularRing (h : IsSemiregularRing R) : IsSemipotentRing R := by
  intro x hx
  obtain ⟨e, he, hmem, hsmall⟩ := h x
  refine ⟨e, he, hmem, ?_⟩
  rintro rfl
  exact hx (by simpa using hsmall)

/-- A left self-injective ring is semipotent (`I₀`). -/
theorem isSemipotentRing_of_injective (hinj : Module.Injective R R) : IsSemipotentRing R :=
  isSemipotentRing_of_isSemiregularRing (isSemiregularRing_of_injective hinj)

end SelfInjective

section Decomposition

/-- An orthogonally finite ring splits `1` into a finite *complete orthogonal* family of
primitive idempotents (`exists_splitsIntoPrimitives_one`, reindexed by `Fin l.length`). -/
theorem exists_completeOrthogonalIdempotents_isPrimitiveIdempotent
    (horth : ¬ ∃ f : ℕ → R, OrthogonalIdempotents f ∧ ∀ n, f n ≠ 0) :
    ∃ (n : ℕ) (e : Fin n → R), CompleteOrthogonalIdempotents e ∧
      ∀ i, TauCeti.IsPrimitiveIdempotent (e i) := by
  obtain ⟨l, hprim, hpw, -, hsum⟩ := exists_splitsIntoPrimitives_one horth
  refine ⟨l.length, l.get, ?_, fun i => hprim _ (List.get_mem l i)⟩
  refine CompleteOrthogonalIdempotents.iff_ortho_complete.mpr ⟨?_, ?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact ((List.pairwise_iff_get.mp hpw) i j h).1
    · exact ((List.pairwise_iff_get.mp hpw) j i h).2
  · rw [← List.sum_ofFn, List.ofFn_get, hsum]

/-- A local idempotent has a simple top, i.e. `topKernel R e` is a maximal left ideal. -/
theorem isMaximal_topKernel_of_isLocalIdempotent {e : R} (he : IsLocalIdempotent e) :
    (topKernel R e).IsMaximal :=
  isMaximal_topKernel (isSimpleModule_iff_isAtom.mpr he.isAtom_span_quotient)

end Decomposition

section Osofsky

/-- **`R e` is an injective hull of a minimal left ideal.**

For a primitive idempotent `e` of a left self-injective ring, `R e` is a direct summand of `R`,
hence injective, and indecomposable, hence uniform.  Finite cogeneration supplies a minimal left
ideal `S ≤ R e` (`exists_atom_le`), and uniformity makes it essential.

This is the finitely cogenerated replacement for the Artinian argument in
`DartLean/Slop/Injectivity/NakayamaPermutation.lean` (`exists_isSimpleModule_isEssentialIn`),
    which used
`IsArtinian` only to produce that minimal left ideal. -/
theorem exists_isSimpleModule_isEssentialIn_of_finitelyCogenerated
    (hinj : Module.Injective R R) (hfc : P103.left R) {e : R}
    (hprim : TauCeti.IsPrimitiveIdempotent e) :
    ∃ S : Ideal R, IsSimpleModule R ↥S ∧ IsEssentialIn S (Ideal.span {e}) := by
  have hI : Module.Injective R ↥(Ideal.span {e} : Ideal R) :=
    injective_of_isCompl hinj (DartLean.isCompl_span_singleton_idempotent hprim.isIdempotentElem)
  have huni : IsUniformModule R ↥(Ideal.span {e} : Ideal R) :=
    isUniformModule_of_isIndecomposableModule hI hprim.isIndecomposableModule
  have hmem : e ∈ (Ideal.span {e} : Ideal R) := Ideal.subset_span rfl
  have hne : (Ideal.span {e} : Ideal R) ≠ ⊥ := fun hcon =>
    hprim.ne_zero (Ideal.mem_bot.mp (hcon ▸ hmem))
  obtain ⟨p, hp, hple⟩ := exists_atom_le hfc hne
  exact ⟨p, isSimpleModule_iff_isAtom.mpr hp, isEssentialIn_of_isUniformModule huni hple hp.1⟩

/-- **The principal indecomposable decomposition of a left self-injective, finitely cogenerated
ring**: `1 = ∑ eᵢ` with the `eᵢ` orthogonal primitive idempotents each having a simple top. -/
theorem exists_completeOrthogonalIdempotents_of_injective_of_finitelyCogenerated
    (hinj : Module.Injective R R) (hfc : P103.left R) :
    ∃ (n : ℕ) (e : Fin n → R), CompleteOrthogonalIdempotents e ∧
      (∀ i, TauCeti.IsPrimitiveIdempotent (e i)) ∧ (∀ i, (topKernel R (e i)).IsMaximal) := by
  obtain ⟨n, e, hcomp, hprim⟩ :=
    exists_completeOrthogonalIdempotents_isPrimitiveIdempotent
      (orthogonallyFinite_of_no_infinite_iSupIndep (T278 hfc))
  exact ⟨n, e, hcomp, hprim, fun i => isMaximal_topKernel_of_isLocalIdempotent
    (isLocalIdempotent_of_isPrimitiveIdempotent (isSemipotentRing_of_injective hinj) (hprim i))⟩

/-- **A left self-injective, finitely cogenerated ring is semiperfect** (Nicholson's theorem
applied to Utumi's: self-injective ⟹ semiregular ⟹ `I₀`, and finite cogeneration ⟹ finite
uniform dimension ⟹ orthogonally finite).  This is `(3) ⟹ (4)` of Nicholson–Yousif,
*Quasi-Frobenius Rings*, Theorem 1.56. -/
theorem isSemiperfectRing_of_injective_of_finitelyCogenerated
    (hinj : Module.Injective R R) (hfc : P103.left R) : IsSemiperfectRing R :=
  isSemiperfectRing_of_isSemipotentRing (isSemipotentRing_of_injective hinj)
    (orthogonallyFinite_of_no_infinite_iSupIndep (T278 hfc))

/-- **`R` contains an injective hull of every simple left module.**

If `R` is left self-injective and finitely cogenerated then for every simple left module `M`
there are an idempotent `e` and a minimal left ideal `S ≤ R e` with `S` essential in `R e` and
`M ≃ₗ[R] S`.  Since `R e` is a direct summand of `R`, hence injective, `R e` *is* an injective
hull of `S ≅ M` sitting inside `R`; this is exactly the condition (Osofsky, *A generalization of
quasi-Frobenius rings*, J. Algebra **4** (1966) 373–387, Lemma 1) for `_R R` to be a cogenerator.

This is the Nakayama-permutation counting argument of
`DartLean/Slop/Injectivity/NakayamaPermutation.lean`, with "left Artinian" weakened to "finitely
cogenerated": `R e i` is uniform with simple essential socle `S i`, each `S i` is isomorphic to
the top of some `R e (φ i)`, and `φ` is injective on isomorphism classes of tops because
isomorphic socles have isomorphic injective hulls (Eckmann–Schopf).  Finiteness of the index set
then makes `φ` surjective on isomorphism classes, so every simple module — in particular every
top — is isomorphic to one of the `S i`. -/
theorem exists_isEssentialIn_span_singleton_of_isSimpleModule
    (hinj : Module.Injective R R) (hfc : P103.left R)
    (M : Type u) [AddCommGroup M] [Module R M] [IsSimpleModule R M] :
    ∃ (e : R) (S : Ideal R), IsIdempotentElem e ∧ IsSimpleModule R ↥S ∧
      IsEssentialIn S (Ideal.span {e}) ∧ Nonempty (M ≃ₗ[R] ↥S) := by
  classical
  obtain ⟨n, e, hcomp, hprim, hmaxi⟩ :=
    exists_completeOrthogonalIdempotents_of_injective_of_finitelyCogenerated hinj hfc
  have hLinj : ∀ i, Module.Injective R ↥(Ideal.span {e i} : Ideal R) := fun i =>
    injective_of_isCompl hinj (DartLean.isCompl_span_singleton_idempotent (hcomp.idem i))
  choose S hSsimple hSess using fun i =>
    exists_isSimpleModule_isEssentialIn_of_finitelyCogenerated hinj hfc (hprim i)
  have hφex : ∀ i, ∃ k, Nonempty ((R ⧸ topKernel R (e k)) ≃ₗ[R] ↥(S i)) := by
    intro i
    have := hSsimple i
    exact exists_linearEquiv_quotient_topKernel hcomp hmaxi ↥(S i)
  choose φ hφ using hφex
  set r : Fin n → Fin n → Prop := fun i j =>
    Nonempty ((R ⧸ topKernel R (e i)) ≃ₗ[R] (R ⧸ topKernel R (e j))) with hrdef
  have hr : Equivalence r :=
    ⟨fun i => ⟨LinearEquiv.refl _ _⟩, fun ⟨f⟩ => ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩
  have htop : ∀ i j,
      Nonempty (↥(Ideal.span {e i} : Ideal R) ≃ₗ[R] ↥(Ideal.span {e j} : Ideal R)) → r i j := by
    rintro i j ⟨f⟩
    obtain ⟨u⟩ := nonempty_quotTopKernel_equiv (hcomp.idem i)
    obtain ⟨v⟩ := nonempty_quotTopKernel_equiv (hcomp.idem j)
    obtain ⟨w⟩ := nonempty_quotSmulTop_equiv_of_linearEquiv f
    exact ⟨u.trans (w.trans v.symm)⟩
  have hkey : ∀ i j, r (φ i) (φ j) → r i j := by
    rintro i j ⟨f⟩
    obtain ⟨fi⟩ := hφ i
    obtain ⟨fj⟩ := hφ j
    exact htop i j (nonempty_linearEquiv_of_linearEquiv_of_isEssentialIn (hSess i) (hSess j)
      (hLinj i) (hLinj j) (fi.symm.trans (f.trans fj)))
  obtain ⟨k, ⟨fk⟩⟩ := exists_linearEquiv_quotient_topKernel hcomp hmaxi M
  obtain ⟨i, ⟨g⟩⟩ := exists_rel_of_finite hr φ hkey k
  obtain ⟨fi⟩ := hφ i
  exact ⟨e i, S i, hcomp.idem i, hSsimple i, hSess i, ⟨fk.symm.trans (g.symm.trans fi)⟩⟩

/-- **Osofsky's theorem, the easy half**: a left self-injective, finitely cogenerated ring is
left Kasch.  (`(3) ⟹ (4) ⟹ (5)` of Nicholson–Yousif, *Quasi-Frobenius Rings*, Theorem 1.56, via
Lemma 1.49; Lam, *Lectures on Modules and Rings*, (19.25) `(4) ⟹ (2)`.) -/
theorem kasch_of_injective_of_finitelyCogenerated
    (hinj : Module.Injective R R) (hfc : P103.left R) : P81.left R := by
  intro M _ _ hM
  have := hM
  obtain ⟨-, S, -, hSsimple, -, hiso⟩ :=
    exists_isEssentialIn_span_singleton_of_isSimpleModule hinj hfc M
  exact ⟨S, hSsimple, hiso⟩

/-! ### Bass's uniqueness of projective covers, in the form needed here -/

/-- **`R e ↠ R e / J R e` is a projective cover** for any idempotent `e`: `R e` is projective
(a direct summand of `R`) and finitely generated, so `J · R e` is superfluous in it. -/
theorem isProjectiveCover_mkQ_span_singleton {e : R} (he : IsIdempotentElem e) :
    TauCeti.IsProjectiveCover (Submodule.mkQ
      (Ring.jacobson R • (⊤ : Submodule R ↥(Ideal.span {e} : Ideal R)))) := by
  have := projective_span_singleton_of_isIdempotentElem he
  exact isProjectiveCover_mkQ_jacobson_smul_top _

/-- **Isomorphic tops force isomorphic principal indecomposables** (Bass; Osofsky, *A
generalization of quasi-Frobenius rings*, Lemma 5).  This is the converse of
`nonempty_quotSmulTop_equiv_of_linearEquiv`, and it is exactly uniqueness of projective covers:
`R e ↠ R e / J R e` and `R f ↠ R f / J R f` are projective covers, so an isomorphism of the two
tops lifts to an isomorphism `R e ≃ R f`. -/
theorem nonempty_linearEquiv_of_nonempty_quotSmulTop_equiv {e f : R}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (w : (↥(Ideal.span {e} : Ideal R) ⧸
        (Ring.jacobson R • (⊤ : Submodule R ↥(Ideal.span {e} : Ideal R)))) ≃ₗ[R]
      (↥(Ideal.span {f} : Ideal R) ⧸
        (Ring.jacobson R • (⊤ : Submodule R ↥(Ideal.span {f} : Ideal R))))) :
    Nonempty (↥(Ideal.span {e} : Ideal R) ≃ₗ[R] ↥(Ideal.span {f} : Ideal R)) := by
  obtain ⟨g, -⟩ := TauCeti.IsProjectiveCover.exists_linearEquiv
    ((isProjectiveCover_mkQ_span_singleton he).comp w.surjective
      (by rw [LinearEquiv.ker]; exact TauCeti.isSuperfluous_bot))
    (isProjectiveCover_mkQ_span_singleton hf)
  exact ⟨g⟩

/-- Bass's lemma in the `topKernel` phrasing used by the counting argument. -/
theorem nonempty_linearEquiv_span_of_nonempty_quotTopKernel_equiv {e f : R}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (w : Nonempty ((R ⧸ topKernel R e) ≃ₗ[R] (R ⧸ topKernel R f))) :
    Nonempty (↥(Ideal.span {e} : Ideal R) ≃ₗ[R] ↥(Ideal.span {f} : Ideal R)) := by
  obtain ⟨w⟩ := w
  obtain ⟨u⟩ := nonempty_quotTopKernel_equiv he
  obtain ⟨v⟩ := nonempty_quotTopKernel_equiv hf
  exact nonempty_linearEquiv_of_nonempty_quotSmulTop_equiv he hf
    (u.symm.trans (w.trans v))

/-! ### Minimal left ideals project into the principal indecomposables -/

/-- **A minimal left ideal has a nonzero projection to some `R eᵢ`.**  If `1 = ∑ eᵢ` and `S` is a
minimal left ideal, then right multiplication by some `eᵢ` is nonzero on `S`, hence — `S` being
simple — injective, so `R eᵢ` contains an isomorphic copy of `S`. -/
theorem exists_isSimpleModule_le_span_singleton {n : ℕ} {e : Fin n → R}
    (hcomp : CompleteOrthogonalIdempotents e) {S : Ideal R} (hS : IsSimpleModule R ↥S) :
    ∃ (i : Fin n) (U : Ideal R), U ≤ Ideal.span {e i} ∧ IsSimpleModule R ↥U ∧
      Nonempty (↥S ≃ₗ[R] ↥U) := by
  have hnt : Nontrivial ↥S := IsSimpleModule.nontrivial R ↥S
  obtain ⟨s, hs⟩ := exists_ne (0 : ↥S)
  have hs0 : (s : R) ≠ 0 := fun hc => hs (Subtype.ext hc)
  have hex : ∃ i, (s : R) * e i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hs0 ?_
    calc (s : R) = (s : R) * ∑ i, e i := by rw [hcomp.complete, mul_one]
      _ = ∑ i, (s : R) * e i := by rw [Finset.mul_sum]
      _ = 0 := by simp [hcon]
  obtain ⟨i, hi⟩ := hex
  set F : ↥S →ₗ[R] R := (LinearMap.mulRight R (e i)).domRestrict S with hF
  have hFs : F s = (s : R) * e i := rfl
  have hker : LinearMap.ker F = ⊥ := by
    have := hS
    rcases (eq_bot_or_eq_top (LinearMap.ker F)) with h | h
    · exact h
    · exact absurd (LinearMap.mem_ker.mp (h ▸ Submodule.mem_top : s ∈ LinearMap.ker F))
        (by rw [hFs]; exact hi)
  have hinjF : Function.Injective F := LinearMap.ker_eq_bot.mp hker
  refine ⟨i, Submodule.map F ⊤, ?_, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨(x : R), rfl⟩
  · exact IsSimpleModule.congr
      ((Submodule.equivMapOfInjective F hinjF ⊤).symm.trans (Submodule.topEquiv))
  · exact ⟨(Submodule.topEquiv (R := R) (M := ↥S)).symm.trans
      (Submodule.equivMapOfInjective F hinjF ⊤)⟩

/-! ### Transporting simple submodules along an isomorphism of summands -/

/-- A simple submodule of `L` is carried by an isomorphism `L ≃ₗ L'` to a simple submodule
of `L'`. -/
theorem exists_isSimpleModule_le_of_linearEquiv {M : Type u} [AddCommGroup M] [Module R M]
    {L L' U : Submodule R M} (hUL : U ≤ L) (hUs : IsSimpleModule R ↥U) (g : ↥L ≃ₗ[R] ↥L') :
    ∃ K : Submodule R M, K ≤ L' ∧ IsSimpleModule R ↥K ∧ Nonempty (↥U ≃ₗ[R] ↥K) := by
  set A : Submodule R ↥L := U.comap L.subtype with hAdef
  have eA : ↥A ≃ₗ[R] ↥U := Submodule.comapSubtypeEquivOfLe hUL
  set W : Submodule R ↥L' := A.map (g : ↥L →ₗ[R] ↥L') with hWdef
  have eW : ↥A ≃ₗ[R] ↥W := Submodule.equivMapOfInjective _ g.injective A
  refine ⟨W.map L'.subtype, ?_, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.property
  · exact IsSimpleModule.congr
      ((Submodule.equivMapOfInjective _ (Submodule.injective_subtype L') W).symm.trans
        (eW.symm.trans eA))
  · exact ⟨eA.symm.trans (eW.trans
      (Submodule.equivMapOfInjective _ (Submodule.injective_subtype L') W))⟩

/-! ### Isomorphic hulls have isomorphic simple socles -/

/-- **Isomorphic uniform hulls have isomorphic socles.**  If `U ≤ₑ L` and `U' ≤ₑ L'` are simple
and `L ≃ₗ L'`, then `U ≃ₗ U'`: the image of `U` in `L'` is a simple submodule, so it meets the
essential `U'` nontrivially, and two simple submodules that meet are equal.

This is the converse of `nonempty_linearEquiv_of_linearEquiv_of_isEssentialIn`
(`DartLean/Slop/Injectivity/NakayamaPermutation.lean`), which goes from isomorphic socles to
    isomorphic
injective hulls by Eckmann–Schopf. -/
theorem nonempty_linearEquiv_socle_of_linearEquiv {M : Type u} [AddCommGroup M] [Module R M]
    {L L' U U' : Submodule R M} (hU : IsEssentialIn U L) (hU' : IsEssentialIn U' L')
    (hUs : IsSimpleModule R ↥U) (hU's : IsSimpleModule R ↥U') (g : ↥L ≃ₗ[R] ↥L') :
    Nonempty (↥U ≃ₗ[R] ↥U') := by
  set A : Submodule R ↥L := U.comap L.subtype with hAdef
  have eA : ↥A ≃ₗ[R] ↥U := Submodule.comapSubtypeEquivOfLe hU.le
  set W : Submodule R ↥L' := A.map (g : ↥L →ₗ[R] ↥L') with hWdef
  have eW : ↥A ≃ₗ[R] ↥W := Submodule.equivMapOfInjective _ g.injective A
  set K : Submodule R M := W.map L'.subtype with hKdef
  have eK : ↥W ≃ₗ[R] ↥K := Submodule.equivMapOfInjective _ (Submodule.injective_subtype L') W
  have hKsimple : IsSimpleModule R ↥K :=
    IsSimpleModule.congr (eK.symm.trans (eW.symm.trans eA))
  have hatomK : IsAtom K := isSimpleModule_iff_isAtom.mp hKsimple
  have hatomU' : IsAtom U' := isSimpleModule_iff_isAtom.mp hU's
  have hKle : K ≤ L' := by
    rintro _ ⟨x, -, rfl⟩
    exact x.property
  have hmeet : U' ⊓ K ≠ ⊥ := hU'.2 K hKle hatomK.1
  have h1 : U' ⊓ K = U' := (hatomU'.le_iff.mp inf_le_left).resolve_left hmeet
  have h2 : U' ⊓ K = K := (hatomK.le_iff.mp inf_le_right).resolve_left hmeet
  exact ⟨eA.symm.trans (eW.trans (eK.trans (LinearEquiv.ofEq K U' (h2.symm.trans h1))))⟩

/-! ### The converse direction, modulo finite uniform dimension -/

/-- Orthogonal idempotents have disjoint principal left ideals. -/
theorem disjoint_span_singleton_biSup {n : ℕ} {e : Fin n → R}
    (hcomp : CompleteOrthogonalIdempotents e) {a : Fin n} {s : Finset (Fin n)} (ha : a ∉ s) :
    Disjoint (Ideal.span {e a} : Ideal R) (⨆ k ∈ s, (Ideal.span {e k} : Ideal R)) := by
  rw [disjoint_iff, eq_bot_iff]
  rintro x ⟨hx1, hx2⟩
  have hxa : x * e a = x := (TauCeti.mem_span_singleton_iff_mul_eq_self (hcomp.idem a)).mp hx1
  have hle : (⨆ k ∈ s, (Ideal.span {e k} : Ideal R)) ≤
      LinearMap.ker (LinearMap.mulRight R (e a)) := by
    refine iSup₂_le fun k hk => ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    have hka : k ≠ a := fun h => ha (h ▸ hk)
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.mulRight_apply]
    exact hcomp.ortho hka
  have hx0 : x * e a = 0 := hle hx2
  rw [Submodule.mem_bot, ← hxa, hx0]

/-- **A direct sum of essential submodules of the principal indecomposables is essential in
`R`.** -/
theorem isEssential_iSup_of_isEssentialIn_span_singleton {n : ℕ} {e : Fin n → R}
    (hcomp : CompleteOrthogonalIdempotents e) {K : Fin n → Ideal R}
    (hK : ∀ i, IsEssentialIn (K i) (Ideal.span {e i})) : IsEssential (⨆ i, K i) := by
  classical
  have key : ∀ s : Finset (Fin n),
      IsEssentialIn (⨆ k ∈ s, K k) (⨆ k ∈ s, (Ideal.span {e k} : Ideal R)) := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using isEssentialIn_self (⊥ : Ideal R)
    | insert a s ha ih =>
        rw [Finset.iSup_insert, Finset.iSup_insert]
        exact (hK a).sup_disjoint ih (disjoint_span_singleton_biSup hcomp ha)
  have htop : (⨆ k ∈ (Finset.univ : Finset (Fin n)), (Ideal.span {e k} : Ideal R)) = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    have h1 : (1 : R) ∈ ⨆ k ∈ (Finset.univ : Finset (Fin n)), (Ideal.span {e k} : Ideal R) := by
      rw [← hcomp.complete]
      exact Submodule.sum_mem _ fun k _ =>
        (le_iSup₂ (f := fun k (_ : k ∈ (Finset.univ : Finset (Fin n))) =>
          (Ideal.span {e k} : Ideal R)) k (Finset.mem_univ k)) (Ideal.subset_span rfl)
    simpa using Submodule.smul_mem _ x h1
  have hfin := key Finset.univ
  rw [htop] at hfin
  have hsimp : (⨆ k ∈ (Finset.univ : Finset (Fin n)), K k) = ⨆ k, K k := by simp
  rw [hsimp] at hfin
  exact isEssentialIn_top_iff.mp hfin

/-- **The converse half of Osofsky's theorem, modulo finite uniform dimension**: a left
self-injective, left Kasch ring of finite left uniform dimension is finitely cogenerated.

Finite uniform dimension splits `1 = ∑ eᵢ` into primitive idempotents with `R eᵢ` uniform
injective with simple top (`R` is semiperfect).  Kasch embeds each top `R eₖ / J eₖ` as a minimal
left ideal, which projects nontrivially into some `R e (ψ k)`; uniformity makes that copy the
socle of `R e (ψ k)`.  Bass's uniqueness of projective covers
(`nonempty_linearEquiv_span_of_nonempty_quotTopKernel_equiv`) makes `ψ` injective on isomorphism
classes of tops, so — the index set being finite — surjective (`exists_rel_of_finite`); hence
*every* `R eₖ` is isomorphic to some `R e (ψ i)` and so has a simple (necessarily essential)
socle.  The socle of `R` is therefore essential, and it is finitely generated because `R` has
finite uniform dimension (`T115`); `T212` turns that into finite cogeneration. -/
theorem finitelyCogenerated_of_injective_of_kasch_of_hasFiniteUniformDimension
    (hinj : Module.Injective R R) (hkasch : P81.left R) (h85 : P85.left R) :
    P103.left R := by
  classical
  obtain ⟨n, e, hcomp, hprim⟩ :=
    exists_completeOrthogonalIdempotents_isPrimitiveIdempotent
      (orthogonallyFinite_of_no_infinite_iSupIndep h85)
  have hmaxi : ∀ i, (topKernel R (e i)).IsMaximal := fun i =>
    isMaximal_topKernel_of_isLocalIdempotent
      (isLocalIdempotent_of_isPrimitiveIdempotent (isSemipotentRing_of_injective hinj) (hprim i))
  have huni : ∀ i, IsUniformModule R ↥(Ideal.span {e i} : Ideal R) := fun i =>
    isUniformModule_of_isIndecomposableModule
      (injective_of_isCompl hinj (DartLean.isCompl_span_singleton_idempotent (hcomp.idem i)))
      (hprim i).isIndecomposableModule
  have hstep : ∀ k : Fin n, ∃ (i : Fin n) (U : Ideal R), U ≤ Ideal.span {e i} ∧
      IsSimpleModule R ↥U ∧ Nonempty ((R ⧸ topKernel R (e k)) ≃ₗ[R] ↥U) := by
    intro k
    have hTk : IsSimpleModule R (R ⧸ topKernel R (e k)) :=
      isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp (hmaxi k))
    obtain ⟨S, hSsimple, ⟨iso⟩⟩ := hkasch (R ⧸ topKernel R (e k)) hTk
    obtain ⟨i, U, hUle, hUs, ⟨iso2⟩⟩ := exists_isSimpleModule_le_span_singleton hcomp hSsimple
    exact ⟨i, U, hUle, hUs, ⟨iso.trans iso2⟩⟩
  choose ψ U hUle hUs hUiso using hstep
  have hUess : ∀ k, IsEssentialIn (U k) (Ideal.span {e (ψ k)}) := fun k =>
    isEssentialIn_of_isUniformModule (huni (ψ k)) (hUle k)
      (isSimpleModule_iff_isAtom.mp (hUs k)).1
  set r : Fin n → Fin n → Prop := fun i j =>
    Nonempty ((R ⧸ topKernel R (e i)) ≃ₗ[R] (R ⧸ topKernel R (e j))) with hrdef
  have hr : Equivalence r :=
    ⟨fun i => ⟨LinearEquiv.refl _ _⟩, fun ⟨f⟩ => ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩
  have hkey : ∀ i j, r (ψ i) (ψ j) → r i j := by
    intro i j hij
    obtain ⟨g⟩ := nonempty_linearEquiv_span_of_nonempty_quotTopKernel_equiv
      (hcomp.idem (ψ i)) (hcomp.idem (ψ j)) hij
    obtain ⟨w⟩ := nonempty_linearEquiv_socle_of_linearEquiv (hUess i) (hUess j)
      (hUs i) (hUs j) g
    obtain ⟨fi⟩ := hUiso i
    obtain ⟨fj⟩ := hUiso j
    exact ⟨fi.trans (w.trans fj.symm)⟩
  have hsoc : ∀ k, ∃ K : Ideal R, K ≤ Ideal.span {e k} ∧ IsSimpleModule R ↥K := by
    intro k
    obtain ⟨i, hik⟩ := exists_rel_of_finite hr ψ hkey k
    obtain ⟨g⟩ := nonempty_linearEquiv_span_of_nonempty_quotTopKernel_equiv
      (hcomp.idem (ψ i)) (hcomp.idem k) hik
    obtain ⟨K, hKle, hKs, -⟩ := exists_isSimpleModule_le_of_linearEquiv (hUle i) (hUs i) g
    exact ⟨K, hKle, hKs⟩
  choose K hKle hKs using hsoc
  have hKess : ∀ k, IsEssentialIn (K k) (Ideal.span {e k}) := fun k =>
    isEssentialIn_of_isUniformModule (huni k) (hKle k)
      (isSimpleModule_iff_isAtom.mp (hKs k)).1
  have hess : IsEssential (Ring.socle R) :=
    IsEssential.mono (iSup_le fun k => TauCeti.le_socle (hKs k))
      (isEssential_iSup_of_isEssentialIn_span_singleton hcomp hKess)
  exact T212.mpr ⟨hess, T115 h85⟩

/-! ### The injective hull of a simple module inside a left Kasch self-injective ring -/

/-- **Every simple left module has an injective hull `R g` inside `R`, with `g` a local
idempotent.**

Left Kasch embeds `M` as a minimal left ideal `S`; left self-injectivity closes `S` up to a direct
summand `R g` in which it is essential (`exists_isCompl_isEssentialIn_of_injective`,
`exists_isIdempotentElem_span_eq_of_isCompl`).  A module with a simple essential submodule is
indecomposable, so `g` is a primitive idempotent, and a primitive idempotent of a semipotent ring
is local (`isLocalIdempotent_of_isPrimitiveIdempotent`; `R` is semipotent by Utumi's theorem).

This is the input to Osofsky's counting argument: it turns each isomorphism class of simple left
modules into a *minimal left ideal of `R ⧸ J(R)`*, namely `(R ⧸ J(R)) gBar`
(`IsLocalIdempotent.isAtom_span_quotient`). -/
theorem exists_isLocalIdempotent_isEssentialIn_of_isSimpleModule
    (hinj : Module.Injective R R) (hkasch : P81.left R)
    (M : Type u) [AddCommGroup M] [Module R M] (hM : IsSimpleModule R M) :
    ∃ (g : R) (S : Ideal R), IsLocalIdempotent g ∧ IsSimpleModule R ↥S ∧
      IsEssentialIn S (Ideal.span {g}) ∧ Nonempty (M ≃ₗ[R] ↥S) := by
  obtain ⟨S, hSs, ⟨iso⟩⟩ := hkasch M hM
  obtain ⟨E, hSE, -, ⟨E', hE'⟩, -⟩ := exists_isCompl_isEssentialIn_of_injective hinj S
  obtain ⟨g, hg, hEg⟩ := exists_isIdempotentElem_span_eq_of_isCompl hE'
  subst hEg
  exact ⟨g, S, isLocalIdempotent_of_isPrimitiveIdempotent (isSemipotentRing_of_injective hinj)
      (TauCeti.isPrimitiveIdempotent_of_isIndecomposableModule hg
        (isIndecomposableModule_of_isEssentialIn_isSimpleModule hSs hSE)),
    hSs, hSE, ⟨iso⟩⟩

/-! ### Osofsky's finiteness theorem (the one remaining gap) -/

/-- **Osofsky's finiteness theorem**: a left self-injective, left Kasch ring has finite left
uniform dimension.

Equivalently (given self-injectivity) `R` has only finitely many isomorphism classes of simple
left modules; equivalently `R` is semiperfect.  This is the crux of Osofsky, *A generalization of
quasi-Frobenius rings*, J. Algebra **4** (1966) 373–387, Theorem 1 — the step "assume the set of
isomorphism classes of simple modules is infinite … a contradiction".  Nicholson–Yousif,
*Quasi-Frobenius Rings*, Corollary 7.32 (Gómez Pardo–Guil Asensio) generalizes it from
self-injective to CS; Lam, *LMR*, (19.25) states the equivalence and declines to prove this
direction.

Osofsky's counting runs on **Tarski's almost-disjoint family lemma** (her Lemma 6) applied to the
central idempotents of `R ⧸ J(R)` cutting out the homogeneous components of the socle.  Tarski's
lemma is *not* used here: its only role is to manufacture more than `#ι` maximal ideals of the
Boolean algebra `𝒫 ι`, and the maximal ideals of `𝒫 ι` are the ultrafilters on `ι`, of which
there are `2 ^ 2 ^ #ι` (`Cardinal.mk_lt_mk_ultrafilter`,
    `DartLean/Slop/Framework/UltrafilterCardinality.lean`).
See the module docstring for the seven steps and the supporting files. -/
theorem hasFiniteUniformDimension_of_injective_of_kasch
    (hinj : Module.Injective R R) (hkasch : P81.left R) : P85.left R := by
  classical
  -- **Step 1.** Attach to every isomorphism class of simple left modules a local idempotent whose
  -- principal left ideal is an injective hull of the corresponding minimal left ideal.
  have hstep : ∀ c : SimpleClass R, ∃ (g : R) (S : Ideal R),
      IsLocalIdempotent g ∧ IsSimpleModule R ↥S ∧ IsEssentialIn S (Ideal.span {g}) ∧
        Nonempty ((R ⧸ c.rep) ≃ₗ[R] ↥S) := fun c =>
    exists_isLocalIdempotent_isEssentialIn_of_isSimpleModule hinj hkasch _
      (isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp c.rep_isMaximal))
  choose g S hgloc hSs hSess hSiso using hstep
  -- **Step 2.** `σ : [U] ↦ [top of E(U)]` is injective on isomorphism classes (Bass).
  have hσinj : Function.Injective (fun c : SimpleClass R =>
      SimpleClass.mk (topKernel R (g c))
        (isMaximal_topKernel_of_isLocalIdempotent (hgloc c))) := by
    intro c c' h
    obtain ⟨w⟩ := SimpleClass.mk_eq_mk.mp h
    obtain ⟨u⟩ := nonempty_linearEquiv_span_of_nonempty_quotTopKernel_equiv
      (hgloc c).isIdempotentElem (hgloc c').isIdempotentElem ⟨w⟩
    obtain ⟨v⟩ := nonempty_linearEquiv_socle_of_linearEquiv (hSess c) (hSess c')
      (hSs c) (hSs c') u
    obtain ⟨f1⟩ := hSiso c
    obtain ⟨f2⟩ := hSiso c'
    have hcc : SimpleClass.mk c.rep c.rep_isMaximal = SimpleClass.mk c'.rep c'.rep_isMaximal :=
      SimpleClass.mk_eq_mk.mpr ⟨f1.trans (v.trans f2.symm)⟩
    simpa using hcc
  -- **Step 3.** The associated family of minimal left ideals of `Q = R ⧸ J(R)`.
  have hTsimple : ∀ c : SimpleClass R, IsSimpleModule (R ⧸ Ring.jacobson R)
      ↥(Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) (g c)} :
        Ideal (R ⧸ Ring.jacobson R)) :=
    fun c => isSimpleModule_iff_isAtom.mpr (hgloc c).isAtom_span_quotient
  have hTne : ∀ c c' : SimpleClass R, c ≠ c' →
      IsEmpty (↥(Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) (g c)} :
          Ideal (R ⧸ Ring.jacobson R)) ≃ₗ[R ⧸ Ring.jacobson R]
        ↥(Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) (g c')} :
          Ideal (R ⧸ Ring.jacobson R))) := by
    intro c c' hne
    refine ⟨fun φ => hne (hσinj ?_)⟩
    refine SimpleClass.mk_eq_mk.mpr ⟨?_⟩
    exact (quotTopKernelEquivSpanQuotient (g c)).trans
      ((φ.restrictScalars R).trans (quotTopKernelEquivSpanQuotient (g c')).symm)
  -- **Step 4.** Osofsky's counting argument: there are at most `#(SimpleClass R)` ultrafilters
  -- on `SimpleClass R`, so `SimpleClass R` is finite.
  obtain ⟨Mx, hMmax, hsep⟩ :=
    exists_maximal_separating_quotient_jacobson_of_injective hinj
      (fun c => Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) (g c)}) hTsimple hTne
  have hcm : ∀ U, ((Mx U).comap (Ideal.Quotient.mk (Ring.jacobson R))).IsMaximal := fun U => by
    have := hMmax U
    exact Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  have hFinj : Function.Injective (fun U : Ultrafilter (SimpleClass R) =>
      SimpleClass.mk ((Mx U).comap (Ideal.Quotient.mk (Ring.jacobson R))) (hcm U)) := by
    intro U V huv
    by_contra hne
    obtain ⟨a, hacen, haU, haV⟩ := hsep U V hne
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨φ⟩ := SimpleClass.mk_eq_mk.mp huv
    have hzero : ∀ z : R ⧸ (Mx V).comap (Ideal.Quotient.mk (Ring.jacobson R)), b • z = 0 := by
      intro z
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      change Ideal.Quotient.mk (Ring.jacobson R) (b * y) ∈ Mx V
      rw [map_mul, hacen]
      exact Ideal.mul_mem_left _ _ haV
    have hone : b • (Submodule.Quotient.mk (1 : R) :
        R ⧸ (Mx U).comap (Ideal.Quotient.mk (Ring.jacobson R))) ≠ 0 := by
      intro hc
      refine haU ?_
      have h1 : (Submodule.Quotient.mk (b * 1) :
          R ⧸ (Mx U).comap (Ideal.Quotient.mk (Ring.jacobson R))) = 0 := hc
      rw [mul_one] at h1
      exact Ideal.mem_comap.mp ((Submodule.Quotient.mk_eq_zero _).mp h1)
    refine hone (φ.injective ?_)
    rw [map_smul, hzero, map_zero]
  have hfin : Finite (SimpleClass R) := by
    rw [← not_infinite_iff_finite]
    intro hinf
    exact absurd (Cardinal.mk_le_of_injective hFinj)
      (not_le_of_gt (Cardinal.mk_lt_mk_ultrafilter (SimpleClass R)))
  -- **Step 5.** `σ` is therefore surjective: every simple left module is the top of some `R g`.
  have hσsurj := Finite.injective_iff_surjective.mp hσinj
  -- **Step 6.** Every simple left `Q`-module is a direct summand of `Q`, so `Q` is semisimple.
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) := by
    refine IsSemisimpleModule.of_sSup_simples_eq_top ?_
    by_contra hnetop
    obtain ⟨M₀, hM₀max, hNM₀⟩ := Ideal.exists_le_maximal
      (sSup {m : Submodule (R ⧸ Ring.jacobson R) (R ⧸ Ring.jacobson R) |
        IsSimpleModule (R ⧸ Ring.jacobson R) ↥m}) hnetop
    have hQs : IsSimpleModule (R ⧸ Ring.jacobson R) ((R ⧸ Ring.jacobson R) ⧸ M₀) :=
      isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hM₀max)
    have hRs : IsSimpleModule R ((R ⧸ Ring.jacobson R) ⧸ M₀) :=
      isSimpleModule_quotient_iff.mp hQs
    obtain ⟨m, hm, ⟨ψ⟩⟩ := isSimpleModule_iff_quot_maximal.mp hRs
    obtain ⟨c, hc⟩ := hσsurj (SimpleClass.mk m hm)
    obtain ⟨w⟩ := SimpleClass.mk_eq_mk.mp hc
    have hQlin : ((R ⧸ Ring.jacobson R) ⧸ M₀) ≃ₗ[R ⧸ Ring.jacobson R]
        ↥(Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) (g c)} :
          Ideal (R ⧸ Ring.jacobson R)) :=
      LinearEquiv.quotientOfRestrictScalars
        (ψ.trans (w.symm.trans (quotTopKernelEquivSpanQuotient (g c))))
    have : Module.Projective (R ⧸ Ring.jacobson R)
        ↥(Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) (g c)} :
          Ideal (R ⧸ Ring.jacobson R)) :=
      projective_span_singleton_of_isIdempotentElem
        ((hgloc c).isIdempotentElem.map (Ideal.Quotient.mk (Ring.jacobson R)))
    obtain ⟨h, hh⟩ := Module.projective_lifting_property M₀.mkQ
      hQlin.symm.toLinearMap (Submodule.mkQ_surjective _)
    have hhapp : ∀ x, M₀.mkQ (h x) = hQlin.symm x := fun x => LinearMap.congr_fun hh x
    have hinjh : Function.Injective h := by
      intro x y hxy
      have := hhapp x
      rw [hxy, hhapp y] at this
      exact hQlin.symm.injective this.symm
    have := hTsimple c
    have hCsimple : IsSimpleModule (R ⧸ Ring.jacobson R) ↥(LinearMap.range h) :=
      IsSimpleModule.congr (LinearEquiv.ofInjective h hinjh).symm
    set x₀ : ↥(Ideal.span {Ideal.Quotient.mk (Ring.jacobson R) (g c)} :
        Ideal (R ⧸ Ring.jacobson R)) :=
      ⟨Ideal.Quotient.mk (Ring.jacobson R) (g c), Ideal.mem_span_singleton_self _⟩ with hx₀
    have hx₀ne : x₀ ≠ 0 := by
      intro hcon
      refine (hgloc c).not_mem_jacobson ?_
      have : Ideal.Quotient.mk (Ring.jacobson R) (g c) = 0 := congrArg Subtype.val hcon
      exact Ideal.Quotient.eq_zero_iff_mem.mp this
    have hCle : LinearMap.range h ≤ M₀ := le_trans (le_sSup hCsimple) hNM₀
    have hmem : h x₀ ∈ M₀ := hCle (LinearMap.mem_range_self h x₀)
    refine hx₀ne (hQlin.symm.injective ?_)
    rw [← hhapp x₀, map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hmem
  -- **Step 7.** A semisimple radical quotient forbids infinite orthogonal families of
  -- idempotents, and self-injectivity turns that into finite uniform dimension.
  have horth : ¬ ∃ f : ℕ → R, OrthogonalIdempotents f ∧ ∀ n, f n ≠ 0 := by
    rintro ⟨f, hf, hf0⟩
    have hQfin : ¬ ∃ u : ℕ → Submodule (R ⧸ Ring.jacobson R) (R ⧸ Ring.jacobson R),
        (∀ n, u n ≠ ⊥) ∧ iSupIndep u := by
      rintro ⟨u, hu0, huind⟩
      have hfinset := WellFoundedGT.finite_ne_bot_of_iSupIndep huind
      have huniv : {n : ℕ | u n ≠ ⊥} = Set.univ := Set.eq_univ_of_forall hu0
      rw [huniv] at hfinset
      exact (Set.infinite_univ (α := ℕ)) hfinset
    refine orthogonallyFinite_of_no_infinite_iSupIndep hQfin
      ⟨fun n => Ideal.Quotient.mk (Ring.jacobson R) (f n), ?_, ?_⟩
    · exact hf.map (Ideal.Quotient.mk (Ring.jacobson R))
    · intro n hcon
      exact hf0 n (eq_zero_of_isIdempotentElem_of_mem_jacobson (hf.idem n)
        (Ideal.Quotient.eq_zero_iff_mem.mp hcon))
  exact OrthogonalFinite.hasFiniteUniformDimension_of_orthogonallyFinite horth hinj

/-- **Osofsky's theorem**: a left self-injective, left Kasch ring is finitely cogenerated
(Lam, *LMR*, (19.25) `(2) ⟹ (4)`; Nicholson–Yousif, Theorem 1.57). -/
theorem finitelyCogenerated_of_injective_of_kasch
    (hinj : Module.Injective R R) (hkasch : P81.left R) : P103.left R :=
  finitelyCogenerated_of_injective_of_kasch_of_hasFiniteUniformDimension hinj hkasch
    (hasFiniteUniformDimension_of_injective_of_kasch hinj hkasch)

/-! ### The PF characterizations, packaged -/

/-- **`P78` (pseudo-Frobenius) is exactly "left self-injective and left Kasch"** — the equivalence
`(2) ↔ (4)` of Lam, *LMR*, (19.25).  This is `T84`. -/
theorem p78_left_iff_injective_and_kasch :
    P78.left R ↔ Module.Injective R R ∧ P81.left R := by
  constructor
  · rintro ⟨hinj, hfc⟩
    exact ⟨hinj, kasch_of_injective_of_finitelyCogenerated hinj hfc⟩
  · rintro ⟨hinj, hkasch⟩
    exact ⟨hinj, finitelyCogenerated_of_injective_of_kasch hinj hkasch⟩

/-- A left PF ring is left Kasch. -/
theorem kasch_of_p78 (h : P78.left R) : P81.left R :=
  kasch_of_injective_of_finitelyCogenerated h.1 h.2

/-- A left PF ring is semiperfect. -/
theorem isSemiperfectRing_of_p78 (h : P78.left R) : IsSemiperfectRing R :=
  isSemiperfectRing_of_injective_of_finitelyCogenerated h.1 h.2

/-- A left PF ring has finite left uniform dimension. -/
theorem p85_of_p78 (h : P78.left R) : P85.left R := T278 h.2

/-- A left PF ring has essential left socle. -/
theorem p101_of_p78 (h : P78.left R) : P101.left R := essSocle_of_finitelyCogenerated h.2

/-- **A left PF ring contains an injective hull of every simple left module**, i.e. `_R R` is a
cogenerator (Osofsky 1966, Lemma 1).  This is the packaged form intended for `T82` (PF ⟹ FPF)
and `T87` (PF ↔ cogenerator + Kasch on the other side): `R e` is an injective left ideal, `S` is
a minimal left ideal essential in it, and `M ≃ₗ S`. -/
theorem exists_injective_isEssentialIn_of_isSimpleModule_of_p78 (h : P78.left R)
    (M : Type u) [AddCommGroup M] [Module R M] [IsSimpleModule R M] :
    ∃ (e : R) (S : Ideal R), IsIdempotentElem e ∧
      Module.Injective R ↥(Ideal.span {e} : Ideal R) ∧ IsSimpleModule R ↥S ∧
      IsEssentialIn S (Ideal.span {e}) ∧ Nonempty (M ≃ₗ[R] ↥S) := by
  obtain ⟨e, S, he, hSs, hSess, hiso⟩ :=
    exists_isEssentialIn_span_singleton_of_isSimpleModule h.1 h.2 M
  exact ⟨e, S, he, injective_of_isCompl h.1 (DartLean.isCompl_span_singleton_idempotent he), hSs,
    hSess, hiso⟩

end Osofsky

end DartLean
