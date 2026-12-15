/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.Topology.Spectral.ConstructibleTopology
public import LeanPool.Dart.Proofs.CommutativeAlgebra.PatchModule
public import LeanPool.Dart.Proofs.Framework.HindmanCPoint
public import Mathlib.Topology.WithTopology

/-!
# The patch (constructible) topology on `spec R`

This is **block C** of `IsFGCRing.finite_minimalPrimes` (Brandal–Wiegand 1978, Lemma 3 =
Brandal, LNM 723, Theorem 8.5): the topological infrastructure of *Section 6* of
Brandal 1979.

Mathlib supplies `constructibleTopology`, the type synonym `WithConstructibleTopology` and — via
the registered `SpectralSpace (PrimeSpectrum R)` instance — `CompactSpace`.  Everything else is
built here.

## Main definitions

* `PatchSpec R` — `spec R` carrying the patch topology (Mathlib's `WithConstructibleTopology`).
* `patchSet`, `toPatch` — transport of sets/points between `PrimeSpectrum R` and `PatchSpec R`.
* `patchBasic a F = D(a) ∩ V(F)` (`F` finite) — the basic patch-clopen sets.
* `patchClosure Y = Yᵖ`, `IsPatch`, `minSet Y = min Y`, `IsThinPatch` — Brandal's §6 vocabulary.
* `minSpec R` — the minimal primes, as a subset of `spec R`.

## Main results

* `isTopologicalBasis_patchBasis`, `isClopen_patchBasic` — Brandal's basis of patch-clopen sets.
* `instT2SpacePatchSpec`, `instTotallySeparatedSpacePatchSpec` (+ Mathlib's `CompactSpace`) —
  **Brandal 6.4**: the patch topology makes `spec R` a *Boolean space*.
* `mem_patchClosure_iff` — the bridge to `DartLean.IsPatchAdherent` of
    `DartLean/Slop/CommutativeAlgebra/PatchModule.lean`
  (block B): `z ∈ Yᵖ ↔ IsPatchAdherent Y z`.
* `isOpen_patchSet_of_isOpen` — **Brandal 6.3**: Zariski open ⟹ patch open.
* `closure_eq_of_isPatch` — the first paragraph of the proof of **Brandal 6.6**: the *Zariski*
  closure of a patch `X` is `{P | ∃ P' ∈ X, P' ≤ P}`.
* `closure_inter_minSet_of_isPatch`, `induced_toPatch_eq_induced_val` — **Brandal 6.6**
  (Shores–Wiegand): on `min Y` for a patch `Y`, the Zariski and patch subspace topologies agree.
* `minSpec.instT2Space` — `minspec R` is Hausdorff, *in the Zariski topology*.
* `exists_mem_isChain_sInf` / `exists_mem_isChain_sSup` — a chain of primes inside a patch has its
  intersection and its union in the patch.
* `IsPatch.nonempty_minSet` — every nonempty patch has a minimal element (Zorn + the chain lemma).
* `exists_isPatchAdherent_of_infinite` — compactness: an infinite set of primes has a patch
  accumulation point.
* `not_isFGCRing_of_mem_patchClosure_three` — block B restated topologically.
* `not_isFGCRing_quotient_of_isThinPatch_three`,
  `not_isFGCRing_quotient_of_isMultiPoint_three` — **Brandal 8.2** (Shores–Wiegand): a *thin patch*
  with a 3-point in the patch topology makes `R ⧸ I(Y)` non-FGC.  The second version takes the
  3-point in the form block A produces it, `Hindman.IsMultiPoint (Fin 3)` on the subspace
  `↥(patchSet Y)`.  Composing with `IsFGCRing.quotient`
    (`DartLean/Slop/Valuation/FGCDecomposition.lean`) gives
  `¬ IsFGCRing R`; that composition is deliberately left to the assembly module, so that
  `FGCDecomposition` can import this file rather than the other way round.

## References

Brandal, *Commutative rings whose finitely generated modules decompose*, LNM 723, §6;
    Shores–Wiegand, J. Algebra 32 (1974).

Note on numbering: Brandal's *Lemma 6.1* is the elementary calculus of `D(I)`/`V(I)` (all of it
already in Mathlib), and his *Lemma 6.2* is a remark about Bézout rings.  The two facts sometimes
attributed to "6.1" and "6.2" are, respectively, the first paragraph of the proof of
**6.6** and an unnumbered step in the proof of **8.5**; they appear here as `closure_eq_of_isPatch`
and `exists_mem_isChain_sInf`/`exists_mem_isChain_sSup`.
-/

@[expose] public section

universe u

namespace DartLean

open Set TopologicalSpace PrimeSpectrum Topology



variable {R : Type u} [CommRing R]

/-! ## The patch space -/

/-- `spec R` equipped with the **patch** (= constructible) topology. -/
abbrev PatchSpec (R : Type u) [CommRing R] : Type u :=
  WithConstructibleTopology (PrimeSpectrum R)

/-- A prime, viewed as a point of the patch space. -/
def toPatch (P : PrimeSpectrum R) : PatchSpec R := WithTopology.toTopology _ P

/-- A subset of `spec R`, viewed as a subset of the patch space.  This is a *preimage*, so it
commutes definitionally with all Boolean operations. -/
def patchSet (s : Set (PrimeSpectrum R)) : Set (PatchSpec R) := WithTopology.ofTopology ⁻¹' s

@[simp] theorem mem_patchSet {s : Set (PrimeSpectrum R)} {P : PrimeSpectrum R} :
    toPatch P ∈ patchSet s ↔ P ∈ s := Iff.rfl

@[simp] theorem toPatch_preimage (s : Set (PrimeSpectrum R)) : toPatch ⁻¹' patchSet s = s := rfl

theorem image_toPatch (s : Set (PrimeSpectrum R)) : toPatch '' s = patchSet s :=
  WithTopology.image_toTopology _ s

theorem toPatch_surjective : Function.Surjective (toPatch (R := R)) :=
  fun x => ⟨x.ofTopology, rfl⟩

theorem toPatch_injective : Function.Injective (toPatch (R := R)) := fun _ _ h =>
  congrArg WithTopology.ofTopology h

@[simp] theorem patchSet_compl (s : Set (PrimeSpectrum R)) : patchSet sᶜ = (patchSet s)ᶜ := rfl

@[simp] theorem patchSet_inter (s t : Set (PrimeSpectrum R)) :
    patchSet (s ∩ t) = patchSet s ∩ patchSet t := rfl

@[simp] theorem patchSet_iInter {ι : Sort*} (s : ι → Set (PrimeSpectrum R)) :
    patchSet (⋂ i, s i) = ⋂ i, patchSet (s i) := preimage_iInter

@[simp] theorem patchSet_union (s t : Set (PrimeSpectrum R)) :
    patchSet (s ∪ t) = patchSet s ∪ patchSet t := rfl

theorem patchSet_diff (s t : Set (PrimeSpectrum R)) :
    patchSet (s \ t) = patchSet s \ patchSet t := rfl

@[simp] theorem patchSet_singleton (z : PrimeSpectrum R) : patchSet {z} = {toPatch z} := by
  ext x
  obtain ⟨P, rfl⟩ := toPatch_surjective x
  simp only [mem_patchSet, mem_singleton_iff]
  exact ⟨fun h => by rw [h], fun h => toPatch_injective h⟩

@[simp] theorem patchSet_nonempty {s : Set (PrimeSpectrum R)} :
    (patchSet s).Nonempty ↔ s.Nonempty := by
  constructor
  · rintro ⟨x, hx⟩; exact ⟨x.ofTopology, hx⟩
  · rintro ⟨x, hx⟩; exact ⟨toPatch x, hx⟩

theorem patchSet_subset_patchSet {s t : Set (PrimeSpectrum R)} :
    patchSet s ⊆ patchSet t ↔ s ⊆ t := by
  constructor
  · intro h x hx; exact h (a := toPatch x) hx
  · exact fun h => preimage_mono h

theorem patchSet_injective : Function.Injective (patchSet (R := R)) := fun _ _ h =>
  Subset.antisymm (patchSet_subset_patchSet.1 h.le) (patchSet_subset_patchSet.1 h.ge)

/-- `IsOpen` in the patch space is `IsOpen` for the constructible topology. -/
theorem isOpen_patchSet_iff {s : Set (PrimeSpectrum R)} :
    IsOpen (patchSet s) ↔ IsOpen[constructibleTopology (PrimeSpectrum R)] s :=
  WithConstructibleTopology.isOpen_iff

/-! ## The basic patch-clopen sets `D(a) ∩ V(F)` -/

/-- The basic patch set `D(a) ∩ V(F)`, for `F` a (finite) set of ring elements. -/
def patchBasic (a : R) (F : Set R) : Set (PrimeSpectrum R) :=
  (basicOpen a : Set (PrimeSpectrum R)) ∩ zeroLocus F

theorem mem_patchBasic {a : R} {F : Set R} {P : PrimeSpectrum R} :
    P ∈ patchBasic a F ↔ a ∉ P.asIdeal ∧ ∀ f ∈ F, f ∈ P.asIdeal := by
  simp [patchBasic, PrimeSpectrum.mem_zeroLocus, Set.subset_def, SetLike.mem_coe]

@[simp] theorem patchBasic_empty (a : R) :
    patchBasic a (∅ : Set R) = ((basicOpen a : Opens (PrimeSpectrum R)) : Set (PrimeSpectrum R))
      := by
  rw [patchBasic, zeroLocus_empty, inter_univ]

theorem patchBasic_inter (a b : R) (F G : Set R) :
    patchBasic a F ∩ patchBasic b G = patchBasic (a * b) (F ∪ G) := by
  ext P
  simp only [mem_patchBasic, mem_inter_iff, mem_union]
  constructor
  · rintro ⟨⟨ha, hF⟩, ⟨hb, hG⟩⟩
    refine ⟨fun h => ?_, by rintro f (hf | hf); exacts [hF f hf, hG f hf]⟩
    rcases P.isPrime.mem_or_mem h with h | h
    exacts [ha h, hb h]
  · rintro ⟨hab, hFG⟩
    exact ⟨⟨fun h => hab (Ideal.mul_mem_right _ _ h), fun f hf => hFG f (Or.inl hf)⟩,
      ⟨fun h => hab (Ideal.mul_mem_left _ _ h), fun f hf => hFG f (Or.inr hf)⟩⟩

theorem patchBasic_one_empty : patchBasic (1 : R) ∅ = univ := by
  ext P
  simp only [mem_patchBasic, mem_empty_iff_false, false_implies, implies_true, and_true, mem_univ,
    iff_true]
  exact fun h => P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)

theorem compl_zeroLocus_eq_biUnion (F : Set R) :
    (zeroLocus F)ᶜ = ⋃ f ∈ F, ((basicOpen f : Opens (PrimeSpectrum R)) :
      Set (PrimeSpectrum R)) := by
  ext P
  simp only [mem_compl_iff, PrimeSpectrum.mem_zeroLocus, mem_iUnion, SetLike.mem_coe,
    PrimeSpectrum.mem_basicOpen, exists_prop]
  exact ⟨fun h => by simpa [Set.not_subset] using h, fun ⟨f, hf, hfP⟩ h => hfP (h hf)⟩

/-- Zariski quasi-compact opens are constructible-open: this is `D(a)`. -/
theorem isOpen_patchSet_basicOpen (a : R) :
    IsOpen (patchSet ((basicOpen a : Opens (PrimeSpectrum R)) : Set (PrimeSpectrum R))) :=
  isOpen_patchSet_iff.2
    ((isCompact_basicOpen a).isOpen_constructibleTopology_of_isOpen (basicOpen a).isOpen)

/-- `V(F)` for `F` finite is constructible-open (it is closed with quasi-compact complement). -/
theorem isOpen_patchSet_zeroLocus {F : Set R} (hF : F.Finite) :
    IsOpen (patchSet (zeroLocus F)) := by
  refine isOpen_patchSet_iff.2 (IsCompact.isOpen_constructibleTopology_of_isClosed ?_
    (isClosed_zeroLocus F))
  rw [compl_zeroLocus_eq_biUnion]
  exact hF.isCompact_biUnion fun f _ => isCompact_basicOpen f

/-- **Brandal 6.3**: every Zariski open subset of `spec R` is patch open. -/
theorem isOpen_patchSet_of_isOpen {s : Set (PrimeSpectrum R)} (hs : IsOpen s) :
    IsOpen (patchSet s) := by
  obtain ⟨t, ht⟩ := (PrimeSpectrum.isOpen_iff s).1 hs
  have hs' : s = ⋃ f ∈ t, ((basicOpen f : Opens (PrimeSpectrum R)) :
      Set (PrimeSpectrum R)) := by
    rw [← compl_zeroLocus_eq_biUnion, ← ht, compl_compl]
  rw [hs', patchSet, preimage_iUnion₂]
  exact isOpen_biUnion fun f _ => isOpen_patchSet_basicOpen f

theorem isClosed_patchSet_of_isClosed {s : Set (PrimeSpectrum R)} (hs : IsClosed s) :
    IsClosed (patchSet s) := by
  rw [← isOpen_compl_iff, ← patchSet_compl]
  exact isOpen_patchSet_of_isOpen hs.isOpen_compl

theorem isOpen_patchSet_patchBasic (a : R) {F : Set R} (hF : F.Finite) :
    IsOpen (patchSet (patchBasic a F)) :=
  (isOpen_patchSet_basicOpen a).inter (isOpen_patchSet_zeroLocus hF)

/-- The basic patch sets are **clopen**: `spec R ∖ (D(a) ∩ V(F)) = V(a) ∪ D(F)`. -/
theorem isClopen_patchBasic (a : R) {F : Set R} (hF : F.Finite) :
    IsClopen (patchSet (patchBasic a F)) := by
  refine ⟨?_, isOpen_patchSet_patchBasic a hF⟩
  rw [← isOpen_compl_iff, ← patchSet_compl]
  have hc : (patchBasic a F)ᶜ = zeroLocus {a} ∪ (zeroLocus F)ᶜ := by
    rw [patchBasic, compl_inter, PrimeSpectrum.basicOpen_eq_zeroLocus_compl, compl_compl]
  rw [hc, patchSet_union]
  exact (isOpen_patchSet_zeroLocus (finite_singleton a)).union
    (isOpen_patchSet_of_isOpen (isClosed_zeroLocus F).isOpen_compl)

theorem isClopen_patchSet_basicOpen (a : R) :
    IsClopen (patchSet ((basicOpen a : Opens (PrimeSpectrum R)) : Set (PrimeSpectrum R))) := by
  simpa using isClopen_patchBasic a (finite_empty (α := R))

/-! ## The basis -/

/-- The collection of basic patch-clopen sets, as a family of subsets of `PatchSpec R`. -/
def patchBasis (R : Type u) [CommRing R] : Set (Set (PatchSpec R)) :=
  {s | ∃ (a : R) (F : Set R), F.Finite ∧ s = patchSet (patchBasic a F)}

theorem isClopen_of_mem_patchBasis {s : Set (PatchSpec R)} (hs : s ∈ patchBasis R) :
    IsClopen s := by
  obtain ⟨a, F, hF, rfl⟩ := hs
  exact isClopen_patchBasic a hF

/-- Every constructible-open set is a union of basic patch sets. -/
theorem exists_patchBasic_subset {u : Set (PrimeSpectrum R)}
    (hu : IsOpen[constructibleTopology (PrimeSpectrum R)] u) :
    ∀ x ∈ u, ∃ (a : R) (F : Set R), F.Finite ∧ x ∈ patchBasic a F ∧ patchBasic a F ⊆ u := by
  induction hu with
  | basic s hs =>
    intro x hx
    rcases hs with ⟨hso, -⟩ | ⟨hsc, hcc⟩
    · obtain ⟨v, ⟨r, rfl⟩, hxv, hvs⟩ :=
        isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx hso
      exact ⟨r, ∅, finite_empty, by simpa using hxv, by simpa using hvs⟩
    · obtain ⟨I, rfl⟩ := (isClosed_iff_zeroLocus s).1 hsc
      have hcover : (zeroLocus I)ᶜ ⊆ ⋃ i : I, ((basicOpen (i : R) : Opens (PrimeSpectrum R)) :
          Set (PrimeSpectrum R)) := by
        intro P hP
        rw [compl_zeroLocus_eq_biUnion] at hP
        obtain ⟨f, hf, hfP⟩ := mem_iUnion₂.1 hP
        exact mem_iUnion.2 ⟨⟨f, hf⟩, hfP⟩
      obtain ⟨t, ht⟩ := hcc.elim_finite_subcover
        (fun i : I => ((basicOpen (i : R) : Opens (PrimeSpectrum R)) : Set (PrimeSpectrum R)))
        (fun i => (basicOpen (i : R)).isOpen) hcover
      refine ⟨1, (↑) '' (↑t : Set I), t.finite_toSet.image _, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · exact fun h => x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
        · rintro f ⟨⟨g, hg⟩, -, rfl⟩
          exact hx hg
      · rintro P ⟨-, hP⟩
        by_contra hPs
        obtain ⟨i, hi⟩ := mem_iUnion.1 (ht hPs)
        obtain ⟨hi', hiP⟩ := mem_iUnion.1 hi
        exact (PrimeSpectrum.mem_basicOpen _ _).1 hiP
          (by simpa using hP (mem_image_of_mem _ hi'))
  | univ => exact fun x _ => ⟨1, ∅, finite_empty, by simp, by simp⟩
  | inter s t _ _ ihs iht =>
    rintro x ⟨hxs, hxt⟩
    obtain ⟨a, F, hF, hxa, has⟩ := ihs x hxs
    obtain ⟨b, G, hG, hxb, hbt⟩ := iht x hxt
    refine ⟨a * b, F ∪ G, hF.union hG, ?_, ?_⟩
    · rw [← patchBasic_inter]; exact ⟨hxa, hxb⟩
    · rw [← patchBasic_inter]; exact inter_subset_inter has hbt
  | sUnion S _ ih =>
    rintro x ⟨s, hsS, hxs⟩
    obtain ⟨a, F, hF, hxa, has⟩ := ih s hsS x hxs
    exact ⟨a, F, hF, hxa, has.trans (subset_sUnion_of_mem hsS)⟩

/-- **The clopen basis of the patch topology** (Brandal §6): the sets
`D(a) ∩ V(b₁) ∩ … ∩ V(bₙ)`. -/
theorem isTopologicalBasis_patchBasis : IsTopologicalBasis (patchBasis R) := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun u hu => (isClopen_of_mem_patchBasis hu).2) ?_
  intro x u hxu hu
  have hu' : IsOpen (patchSet (toPatch ⁻¹' u)) := hu
  obtain ⟨a, F, hF, hxa, hau⟩ :=
    exists_patchBasic_subset (isOpen_patchSet_iff.1 hu') x.ofTopology hxu
  exact ⟨patchSet (patchBasic a F), ⟨a, F, hF, rfl⟩, hxa,
    (patchSet_subset_patchSet (t := toPatch ⁻¹' u)).2 hau⟩

/-! ## Brandal 6.4: the patch topology makes `spec R` a Boolean space -/

/-- Two distinct primes are separated by a patch-clopen set. -/
theorem exists_isClopen_separating {x y : PatchSpec R} (h : x ≠ y) :
    ∃ U : Set (PatchSpec R), IsClopen U ∧ x ∈ U ∧ y ∉ U := by
  obtain ⟨P, rfl⟩ := toPatch_surjective x
  obtain ⟨Q, rfl⟩ := toPatch_surjective y
  have hne : P.asIdeal ≠ Q.asIdeal := fun he => h (congrArg toPatch (PrimeSpectrum.ext he))
  by_cases hPQ : P.asIdeal ≤ Q.asIdeal
  · obtain ⟨a, haQ, haP⟩ :=
      IsConcreteLE.not_le_iff_exists.1 (fun hsub => hne (le_antisymm hPQ hsub))
    refine ⟨patchSet ((basicOpen a : Opens (PrimeSpectrum R)) : Set (PrimeSpectrum R)),
      isClopen_patchSet_basicOpen a, ?_, ?_⟩
    · exact (PrimeSpectrum.mem_basicOpen a P).2 haP
    · exact fun hc => ((PrimeSpectrum.mem_basicOpen a Q).1 hc) haQ
  · obtain ⟨a, haP, haQ⟩ := IsConcreteLE.not_le_iff_exists.1 hPQ
    refine ⟨(patchSet ((basicOpen a : Opens (PrimeSpectrum R)) : Set (PrimeSpectrum R)))ᶜ,
      (isClopen_patchSet_basicOpen a).compl, ?_, ?_⟩
    · exact fun hc => ((PrimeSpectrum.mem_basicOpen a P).1 hc) haP
    · exact fun hc => hc ((PrimeSpectrum.mem_basicOpen a Q).2 haQ)

instance instT2SpacePatchSpec : T2Space (PatchSpec R) := by
  refine ⟨fun x y h => ?_⟩
  obtain ⟨U, hU, hxU, hyU⟩ := exists_isClopen_separating h
  exact ⟨U, Uᶜ, hU.2, hU.1.isOpen_compl, hxU, hyU, disjoint_compl_right⟩

instance instTotallySeparatedSpacePatchSpec : TotallySeparatedSpace (PatchSpec R) :=
  have : ZeroDimensionalSpace (PatchSpec R) :=
    zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.mpr <|
    isTopologicalBasis_of_isOpen_of_nhds (fun _ hu => hu.2) fun x u hxu hu => by
      obtain ⟨v, hv, hxv, hvu⟩ := isTopologicalBasis_patchBasis.exists_subset_of_mem_open hxu hu
      exact ⟨v, isClopen_of_mem_patchBasis hv, hxv, hvu⟩
  inferInstance

/-- **Brandal 6.4**: `spec R` with the patch topology is a Boolean space (compact — from Mathlib's
`compactSpace_withConstructibleTopology` — Hausdorff and totally disconnected). -/
theorem isBooleanSpace_patchSpec :
    CompactSpace (PatchSpec R) ∧ T2Space (PatchSpec R) ∧ TotallyDisconnectedSpace (PatchSpec R) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-! ## Patch closure, patches and thin patches -/

/-- The **patch closure** `Yᵖ` of a set of primes. -/
def patchClosure (Y : Set (PrimeSpectrum R)) : Set (PrimeSpectrum R) :=
  toPatch ⁻¹' closure (patchSet Y)

theorem patchSet_patchClosure (Y : Set (PrimeSpectrum R)) :
    patchSet (patchClosure Y) = closure (patchSet Y) := by
  ext x
  obtain ⟨P, rfl⟩ := toPatch_surjective x
  rfl

/-- The bridge to `DartLean/Slop/CommutativeAlgebra/PatchModule.lean` (block B): membership in the
    patch closure is exactly
`IsPatchAdherent`. -/
theorem mem_patchClosure_iff {Y : Set (PrimeSpectrum R)} {z : PrimeSpectrum R} :
    z ∈ patchClosure Y ↔ IsPatchAdherent Y z := by
  rw [patchClosure, mem_preimage, isTopologicalBasis_patchBasis.mem_closure_iff]
  constructor
  · intro h t ht F hF hFz
    obtain ⟨y, hy⟩ := h (patchSet (patchBasic t F)) ⟨t, F, hF, rfl⟩
      (by rw [mem_patchSet, mem_patchBasic]; exact ⟨ht, hFz⟩)
    obtain ⟨M, rfl⟩ := toPatch_surjective y
    obtain ⟨hM1, hM2⟩ := hy
    rw [mem_patchSet, mem_patchBasic] at hM1
    exact ⟨M, hM2, hM1.1, hM1.2⟩
  · rintro h o ⟨a, F, hF, rfl⟩ hzo
    rw [mem_patchSet, mem_patchBasic] at hzo
    obtain ⟨M, hMV, haM, hFM⟩ := h a hzo.1 F hF hzo.2
    exact ⟨toPatch M, mem_patchBasic.2 ⟨haM, hFM⟩, hMV⟩

theorem subset_patchClosure (Y : Set (PrimeSpectrum R)) : Y ⊆ patchClosure Y :=
  fun _ hz => mem_patchClosure_iff.2 (isPatchAdherent_of_mem hz)

theorem patchClosure_mono {Y Z : Set (PrimeSpectrum R)} (h : Y ⊆ Z) :
    patchClosure Y ⊆ patchClosure Z :=
  fun _ hz => mem_patchClosure_iff.2 ((mem_patchClosure_iff.1 hz).mono h)

/-- `Y` is a **patch** when `Y = Yᵖ`, i.e. `Y` is closed in the patch topology. -/
def IsPatch (Y : Set (PrimeSpectrum R)) : Prop := patchClosure Y = Y

theorem isPatch_iff_isClosed {Y : Set (PrimeSpectrum R)} :
    IsPatch Y ↔ IsClosed (patchSet Y) := by
  rw [IsPatch, ← closure_eq_iff_isClosed, ← patchSet_patchClosure]
  exact ⟨fun h => by rw [h], fun h => patchSet_injective h⟩

theorem IsPatch.isClosed {Y : Set (PrimeSpectrum R)} (h : IsPatch Y) : IsClosed (patchSet Y) :=
  isPatch_iff_isClosed.1 h

theorem isPatch_patchClosure (Y : Set (PrimeSpectrum R)) : IsPatch (patchClosure Y) := by
  rw [isPatch_iff_isClosed, patchSet_patchClosure]
  exact isClosed_closure

theorem IsPatch.of_isClosed {Y : Set (PrimeSpectrum R)} (h : IsClosed Y) : IsPatch Y :=
  isPatch_iff_isClosed.2 (isClosed_patchSet_of_isClosed h)

theorem IsPatch.patchClosure_subset {Y Z : Set (PrimeSpectrum R)} (hZ : IsPatch Z) (h : Y ⊆ Z) :
    patchClosure Y ⊆ Z := hZ ▸ patchClosure_mono h

theorem isPatch_univ : IsPatch (univ : Set (PrimeSpectrum R)) :=
  IsPatch.of_isClosed isClosed_univ

theorem IsPatch.isCompact {Y : Set (PrimeSpectrum R)} (h : IsPatch Y) :
    IsCompact (patchSet Y) := h.isClosed.isCompact

/-- The minimal elements of a set of primes. -/
def minSet (Y : Set (PrimeSpectrum R)) : Set (PrimeSpectrum R) :=
  {P ∈ Y | ∀ Q ∈ Y, Q ≤ P → Q = P}

theorem minSet_subset (Y : Set (PrimeSpectrum R)) : minSet Y ⊆ Y := fun _ h => h.1

/-- `Y` is a **thin patch** when `Y = (min Y)ᵖ`. -/
def IsThinPatch (Y : Set (PrimeSpectrum R)) : Prop := patchClosure (minSet Y) = Y

theorem IsThinPatch.isPatch {Y : Set (PrimeSpectrum R)} (h : IsThinPatch Y) : IsPatch Y :=
  h ▸ isPatch_patchClosure _

/-! ## Brandal 6.6 -/

/-- The set `{P | P ≤ M}` is a patch (it is `⋂_{x ∉ M} D(x)`). -/
theorem isPatch_setOf_le (M : PrimeSpectrum R) : IsPatch {P : PrimeSpectrum R | P ≤ M} := by
  rw [isPatch_iff_isClosed]
  have hrw : {P : PrimeSpectrum R | P ≤ M} =
      ⋂ x : {x : R // x ∉ M.asIdeal},
        ((basicOpen (x : R) : Opens (PrimeSpectrum R)) : Set (PrimeSpectrum R)) := by
    ext P
    simp only [Set.mem_ofPred_eq, mem_iInter, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen,
      Subtype.forall]
    constructor
    · exact fun h x hx hxP => hx (h hxP)
    · intro h
      rw [← PrimeSpectrum.asIdeal_le_asIdeal]
      intro a ha
      by_contra hc
      exact h a hc ha
  rw [hrw, patchSet_iInter]
  exact isClosed_iInter fun x => (isClopen_patchSet_basicOpen (x : R)).1

/-- The first paragraph of the proof of **Brandal 6.6**: the *Zariski* closure of a patch `X` is
`{P | ∃ P' ∈ X, P' ≤ P}`.  (Compactness of the patch topology is what makes this work.) -/
theorem closure_eq_of_isPatch {X : Set (PrimeSpectrum R)} (hX : IsPatch X) :
    closure X = {P : PrimeSpectrum R | ∃ P' ∈ X, P' ≤ P} := by
  apply Subset.antisymm
  · intro P hP
    -- `P ∈ closure X` says `⋂ X ≤ P`: every `x ∉ P` is missing from some member of `X`.
    have key : ∀ x : R, x ∉ P.asIdeal →
        (X ∩ ((basicOpen x : Opens (PrimeSpectrum R)) : Set (PrimeSpectrum R))).Nonempty := by
      intro x hx
      by_contra hc
      rw [not_nonempty_iff_eq_empty] at hc
      refine hx ?_
      have hmem : x ∈ vanishingIdeal X := by
        rw [mem_vanishingIdeal]
        intro Q hQ
        by_contra hQx
        have : Q ∈ X ∩ ((basicOpen x : Opens (PrimeSpectrum R)) : Set (PrimeSpectrum R)) :=
          ⟨hQ, (PrimeSpectrum.mem_basicOpen x Q).2 hQx⟩
        rw [hc] at this
        exact this
      have hz := (zeroLocus_vanishingIdeal_eq_closure X) ▸ hP
      exact (PrimeSpectrum.mem_zeroLocus _ _).1 hz hmem
    have : Nonempty {x : R // x ∉ P.asIdeal} :=
      ⟨⟨1, fun h => P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)⟩⟩
    have hne : (⋂ x : {x : R // x ∉ P.asIdeal},
        patchSet (X ∩ ((basicOpen (x : R) : Opens (PrimeSpectrum R)) :
          Set (PrimeSpectrum R)))).Nonempty := by
      have hcl : ∀ x : {x : R // x ∉ P.asIdeal}, IsClosed (patchSet (X ∩
          ((basicOpen (x : R) : Opens (PrimeSpectrum R)) : Set (PrimeSpectrum R)))) := by
        intro x
        exact hX.isClosed.inter (isClopen_patchSet_basicOpen (x : R)).1
      refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ ?_ ?_
        (fun x => (hcl x).isCompact) hcl
      · rintro ⟨x, hx⟩ ⟨y, hy⟩
        refine ⟨⟨x * y, fun h => ?_⟩, ?_, ?_⟩
        · rcases P.isPrime.mem_or_mem h with h | h
          exacts [hx h, hy h]
        · refine patchSet_subset_patchSet.2 (inter_subset_inter_right _ fun Q hQ => ?_)
          exact (PrimeSpectrum.mem_basicOpen _ _).2 fun h =>
            (PrimeSpectrum.mem_basicOpen _ _).1 hQ (Ideal.mul_mem_right _ _ h)
        · refine patchSet_subset_patchSet.2 (inter_subset_inter_right _ fun Q hQ => ?_)
          exact (PrimeSpectrum.mem_basicOpen _ _).2 fun h =>
            (PrimeSpectrum.mem_basicOpen _ _).1 hQ (Ideal.mul_mem_left _ _ h)
      · exact fun x => patchSet_nonempty.2 (key x x.property)
    obtain ⟨y, hy⟩ := hne
    obtain ⟨P', rfl⟩ := toPatch_surjective y
    rw [mem_iInter] at hy
    refine ⟨P', (hy ⟨1, fun h =>
      P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)⟩).1, ?_⟩
    rw [← PrimeSpectrum.asIdeal_le_asIdeal]
    intro x hx
    by_contra hxP
    exact ((PrimeSpectrum.mem_basicOpen x P').1 (hy ⟨x, hxP⟩).2) hx
  · rintro P ⟨P', hP', hle⟩
    exact closure_mono (singleton_subset_iff.2 hP')
      ((PrimeSpectrum.le_iff_mem_closure P' P).1 hle)

/-- **Brandal 6.6** (Shores–Wiegand), closure form: for `Y` a patch and `A ⊆ min Y` closed in the
patch subspace topology of `min Y`, `A` is closed in the *Zariski* subspace topology. -/
theorem closure_inter_minSet_of_isPatch {Y : Set (PrimeSpectrum R)} (hY : IsPatch Y)
    {A : Set (PrimeSpectrum R)} (hA : A ⊆ minSet Y) (hAc : patchClosure A ∩ minSet Y ⊆ A) :
    closure A ∩ minSet Y ⊆ A := by
  rintro P ⟨hPcl, hPmin⟩
  have hsub : patchClosure A ⊆ Y := hY.patchClosure_subset (hA.trans (minSet_subset Y))
  have hcl : closure A ⊆ closure (patchClosure A) := closure_mono (subset_patchClosure A)
  obtain ⟨P', hP', hle⟩ := (closure_eq_of_isPatch (isPatch_patchClosure A)) ▸ (hcl hPcl)
  have hPP : P' = P := hPmin.2 P' (hsub hP') hle
  exact hAc ⟨hPP ▸ hP', hPmin⟩

/-- **Brandal 6.6**: on `min Y` for a patch `Y`, the Zariski and patch subspace topologies agree. -/
theorem induced_toPatch_eq_induced_val {Y S : Set (PrimeSpectrum R)} (hY : IsPatch Y)
    (hS : S = minSet Y) :
    induced (fun x : ↥S => toPatch (x : PrimeSpectrum R)) inferInstance =
      induced (fun x : ↥S => (x : PrimeSpectrum R)) inferInstance := by
  subst hS
  set tP : TopologicalSpace ↥(minSet Y) :=
    induced (fun x : ↥(minSet Y) => toPatch (x : PrimeSpectrum R)) inferInstance with htP
  set tZ : TopologicalSpace ↥(minSet Y) :=
    induced (fun x : ↥(minSet Y) => (x : PrimeSpectrum R)) inferInstance with htZ
  have key : ∀ A : Set ↥(minSet Y), IsClosed[tP] A → IsClosed[tZ] A := by
    intro A hA
    rw [htP, isClosed_induced_iff] at hA
    obtain ⟨C, hC, hCA⟩ := hA
    set B : Set (PrimeSpectrum R) := {P | P ∈ minSet Y ∧ toPatch P ∈ C} with hB
    have hBsub : B ⊆ minSet Y := fun _ h => h.1
    have hBC : patchSet B ⊆ C := by
      intro x hx
      obtain ⟨Q, rfl⟩ := toPatch_surjective x
      exact hx.2
    have hBc : patchClosure B ∩ minSet Y ⊆ B := by
      rintro P ⟨hP, hPmin⟩
      refine ⟨hPmin, ?_⟩
      have h1 : toPatch P ∈ patchSet (patchClosure B) := hP
      rw [patchSet_patchClosure] at h1
      exact hC.closure_subset_iff.2 hBC h1
    have hBcl : closure B ∩ minSet Y ⊆ B := closure_inter_minSet_of_isPatch hY hBsub hBc
    rw [htZ, isClosed_induced_iff]
    refine ⟨closure B, isClosed_closure, ?_⟩
    ext x
    simp only [mem_preimage]
    constructor
    · intro hx
      have : (x : PrimeSpectrum R) ∈ B := hBcl ⟨hx, x.property⟩
      rw [← hCA]
      exact this.2
    · intro hx
      rw [← hCA] at hx
      exact subset_closure ⟨x.property, hx⟩
  refine le_antisymm ?_ ?_
  · rw [TopologicalSpace.le_def]
    intro U hU
    rw [htZ, isOpen_induced_iff] at hU
    obtain ⟨V, hV, rfl⟩ := hU
    rw [htP, isOpen_induced_iff]
    exact ⟨patchSet V, isOpen_patchSet_of_isOpen hV, rfl⟩
  · rw [TopologicalSpace.le_def]
    intro U hU
    exact (@isClosed_compl_iff _ tZ U).1 (key Uᶜ ((@isClosed_compl_iff _ tP U).2 hU))

/-- **Brandal 6.6**, the form 8.2 consumes: a patch-open set is cut out of `min Y` by a *Zariski*
open set. -/
theorem exists_isOpen_inter_minSet_eq {Y : Set (PrimeSpectrum R)} (hY : IsPatch Y)
    {U : Set (PrimeSpectrum R)} (hU : IsOpen (patchSet U)) :
    ∃ W : Set (PrimeSpectrum R), IsOpen W ∧ W ∩ minSet Y = U ∩ minSet Y := by
  have heq := induced_toPatch_eq_induced_val (Y := Y) (S := minSet Y) hY rfl
  have hopen : IsOpen[induced (fun x : ↥(minSet Y) => toPatch (x : PrimeSpectrum R))
      inferInstance] ((fun x : ↥(minSet Y) => toPatch (x : PrimeSpectrum R)) ⁻¹' patchSet U) :=
    ⟨patchSet U, hU, rfl⟩
  rw [heq] at hopen
  obtain ⟨W, hW, hWeq⟩ := hopen
  refine ⟨W, hW, ?_⟩
  ext P
  constructor
  · rintro ⟨hPW, hPmin⟩
    have : (⟨P, hPmin⟩ : ↥(minSet Y)) ∈ (fun x : ↥(minSet Y) => (x : PrimeSpectrum R)) ⁻¹' W :=
      hPW
    rw [hWeq] at this
    exact ⟨this, hPmin⟩
  · rintro ⟨hPU, hPmin⟩
    have : (⟨P, hPmin⟩ : ↥(minSet Y)) ∈
        (fun x : ↥(minSet Y) => toPatch (x : PrimeSpectrum R)) ⁻¹' patchSet U := hPU
    rw [← hWeq] at this
    exact ⟨this, hPmin⟩

/-! ## Thin patches, minimal elements -/

/-- The patch topology is finer than the Zariski topology, so `Yᵖ ⊆ YBar`. -/
theorem patchClosure_subset_closure (Y : Set (PrimeSpectrum R)) :
    patchClosure Y ⊆ closure Y :=
  (IsPatch.of_isClosed isClosed_closure).patchClosure_subset subset_closure

/-- For a thin patch, `min Y` is Zariski dense in `Y` (indeed `YBar = (min Y)‾`). -/
theorem IsThinPatch.closure_minSet {Y : Set (PrimeSpectrum R)} (h : IsThinPatch Y) :
    closure (minSet Y) = closure Y := by
  refine Subset.antisymm (closure_mono (minSet_subset Y)) (closure_minimal ?_ isClosed_closure)
  conv_lhs => rw [← h]
  exact patchClosure_subset_closure (minSet Y)

/-! ## `minspec R` -/

/-- The minimal primes, as a subset of `spec R`. -/
def minSpec (R : Type u) [CommRing R] : Set (PrimeSpectrum R) :=
  {P | P.asIdeal ∈ minimalPrimes R}

theorem minSet_univ : minSet (univ : Set (PrimeSpectrum R)) = minSpec R := by
  ext P
  constructor
  · rintro ⟨-, h⟩
    change P.asIdeal ∈ minimalPrimes R
    rw [minimalPrimes_eq_minimals]
    refine ⟨P.isPrime, fun J hJ hJP => ?_⟩
    have hQP : (⟨J, hJ⟩ : PrimeSpectrum R) = P :=
      h ⟨J, hJ⟩ (mem_univ _) ((PrimeSpectrum.asIdeal_le_asIdeal _ _).1 hJP)
    exact le_of_eq (congrArg PrimeSpectrum.asIdeal hQP).symm
  · intro hP
    have hP' : Minimal Ideal.IsPrime P.asIdeal := by
      have hmem : P.asIdeal ∈ minimalPrimes R := hP
      rwa [minimalPrimes_eq_minimals] at hmem
    refine ⟨mem_univ _, fun Q _ hQP => ?_⟩
    refine PrimeSpectrum.ext (le_antisymm ((PrimeSpectrum.asIdeal_le_asIdeal _ _).2 hQP) ?_)
    exact hP'.2 Q.isPrime ((PrimeSpectrum.asIdeal_le_asIdeal _ _).2 hQP)

/-- `minspec R` is **Hausdorff in the Zariski topology** — Brandal 6.6 with `Y = spec R`, which is
what 8.4/8.5 consume.  (In the patch topology it is Hausdorff for free, as a subspace of
`PatchSpec R`.) -/
instance minSpec.instT2Space : T2Space ↥(minSpec R) := by
  have heq := induced_toPatch_eq_induced_val (Y := (univ : Set (PrimeSpectrum R)))
    (S := minSpec R) isPatch_univ minSet_univ.symm
  have hopen : ∀ W : Set (PatchSpec R), IsOpen W →
      IsOpen ((fun x : ↥(minSpec R) => toPatch (x : PrimeSpectrum R)) ⁻¹' W) := by
    intro W hW
    have hW' : IsOpen[induced (fun x : ↥(minSpec R) => toPatch (x : PrimeSpectrum R))
        inferInstance] ((fun x : ↥(minSpec R) => toPatch (x : PrimeSpectrum R)) ⁻¹' W) :=
      ⟨W, hW, rfl⟩
    rw [heq] at hW'
    exact hW'
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨U, hU, hxU, hyU⟩ := exists_isClopen_separating
    (x := toPatch (x : PrimeSpectrum R)) (y := toPatch (y : PrimeSpectrum R))
    (fun he => hxy (Subtype.ext (toPatch_injective he)))
  exact ⟨_, _, hopen U hU.2, hopen Uᶜ hU.1.isOpen_compl, hxU, hyU,
    disjoint_compl_right.preimage _⟩

/-! ## Chains inside a patch -/

/-- The union of a chain of prime ideals is prime. -/
theorem sSup_isPrime_of_isChain {s : Set (Ideal R)} (hs : s.Nonempty)
    (hs' : IsChain (· ≤ ·) s) (H : ∀ p ∈ s, p.IsPrime) : (sSup s).IsPrime := by
  have hdir : DirectedOn (· ≤ ·) s := hs'.directedOn
  constructor
  · intro htop
    have h1 : (1 : R) ∈ sSup s := by rw [htop]; trivial
    obtain ⟨J, hJ, hJ1⟩ := (Submodule.mem_sSup_of_directed hs hdir).1 h1
    exact (H J hJ).ne_top ((Ideal.eq_top_iff_one J).2 hJ1)
  · intro x y hxy
    obtain ⟨J, hJ, hJxy⟩ := (Submodule.mem_sSup_of_directed hs hdir).1 hxy
    rcases (H J hJ).mem_or_mem hJxy with h | h
    · exact Or.inl (le_sSup hJ h)
    · exact Or.inr (le_sSup hJ h)

private theorem isChain_image {C : Set (PrimeSpectrum R)} (hch : IsChain (· ≤ ·) C) :
    IsChain (· ≤ ·) (PrimeSpectrum.asIdeal '' C) := by
  rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ hne'
  rcases hch hP hQ (fun h => hne' (by rw [h])) with h | h
  exacts [Or.inl ((PrimeSpectrum.asIdeal_le_asIdeal _ _).2 h),
    Or.inr ((PrimeSpectrum.asIdeal_le_asIdeal _ _).2 h)]

/-- **A chain of primes inside a patch has its intersection in the patch.** -/
theorem exists_mem_isChain_sInf {Y C : Set (PrimeSpectrum R)} (hY : IsPatch Y) (hCY : C ⊆ Y)
    (hne : C.Nonempty) (hch : IsChain (· ≤ ·) C) :
    ∃ P : PrimeSpectrum R, P ∈ Y ∧ (∀ Q ∈ C, P ≤ Q) ∧
      P.asIdeal = sInf (PrimeSpectrum.asIdeal '' C) := by
  have hIm : (PrimeSpectrum.asIdeal '' C).Nonempty := hne.image _
  have hprime : (sInf (PrimeSpectrum.asIdeal '' C)).IsPrime :=
    Ideal.sInf_isPrime_of_isChain hIm (isChain_image hch)
      (by rintro _ ⟨P, -, rfl⟩; exact P.isPrime)
  refine ⟨⟨_, hprime⟩, ?_, ?_, rfl⟩
  · refine hY.patchClosure_subset hCY (mem_patchClosure_iff.2 ?_)
    intro t ht F hF hFz
    have ht' : t ∉ sInf (PrimeSpectrum.asIdeal '' C) := ht
    rw [Ideal.mem_sInf] at ht'
    push Not at ht'
    obtain ⟨I, ⟨Q, hQ, rfl⟩, htQ⟩ := ht'
    refine ⟨Q, hQ, htQ, fun f hf => ?_⟩
    have hf' : f ∈ sInf (PrimeSpectrum.asIdeal '' C) := hFz f hf
    exact Ideal.mem_sInf.1 hf' (Set.mem_image_of_mem _ hQ)
  · intro Q hQ
    exact (PrimeSpectrum.asIdeal_le_asIdeal _ _).1 (sInf_le (Set.mem_image_of_mem _ hQ))

/-- **A chain of primes inside a patch has its union in the patch.** -/
theorem exists_mem_isChain_sSup {Y C : Set (PrimeSpectrum R)} (hY : IsPatch Y) (hCY : C ⊆ Y)
    (hne : C.Nonempty) (hch : IsChain (· ≤ ·) C) :
    ∃ P : PrimeSpectrum R, P ∈ Y ∧ (∀ Q ∈ C, Q ≤ P) ∧
      P.asIdeal = sSup (PrimeSpectrum.asIdeal '' C) := by
  have hIm : (PrimeSpectrum.asIdeal '' C).Nonempty := hne.image _
  have hchI := isChain_image hch
  have hprime : (sSup (PrimeSpectrum.asIdeal '' C)).IsPrime :=
    sSup_isPrime_of_isChain hIm hchI (by rintro _ ⟨P, -, rfl⟩; exact P.isPrime)
  have hdir : DirectedOn (· ≤ ·) (PrimeSpectrum.asIdeal '' C) := hchI.directedOn
  refine ⟨⟨_, hprime⟩, ?_, fun Q hQ =>
    (PrimeSpectrum.asIdeal_le_asIdeal _ _).1 (le_sSup (Set.mem_image_of_mem _ hQ)), rfl⟩
  refine hY.patchClosure_subset hCY (mem_patchClosure_iff.2 ?_)
  intro t ht F hF hFz
  have hcarr : DirectedOn (· ⊆ ·)
      ((fun P : PrimeSpectrum R => (P.asIdeal : Set R)) '' C) := by
    rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
    rcases hch.total hP hQ with h | h
    · exact ⟨_, ⟨Q, hQ, rfl⟩, h, subset_rfl⟩
    · exact ⟨_, ⟨P, hP, rfl⟩, subset_rfl, h⟩
  have hFsub : F ⊆ ⋃₀ ((fun P : PrimeSpectrum R => (P.asIdeal : Set R)) '' C) := by
    intro f hf
    obtain ⟨J, hJ, hfJ⟩ := (Submodule.mem_sSup_of_directed hIm hdir).1 (hFz f hf)
    obtain ⟨Q, hQ, rfl⟩ := hJ
    exact ⟨_, ⟨Q, hQ, rfl⟩, hfJ⟩
  obtain ⟨S, ⟨Q, hQ, rfl⟩, hFS⟩ :=
    hcarr.exists_mem_subset_of_finite_of_subset_sUnion (hne.image _) hF hFsub
  refine ⟨Q, hQ, fun h => ht ?_, fun f hf => hFS hf⟩
  exact le_sSup (Set.mem_image_of_mem PrimeSpectrum.asIdeal hQ) h

/-- **Every nonempty patch has a minimal element** (Zorn, using that a chain inside a patch has its
intersection in the patch).  This is what makes `Pₙ ∈ min Vₙ` work in Brandal 8.5. -/
theorem IsPatch.nonempty_minSet {Y : Set (PrimeSpectrum R)} (hY : IsPatch Y) (hne : Y.Nonempty) :
    (minSet Y).Nonempty := by
  obtain ⟨y₀, hy₀⟩ := hne
  have hub : ∀ c ⊆ Y, IsChain (· ≤ ·) c → ∃ lb ∈ Y, ∀ z ∈ c, lb ≤ z := by
    intro c hcs hc
    rcases c.eq_empty_or_nonempty with rfl | hcne
    · exact ⟨y₀, hy₀, by simp⟩
    · obtain ⟨P, hPY, hPle, -⟩ := exists_mem_isChain_sInf hY hcs hcne hc
      exact ⟨P, hPY, fun z hz => hPle z hz⟩
  obtain ⟨m, hm⟩ := zorn_le₀ (α := (PrimeSpectrum R)ᵒᵈ) Y (fun c hcs hc =>
    hub c hcs (fun x hx y hy hxy => (hc hx hy hxy).symm))
  exact ⟨m, hm.1, fun Q hQ hQm => le_antisymm hQm (hm.2 hQ hQm)⟩

/-! ## Accumulation points, and the tie-in with block B -/

/-- Compactness of the patch topology: an infinite set `V` of primes has a patch accumulation
point, i.e. some `z` with `IsPatchAdherent (V \ {z}) z`. -/
theorem exists_isPatchAdherent_of_infinite {V : Set (PrimeSpectrum R)} (hV : V.Infinite) :
    ∃ z : PrimeSpectrum R, IsPatchAdherent (V \ {z}) z := by
  have hVinf : (patchSet V).Infinite := by
    rw [← image_toPatch]
    exact hV.image (fun a _ b _ h => toPatch_injective h)
  obtain ⟨x, -, hx⟩ := hVinf.exists_accPt_of_subset_isCompact
    (isCompact_univ (X := PatchSpec R)) (subset_univ _)
  obtain ⟨z, rfl⟩ := toPatch_surjective x
  refine ⟨z, mem_patchClosure_iff.1 ?_⟩
  rw [accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt] at hx
  have hd : patchSet V \ {toPatch z} = patchSet (V \ {z}) := by
    rw [patchSet_diff, patchSet_singleton]
  rw [hd] at hx
  exact hx

/-! ## Brandal 8.2: a thin patch with a 3-point kills FGC -/

/-- Inside a thin patch, a patch-open piece is already the patch closure of its trace on
`min Y`. -/
theorem patchClosure_inter_subset_minSet {Y U : Set (PrimeSpectrum R)} (hY : IsThinPatch Y)
    (hU : IsOpen (patchSet U)) :
    patchClosure (U ∩ Y) ⊆ patchClosure (U ∩ minSet Y) := by
  refine (isPatch_patchClosure _).patchClosure_subset ?_
  rintro w ⟨hwU, hwY⟩
  have hw : toPatch w ∈ patchSet U ∩ closure (patchSet (minSet Y)) := by
    refine ⟨hwU, ?_⟩
    rw [← patchSet_patchClosure]
    change w ∈ patchClosure (minSet Y)
    rw [hY]
    exact hwY
  exact hU.inter_closure hw

/-- `min Y` is Zariski dense in `YBar` for a thin patch `Y`. -/
theorem inter_minSet_nonempty_of_isOpen {Y W : Set (PrimeSpectrum R)} (hY : IsThinPatch Y)
    (hW : IsOpen W) (hne : (W ∩ closure Y).Nonempty) : (W ∩ minSet Y).Nonempty := by
  obtain ⟨x, hxW, hxY⟩ := hne
  rw [← hY.closure_minSet] at hxY
  exact mem_closure_iff.1 hxY W hW hxW

/-- **Brandal LNM 723, Theorem 8.2** (T. Shores and R. Wiegand): if `spec R` contains a *thin
patch* `Y` with a **3-point** relative to the patch topology — three pairwise disjoint patch-open
pieces of `Y` whose patch closures share a point — then `R ⧸ I(Y)` is not an FGC ring.

Combined with `IsFGCRing.quotient` (`DartLean/Slop/Valuation/FGCDecomposition.lean`, which cannot
    be imported here
without creating an import cycle with the final assembly) this gives `¬ IsFGCRing R`. -/
theorem not_isFGCRing_quotient_of_isThinPatch_three {Y : Set (PrimeSpectrum R)}
    (hY : IsThinPatch Y) {U₁ U₂ U₃ : Set (PrimeSpectrum R)}
    (ho₁ : IsOpen (patchSet U₁)) (ho₂ : IsOpen (patchSet U₂)) (ho₃ : IsOpen (patchSet U₃))
    (hd₁₂ : Disjoint (U₁ ∩ Y) (U₂ ∩ Y)) (hd₁₃ : Disjoint (U₁ ∩ Y) (U₃ ∩ Y))
    (hd₂₃ : Disjoint (U₂ ∩ Y) (U₃ ∩ Y))
    {z : PrimeSpectrum R} (hz₁ : z ∈ patchClosure (U₁ ∩ Y)) (hz₂ : z ∈ patchClosure (U₂ ∩ Y))
    (hz₃ : z ∈ patchClosure (U₃ ∩ Y)) :
    ¬ IsFGCRing (R ⧸ vanishingIdeal Y) := by
  classical
  have hYp : IsPatch Y := hY.isPatch
  set J : Ideal R := vanishingIdeal Y with hJ
  have hZY : closure Y = zeroLocus (J : Set R) := (zeroLocus_vanishingIdeal_eq_closure Y).symm
  -- Step 1 (Brandal 6.6): replace each patch-open `Uᵢ` by a Zariski open `Wᵢ`.
  obtain ⟨W₁, hW₁o, hW₁⟩ := exists_isOpen_inter_minSet_eq hYp ho₁
  obtain ⟨W₂, hW₂o, hW₂⟩ := exists_isOpen_inter_minSet_eq hYp ho₂
  obtain ⟨W₃, hW₃o, hW₃⟩ := exists_isOpen_inter_minSet_eq hYp ho₃
  -- Step 2: the adherence transfers to `Wᵢ ∩ YBar`.
  have hadh : ∀ U W : Set (PrimeSpectrum R), IsOpen (patchSet U) →
      W ∩ minSet Y = U ∩ minSet Y → z ∈ patchClosure (U ∩ Y) →
      IsPatchAdherent (W ∩ closure Y) z := by
    intro U W hU hWe hzU
    refine mem_patchClosure_iff.1 (patchClosure_mono ?_ (patchClosure_inter_subset_minSet hY hU
      hzU))
    rw [← hWe]
    rintro x ⟨hxW, hxmin⟩
    exact ⟨hxW, subset_closure (minSet_subset Y hxmin)⟩
  -- Step 3: over `YBar` the `Wᵢ` are pairwise disjoint (`min Y` is dense in `YBar`).
  have hdis : ∀ U U' W W' : Set (PrimeSpectrum R), IsOpen W → IsOpen W' →
      W ∩ minSet Y = U ∩ minSet Y → W' ∩ minSet Y = U' ∩ minSet Y →
      Disjoint (U ∩ Y) (U' ∩ Y) → W ∩ W' ∩ closure Y = ∅ := by
    intro U U' W W' hW hW' hWe hW'e hd
    by_contra hc
    obtain ⟨y, hyW, hymin⟩ :=
      inter_minSet_nonempty_of_isOpen hY (hW.inter hW') (Set.nonempty_iff_ne_empty.mpr hc)
    have h1 : y ∈ U ∩ Y := by
      have : y ∈ W ∩ minSet Y := ⟨hyW.1, hymin⟩
      rw [hWe] at this
      exact ⟨this.1, hymin.1⟩
    have h2 : y ∈ U' ∩ Y := by
      have : y ∈ W' ∩ minSet Y := ⟨hyW.2, hymin⟩
      rw [hW'e] at this
      exact ⟨this.1, hymin.1⟩
    exact hd.le_bot ⟨h1, h2⟩
  -- Step 4 (Shores–Wiegand 5.3): descend everything to `R ⧸ I(Y)`.
  set f : R →+* R ⧸ J := Ideal.Quotient.mk J with hf
  have hfs : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hrange : Set.range (PrimeSpectrum.comap f) = closure Y := by
    rw [_root_.range_comap_of_surjective _ _ hfs, hZY, hf, Ideal.mk_ker]
  have hzY : z ∈ Y := hYp ▸ patchClosure_mono inter_subset_right hz₁
  obtain ⟨z', hz'⟩ : z ∈ Set.range (PrimeSpectrum.comap f) := by
    rw [hrange]; exact subset_closure hzY
  have himg : ∀ W : Set (PrimeSpectrum R),
      PrimeSpectrum.comap f '' (PrimeSpectrum.comap f ⁻¹' W) = W ∩ closure Y := by
    intro W
    rw [Set.image_preimage_eq_inter_range, hrange]
  have hdescend : ∀ U W : Set (PrimeSpectrum R), IsOpen (patchSet U) →
      W ∩ minSet Y = U ∩ minSet Y → z ∈ patchClosure (U ∩ Y) →
      IsPatchAdherent (PrimeSpectrum.comap f ⁻¹' W) z' := by
    intro U W hU hWe hzU
    refine IsPatchAdherent.of_comap f hfs ?_
    rw [himg W, hz']
    exact hadh U W hU hWe hzU
  have hOdisj : ∀ W W' : Set (PrimeSpectrum R), W ∩ W' ∩ closure Y = ∅ →
      Disjoint (PrimeSpectrum.comap f ⁻¹' W) (PrimeSpectrum.comap f ⁻¹' W') := by
    intro W W' he
    rw [Set.disjoint_left]
    intro x hx hx'
    have : PrimeSpectrum.comap f x ∈ W ∩ W' ∩ closure Y :=
      ⟨⟨hx, hx'⟩, hrange ▸ Set.mem_range_self x⟩
    rw [he] at this
    exact this
  refine ShoresWiegand.not_isFGCRing_of_patchAdherent_three_opens _ _ _
    (hW₁o.preimage (PrimeSpectrum.continuous_comap f))
    (hW₂o.preimage (PrimeSpectrum.continuous_comap f))
    (hW₃o.preimage (PrimeSpectrum.continuous_comap f))
    (hOdisj _ _ (hdis _ _ _ _ hW₁o hW₂o hW₁ hW₂ hd₁₂))
    (hOdisj _ _ (hdis _ _ _ _ hW₁o hW₃o hW₁ hW₃ hd₁₃))
    (hOdisj _ _ (hdis _ _ _ _ hW₂o hW₃o hW₂ hW₃ hd₂₃))
    z' (hdescend _ _ ho₁ hW₁ hz₁) (hdescend _ _ ho₂ hW₂ hz₂) (hdescend _ _ ho₃ hW₃ hz₃)

/-- **Brandal 8.2, in the form block A produces it**: a thin patch `Y` carrying a `3`-point of the
patch subspace topology (`Hindman.IsMultiPoint (Fin 3)`, the predicate of
    `DartLean/Slop/Framework/HindmanCPoint.lean`) forces
`R ⧸ I(Y)` — hence `R` — not to be FGC. -/
theorem not_isFGCRing_quotient_of_isMultiPoint_three {Y : Set (PrimeSpectrum R)}
    (hY : IsThinPatch Y) (x : ↥(patchSet Y)) (hx : Hindman.IsMultiPoint (Fin 3) x) :
    ¬ IsFGCRing (R ⧸ vanishingIdeal Y) := by
  obtain ⟨V, hVo, hVd, hVc⟩ := hx
  -- Each `V i` is cut out of `Y` by a patch-open subset `U i` of `spec R`.
  choose O hOo hOV using fun i => isOpen_induced_iff.1 (hVo i)
  set U : Fin 3 → Set (PrimeSpectrum R) := fun i => toPatch ⁻¹' O i with hU
  have hUo : ∀ i, IsOpen (patchSet (U i)) := by
    intro i
    have : patchSet (U i) = O i := by
      ext y
      obtain ⟨P, rfl⟩ := toPatch_surjective y
      rfl
    rw [this]; exact hOo i
  have hVeq : ∀ i, ((↑) : ↥(patchSet Y) → PatchSpec R) '' V i = patchSet (U i ∩ Y) := by
    intro i
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, w.property⟩
      have : (w : PatchSpec R) ∈ O i := by rw [← hOV i] at hw; exact hw
      obtain ⟨P, hP⟩ := toPatch_surjective (w : PatchSpec R)
      exact hP ▸ this
    · rintro ⟨hyU, hyY⟩
      refine ⟨⟨y, hyY⟩, ?_, rfl⟩
      rw [← hOV i]
      exact hyU
  -- Disjointness and adherence transfer to `spec R`.
  have hd : ∀ i j : Fin 3, i ≠ j → Disjoint (U i ∩ Y) (U j ∩ Y) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro w hw hw'
    have h1 : (⟨toPatch w, hw.2⟩ : ↥(patchSet Y)) ∈ V i := by
      have : toPatch w ∈ patchSet (U i ∩ Y) := ⟨hw.1, hw.2⟩
      rw [← hVeq i] at this
      obtain ⟨v, hv, hveq⟩ := this
      have : v = (⟨toPatch w, hw.2⟩ : ↥(patchSet Y)) := Subtype.ext hveq
      exact this ▸ hv
    have h2 : (⟨toPatch w, hw.2⟩ : ↥(patchSet Y)) ∈ V j := by
      have : toPatch w ∈ patchSet (U j ∩ Y) := ⟨hw'.1, hw.2⟩
      rw [← hVeq j] at this
      obtain ⟨v, hv, hveq⟩ := this
      have : v = (⟨toPatch w, hw.2⟩ : ↥(patchSet Y)) := Subtype.ext hveq
      exact this ▸ hv
    exact (hVd hij).le_bot ⟨h1, h2⟩
  have hz : ∀ i, (x : PatchSpec R).ofTopology ∈ patchClosure (U i ∩ Y) := by
    intro i
    have := closure_subtype.1 (hVc i)
    rw [hVeq i, ← patchSet_patchClosure] at this
    exact this
  exact not_isFGCRing_quotient_of_isThinPatch_three hY (hUo 0) (hUo 1) (hUo 2)
    (hd 0 1 (by decide)) (hd 0 2 (by decide)) (hd 1 2 (by decide))
    (hz 0) (hz 1) (hz 2)

/-- Block B (`ShoresWiegand`), restated topologically: three pairwise disjoint Zariski-open sets
whose **patch closures** share a point force `R` not to be FGC. -/
theorem not_isFGCRing_of_mem_patchClosure_three (U₁ U₂ U₃ : Set (PrimeSpectrum R))
    (h₁ : IsOpen U₁) (h₂ : IsOpen U₂) (h₃ : IsOpen U₃)
    (d₁₂ : Disjoint U₁ U₂) (d₁₃ : Disjoint U₁ U₃) (d₂₃ : Disjoint U₂ U₃)
    (z : PrimeSpectrum R) (hz₁ : z ∈ patchClosure U₁) (hz₂ : z ∈ patchClosure U₂)
    (hz₃ : z ∈ patchClosure U₃) : ¬ IsFGCRing R :=
  ShoresWiegand.not_isFGCRing_of_patchAdherent_three_opens U₁ U₂ U₃ h₁ h₂ h₃ d₁₂ d₁₃ d₂₃ z
    (mem_patchClosure_iff.1 hz₁) (mem_patchClosure_iff.1 hz₂) (mem_patchClosure_iff.1 hz₃)

end DartLean
