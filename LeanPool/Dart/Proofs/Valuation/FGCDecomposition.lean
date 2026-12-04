/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.CommutativeAlgebra.PatchTopology
public import LeanPool.Dart.Proofs.Valuation.PierceLemma
public import Mathlib.RingTheory.Idempotents

/-! # Reducing the FGC classification to its two published kernels -/

@[expose] public section

universe u

namespace DartLean



section RestrictScalars

variable (R : Type*) (S : Type*) (M : Type*) [CommSemiring R] [Semiring S] [Algebra R S]
  [AddCommMonoid M] [Module S M] [Module R M] [IsScalarTower R S M]

/-- When `R → S` is surjective, an `R`-submodule of an `S`-module is automatically an
`S`-submodule: restriction of scalars is an order isomorphism. -/
def Submodule.restrictScalarsOrderIso (h : Function.Surjective (algebraMap R S)) :
    Submodule S M ≃o Submodule R M where
  toFun := Submodule.restrictScalars R
  invFun N :=
    { carrier := N
      zero_mem' := N.zero_mem
      add_mem' := N.add_mem
      smul_mem' := fun s x hx => by
        obtain ⟨r, rfl⟩ := h s
        rw [algebraMap_smul]
        exact N.smul_mem r hx }
  left_inv V := by ext x; rfl
  right_inv N := by ext x; rfl
  map_rel_iff' := Iff.rfl

end RestrictScalars

section Quotient

/-- **FGC passes to surjective images.**  (Brandal, LNM 723, Lemma 4.1(2).)  A module over the
image is a module over the source with the same submodule lattice, so a cyclic decomposition
downstairs is literally a cyclic decomposition upstairs. -/
theorem isFGCRing_of_surjective {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (hR : IsFGCRing R) (h : Function.Surjective (algebraMap R S)) : IsFGCRing S := by
  classical
  intro M _ _ hfin
  let : Module R M := Module.compHom M (algebraMap R S)
  have : IsScalarTower R S M := ⟨fun x y z => by
    rw [Algebra.smul_def]
    change (algebraMap R S x * y) • z = algebraMap R S x • (y • z)
    rw [mul_smul]⟩
  have : Module.Finite R M := by
    refine ⟨?_⟩
    have := (hfin.fg_top).restrictScalars_of_surjective (R := R) h
    simpa using this
  obtain ⟨ι, C, hint, hprin⟩ := hR M inferInstance
  set f := Submodule.restrictScalarsOrderIso R S M h with hf
  refine ⟨ι, fun i => f.symm (C i), ?_, ?_⟩
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hint ⊢
    obtain ⟨hind, htop⟩ := hint
    constructor
    · exact hind.map_orderIso f.symm
    · apply f.injective
      rw [OrderIso.map_iSup]
      simpa using htop
  · intro i
    obtain ⟨a, ha⟩ := hprin i
    refine ⟨a, ?_⟩
    apply f.injective
    rw [OrderIso.apply_symm_apply, ha, hf]
    exact (Submodule.restrictScalars_span R S h _).symm

/-- A quotient of an FGC ring is an FGC ring. -/
theorem IsFGCRing.quotient {R : Type u} [CommRing R] (hR : IsFGCRing R) (I : Ideal R) :
    IsFGCRing (R ⧸ I) :=
  isFGCRing_of_surjective hR Ideal.Quotient.mk_surjective

end Quotient

section MinimalPrimes

variable {R : Type u} [CommRing R]

/-- **Distinct minimal primes of an FGC ring are comaximal.**

If `p` and `q` were both contained in a maximal ideal `m`, then `p R_m` and `q R_m` would be two
primes of the *local* FGC ring `R_m`, whose ideals are totally ordered
(`ideal_total_of_isFGCRing`); contracting the comparison back gives `p ≤ q` or `q ≤ p`, which
minimality turns into `p = q`. -/
theorem IsFGCRing.sup_eq_top_of_mem_minimalPrimes (hR : IsFGCRing R) {p q : Ideal R}
    (hp : p ∈ minimalPrimes R) (hq : q ∈ minimalPrimes R) (hne : p ≠ q) : p ⊔ q = ⊤ := by
  by_contra hsup
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hsup
  have : m.IsPrime := hm.isPrime
  have hpp : p.IsPrime := hp.1.1
  have hqp : q.IsPrime := hq.1.1
  have hpm : p ≤ m := le_trans le_sup_left hle
  have hqm : q ≤ m := le_trans le_sup_right hle
  set A := Localization.AtPrime m with hAdef
  have hA : IsFGCRing A := isFGCRing_of_isLocalization hR m.primeCompl A
  have hdisj : ∀ {I : Ideal R}, I ≤ m → Disjoint (m.primeCompl : Set R) (I : Set R) := by
    intro I hI
    rw [Set.disjoint_left]
    intro x hx hxI
    exact hx (hI hxI)
  have hcomap : ∀ {I : Ideal R}, I.IsPrime → I ≤ m →
      (I.map (algebraMap R A)).comap (algebraMap R A) = I := by
    intro I hI hIm
    have h := IsLocalization.under_map_of_isPrime_disjoint m.primeCompl A hI (hdisj hIm)
    rwa [Ideal.under_def] at h
  have key : p ≤ q ∨ q ≤ p := by
    rcases ideal_total_of_isFGCRing hA (p.map (algebraMap R A)) (q.map (algebraMap R A)) with h | h
    · exact Or.inl (by
        have := Ideal.comap_mono (f := algebraMap R A) h
        rwa [hcomap hpp hpm, hcomap hqp hqm] at this)
    · exact Or.inr (by
        have := Ideal.comap_mono (f := algebraMap R A) h
        rwa [hcomap hpp hpm, hcomap hqp hqm] at this)
  rcases key with h | h
  · exact hne (le_antisymm h (hq.2 hp.1 h))
  · exact hne (le_antisymm (hp.2 hq.1 h) h)

end MinimalPrimes

section BrandalEightFive

variable {R : Type u} [CommRing R]

open Set PrimeSpectrum

/-- `patchSet` and `toPatch ⁻¹'` are mutually inverse. -/
theorem patchSet_toPatch_preimage (s : Set (PatchSpec R)) : patchSet (toPatch ⁻¹' s) = s := by
  ext x
  obtain ⟨P, rfl⟩ := toPatch_surjective x
  rfl

/-- A finite set of primes is a patch (the patch topology is Hausdorff). -/
theorem isPatch_of_finite {s : Set (PrimeSpectrum R)} (hs : s.Finite) : IsPatch s := by
  rw [isPatch_iff_isClosed, ← image_toPatch]
  exact (hs.image _).isClosed

theorem patchClosure_union (s t : Set (PrimeSpectrum R)) :
    patchClosure (s ∪ t) = patchClosure s ∪ patchClosure t := by
  ext P
  change toPatch P ∈ closure (patchSet (s ∪ t)) ↔ _
  rw [patchSet_union, closure_union]
  rfl

/-- `{P | Q ≤ P} = V(Q)` is Zariski closed, hence a patch. -/
theorem isPatch_setOf_ge (Q : PrimeSpectrum R) : IsPatch {P : PrimeSpectrum R | Q ≤ P} := by
  refine IsPatch.of_isClosed ?_
  have hrw : {P : PrimeSpectrum R | Q ≤ P} = zeroLocus (Q.asIdeal : Set R) := by
    ext P
    rw [mem_zeroLocus]
    exact Iff.rfl
  rw [hrw]
  exact isClosed_zeroLocus _

/-- **Primes below a fixed prime of an FGC ring form a chain.**  The localization `R_M` is a
valuation ring (`ideal_total_of_isFGCRing` applied to the FGC ring `R_M`), so its ideals are
totally ordered; contracting the comparison back to `R` compares `p` and `q`. -/
theorem IsFGCRing.le_total_of_le (hR : IsFGCRing R) {M : Ideal R} (hM : M.IsPrime)
    {p q : PrimeSpectrum R} (hp : p.asIdeal ≤ M) (hq : q.asIdeal ≤ M) : p ≤ q ∨ q ≤ p := by
  have : M.IsPrime := hM
  set A := Localization.AtPrime M with hAdef
  have hA : IsFGCRing A := isFGCRing_of_isLocalization hR M.primeCompl A
  have hdisj : ∀ {I : Ideal R}, I ≤ M → Disjoint (M.primeCompl : Set R) (I : Set R) := by
    intro I hI
    rw [Set.disjoint_left]
    intro x hx hxI
    exact hx (hI hxI)
  have hcomap : ∀ {I : Ideal R}, I.IsPrime → I ≤ M →
      (I.map (algebraMap R A)).comap (algebraMap R A) = I := by
    intro I hI hIm
    have h := IsLocalization.under_map_of_isPrime_disjoint M.primeCompl A hI (hdisj hIm)
    rwa [Ideal.under_def] at h
  have hpp : p.asIdeal.IsPrime := p.isPrime
  have hqp : q.asIdeal.IsPrime := q.isPrime
  rcases ideal_total_of_isFGCRing hA (p.asIdeal.map (algebraMap R A))
      (q.asIdeal.map (algebraMap R A)) with h | h
  · refine Or.inl ((PrimeSpectrum.asIdeal_le_asIdeal _ _).1 ?_)
    have h2 := Ideal.comap_mono (f := algebraMap R A) h
    rwa [hcomap hpp hp, hcomap hqp hq] at h2
  · refine Or.inr ((PrimeSpectrum.asIdeal_le_asIdeal _ _).1 ?_)
    have h2 := Ideal.comap_mono (f := algebraMap R A) h
    rwa [hcomap hqp hq, hcomap hpp hp] at h2

/-- The set of primes carrying a closed copy of `βℕ ∖ ℕ` inside the patch space. -/
def nstarCarrier (e : ↥Hindman.NStar → PatchSpec R) : Set (PrimeSpectrum R) :=
  toPatch ⁻¹' Set.range e

theorem patchSet_nstarCarrier (e : ↥Hindman.NStar → PatchSpec R) :
    patchSet (nstarCarrier e) = Set.range e :=
  patchSet_toPatch_preimage _

theorem isPatch_nstarCarrier {e : ↥Hindman.NStar → PatchSpec R}
    (he : Topology.IsClosedEmbedding e) : IsPatch (nstarCarrier e) := by
  rw [isPatch_iff_isClosed, patchSet_nstarCarrier]
  exact he.isClosed_range

instance : Nonempty ↥Hindman.NStar :=
  ⟨⟨(Hindman.exists_isFree_mem (X := Set.univ) Set.infinite_univ).choose,
    (Hindman.exists_isFree_mem (X := Set.univ) Set.infinite_univ).choose_spec.1⟩⟩

/-- **The recursive step of Brandal 8.5.**  A closed copy of `βℕ ∖ ℕ` inside `spec R` (patch
topology) is never a thin patch — `βℕ ∖ ℕ` has a 3-point (Hindman) and thin patches do not
(Shores–Wiegand) — so it has a nonempty patch-open piece missing its minimal elements, and that
piece contains a smaller closed copy of `βℕ ∖ ℕ`. -/
theorem exists_nstarCarrier_avoiding_minSet (hR : IsFGCRing R)
    (e : ↥Hindman.NStar → PatchSpec R) (he : Topology.IsClosedEmbedding e) :
    ∃ e' : ↥Hindman.NStar → PatchSpec R, Topology.IsClosedEmbedding e' ∧
      Set.range e' ⊆ Set.range e ∧
      ∀ P ∈ nstarCarrier e', P ∉ minSet (nstarCarrier e) := by
  classical
  set V : Set (PrimeSpectrum R) := nstarCarrier e with hVdef
  have hVpatch : IsPatch V := isPatch_nstarCarrier he
  have hrange : patchSet V = Set.range e := patchSet_nstarCarrier e
  -- `V` is not a thin patch: it has a 3-point, and thin patches do not.
  have hnotthin : ¬ IsThinPatch V := by
    intro hthin
    have : CompactSpace ↥(patchSet V) := isCompact_iff_compactSpace.mp hVpatch.isCompact
    set f : ↥Hindman.NStar → ↥(patchSet V) := fun p => ⟨e p, by rw [hrange]; exact ⟨p, rfl⟩⟩
      with hfdef
    have hfcont : Continuous f := Continuous.subtype_mk he.continuous _
    have hfbij : Function.Bijective f := by
      constructor
      · intro a b h
        exact he.injective (congrArg Subtype.val h)
      · rintro ⟨x, hx⟩
        rw [hrange] at hx
        obtain ⟨p, rfl⟩ := hx
        exact ⟨p, rfl⟩
    let hom : ↥Hindman.NStar ≃ₜ ↥(patchSet V) :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfbij) hfcont
    obtain ⟨y, hy⟩ := Hindman.exists_isMultiPoint_fin_three
    exact not_isFGCRing_quotient_of_isMultiPoint_three hthin (hom y)
      (Hindman.IsMultiPoint.homeomorph hom hy) (hR.quotient _)
  -- hence a point of `V` outside the patch closure of `min V`
  have hsub : patchClosure (minSet V) ⊆ V := hVpatch.patchClosure_subset (minSet_subset V)
  obtain ⟨w, hwV, hwnot⟩ : ∃ w ∈ V, w ∉ patchClosure (minSet V) := by
    by_contra hc
    push Not at hc
    exact hnotthin (Set.Subset.antisymm hsub hc)
  -- pull it back to `βℕ ∖ ℕ`
  set Sbad : Set ↥Hindman.NStar := e ⁻¹' patchSet (patchClosure (minSet V)) with hSbad
  have hSclosed : IsClosed Sbad := by
    refine IsClosed.preimage he.continuous ?_
    rw [patchSet_patchClosure]
    exact isClosed_closure
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : ↥Hindman.NStar, p₀ ∉ Sbad := by
    have hwr : toPatch w ∈ Set.range e := by rw [← hrange]; exact hwV
    obtain ⟨p₀, hp₀e⟩ := hwr
    refine ⟨p₀, fun hc => hwnot ?_⟩
    have hc' : e p₀ ∈ patchSet (patchClosure (minSet V)) := hc
    rw [hp₀e] at hc'
    exact hc'
  obtain ⟨G, hGopen, hGeq⟩ := isOpen_induced_iff.1 hSclosed.isOpen_compl
  have hp₀G : (p₀ : Ultrafilter ℕ) ∈ G := by
    have : p₀ ∈ Subtype.val ⁻¹' G := by rw [hGeq]; exact hp₀
    exact this
  obtain ⟨v, hvb, hp₀v, hvsub⟩ :=
    (ultrafilterBasis_is_basis (α := ℕ)).exists_subset_of_mem_open hp₀G hGopen
  obtain ⟨A, rfl⟩ := hvb
  have hAmem : A ∈ (p₀ : Ultrafilter ℕ) := hp₀v
  have hAinf : A.Infinite := p₀.property A hAmem
  have hDcl : IsClosed {u : Ultrafilter ℕ | Hindman.IsFree u ∧ A ∈ u} := by
    have hrw : {u : Ultrafilter ℕ | Hindman.IsFree u ∧ A ∈ u} =
        Hindman.NStar ∩ {u : Ultrafilter ℕ | A ∈ u} := Set.ext fun _ => Iff.rfl
    rw [hrw]
    exact Hindman.isClosed_nStar.inter (ultrafilter_isClosed_basic A)
  obtain ⟨g, hgemb, hgD⟩ := Hindman.exists_isClosedEmbedding_nStar_of_infinite_closed
    (C := {u : Ultrafilter ℕ | Hindman.IsFree u ∧ A ∈ u}) (fun u hu => hu.1) hDcl
    (Hindman.infinite_basic_nStar hAinf)
  refine ⟨e ∘ g, he.comp hgemb, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨g p, rfl⟩
  · rintro P hP
    obtain ⟨p, hp⟩ : toPatch P ∈ Set.range (e ∘ g) := hP
    have hgp : g p ∉ Sbad := by
      have h1 : ((g p : ↥Hindman.NStar) : Ultrafilter ℕ) ∈ {u : Ultrafilter ℕ | A ∈ u} :=
        (hgD p).2
      have h2 : g p ∈ Subtype.val ⁻¹' G := hvsub h1
      rw [hGeq] at h2
      exact h2
    intro hmin
    refine hgp ?_
    rw [hSbad]
    have : toPatch P ∈ patchSet (patchClosure (minSet V)) :=
      subset_patchClosure (minSet V) hmin
    rw [← hp] at this
    exact this

/-- A closed copy of the ultrafilter remainder contradicts the FGC hypothesis. -/
private theorem false_of_nstar_closedEmbedding (hR : IsFGCRing R)
    {E₀ : ↥Hindman.NStar → PatchSpec R} (hE₀ : Topology.IsClosedEmbedding E₀) : False := by
  classical
  choose! nxt hnxtEmb hnxtSub hnxtAvoid using exists_nstarCarrier_avoiding_minSet hR
  set E : ℕ → (↥Hindman.NStar → PatchSpec R) :=
    fun n => Nat.rec E₀ (fun _ f => nxt f) n with hEdef
  have hEsucc : ∀ n, E (n + 1) = nxt (E n) := fun _ => rfl
  have hEemb : ∀ n, Topology.IsClosedEmbedding (E n) := by
    intro n
    induction n with
    | zero => exact hE₀
    | succ n ih => rw [hEsucc]; exact hnxtEmb _ ih
  set V : ℕ → Set (PrimeSpectrum R) := fun n => nstarCarrier (E n) with hVdef
  have hVpatch : ∀ n, IsPatch (V n) := fun n => isPatch_nstarCarrier (hEemb n)
  have hVsub : ∀ n, V (n + 1) ⊆ V n := by
    intro n P hP
    have h : toPatch P ∈ Set.range (nxt (E n)) := by rw [← hEsucc]; exact hP
    exact hnxtSub (E n) (hEemb n) h
  have hVmono : ∀ n m, m ≤ n → V n ⊆ V m := by
    intro n
    induction n with
    | zero => intro m hm; rw [Nat.le_zero.1 hm]
    | succ n ih =>
        intro m hm
        rcases Nat.of_le_succ hm with h | h
        · exact (hVsub n).trans (ih m h)
        · rw [h]
  have hVavoid : ∀ (n : ℕ), ∀ P ∈ V (n + 1), P ∉ minSet (V n) := by
    intro n P hP
    have h : P ∈ nstarCarrier (nxt (E n)) := by rw [← hEsucc]; exact hP
    exact hnxtAvoid (E n) (hEemb n) P h
  -- **Step 4**: a common point `M` of all the copies
  obtain ⟨xM, hxM⟩ : (⋂ n, patchSet (V n)).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => patchSet (V n)) (fun n => patchSet_subset_patchSet.2 (hVsub n)) (fun n => ?_)
      (hVpatch 0).isCompact (fun n => (hVpatch n).isClosed)
    rw [patchSet_nstarCarrier]
    exact Set.range_nonempty _
  set M : PrimeSpectrum R := xM.ofTopology with hMdef
  have hMV : ∀ n, M ∈ V n := fun n => Set.mem_iInter.1 hxM n
  -- **Step 5**: primes below `M` form a chain
  have hchain : ∀ P Q : PrimeSpectrum R, P ≤ M → Q ≤ M → P ≤ Q ∨ Q ≤ P := by
    intro P Q hP hQ
    exact hR.le_total_of_le M.isPrime ((PrimeSpectrum.asIdeal_le_asIdeal _ _).2 hP)
      ((PrimeSpectrum.asIdeal_le_asIdeal _ _).2 hQ)
  set C : ℕ → Set (PrimeSpectrum R) := fun n => V n ∩ {P : PrimeSpectrum R | P ≤ M} with hCdef
  have hCpatch : ∀ n, IsPatch (C n) := by
    intro n
    rw [isPatch_iff_isClosed, hCdef, patchSet_inter]
    exact ((hVpatch n).isClosed).inter ((isPatch_setOf_le M).isClosed)
  have hCne : ∀ n, (C n).Nonempty := by
    intro n
    refine ⟨M, hMV n, ?_⟩
    change M ≤ M
    exact le_rfl
  have hCchain : ∀ n, IsChain (· ≤ ·) (C n) := by
    intro n P hP Q hQ _
    exact hchain P Q hP.2 hQ.2
  have hex : ∀ n, ∃ P : PrimeSpectrum R, P ∈ C n ∧ ∀ Q ∈ C n, P ≤ Q := by
    intro n
    obtain ⟨P, hP, hle, -⟩ :=
      exists_mem_isChain_sInf (hCpatch n) (Set.Subset.rfl) (hCne n) (hCchain n)
    exact ⟨P, hP, hle⟩
  choose Pm hPmC hPmle using hex
  have hPmMin : ∀ n, Pm n ∈ minSet (V n) := by
    intro n
    refine ⟨(hPmC n).1, fun Q hQ hQle => ?_⟩
    exact le_antisymm hQle (hPmle n Q ⟨hQ, hQle.trans (hPmC n).2⟩)
  have hPmMono : ∀ n, Pm n ≤ Pm (n + 1) :=
    fun n => hPmle n _ ⟨hVsub n (hPmC (n + 1)).1, (hPmC (n + 1)).2⟩
  have hPmNe : ∀ n, Pm n ≠ Pm (n + 1) := by
    intro n h
    exact hVavoid n (Pm (n + 1)) (hPmC (n + 1)).1 (h ▸ hPmMin n)
  have hPmStrict : StrictMono Pm :=
    strictMono_nat_of_lt_succ fun n => lt_of_le_of_ne (hPmMono n) (hPmNe n)
  -- **Step 6**: the countable closed set `{Pₙ} ∪ {⋃ Pₙ}`
  set D : Set (PrimeSpectrum R) := Set.range Pm with hDdef
  have hDV : D ⊆ V 0 := by
    rintro _ ⟨n, rfl⟩
    exact hVmono n 0 (Nat.zero_le n) (hPmC n).1
  have hDchain : IsChain (· ≤ ·) D := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl (le_of_lt (hPmStrict h))
    · exact absurd (congrArg Pm h) hne
    · exact Or.inr (le_of_lt (hPmStrict h))
  obtain ⟨Pinf, hPinfV, hPinfge, hPinfeq⟩ :=
    exists_mem_isChain_sSup (hVpatch 0) hDV ⟨Pm 0, 0, rfl⟩ hDchain
  have hDclosure : patchClosure D ⊆ D ∪ {Pinf} := by
    intro Q hQ
    by_cases hQD : Q ∈ D
    · exact Or.inl hQD
    refine Or.inr ?_
    have hQle : Q ≤ Pinf := by
      refine (isPatch_setOf_le Pinf).patchClosure_subset ?_ hQ
      rintro _ ⟨n, rfl⟩
      exact hPinfge _ ⟨n, rfl⟩
    have hQge : ∀ n, Pm n ≤ Q := by
      intro n
      have hsplit : D = Pm '' Set.Iio n ∪ Pm '' Set.Ici n := by
        rw [← Set.image_union, hDdef, ← Set.image_univ]
        congr 1
        ext m
        refine ⟨fun _ => ?_, fun _ => Set.mem_univ m⟩
        rcases lt_or_ge m n with h | h
        · exact Or.inl h
        · exact Or.inr h
      rw [hsplit, patchClosure_union] at hQ
      rcases hQ with h | h
      · refine absurd ?_ hQD
        have := (isPatch_of_finite ((Set.finite_Iio n).image Pm)).patchClosure_subset
          (Set.Subset.rfl) h
        obtain ⟨m, -, rfl⟩ := this
        exact ⟨m, rfl⟩
      · refine (isPatch_setOf_ge (Pm n)).patchClosure_subset ?_ h
        rintro _ ⟨m, hm, rfl⟩
        change Pm n ≤ Pm m
        rcases eq_or_lt_of_le (Set.mem_Ici.1 hm) with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (hPmStrict hlt)
    refine PrimeSpectrum.ext (le_antisymm ?_ ((PrimeSpectrum.asIdeal_le_asIdeal _ _).2 hQle)).symm
    rw [hPinfeq]
    refine sSup_le ?_
    rintro I ⟨S, ⟨n, rfl⟩, rfl⟩
    exact (PrimeSpectrum.asIdeal_le_asIdeal _ _).2 (hQge n)
  -- **Step 7**: contradiction with `βℕ ∖ ℕ` having no countable infinite closed subsets
  set W : Set (PrimeSpectrum R) := patchClosure D with hWdef
  have hWV : W ⊆ V 0 := (hVpatch 0).patchClosure_subset hDV
  have hWcount : W.Countable :=
    ((Set.countable_range Pm).union (Set.countable_singleton _)).mono hDclosure
  set T : Set ↥Hindman.NStar := E 0 ⁻¹' patchSet W with hTdef
  have hTclosed : IsClosed T := by
    refine IsClosed.preimage (hEemb 0).continuous ?_
    rw [hWdef, patchSet_patchClosure]
    exact isClosed_closure
  set Cfin : Set (Ultrafilter ℕ) := Subtype.val '' T with hCfin
  have hCsub : Cfin ⊆ Hindman.NStar := by
    rintro _ ⟨q, -, rfl⟩
    exact q.property
  have hCclosed : IsClosed Cfin := by
    have : IsCompact T := hTclosed.isCompact
    exact (this.image continuous_subtype_val).isClosed
  have hCcount : Cfin.Countable := by
    refine Set.Countable.image ?_ _
    have hWp : (patchSet W).Countable := by
      rw [← image_toPatch]
      exact hWcount.image _
    exact Set.Countable.preimage hWp (hEemb 0).injective
  have hCinf : Cfin.Infinite := by
    have hq : ∀ n, ∃ q : ↥Hindman.NStar, E 0 q = toPatch (Pm n) := by
      intro n
      have h1 : Pm n ∈ W := subset_patchClosure D ⟨n, rfl⟩
      have h2 : Pm n ∈ V 0 := hWV h1
      have : toPatch (Pm n) ∈ Set.range (E 0) := by
        rw [← patchSet_nstarCarrier (E 0)]
        exact h2
      exact this
    choose q hqval using hq
    have hqT : ∀ n, q n ∈ T := by
      intro n
      have : toPatch (Pm n) ∈ patchSet W := subset_patchClosure D ⟨n, rfl⟩
      rw [hTdef, Set.mem_preimage, hqval n]
      exact this
    have hqinj : Function.Injective q := by
      intro i j h
      have := hqval i
      rw [h, hqval j] at this
      exact hPmStrict.injective (toPatch_injective this.symm)
    have : (Set.range q).Infinite := Set.infinite_range_of_injective hqinj
    have hsub : Subtype.val '' Set.range q ⊆ Cfin :=
      Set.image_mono (Set.range_subset_iff.2 hqT)
    exact Set.Infinite.mono hsub
      (this.image (fun a _ b _ h => Subtype.val_injective h))
  exact Hindman.not_countable_of_infinite_closed hCclosed hCinf hCcount

/-- **Brandal & Wiegand 1978, Lemma 3 = Brandal LNM 723, Theorem 8.5**: an FGC ring has only
finitely many minimal primes.  (Stated and proved as `IsFGCRing.finite_minimalPrimes` below.) -/
theorem IsFGCRing.finite_minimalPrimes_aux (hR : IsFGCRing R)
    (hcon : ¬ (minimalPrimes R).Finite) : False := by
  classical
  -- **Step 0**: `minspec R` is infinite.
  have hminf : (minSpec R).Infinite := by
    intro hfin
    refine hcon ?_
    have hrw : minimalPrimes R = PrimeSpectrum.asIdeal '' minSpec R := by
      ext I
      constructor
      · intro hI
        exact ⟨⟨I, hI.1.1⟩, hI, rfl⟩
      · rintro ⟨P, hP, rfl⟩
        exact hP
    rw [hrw]
    exact hfin.image _
  have hpatchinf : (patchSet (minSpec R)).Infinite := by
    rw [← image_toPatch]
    exact hminf.image fun a _ b _ h => toPatch_injective h
  -- **Step 1** (Brandal 8.4): a countably infinite discrete subset of `minspec R`.
  obtain ⟨wpt, O, hwS, hOopen, hwO, hOdisj⟩ :=
    exists_pairwiseDisjoint_clopen (X := PatchSpec R)
      (fun x y h => exists_isClopen_separating h) hpatchinf
  set p : ℕ → PrimeSpectrum R := fun n => (wpt n).ofTopology with hpdef
  have hpw : ∀ n, toPatch (p n) = wpt n := fun _ => rfl
  have hpmin : ∀ n, p n ∈ minSpec R := hwS
  have hpinj : Function.Injective p := by
    intro m n h
    by_contra hmn
    have hd : Disjoint (O m) (O n) := hOdisj hmn
    have hwe : wpt m = wpt n := by rw [← hpw m, h, hpw n]
    exact (Set.disjoint_left.1 hd) (hwO m) (hwe ▸ hwO n)
  set Y₀ : Set (PrimeSpectrum R) := Set.range p with hY₀def
  set Y : Set (PrimeSpectrum R) := patchClosure Y₀ with hYdef
  have hY₀patch : patchSet Y₀ = Set.range wpt := by
    ext x
    obtain ⟨P, rfl⟩ := toPatch_surjective x
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, toPatch_injective hn⟩
  have hYpatch : IsPatch Y := isPatch_patchClosure _
  have hY₀min : Y₀ ⊆ minSet Y := by
    rintro _ ⟨n, rfl⟩
    refine ⟨subset_patchClosure _ ⟨n, rfl⟩, fun Q _ hQ => ?_⟩
    have hmin : (p n).asIdeal ∈ minimalPrimes R := hpmin n
    refine PrimeSpectrum.ext (le_antisymm ((PrimeSpectrum.asIdeal_le_asIdeal _ _).2 hQ) ?_)
    exact hmin.2 ⟨Q.isPrime, bot_le⟩ ((PrimeSpectrum.asIdeal_le_asIdeal _ _).2 hQ)
  have hthin : IsThinPatch Y := by
    refine Set.Subset.antisymm (hYpatch.patchClosure_subset (minSet_subset Y)) ?_
    conv_lhs => rw [hYdef]
    exact patchClosure_mono hY₀min
  -- **Step 2**: Pierce's Lemma applied to `Yᵖ`
  have hYcompact : CompactSpace ↥(patchSet Y) := isCompact_iff_compactSpace.mp hYpatch.isCompact
  have hwYmem : ∀ n, wpt n ∈ patchSet Y := by
    intro n
    exact subset_patchClosure Y₀ ⟨n, rfl⟩
  set φ₀ : ℕ → ↥(patchSet Y) := fun n => ⟨wpt n, hwYmem n⟩ with hφ₀def
  have hφ₀inj : Function.Injective φ₀ := by
    intro m n h
    exact hpinj (toPatch_injective (congrArg Subtype.val h))
  have hφ₀iso : ∀ n, IsOpen ({φ₀ n} : Set ↥(patchSet Y)) := by
    intro n
    have hrw : ({φ₀ n} : Set ↥(patchSet Y)) = Subtype.val ⁻¹' O n := by
      ext v
      constructor
      · rintro rfl
        exact hwO n
      · intro hv
        have hvY : (v : PatchSpec R) ∈ closure (patchSet Y₀) := by
          rw [← patchSet_patchClosure]
          exact v.property
        have hstep : (v : PatchSpec R) ∈ closure (O n ∩ patchSet Y₀) :=
          (hOopen n).inter_closure ⟨hv, hvY⟩
        have hON : O n ∩ patchSet Y₀ = {wpt n} := by
          rw [hY₀patch]
          ext z
          constructor
          · rintro ⟨hz1, m, rfl⟩
            by_contra hne
            have hmn : n ≠ m := by rintro rfl; exact hne rfl
            have hd : Disjoint (O n) (O m) := hOdisj hmn
            exact (Set.disjoint_left.1 hd) hz1 (hwO m)
          · rintro rfl
            exact ⟨hwO n, n, rfl⟩
        rw [hON, _root_.closure_singleton] at hstep
        exact Subtype.ext hstep
    rw [hrw]
    exact (hOopen n).preimage continuous_subtype_val
  rcases Pierce.exists_isMultiPoint_or_isClosedEmbedding_nStar φ₀ hφ₀inj hφ₀iso with
    ⟨x, hx⟩ | ⟨e₀, he₀⟩
  · exact not_isFGCRing_quotient_of_isMultiPoint_three hthin x hx (hR.quotient _)
  -- **Step 3**: the descending recursion of copies of `βℕ ∖ ℕ`
  have hvalemb : Topology.IsClosedEmbedding ((↑) : ↥(patchSet Y) → PatchSpec R) :=
    Continuous.isClosedEmbedding continuous_subtype_val Subtype.val_injective
  set E₀ : ↥Hindman.NStar → PatchSpec R := fun q => (e₀ q : PatchSpec R) with hE₀def
  have hE₀ : Topology.IsClosedEmbedding E₀ := hvalemb.comp he₀
  exact false_of_nstar_closedEmbedding hR hE₀


end BrandalEightFive

section Decomposition

variable {R : Type u} [CommRing R]

/-- **Brandal & Wiegand, *Reduced rings whose finitely generated modules decompose*,
Comm. Algebra 6 (1978) 195–201, Lemma 3** (p. 197): *every* FGC ring — reduced or not — has only
finitely many minimal primes.

This is the first of the two published kernels the FGC classification rests on, and the one that
was open when Vámos wrote (his "finitary" hypothesis).  Brandal–Wiegand's proof is a patch-topology
argument: their Lemma 1 (= Shores–Wiegand Thm 6.4) says no *thin* patch of `spec R` has a 3-point;
Pierce's Lemma 21.5 then produces a copy of `βℕ ∖ ℕ` inside an infinite thin patch, and Hindman's
theorem (`βℕ ∖ ℕ` has c-points) contradicts it.

The whole argument is now formalized: `DartLean/Slop/Framework/HindmanCPoint.lean` (Hindman 1969,
Tarski 1928, Gillman–Jerison 9.11), `DartLean/Slop/CommutativeAlgebra/PatchModule.lean`
    (Shores–Wiegand Thm 5.1/5.3 = Brandal
8.1), `DartLean/Slop/CommutativeAlgebra/PatchTopology.lean` (Brandal §6 and 8.2),
    `DartLean/Slop/Valuation/PierceLemma.lean` (Pierce's Lemma =
Brandal 8.3, plus Brandal 8.4) and `IsFGCRing.finite_minimalPrimes_aux` above (Brandal 8.5). -/
theorem IsFGCRing.finite_minimalPrimes (hR : IsFGCRing R) : (minimalPrimes R).Finite := by
  by_contra hcon
  exact hR.finite_minimalPrimes_aux hcon

/-- **The idempotent splitting of an FGC ring.**

An FGC ring has finitely many minimal primes (`IsFGCRing.finite_minimalPrimes`) and they are
pairwise comaximal (`IsFGCRing.sup_eq_top_of_mem_minimalPrimes`), so the Chinese remainder theorem
splits `R ⧸ nil R` as a finite product of domains; the resulting complete orthogonal idempotents
lift along the nil ideal `nil R`, and `R` itself is the corresponding finite product.  Each factor
`R ⧸ (1 - eᵢ)` carries a prime `pᵢ` contained in every prime, i.e. it has a *unique* minimal
prime — which is the hypothesis under which the three-type classification applies. -/
theorem IsFGCRing.exists_idempotent_decomposition (hR : IsFGCRing R) :
    ∃ (ι : Type u) (_ : Fintype ι) (e : ι → R),
      Function.Bijective (RingHom.pi fun i ↦ Ideal.Quotient.mk (Ideal.span {1 - e i})) ∧
      ∀ i, ∃ P : Ideal (R ⧸ Ideal.span {1 - e i}), P.IsPrime ∧
        ∀ Q : Ideal (R ⧸ Ideal.span {1 - e i}), Q.IsPrime → P ≤ Q := by
  classical
  have hfin := hR.finite_minimalPrimes
  have hft : Fintype ↥(minimalPrimes R) := hfin.fintype
  set p : ↥(minimalPrimes R) → Ideal R := fun i ↦ (i : Ideal R) with hpdef
  have hprime : ∀ i, (p i).IsPrime := fun i ↦ i.property.1.1
  have hcop : Pairwise (Function.onFun IsCoprime p) := by
    intro i j hij
    have hst : p i ⊔ p j = ⊤ :=
      hR.sup_eq_top_of_mem_minimalPrimes i.property j.property fun h ↦ hij (Subtype.ext h)
    exact Ideal.isCoprime_iff_sup_eq.mpr hst
  have hinf : (⨅ i, p i) = nilradical R := by
    rw [← sInf_eq_iInf']
    exact Ideal.sInf_minimalPrimes
  have hnilN : ∀ x ∈ (⨅ i, p i), IsNilpotent x := by
    intro x hx
    rw [hinf] at hx
    exact hx
  set φ : (R ⧸ ⨅ i, p i) ≃+* ∀ i, R ⧸ p i := Ideal.quotientInfRingEquivPiQuotient p hcop with hφdef
  have hφmk : ∀ (x : R) (i), φ (Ideal.Quotient.mk _ x) i = Ideal.Quotient.mk (p i) x :=
    fun _ _ ↦ rfl
  have hCOI : CompleteOrthogonalIdempotents
      (fun i ↦ φ.symm (Pi.single (M := fun k ↦ R ⧸ p k) i 1)) :=
    (CompleteOrthogonalIdempotents.single (fun i ↦ R ⧸ p i)).map
      (f := (φ.symm : (∀ i, R ⧸ p i) →+* R ⧸ ⨅ i, p i))
  obtain ⟨e, he, hemk⟩ := CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker
      (Ideal.Quotient.mk (⨅ i, p i)) (by simpa [Ideal.mk_ker] using hnilN) hCOI
      (fun i ↦ RingHom.mem_range.mpr (Ideal.Quotient.mk_surjective _))
  have hval : ∀ i j, Ideal.Quotient.mk (p i) (e j) = Pi.single (M := fun k ↦ R ⧸ p k) j 1 i := by
    intro i j
    have h1 : Ideal.Quotient.mk (⨅ i, p i) (e j)
        = φ.symm (Pi.single (M := fun k ↦ R ⧸ p k) j 1) := congrFun hemk j
    have h2 := hφmk (e j) i
    rw [h1, RingEquiv.apply_symm_apply] at h2
    exact h2.symm
  have hmem1 : ∀ i, 1 - e i ∈ p i := by
    intro i
    refine (Ideal.Quotient.eq_zero_iff_mem).mp ?_
    rw [map_sub, map_one, hval i i]
    simp
  have hmem0 : ∀ i j, i ≠ j → e j ∈ p i := by
    intro i j hij
    refine (Ideal.Quotient.eq_zero_iff_mem).mp ?_
    rw [hval i j]
    simp [hij]
  have hG3 : ∀ (i) (Q : Ideal R), Q.IsPrime → 1 - e i ∈ Q → p i ≤ Q := by
    intro i Q hQ hmem
    obtain ⟨q, hq, hqQ⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := Q) bot_le
    by_cases hqi : (⟨q, hq⟩ : ↥(minimalPrimes R)) = i
    · rw [← hqi]
      exact hqQ
    · exact absurd (Q.eq_top_iff_one.mpr (by
        have h1 : e i ∈ Q := hqQ (hmem0 ⟨q, hq⟩ i hqi)
        simpa using Q.add_mem hmem h1)) hQ.ne_top
  refine ⟨↥(minimalPrimes R), hft, e, he.bijective_pi, fun i ↦ ?_⟩
  have hker : Ideal.span {1 - e i} ≤ p i := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hmem1 i
  have : (p i).IsPrime := hprime i
  refine ⟨(p i).map (Ideal.Quotient.mk (Ideal.span {1 - e i})), ?_, ?_⟩
  · refine Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective ?_
    rwa [Ideal.mk_ker]
  · intro Q hQ
    rw [Ideal.map_le_iff_le_comap]
    refine hG3 i _ (Ideal.comap_isPrime _ _) ?_
    have hsub : Ideal.span ({1 - e i} : Set R)
        ≤ Q.comap (Ideal.Quotient.mk (Ideal.span {1 - e i})) := by
      intro x hx
      have hx0 : Ideal.Quotient.mk (Ideal.span ({1 - e i} : Set R)) x = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hx
      simp [Ideal.mem_comap, hx0]
    exact hsub (Ideal.subset_span rfl)

end Decomposition

section PiInduction

/-- A property of commutative rings that holds for trivial rings and is stable under binary
products and ring isomorphism holds for arbitrary finite products.  (Bookkeeping for
`IsFGCRing.factor_induction`, which only ever needs *binary* products.) -/
theorem motive_pi {motive : ∀ (A : Type u) [CommRing A], Prop}
    (htriv : ∀ (A : Type u) [CommRing A], Subsingleton A → motive A)
    (hprod : ∀ (A B : Type u) [CommRing A] [CommRing B], motive A → motive B → motive (A × B))
    (hequiv : ∀ (A B : Type u) [CommRing A] [CommRing B], (A ≃+* B) → motive A → motive B)
    (ι : Type u) [Finite ι] :
    ∀ (A : ι → Type u) [∀ i, CommRing (A i)], (∀ i, motive (A i)) → motive (∀ i, A i) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv eq ih =>
      intro A _ hA
      exact hequiv _ _ (RingEquiv.piCongrLeft A eq) (ih (fun i ↦ A (eq i)) (fun i ↦ hA (eq i)))
  | h_empty =>
      intro A _ _
      have : Unique (∀ i : PEmpty.{u + 1}, A i) := Pi.uniqueOfIsEmpty _
      exact htriv _ inferInstance
  | h_option ih =>
      intro A _ hA
      exact hequiv _ _ (RingEquiv.piOptionEquivProd (R := A)).symm
        (hprod _ _ (hA none) (ih (fun i ↦ A (some i)) (fun i ↦ hA (some i))))

end PiInduction

end DartLean
