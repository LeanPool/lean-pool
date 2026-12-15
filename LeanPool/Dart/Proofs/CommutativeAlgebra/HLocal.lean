/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Ideal.Prod
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import LeanPool.Dart.Proofs.Completion.LinearCompact
public import LeanPool.Dart.Proofs.RingProperties.P165.Def
public import LeanPool.Dart.Proofs.RingProperties.P166.Def
public import Mathlib.Tactic.Linter.HaveILetI

/-!
# Matlis' torsion decomposition over an `h`-local domain

Let `R` be an `h`-local domain (`IsHLocal`, `P166`) and `J ≠ 0` an ideal.  Matlis'
decomposition theorem (E. Matlis, *Cotorsion modules*, Mem. AMS 49 (1964); see also
W. Brandal, *Commutative rings whose finitely generated modules decompose*, LNM 723 (1979),
Theorem 2.6) says every torsion `R`-module is the direct sum of its localizations.  For the
*cyclic* torsion module `R ⧸ J` this takes the concrete ring-theoretic form

  `R ⧸ J ≅ ∏_{m ∈ mspec J} R_m ⧸ J R_m`,

a **finite** product because `h`-locality makes `mspec J = {m maximal | J ≤ m}` finite.

This file proves that decomposition, in the elementary form used by Brandal
(Chinese remainder theorem applied to the contractions `J(m) := J R_m ∩ R`), and deduces the
linear compactness statement needed by `T533`.

The key input is the second `h`-locality clause ("every nonzero prime lies under a unique
maximal ideal"), used through `Ideal.exists_mul_mem_of_mem_minimalPrimes`: it forces every
maximal ideal containing `J(m)` to be `m` itself, which is simultaneously what makes the
`J(m)` pairwise comaximal and what makes `R ⧸ J(m) → R_m ⧸ J R_m` surjective.
-/

@[expose] public section

universe u

namespace DartLean



section Saturation

variable {R : Type u} [CommRing R]

/-- The `S`-saturation of an ideal `J` with respect to a submonoid `S`: `{x | ∃ s ∈ S, s x ∈ J}`.
For `S = m.primeCompl` this is the contraction `J R_m ∩ R` of the localized ideal. -/
def satIdeal (J : Ideal R) (S : Submonoid R) : Ideal R where
  carrier := {x | ∃ s ∈ S, s * x ∈ J}
  zero_mem' := ⟨1, S.one_mem, by simp⟩
  add_mem' := by
    rintro a b ⟨s, hs, hsa⟩ ⟨t, ht, htb⟩
    refine ⟨s * t, S.mul_mem hs ht, ?_⟩
    have h : s * t * (a + b) = t * (s * a) + s * (t * b) := by ring
    rw [h]
    exact J.add_mem (J.mul_mem_left _ hsa) (J.mul_mem_left _ htb)
  smul_mem' := by
    rintro c x ⟨s, hs, hsx⟩
    refine ⟨s, hs, ?_⟩
    have h : s * (c • x) = c * (s * x) := by rw [smul_eq_mul]; ring
    rw [h]
    exact J.mul_mem_left _ hsx

theorem mem_satIdeal {J : Ideal R} {S : Submonoid R} {x : R} :
    x ∈ satIdeal J S ↔ ∃ s ∈ S, s * x ∈ J := Iff.rfl

theorem le_satIdeal (J : Ideal R) (S : Submonoid R) : J ≤ satIdeal J S :=
  fun _ hx ↦ ⟨1, S.one_mem, by simpa using hx⟩

/-- `satIdeal J S` is saturated: multiplying by an element of `S` does not change membership. -/
theorem satIdeal_of_mul {J : Ideal R} {S : Submonoid R} {s x : R} (hs : s ∈ S)
    (h : s * x ∈ satIdeal J S) : x ∈ satIdeal J S := by
  obtain ⟨t, ht, htx⟩ := h
  exact ⟨t * s, S.mul_mem ht hs, by rwa [mul_assoc]⟩

/-- The contraction `J(m) = J R_m ∩ R` of `J` along `R → R_m`, written without mentioning the
localization. -/
def satAt (J m : Ideal R) (hm : m.IsPrime) : Ideal R :=
  satIdeal J (@Ideal.primeCompl R _ m hm)

theorem mem_satAt {J m : Ideal R} {hm : m.IsPrime} {x : R} :
    x ∈ satAt J m hm ↔ ∃ s ∉ m, s * x ∈ J := Iff.rfl

theorem le_satAt (J m : Ideal R) (hm : m.IsPrime) : J ≤ satAt J m hm :=
  le_satIdeal _ _

theorem satAt_of_mul {J m : Ideal R} {hm : m.IsPrime} {s x : R} (hs : s ∉ m)
    (h : s * x ∈ satAt J m hm) : x ∈ satAt J m hm :=
  satIdeal_of_mul (S := @Ideal.primeCompl R _ m hm) hs h

theorem satAt_le_self {J m : Ideal R} (hm : m.IsPrime) (hJ : J ≤ m) : satAt J m hm ≤ m := by
  rintro x ⟨s, hs, hsx⟩
  exact (hm.mem_or_mem (hJ hsx)).resolve_left hs

/-- Local-global principle for the saturations: an element lying in `J(m)` for every maximal
`m ⊇ J` already lies in `J`.  (For a maximal `m` not containing `J` the condition is vacuous,
which is why only `m ⊇ J` is assumed.) -/
theorem mem_of_forall_mem_satAt {J : Ideal R} {x : R}
    (h : ∀ (m : Ideal R) (hm : m.IsMaximal), J ≤ m → x ∈ satAt J m hm.isPrime) : x ∈ J := by
  have hC : J.colon {x} = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hCM⟩ := Ideal.exists_le_maximal _ hne
    by_cases hJM : J ≤ M
    · obtain ⟨s, hs, hsx⟩ := h M hM hJM
      exact hs (hCM (Submodule.mem_colon_singleton.mpr (by simpa [smul_eq_mul] using hsx)))
    · obtain ⟨a, haJ, haM⟩ := Set.not_subset.mp hJM
      exact haM (hCM (Submodule.mem_colon_singleton.mpr
        (by simpa [smul_eq_mul] using J.mul_mem_right x haJ)))
  have h1 : (1 : R) ∈ J.colon {x} := hC ▸ Submodule.mem_top
  simpa using Submodule.mem_colon_singleton.mp h1

end Saturation

section HLocal

variable {R : Type u} [CommRing R]

/-- **The pivotal lemma.** Over an `h`-local ring, for a nonzero `J` contained in a maximal
ideal `m`, the *only* maximal ideal containing the contraction `J(m)` is `m` itself.

Proof: a minimal prime `Q` over `J(m)` inside a maximal `M ⊇ J(m)` is contained in `m`, because
every element of `Q` is a zero divisor modulo `J(m)`
(`Ideal.exists_mul_mem_of_mem_minimalPrimes`) whereas `J(m)` is saturated at `m`.  As
`Q ⊇ J ≠ 0`, `h`-locality gives `Q` a *unique* maximal ideal above it, so `M = m`. -/
theorem eq_of_satAt_le_maximal (hhl : IsHLocal R) {J : Ideal R} (hJ : J ≠ ⊥)
    {m M : Ideal R} (hm : m.IsMaximal) (hM : M.IsMaximal)
    (hle : satAt J m hm.isPrime ≤ M) : M = m := by
  have : M.IsPrime := hM.isPrime
  obtain ⟨Q, hQ, hQM⟩ := Ideal.exists_minimalPrimes_le (I := satAt J m hm.isPrime) (J := M) hle
  have hQm : Q ≤ m := by
    intro q hq
    by_contra hqm
    obtain ⟨y, hy, hqy⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hQ hq
    exact hy (satAt_of_mul hqm hqy)
  have hQ0 : Q ≠ ⊥ := by
    intro h0
    exact hJ (le_bot_iff.mp (h0 ▸ (le_satAt J m hm.isPrime).trans hQ.le))
  obtain ⟨n, -, huniq⟩ := hhl.2 Q hQ.isPrime hQ0
  rw [huniq M ⟨hM, hQM⟩, huniq m ⟨hm, hQm⟩]

/-- Distinct maximal ideals give comaximal contractions. -/
theorem isCoprime_satAt (hhl : IsHLocal R) {J : Ideal R} (hJ : J ≠ ⊥)
    {m m' : Ideal R} (hm : m.IsMaximal) (hm' : m'.IsMaximal)
    (hne : m ≠ m') : IsCoprime (satAt J m hm.isPrime) (satAt J m' hm'.isPrime) := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hsup
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hsup
  exact hne (((eq_of_satAt_le_maximal hhl hJ hm hM (le_sup_left.trans hle)).symm).trans
    (eq_of_satAt_le_maximal hhl hJ hm' hM (le_sup_right.trans hle)))

/-- The quotient by a contraction is *local*: `s ∉ m` is invertible modulo `J(m)`. -/
theorem satAt_sup_span_eq_top (hhl : IsHLocal R) {J : Ideal R} (hJ : J ≠ ⊥)
    {m : Ideal R} (hm : m.IsMaximal) {s : R} (hs : s ∉ m) :
    satAt J m hm.isPrime ⊔ Ideal.span {s} = ⊤ := by
  by_contra hne
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  have hMm := eq_of_satAt_le_maximal hhl hJ hm hM (le_sup_left.trans hle)
  exact hs (hMm ▸ hle (Ideal.mem_sup_right (Ideal.subset_span rfl)))

end HLocal

section Transfer

/-- Linear compactness of a ring transfers along a ring isomorphism (this is
`P170.well_defined`). -/
theorem IsLinearlyCompact.of_ringEquiv {A B : Type u} [Ring A] [Ring B] (e : A ≃+* B)
    (h : IsLinearlyCompact A A) : IsLinearlyCompact B B :=
  (p170_left_iff_isLinearlyCompact B).mp
    (P170.well_defined e ((p170_left_iff_isLinearlyCompact A).mpr h))

/-- A ring with at most one element is linearly compact. -/
theorem isLinearlyCompact_of_subsingleton {A : Type u} [Ring A] [Subsingleton A] :
    IsLinearlyCompact A A :=
  fun _ N c _ ↦ ⟨0, fun i ↦ by simp [Subsingleton.elim (0 - c i) 0]⟩

/-- A product of two linearly compact **rings** is linearly compact: every ideal of `A × B` is a
product of ideals (`Ideal.ideal_prod_eq`), so a system of congruences splits into its two
components.

Distinct from `IsLinearlyCompact.prod` (`DartLean/Slop/Completion/LinearCompact.lean`), which is
    Zelinsky's
finite-direct-sum theorem for two **modules over one fixed ring**; here the two base rings differ
and the product is taken as a module over itself, so neither statement subsumes the other. -/
theorem IsLinearlyCompact.prodRing {A B : Type u} [CommRing A] [CommRing B]
    (hA : IsLinearlyCompact A A) (hB : IsLinearlyCompact B B) :
    IsLinearlyCompact (A × B) (A × B) := by
  intro ι N c hfin
  set P : ι → Ideal A := fun i ↦ Ideal.map (RingHom.fst A B) (N i) with hP
  set Q : ι → Ideal B := fun i ↦ Ideal.map (RingHom.snd A B) (N i) with hQ
  have hsplit : ∀ (x : A × B) (i : ι),
      x - c i ∈ N i ↔ (x.1 - (c i).1 ∈ P i ∧ x.2 - (c i).2 ∈ Q i) := by
    intro x i
    constructor
    · intro hx
      exact ⟨Ideal.mem_map_of_mem _ hx, Ideal.mem_map_of_mem _ hx⟩
    · intro hx
      rw [Ideal.ideal_prod_eq (N i)]
      exact (Ideal.mem_prod _ _).mpr ⟨hx.1, hx.2⟩
  obtain ⟨a, ha⟩ := hA ι P (fun i ↦ (c i).1) (fun s ↦ by
    obtain ⟨x, hx⟩ := hfin s
    exact ⟨x.1, fun i hi ↦ ((hsplit x i).mp (hx i hi)).1⟩)
  obtain ⟨b, hb⟩ := hB ι Q (fun i ↦ (c i).2) (fun s ↦ by
    obtain ⟨x, hx⟩ := hfin s
    exact ⟨x.2, fun i hi ↦ ((hsplit x i).mp (hx i hi)).2⟩)
  exact ⟨(a, b), fun i ↦ (hsplit (a, b) i).mpr ⟨ha i, hb i⟩⟩

end Transfer

section Localization

variable {R : Type u} [CommRing R]

/-- `R ⧸ J(m) ≅ R_m ⧸ J R_m`.

Injectivity is the identification of `J(m)` with the contraction of `J R_m`
(`IsLocalization.algebraMap_mem_map_algebraMap_iff`); surjectivity uses
`satAt_sup_span_eq_top`, i.e. that every `s ∉ m` is already invertible modulo `J(m)`. -/
noncomputable def quotSatAtEquiv (hhl : IsHLocal R) {J : Ideal R} (hJ : J ≠ ⊥)
    {m : Ideal R} (hm : m.IsMaximal) :
    letI : m.IsPrime := hm.isPrime
    (R ⧸ satAt J m hm.isPrime) ≃+*
      (Localization.AtPrime m ⧸ J.map (algebraMap R (Localization.AtPrime m))) := by
  letI : m.IsPrime := hm.isPrime
  set S := Localization.AtPrime m
  set K : Ideal S := J.map (algebraMap R S) with hK
  set f : R →+* S ⧸ K := (Ideal.Quotient.mk K).comp (algebraMap R S) with hf
  have hker : RingHom.ker f = satAt J m hm.isPrime := by
    ext x
    simp only [hf, RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem, hK,
      IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl S]
    exact ⟨fun ⟨s, hs, hsx⟩ ↦ ⟨s, hs, hsx⟩, fun ⟨s, hs, hsx⟩ ↦ ⟨s, hs, hsx⟩⟩
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl z
    have hs : (s : R) ∉ m := s.property
    obtain ⟨u, hu, w, hw, huw⟩ :=
      Submodule.mem_sup.mp (satAt_sup_span_eq_top hhl hJ hm hs ▸ Submodule.mem_top (x := (1 : R)))
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hw
    obtain ⟨t, ht, htu⟩ := hu
    refine ⟨r * a, ?_⟩
    rw [hf]
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [Ideal.Quotient.eq, hK]
    rw [IsLocalization.mem_map_algebraMap_iff m.primeCompl S]
    refine ⟨⟨⟨-(a * (t * u)), J.neg_mem (J.mul_mem_left _ htu)⟩, ⟨s * t, ?_⟩⟩, ?_⟩
    · exact Submonoid.mul_mem _ s.property ht
    · have hspec : IsLocalization.mk' S a s * algebraMap R S (s : R) = algebraMap R S a :=
        IsLocalization.mk'_spec S a s
      change (algebraMap R S (r * a) - IsLocalization.mk' S a s) * algebraMap R S ((s : R) * t)
          = algebraMap R S (-(a * (t * u)))
      have expand : (algebraMap R S (r * a) - IsLocalization.mk' S a s)
            * algebraMap R S ((s : R) * t)
          = algebraMap R S (r * a * (s : R) * t)
            - IsLocalization.mk' S a s * algebraMap R S (s : R) * algebraMap R S t := by
        simp only [map_mul]
        ring
      have hru : r * (s : R) = 1 - u := by rw [← huw]; ring
      rw [expand, hspec, ← map_mul, ← map_sub]
      congr 1
      rw [show r * a * (s : R) * t = a * t * (r * (s : R)) by ring, hru]
      ring
  exact (Ideal.quotEquivOfEq hker.symm).trans (f.quotientKerEquivOfSurjective hsurj)

end Localization

section Main

variable {R : Type u} [CommRing R]

/-- **Brandal, LNM 723, Theorem 2.9** (also Brandal, Trans. AMS 183 (1973), Theorem 2.9), the
direction actually needed: an `h`-local domain that is *locally almost maximal* (every `R_m` has
all its proper nonzero quotients linearly compact) is an **almost maximal ring** — every
`R ⧸ J` with `J ≠ 0` is linearly compact.

Note that no uniseriality of the `R_m` is used; `isLinearlyCompact_quotient_of_isHLocal'` is the
specialization to almost maximal *valuation* localizations. -/
theorem isLinearlyCompact_quotient_of_isHLocal [IsDomain R] (hhl : IsHLocal R)
    (hloc : ∀ (m : Ideal R) (hm : m.IsMaximal),
      letI : m.IsPrime := hm.isPrime
      ∀ K : Ideal (Localization.AtPrime m), K ≠ ⊥ →
        IsLinearlyCompact (Localization.AtPrime m ⧸ K) (Localization.AtPrime m ⧸ K))
    {J : Ideal R} (hJ : J ≠ ⊥) : IsLinearlyCompact (R ⧸ J) (R ⧸ J) := by
  classical
  -- Linear compactness of each `R ⧸ J(m)`, transported from `R_m ⧸ J R_m`.
  have hstep : ∀ (m : Ideal R) (hm : m.IsMaximal),
      IsLinearlyCompact (R ⧸ satAt J m hm.isPrime) (R ⧸ satAt J m hm.isPrime) := by
    intro m hm
    let _ : m.IsPrime := hm.isPrime
    set S := Localization.AtPrime m
    set K : Ideal S := J.map (algebraMap R S) with hK
    have hK0 : K ≠ ⊥ := by
      obtain ⟨a, haJ, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
      intro h0
      have : algebraMap R S a ∈ K := Ideal.mem_map_of_mem _ haJ
      rw [h0, Ideal.mem_bot] at this
      exact ha0 (IsLocalization.injective S m.primeCompl_le_nonZeroDivisors
        (by simpa using this))
    exact IsLinearlyCompact.of_ringEquiv (quotSatAtEquiv hhl hJ hm).symm (hloc m hm K hK0)
  -- Induction over a finite family of maximal ideals containing `J`.
  have hind : ∀ (F : Finset {m : Ideal R // m.IsMaximal}), (∀ m ∈ F, J ≤ m.val) →
      IsLinearlyCompact (R ⧸ ⨅ m ∈ F, satAt J m.val m.property.isPrime)
        (R ⧸ ⨅ m ∈ F, satAt J m.val m.property.isPrime) := by
    intro F
    induction F using Finset.induction with
    | empty =>
      intro _
      have : Subsingleton (R ⧸ (⨅ m ∈ (∅ : Finset {m : Ideal R // m.IsMaximal}),
          satAt J m.val m.property.isPrime)) := by
        rw [Ideal.Quotient.subsingleton_iff]
        simp
      exact isLinearlyCompact_of_subsingleton
    | insert a F ha ih =>
      intro hmem
      have hIH := ih (fun m hm ↦ hmem m (Finset.mem_insert_of_mem hm))
      have hcop : IsCoprime (satAt J a.val a.property.isPrime) (⨅ m ∈ F, satAt J m.val
        m.property.isPrime) := by
        refine Ideal.isCoprime_biInf (fun j hj ↦ ?_)
        refine isCoprime_satAt hhl hJ a.property j.property ?_
        intro h
        exact ha (Subtype.ext h ▸ hj)
      have heq : (⨅ m ∈ insert a F, satAt J m.val m.property.isPrime)
          = satAt J a.val a.property.isPrime ⊓ ⨅ m ∈ F, satAt J m.val m.property.isPrime := by
        rw [Finset.iInf_insert]
      refine IsLinearlyCompact.of_ringEquiv ?_ (IsLinearlyCompact.prodRing (hstep a.val
        a.property) hIH)
      exact ((Ideal.quotientInfEquivQuotientProd _ _ hcop).symm).trans
        (Ideal.quotEquivOfEq heq.symm)
  -- Assemble: `J` is the intersection of its contractions at the finitely many maximal ideals
  -- containing it.
  have hfin : {m : Ideal R | m.IsMaximal ∧ J ≤ m}.Finite := hhl.finite_maximal J hJ
  have hfin' : {m : {m : Ideal R // m.IsMaximal} | J ≤ m.val}.Finite := by
    apply Set.Finite.subset (hfin.preimage (Set.injOn_of_injective Subtype.val_injective))
    intro m hm
    exact ⟨m.property, hm⟩
  set F := hfin'.toFinset with hF
  have hmem : ∀ m ∈ F, J ≤ m.val := by
    intro m hm
    simpa [hF] using hm
  have hJeq : J = ⨅ m ∈ F, satAt J m.val m.property.isPrime := by
    refine le_antisymm (le_iInf fun m ↦ le_iInf fun _ ↦ le_satAt _ _ _) ?_
    intro x hx
    refine mem_of_forall_mem_satAt (fun m hm hJm ↦ ?_)
    have hmF : (⟨m, hm⟩ : {m : Ideal R // m.IsMaximal}) ∈ F := by simpa [hF] using hJm
    simp only [Ideal.mem_iInf] at hx
    exact hx ⟨m, hm⟩ hmF
  exact IsLinearlyCompact.of_ringEquiv (Ideal.quotEquivOfEq hJeq.symm) (hind F hmem)

/-- `isLinearlyCompact_quotient_of_isHLocal` when each `Localization.AtPrime m` is an almost
maximal *valuation* ring; only the almost-maximality half is used, through the linear-compactness
consequence of `CongruenceSolvable`. -/
theorem isLinearlyCompact_quotient_of_isHLocal' [IsDomain R] (hhl : IsHLocal R)
    (hloc : ∀ (m : Ideal R) (hm : m.IsMaximal),
      letI : m.IsPrime := hm.isPrime
      IsAlmostMaximalValuation (Localization.AtPrime m))
    {J : Ideal R} (hJ : J ≠ ⊥) : IsLinearlyCompact (R ⧸ J) (R ⧸ J) := by
  classical
  refine isLinearlyCompact_quotient_of_isHLocal hhl (fun m hm K hK ι N c hfin ↦ ?_) hJ
  exact (hloc m hm).2 K hK ι N c (fun i j ↦ by
    obtain ⟨x, hx⟩ := hfin {i, j}
    exact ⟨x, hx i (by simp), hx j (by simp)⟩)

end Main

/-! ### The "element in infinitely many maximal ideals" refuter for `h`-locality

DART's stated reasons for `PROP_000166` failing are usually of the shape *"the element `a` lies in
infinitely many maximal ideals"* (e.g. `RING_000006`: "`x` is contained in infinitely many primes
of the form `(p, x)`"; `RING_000036`: "the prime ideal `(x)` is contained in `(p, x)`, which is
maximal for every prime `p`").  That is precisely the *first* `IsHLocal` clause — "every nonzero
ideal lies in only finitely many maximal ideals" — applied to the principal ideal `(a)`.

This complements `not_isHLocal_of_surjective` (`DartLean/Slop/RingProperties/P166/Meta.lean`),
which refutes the *second* clause (uniqueness) and is usually cheaper when a surjection onto a
domain with two maximal ideals is available.  Use this one when the natural datum is a family of
maximal ideals rather than a quotient. -/

/-- **`h`-locality refuter, finiteness clause.**  A nonzero element lying in infinitely many
maximal ideals refutes `IsHLocal`. -/
theorem not_isHLocal_of_infinite_setOf_maximal {R : Type u} [CommRing R] {a : R} (ha : a ≠ 0)
    (hinf : {m : Ideal R | m.IsMaximal ∧ a ∈ m}.Infinite) : ¬ IsHLocal R := by
  intro hhl
  have hbot : Ideal.span {a} ≠ ⊥ := by
    intro h
    exact ha (Ideal.mem_bot.mp (h ▸ Ideal.mem_span_singleton_self a))
  have hfin := hhl.finite_maximal (Ideal.span {a}) hbot
  refine hinf ?_
  convert hfin using 2 with m
  simp [Ideal.span_le, Set.singleton_subset_iff]

/-- The same refuter fed by an injective family of maximal ideals through `a`, which is how
concrete rings supply it (`m p = (p, x)` indexed by the primes `p`). -/
theorem not_isHLocal_of_injective_maximal {R : Type u} {ι : Type*} [CommRing R] [Infinite ι]
    {a : R} (ha : a ≠ 0) (m : ι → Ideal R) (hmax : ∀ i, (m i).IsMaximal)
    (hmem : ∀ i, a ∈ m i) (hinj : Function.Injective m) : ¬ IsHLocal R :=
  not_isHLocal_of_infinite_setOf_maximal ha
    (Set.infinite_of_injective_forall_mem (f := m) hinj (fun i => ⟨hmax i, hmem i⟩))

end DartLean
