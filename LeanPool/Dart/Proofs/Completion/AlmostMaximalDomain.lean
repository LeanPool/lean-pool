/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.CommutativeAlgebra.HLocal
public import LeanPool.Dart.Proofs.Completion.LinearCompactSemiperfect
public import LeanPool.Dart.Proofs.RingProperties.P169.Def

/-!
# Almost maximal domains: the forward half of Brandal 2.9

DART's `PROP_000169` ("almost maximal domain") is, per its own source, *"almost maximal ring +
domain"*: `R` is a domain and `R ⧸ I` is linearly compact for every `I ≠ 0` (`P174`).  That is
the definition `P169` now carries.

W. Brandal, *Almost maximal integral domains and finitely generated modules*, Trans. AMS **183**
(1973), Theorem 2.9 (verbatim again as LNM 723, Thm 2.9, p. 20) reads, in his words: *"Let `R` be
an integral domain.  Then `R` is an almost maximal ring if and only if `R` is an `h`-local
locally almost maximal **ring**"*, where (2.8) *locally almost maximal* means each `R_M` is an
almost maximal **ring** — not an almost maximal *valuation* ring, and not an almost maximal
*domain*.  (Nothing is lost by the "ring" wording here: `0` lies in every prime `m`, so
`Ideal.primeCompl m` never contains `0` and `R_m ⊆ Frac R` is again a domain.)

DaRT's definition text for `PROP_000169` is the right-hand side of 2.9 (domain, `h`-local, every
`R_m` an almost maximal ring) and names the left-hand side as equivalent; `P169` carries the
left-hand side. `brandal_2_9` and `P169_iff` at the end of this file prove the two agree.

`DartLean/Slop/CommutativeAlgebra/HLocal.lean` proves the "←" half
(`isLinearlyCompact_quotient_of_isHLocal`).  This file proves the "⟹" half, which is what the
new `P169` needs in order to keep feeding the downstream rules `T502`/`T503`:

* `isLocalRing_of_isLinearlyCompact` — a linearly compact commutative **domain** is local.  This
  is the semiperfect half of `DartLean/Slop/Completion/LinearCompactSemiperfect.lean` specialized
    to a ring
  with no nontrivial idempotents, but proved directly off minimal supplements so that no
  semisimple-decomposition machinery is needed.
* `finite_setOf_isMaximal_of_isLinearlyCompact` — a linearly compact commutative ring is
  semilocal in the strong sense of having *finitely many maximal ideals*.
* `isHLocal_of_isLinearlyCompact_quotient` — the two clauses of `IsHLocal` (`P166`) for an
  almost maximal domain.
* `isLinearlyCompact_localization_quotient` — the localization clause: every `R_m ⧸ K`, `K ≠ 0`,
  is linearly compact, obtained by transporting `R ⧸ J(m)` along `quotSatAtEquiv`.

Also here, and logically independent: `isLinearlyCompact_of_isArtinian`, the standard fact that
an Artinian module is linearly compact.  It is what makes a Noetherian domain of Krull dimension
`≤ 1` an almost maximal domain (`T507`), with no normality hypothesis.
-/

@[expose] public section

universe u v w

namespace DartLean



/-! ### Artinian modules are linearly compact -/

/-- **An Artinian module is linearly compact.**

Given a finitely solvable system `x ≡ c i [mod N i]`, the finite intersections `⨅ i ∈ s, N i`
have a minimal member `⨅ i ∈ s₀, N i` by the DCC; minimality forces `⨅ i ∈ s₀, N i ≤ N j` for
*every* `j`, since adjoining `j` to `s₀` cannot shrink the intersection.  A solution `x` of the
finite subsystem `s₀` then solves everything: for `j` pick a solution `y` of `s₀ ∪ {j}`; then
`x - y ∈ ⨅ i ∈ s₀, N i ≤ N j`, and `y - c j ∈ N j`. -/
theorem isLinearlyCompact_of_isArtinian {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module R M] [IsArtinian R M] : IsLinearlyCompact R M := by
  classical
  intro ι N c hfin
  set F : Finset ι → Submodule R M := fun s ↦ ⨅ i ∈ s, N i with hF
  obtain ⟨P, ⟨s₀, rfl⟩, hmin⟩ :=
    IsArtinian.set_has_minimal (Set.range F) ⟨F ∅, ⟨∅, rfl⟩⟩
  -- Minimality upgrades `s₀`'s intersection to a lower bound for every single `N j`.
  have hle : ∀ j, F s₀ ≤ N j := by
    intro j
    have hsub : F (insert j s₀) ≤ F s₀ :=
      biInf_mono (fun i hi ↦ Finset.mem_insert_of_mem hi)
    have heq : F (insert j s₀) = F s₀ :=
      (lt_or_eq_of_le hsub).resolve_left (hmin _ ⟨insert j s₀, rfl⟩)
    exact heq ▸ biInf_le _ (Finset.mem_insert_self j s₀)
  obtain ⟨x, hx⟩ := hfin s₀
  refine ⟨x, fun j ↦ ?_⟩
  obtain ⟨y, hy⟩ := hfin (insert j s₀)
  have hxy : x - y ∈ F s₀ := by
    simp only [hF, Submodule.mem_iInf]
    intro i hi
    have : x - y = (x - c i) - (y - c i) := by abel
    exact this ▸ sub_mem (hx i hi) (hy i (Finset.mem_insert_of_mem hi))
  have hstep : x - c j = (x - y) + (y - c j) := by abel
  exact hstep ▸ add_mem (hle j hxy) (hy j (Finset.mem_insert_self j s₀))

/-- Ring-level restatement: an Artinian ring is linearly compact. -/
theorem isLinearlyCompact_of_isArtinianRing {A : Type u} [Ring A] [IsArtinianRing A] :
    IsLinearlyCompact A A :=
  isLinearlyCompact_of_isArtinian

/-! ### A countability obstruction to linear compactness -/

/-- **A countable ring in which no `t ^ (j + 1)` divides `t ^ j` is not linearly compact.**

This is the cheap, transcendence-free form of "a non-complete Noetherian local ring is not
linearly compact".  Linear compactness would solve, for *every* subset `S ⊆ ℕ`, the system

  `x ≡ ∑_{k < n, k ∈ S} t ^ k  [mod t ^ n]`   (`n : ℕ`),

which is finitely solvable because its partial sums are coherent.  Distinct `S` give distinct
solutions: at the least `j` where `S` and `S'` differ the two partial sums up to `j + 1` differ by
`± t ^ j`, and a common solution would put `t ^ j` inside `(t ^ (j + 1))`.  So `Set ℕ` would embed
into the ring, contradicting countability by Cantor (`Function.cantor_injective`).

The divisibility hypothesis is what a `t`-adic order supplies; in practice it comes from a ring
map to a power series ring (see `DartLean/Slop/Rings/R61/Properties.lean`). -/
theorem not_isLinearlyCompact_of_countable {B : Type u} [CommRing B] [Countable B] {t : B}
    (ht : ∀ j : ℕ, ¬ t ^ (j + 1) ∣ t ^ j) : ¬ IsLinearlyCompact B B := by
  classical
  intro h
  set a : Set ℕ → ℕ → B := fun S n ↦ ∑ k ∈ Finset.range n, if k ∈ S then t ^ k else 0 with ha
  -- The partial sums are coherent: `a S m - a S n ∈ (t ^ n)` for `n ≤ m`.
  have hcoh : ∀ (S : Set ℕ) {n m : ℕ}, n ≤ m → a S m - a S n ∈ Ideal.span {t ^ n} := by
    intro S n m hnm
    rw [ha, ← Finset.sum_Ico_eq_sub _ hnm]
    refine Ideal.sum_mem _ fun k hk ↦ ?_
    have hnk : n ≤ k := (Finset.mem_Ico.mp hk).1
    by_cases hkS : k ∈ S
    · simp only [hkS, ite_true]
      exact Ideal.mem_span_singleton.mpr ⟨t ^ (k - n), by rw [← pow_add, Nat.add_sub_cancel' hnk]⟩
    · simp [hkS]
  -- Linear compactness solves every one of these systems.
  have hsol : ∀ S : Set ℕ, ∃ x : B, ∀ n, x - a S n ∈ Ideal.span {t ^ n} := by
    intro S
    refine h.system (fun n : ℕ ↦ Ideal.span {t ^ n}) (a S) fun s ↦ ?_
    refine ⟨a S (s.sup id + 1), fun n hn ↦ hcoh S ?_⟩
    exact le_trans (Finset.le_sup (f := id) hn) (Nat.le_succ _)
  choose F hF using hsol
  -- Distinct subsets give distinct solutions.
  have hinj : Function.Injective F := by
    intro S S' hSS'
    by_contra hne
    have hex : ∃ j, (j ∈ S) ≠ (j ∈ S') := by
      by_contra hall
      push Not at hall
      exact hne (Set.ext fun j ↦ by rw [hall j])
    set j := Nat.find hex with hj
    have hjne : (j ∈ S) ≠ (j ∈ S') := Nat.find_spec hex
    have hlt : ∀ k < j, (k ∈ S) = (k ∈ S') := fun k hk ↦
      not_not.mp (Nat.find_min hex (hj ▸ hk))
    -- The two partial sums up to `j + 1` differ by exactly `± t ^ j`.
    have hdiff : a S (j + 1) - a S' (j + 1) = (if j ∈ S then t ^ j else 0)
        - (if j ∈ S' then t ^ j else 0) := by
      rw [ha]
      simp only [Finset.sum_range_succ]
      rw [Finset.sum_congr rfl (fun k hk ↦ by rw [hlt k (Finset.mem_range.mp hk)])]
      ring
    -- But a common solution forces that difference into `(t ^ (j + 1))`.
    have hmem : a S (j + 1) - a S' (j + 1) ∈ Ideal.span {t ^ (j + 1)} := by
      have h1 := hF S (j + 1)
      have h2 := hF S' (j + 1)
      rw [hSS'] at h1
      have : a S (j + 1) - a S' (j + 1) = -(F S' - a S (j + 1)) + (F S' - a S' (j + 1)) := by abel
      rw [this]
      exact add_mem (neg_mem h1) h2
    rw [hdiff] at hmem
    -- Either way this says `t ^ (j + 1) ∣ t ^ j`.
    refine ht j (Ideal.mem_span_singleton.mp ?_)
    by_cases hS : j ∈ S
    · have hS' : j ∉ S' := by simpa [hS] using hjne
      simpa [hS, hS'] using hmem
    · have hS' : j ∈ S' := by simpa [hS] using Ne.symm hjne
      simpa [hS, hS'] using neg_mem hmem
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat B
  exact Function.cantor_injective (g ∘ F) (hg.comp hinj)

/-! ### A linearly compact domain is local -/

section Local

variable {A : Type u} [CommRing A]

/-- **Any two maximal ideals of a linearly compact commutative domain coincide.**

Let `m₁ ≠ m₂` be maximal.  Linear compactness gives `m₁` a *minimal supplement* `L`
(`IsLinearlyCompact.exists_minimal_supplement`), and `m₁ ⊓ L` is then superfluous, hence inside
the Jacobson radical (`le_jacobson_of_small`).  Splitting `1 = a + e` with `a ∈ m₁`, `e ∈ L`
makes `e * e - e = -(e * a) ∈ m₁ ⊓ L ⊆ J(A)`, so `e` is idempotent *modulo the radical*; a
linearly compact ring lifts idempotents (`liftRad_of_isLinearlyCompact`), and a domain has none
but `0` and `1`.  Both outcomes are absurd:

* the lift is `0`, i.e. `e ∈ J(A) ⊆ m₁`, forcing `1 = a + e ∈ m₁`;
* the lift is `1`, i.e. `a ∈ J(A)`, so `e = 1 - a` is a unit and `L = ⊤`; but then minimality of
  `L` says `⊤` is the *only* supplement of `m₁`, while `m₂` is one (`m₁ ⊔ m₂ = ⊤`) and is
  proper. -/
theorem eq_of_isMaximal_of_isLinearlyCompact [IsDomain A] (h : IsLinearlyCompact A A)
    {m₁ m₂ : Ideal A} (h₁ : m₁.IsMaximal) (h₂ : m₂.IsMaximal) : m₁ = m₂ := by
  by_contra hne
  obtain ⟨L, hLsup, hmin⟩ := h.exists_minimal_supplement m₁
  have hsmall : ∀ X : Ideal A, (m₁ ⊓ L) ⊔ X = ⊤ → X = ⊤ := fun X hX ↦
    IsLinearlyCompact.inf_minimal_supplement_small hLsup hmin hX
  have hJ : m₁ ⊓ L ≤ Ring.jacobson A := le_jacobson_of_small hsmall
  obtain ⟨a, ha, e, he, hae⟩ :=
    Submodule.mem_sup.mp (hLsup ▸ Submodule.mem_top (x := (1 : A)))
  -- `e` is idempotent modulo `J(A)`.
  have hidem : e * e - e ∈ Ring.jacobson A := by
    have hea : e * a ∈ m₁ ⊓ L := ⟨Ideal.mul_mem_left _ _ ha, Ideal.mul_mem_right _ _ he⟩
    have : e * e - e = -(e * a) := by
      have : a = 1 - e := by rw [← hae]; ring
      rw [this]; ring
    exact this ▸ neg_mem (hJ hea)
  obtain ⟨f, hf, hfe⟩ := (P25.liftRad_iff.mp (liftRad_of_isLinearlyCompact h)) e hidem
  -- In a domain the only idempotents are `0` and `1`.
  have hf01 : f = 0 ∨ f = 1 := by
    rcases mul_eq_zero.mp (show f * (f - 1) = 0 by rw [mul_sub, hf, mul_one, sub_self]) with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h0)
  rcases hf01 with rfl | rfl
  · -- `e ∈ J(A) ⊆ m₁`, so `1 = a + e ∈ m₁`.
    have heJ : e ∈ Ring.jacobson A := by simpa using neg_mem hfe
    exact h₁.ne_top (Ideal.eq_top_iff_one _ |>.mpr
      (hae ▸ Ideal.add_mem _ ha (Ring.jacobson_le_of_isMaximal (m := m₁) heJ)))
  · -- `a = 1 - e ∈ J(A)`, so `e` is a unit and `L = ⊤`; minimality then kills `m₂`.
    have haJ : a ∈ Ring.jacobson A := by
      have : (1 : A) - e ∈ Ring.jacobson A := by simpa using hfe
      have hae' : a = 1 - e := by rw [← hae]; ring
      exact hae' ▸ this
    have hunit : IsUnit e := by
      have hu : IsUnit (1 + (-1) * a * 1) := mem_jacobson_iff_isUnit.mp haJ (-1) 1
      have hea : (1 : A) + (-1) * a * 1 = e := by linear_combination -hae
      exact hea ▸ hu
    have hLtop : L = ⊤ := Ideal.eq_top_of_isUnit_mem L he hunit
    exact h₂.ne_top (hmin m₂ (hLtop ▸ le_top) (h₁.coprime_of_ne h₂ hne) |>.trans hLtop)

/-- **A linearly compact commutative domain is local** — the idempotent-free core of Brandal's
`h`-local decomposition. -/
theorem isLocalRing_of_isLinearlyCompact [IsDomain A] (h : IsLinearlyCompact A A) :
    IsLocalRing A := by
  obtain ⟨m, hm, -⟩ := Ideal.exists_le_maximal (⊥ : Ideal A) bot_ne_top
  exact IsLocalRing.of_unique_max_ideal
    ⟨m, hm, fun m' hm' ↦ eq_of_isMaximal_of_isLinearlyCompact h hm' hm⟩

end Local

/-! ### `h`-locality -/

section HLocal

variable {R : Type u} [CommRing R]

/-- Maximal ideals of `R` above `I` inject into maximal ideals of `R ⧸ I` (via `Ideal.map`, with
`Ideal.comap` as a retraction), so finiteness downstairs transfers up. -/
theorem finite_setOf_isMaximal_ge_of_quotient (I : Ideal R)
    (hfin : {M : Ideal (R ⧸ I) | M.IsMaximal}.Finite) :
    {m : Ideal R | m.IsMaximal ∧ I ≤ m}.Finite := by
  refine (hfin.image (fun M ↦ Ideal.comap (Ideal.Quotient.mk I) M)).subset ?_
  rintro m ⟨hm, hle⟩
  have hm' : m.IsMaximal := hm
  refine ⟨Ideal.map (Ideal.Quotient.mk I) m, ?_, ?_⟩
  · exact Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hle)
  · change Ideal.comap (Ideal.Quotient.mk I) (Ideal.map (Ideal.Quotient.mk I) m) = m
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    exact sup_eq_left.mpr hle

/-- **A linearly compact commutative ring has only finitely many maximal ideals.**

`p24_of_isLinearlyCompact` makes `R ⧸ J(R)` Artinian, an Artinian ring has finitely many maximal
ideals (`IsArtinianRing.setOfPred_isMaximal_finite`), and every maximal ideal contains `J(R)`. -/
theorem finite_setOf_isMaximal_of_isLinearlyCompact (h : IsLinearlyCompact R R) :
    {m : Ideal R | m.IsMaximal}.Finite := by
  have _ : IsArtinianRing (R ⧸ Ring.jacobson R) := p24_of_isLinearlyCompact h
  refine (finite_setOf_isMaximal_ge_of_quotient (Ring.jacobson R)
    (IsArtinianRing.setOfPred_isMaximal_finite _)).subset (fun m hm ↦ ⟨hm, ?_⟩)
  have _ : m.IsMaximal := hm
  exact Ring.jacobson_le_of_isMaximal m

/-- Two maximal ideals above a prime `P` whose quotient `R ⧸ P` is linearly compact coincide:
their images in `R ⧸ P` are maximal, hence equal by
`eq_of_isMaximal_of_isLinearlyCompact`, and `Ideal.comap` recovers them. -/
theorem eq_of_isMaximal_ge_of_isLinearlyCompact_quotient {P : Ideal R} (hP : P.IsPrime)
    (h : IsLinearlyCompact (R ⧸ P) (R ⧸ P)) {m₁ m₂ : Ideal R}
    (h₁ : m₁.IsMaximal) (hP₁ : P ≤ m₁) (h₂ : m₂.IsMaximal) (hP₂ : P ≤ m₂) : m₁ = m₂ := by
  have _ : IsDomain (R ⧸ P) := (Ideal.Quotient.isDomain_iff_prime P).mpr hP
  have hmap : ∀ {m : Ideal R}, m.IsMaximal → P ≤ m →
      (Ideal.map (Ideal.Quotient.mk P) m).IsMaximal ∧
        Ideal.comap (Ideal.Quotient.mk P) (Ideal.map (Ideal.Quotient.mk P) m) = m := by
    intro m hm hle
    refine ⟨Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hle), ?_⟩
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    exact sup_eq_left.mpr hle
  obtain ⟨hmax₁, hcom₁⟩ := hmap h₁ hP₁
  obtain ⟨hmax₂, hcom₂⟩ := hmap h₂ hP₂
  rw [← hcom₁, ← hcom₂, eq_of_isMaximal_of_isLinearlyCompact h hmax₁ hmax₂]

/-- **Brandal 2.9, the `h`-local half.** An almost maximal domain — every `R ⧸ I` with `I ≠ 0`
linearly compact — is `h`-local (`P166`'s chain condition).

* *Finiteness*: `R ⧸ I` is linearly compact, hence has finitely many maximal ideals
  (`finite_setOf_isMaximal_of_isLinearlyCompact`), and those are exactly the maximal ideals of
  `R` above `I`.
* *Uniqueness*: for a nonzero prime `P`, `R ⧸ P` is a linearly compact **domain**, hence local
  (`isLocalRing_of_isLinearlyCompact`), so `P` sits under exactly one maximal ideal. -/
theorem isHLocal_of_isLinearlyCompact_quotient
    (hq : ∀ I : Ideal R, I ≠ ⊥ → IsLinearlyCompact (R ⧸ I) (R ⧸ I)) : IsHLocal R := by
  refine (isHLocal_iff R).mpr ⟨fun I hI ↦ ?_, fun P hP hP0 ↦ ?_⟩
  · exact finite_setOf_isMaximal_ge_of_quotient I
      (finite_setOf_isMaximal_of_isLinearlyCompact (hq I hI))
  · obtain ⟨m, hm, hPm⟩ := Ideal.exists_le_maximal P hP.ne_top
    exact ⟨m, ⟨hm, hPm⟩, fun m' ⟨hm', hPm'⟩ ↦
      eq_of_isMaximal_ge_of_isLinearlyCompact_quotient hP (hq P hP0) hm' hPm' hm hPm⟩

end HLocal

/-! ### Local almost maximality -/

section Localization

variable {R : Type u} [CommRing R]

/-- **Brandal 2.8**: `R` is a *locally almost maximal ring* if `R_M` is an almost maximal **ring**
for every maximal ideal `M` — i.e. every `R_M ⧸ K` with `K ≠ 0` is linearly compact.

W. Brandal, *Almost maximal integral domains and finitely generated modules*, Trans. AMS **183**
(1973), Definition 2.8, p. 211 (verbatim again as LNM 723, Thm/Def 2.8, p. 20).  Note "ring", not
"valuation ring": no uniseriality of the `R_M` is asked for.

This is the `P174`-at-every-localization condition (`isLocallyAlmostMaximal_iff_p174`), stated
    here in the linear-compactness form that
`isLinearlyCompact_quotient_of_isHLocal` consumes directly.  **DaRT has no property for it** — the
word "locally" does not occur anywhere in its property set — which is why Brandal 2.9 cannot
currently be recorded as a rule. -/
def IsLocallyAlmostMaximal (R : Type u) [CommRing R] : Prop :=
  ∀ (m : Ideal R) (hm : m.IsMaximal),
    letI : m.IsPrime := hm.isPrime
    ∀ K : Ideal (Localization.AtPrime m), K ≠ ⊥ →
      IsLinearlyCompact (Localization.AtPrime m ⧸ K) (Localization.AtPrime m ⧸ K)

/-- **Brandal 2.9, the local half.** In an almost maximal domain every localization `R_m` at a
maximal ideal is again almost maximal: `R_m ⧸ K` for `K ≠ 0` is `R ⧸ J(m)` under
`quotSatAtEquiv`, where `J = K ∩ R` and `J(m)` is its saturation — and `J(m) ⊇ J ≠ 0`, so that
quotient is linearly compact by hypothesis.

Note this consumes `IsHLocal R`, which `isHLocal_of_isLinearlyCompact_quotient` supplies from the
same hypothesis; `quotSatAtEquiv` needs it to know `s ∉ m` is invertible modulo `J(m)`. -/
theorem isLinearlyCompact_localization_quotient (hhl : IsHLocal R)
    (hq : ∀ I : Ideal R, I ≠ ⊥ → IsLinearlyCompact (R ⧸ I) (R ⧸ I))
    (m : Ideal R) (hm : m.IsMaximal) :
    letI : m.IsPrime := hm.isPrime
    ∀ K : Ideal (Localization.AtPrime m), K ≠ ⊥ →
      IsLinearlyCompact (Localization.AtPrime m ⧸ K) (Localization.AtPrime m ⧸ K) := by
  let : m.IsPrime := hm.isPrime
  intro K hK
  set S := Localization.AtPrime m with hS
  set J : Ideal R := K.comap (algebraMap R S) with hJdef
  -- `K ≠ 0` contracts to `J ≠ 0`: a nonzero `mk' a s ∈ K` has `a ∈ J`, `a ≠ 0`.
  have hJ0 : J ≠ ⊥ := by
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl z
    have haK : algebraMap R S a ∈ K := by
      rw [← IsLocalization.mk'_spec S a s]
      exact K.mul_mem_right _ hz
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hz0 (by simp)
    have haJ : a ∈ J := Ideal.mem_comap.mpr haK
    intro h0
    rw [h0, Ideal.mem_bot] at haJ
    exact ha0 haJ
  have hKeq : J.map (algebraMap R S) = K := IsLocalization.map_under m.primeCompl S K
  have hsat : satAt J m hm.isPrime ≠ ⊥ := fun h0 ↦
    hJ0 (le_bot_iff.mp (h0 ▸ le_satAt J m hm.isPrime))
  exact IsLinearlyCompact.of_ringEquiv (hKeq ▸ quotSatAtEquiv hhl hJ0 hm) (hq _ hsat)

/-- `isLinearlyCompact_localization_quotient` packaged as `IsLocallyAlmostMaximal`. -/
theorem isLocallyAlmostMaximal_of_isLinearlyCompact_quotient (hhl : IsHLocal R)
    (hq : ∀ I : Ideal R, I ≠ ⊥ → IsLinearlyCompact (R ⧸ I) (R ⧸ I)) :
    IsLocallyAlmostMaximal R :=
  fun m hm ↦ isLinearlyCompact_localization_quotient hhl hq m hm

/-- **Brandal 2.9**: a domain is an almost maximal ring iff it is `h`-local and locally almost
maximal.  W. Brandal, *Almost maximal integral domains and finitely generated modules*, Trans.
AMS **183** (1973), Theorem 2.9, p. 211. -/
theorem brandal_2_9 [IsDomain R] :
    (∀ I : Ideal R, I ≠ ⊥ → IsLinearlyCompact (R ⧸ I) (R ⧸ I)) ↔
      IsHLocal R ∧ IsLocallyAlmostMaximal R :=
  ⟨fun hq ↦ ⟨isHLocal_of_isLinearlyCompact_quotient hq,
      isLocallyAlmostMaximal_of_isLinearlyCompact_quotient
        (isHLocal_of_isLinearlyCompact_quotient hq) hq⟩,
    fun ⟨hhl, hloc⟩ _ hI ↦ isLinearlyCompact_quotient_of_isHLocal hhl hloc hI⟩

/-- `PROP_000169` in DaRT's own words: *"`R` is an integral domain, is `h`-local, and the
localization at each maximal ideal is an almost maximal ring"*.  `P169` is stated as "domain ∧
almost maximal ring" (`P174`); this is Brandal 2.9 (`brandal_2_9`). -/
theorem P169_iff : P169 R ↔ IsDomain R ∧ IsHLocal R ∧ IsLocallyAlmostMaximal R := by
  have hq : (∀ I : Ideal R, I ≠ ⊥ → P171 (R ⧸ I)) ↔
      ∀ I : Ideal R, I ≠ ⊥ → IsLinearlyCompact (R ⧸ I) (R ⧸ I) :=
    forall₂_congr fun I _ ↦ ⟨fun ⟨_, h⟩ ↦ (p170_left_iff_isLinearlyCompact (R ⧸ I)).mp h,
      fun h ↦ ⟨inferInstance, (p170_left_iff_isLinearlyCompact (R ⧸ I)).mpr h⟩⟩
  constructor
  · rintro ⟨_, hdom, _, h174⟩
    exact ⟨hdom, brandal_2_9.mp (hq.mp h174)⟩
  · rintro ⟨hdom, h⟩
    exact ⟨inferInstance, hdom, inferInstance, hq.mpr (brandal_2_9.mpr h)⟩

end Localization

end DartLean
