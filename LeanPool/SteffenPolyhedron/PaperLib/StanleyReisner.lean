/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  `PaperLib/AlgebraicTopology/ToricTopology/StanleyReisner.lean`.
Modified for Lean Pool: module paths. -/
module

public import LeanPool.SteffenPolyhedron.PaperLib.AlexanderDual
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.TensorProduct.Maps

import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Stanley–Reisner Ideals, Face Rings, Minimal Non-Faces, and Flag Complexes

This module develops squarefree monomials, minimal finite non-faces, flag simplicial complexes,
Stanley–Reisner ideals, and Stanley–Reisner face rings over arbitrary vertex types `ι` and
commutative semirings or rings `R`, without finiteness or decidability assumptions on `ι`.

## Main declarations

- `LowerSet.IsMinimalNonFace`, `LowerSet.exists_subset_isMinimalNonFace`,
  `PreAbstractSimplicialComplex.IsMinimalNonFace`, `AbstractSimplicialComplex.IsMinimalNonFace`,
  `PreAbstractSimplicialComplex.IsFlag`, `AbstractSimplicialComplex.IsFlag`: minimal finite
  non-faces, flag complexes, and minimal non-face cardinality characterizations.
- `MvPolynomial.squarefreeMonomial`, `MvPolynomial.stanleyReisnerIdeal`,
  `PreAbstractSimplicialComplex.stanleyReisnerIdeal`,
  `AbstractSimplicialComplex.stanleyReisnerIdeal`, `MvPolynomial.mem_stanleyReisnerIdeal_iff`,
  `MvPolynomial.stanleyReisnerIdeal_eq_span_isMinimalNonFace`,
  `MvPolynomial.stanleyReisnerIdeal_sup`, `MvPolynomial.stanleyReisnerIdeal_inf`,
  `MvPolynomial.stanleyReisnerIdeal_iSup`,
  `MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal_iff`,
  `PreAbstractSimplicialComplex.stanleyReisnerIdeal_le_stanleyReisnerIdeal_iff`,
  `AbstractSimplicialComplex.stanleyReisnerIdeal_le_stanleyReisnerIdeal_iff`: squarefree
  monomials, Stanley–Reisner ideals, support criterion, De Morgan laws, and faithfulness.
- `MvPolynomial.stanleyReisnerIdeal_eq_iInf_span_X_compl`,
  `MvPolynomial.stanleyReisnerIdeal_isRadical`, `MvPolynomial.StanleyReisnerRing`,
  `MvPolynomial.stanleyReisnerMk`, `MvPolynomial.stanleyReisnerVar`,
  `PreAbstractSimplicialComplex.StanleyReisnerRing`,
  `AbstractSimplicialComplex.StanleyReisnerRing`: variable-ideal intersection, radicality, and
  Stanley–Reisner face rings.
- `AbstractSimplicialComplex.isFlag_iff_stanleyReisnerIdeal_eq_span_card_two`,
  `MvPolynomial.stanleyReisnerFactor`, `MvPolynomial.stanleyReisnerInl`,
  `MvPolynomial.stanleyReisnerInr`, `MvPolynomial.stanleyReisnerSumJoinAlgEquiv`,
  `PreAbstractSimplicialComplex.stanleyReisnerJoinAlgEquiv`,
  `AbstractSimplicialComplex.stanleyReisnerJoinAlgEquiv`: quadratic flag criterion, functorial
  quotient maps, and join tensor-product isomorphisms.
- `AbstractSimplicialComplex.isFlag_bot_fin_three`,
  `AbstractSimplicialComplex.stanleyReisnerIdeal_bot_fin_three`,
  `AbstractSimplicialComplex.not_isFlag_simplexBoundaryUniv_fin_three`,
  `AbstractSimplicialComplex.isMinimalNonFace_simplexBoundaryUniv_fin_three_iff`,
  `AbstractSimplicialComplex.not_isMinimalNonFace_pair_simplexBoundaryUniv_fin_three`,
  `AbstractSimplicialComplex.not_isMinimalNonFace_univ_bot_fin_three`,
  `AbstractSimplicialComplex.stanleyReisnerIdeal_simplexBoundaryUniv_fin_three`,
  `AbstractSimplicialComplex.span_card_two_simplexBoundaryUniv_fin_three_ne_stanleyReisnerIdeal`:
  flag, non-flag, and `IsMinimalNonFace` `Fin 3` witnesses.
-/
public section

/-! ### Minimal finite non-faces of lower sets -/

namespace LowerSet
section MinimalNonFace
variable {ι : Type*}

/-- A finite subset `S : Finset ι` is a minimal finite non-face of `F : LowerSet (Set ι)` if
`(S : Set ι) ∉ F` and every proper subset `T ⊂ S` satisfies `(T : Set ι) ∈ F`. -/
def IsMinimalNonFace (F : LowerSet (Set ι)) (S : Finset ι) : Prop :=
  (S : Set ι) ∉ F ∧ ∀ ⦃T : Finset ι⦄, T ⊂ S → (T : Set ι) ∈ F

/-- Definitional unfolding of `LowerSet.IsMinimalNonFace`. -/
lemma isMinimalNonFace_def (F : LowerSet (Set ι)) (S : Finset ι) :
    F.IsMinimalNonFace S = ((S : Set ι) ∉ F ∧ ∀ ⦃T : Finset ι⦄, T ⊂ S → (T : Set ι) ∈ F) := (rfl)

/-- Equivalence unfolding `LowerSet.IsMinimalNonFace`. -/
@[grind =] lemma isMinimalNonFace_iff {F : LowerSet (Set ι)} {S : Finset ι} :
    F.IsMinimalNonFace S ↔ (S : Set ι) ∉ F ∧ ∀ ⦃T : Finset ι⦄, T ⊂ S → (T : Set ι) ∈ F := Iff.rfl

/-- Every finite `S : Finset ι` with `(S : Set ι) ∉ F` contains a minimal non-face `T ⊆ S`. -/
theorem exists_subset_isMinimalNonFace {F : LowerSet (Set ι)} {S : Finset ι}
    (hS : (S : Set ι) ∉ F) : ∃ T ⊆ S, F.IsMinimalNonFace T := by
  classical obtain ⟨n, hn⟩ : ∃ n, S.card = n := ⟨S.card, rfl⟩
  induction n using Nat.strongRecOn generalizing S with
  | ind n ih =>
    by_cases hmin : ∀ ⦃T : Finset ι⦄, T ⊂ S → (T : Set ι) ∈ F
    · exact ⟨S, Finset.Subset.rfl, hS, hmin⟩
    · push Not at hmin; obtain ⟨T, hTS, hTF⟩ := hmin
      exact (ih T.card (hn ▸ Finset.card_lt_card hTS) hTF rfl).imp
        fun _ ⟨hT₀, hmin₀⟩ ↦ ⟨hT₀.trans hTS.subset, hmin₀⟩

end MinimalNonFace
end LowerSet

namespace PreAbstractSimplicialComplex
section FlagAndMinimalNonFace
variable {ι : Type*}

/-- Minimal finite non-face of `K : PreAbstractSimplicialComplex ι`, via `K.faceIdeal`. -/
def IsMinimalNonFace (K : PreAbstractSimplicialComplex ι) (S : Finset ι) : Prop :=
  K.faceIdeal.IsMinimalNonFace S

/-- Definitional unfolding of `PreAbstractSimplicialComplex.IsMinimalNonFace`. -/
lemma isMinimalNonFace_def (K : PreAbstractSimplicialComplex ι) (S : Finset ι) :
    K.IsMinimalNonFace S = K.faceIdeal.IsMinimalNonFace S := (rfl)

/-- Characterization of minimal finite non-faces of a `PreAbstractSimplicialComplex` directly in
terms of nonempty subsets of `S`. -/
@[grind =] lemma isMinimalNonFace_iff {K : PreAbstractSimplicialComplex ι} {S : Finset ι} :
    K.IsMinimalNonFace S ↔ S.Nonempty ∧ S ∉ K ∧ ∀ ⦃T : Finset ι⦄, T.Nonempty → T ⊂ S → T ∈ K := by
  rw [isMinimalNonFace_def, LowerSet.isMinimalNonFace_iff, coe_mem_faceIdeal_iff, not_or,
    ← ne_eq, ← Finset.nonempty_iff_ne_empty, and_assoc]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h T hTne hTS ↦ (coe_mem_faceIdeal_iff.mp (h hTS)).resolve_left hTne.ne_empty, fun h T hTS ↦
      coe_mem_faceIdeal_iff.mpr <| T.eq_empty_or_nonempty.imp id fun hTne ↦ h hTne hTS⟩

/-- Every nonempty finite non-face `S` of `K` contains a minimal finite non-face `T ⊆ S` of `K`. -/
theorem exists_subset_isMinimalNonFace {K : PreAbstractSimplicialComplex ι} {S : Finset ι}
    (hSne : S.Nonempty) (hSK : S ∉ K) : ∃ T ⊆ S, K.IsMinimalNonFace T :=
  LowerSet.exists_subset_isMinimalNonFace fun h ↦
    (coe_mem_faceIdeal_iff.mp h).elim hSne.ne_empty hSK

/-- `K` is flag if every nonempty `σ` whose nonempty `≤ 2`-subsets lie in `K` lies in `K`. -/
def IsFlag (K : PreAbstractSimplicialComplex ι) : Prop := ∀ ⦃σ : Finset ι⦄, σ.Nonempty →
  (∀ ⦃τ : Finset ι⦄, τ.Nonempty → τ ⊆ σ → τ.card ≤ 2 → τ ∈ K) → σ ∈ K

/-- Definitional unfolding of `PreAbstractSimplicialComplex.IsFlag`. -/
lemma isFlag_def (K : PreAbstractSimplicialComplex ι) :
    K.IsFlag = (∀ ⦃σ : Finset ι⦄, σ.Nonempty →
      (∀ ⦃τ : Finset ι⦄, τ.Nonempty → τ ⊆ σ → τ.card ≤ 2 → τ ∈ K) → σ ∈ K) := (rfl)

/-- Equivalence unfolding `PreAbstractSimplicialComplex.IsFlag`. -/
@[grind =] lemma isFlag_iff {K : PreAbstractSimplicialComplex ι} :
    K.IsFlag ↔ ∀ ⦃σ : Finset ι⦄, σ.Nonempty →
      (∀ ⦃τ : Finset ι⦄, τ.Nonempty → τ ⊆ σ → τ.card ≤ 2 → τ ∈ K) → σ ∈ K := Iff.rfl

/-- `K` is a flag precomplex iff every minimal finite non-face has cardinality `≤ 2`. -/
theorem isFlag_iff_card_le_two_of_isMinimalNonFace {K : PreAbstractSimplicialComplex ι} :
    K.IsFlag ↔ ∀ ⦃S : Finset ι⦄, K.IsMinimalNonFace S → S.card ≤ 2 := by
  refine ⟨fun hflag S hmin ↦ ?_, fun hcard σ hσ hsub ↦ ?_⟩
  · obtain ⟨hSne, hSK, hprop⟩ := isMinimalNonFace_iff.mp hmin; by_contra! hgt
    refine hSK (hflag hSne fun τ hτne hτS hτcard ↦ hprop hτne ?_)
    exact lt_of_le_of_ne hτS fun h_eq ↦ by subst h_eq; omega
  · by_contra hσK; obtain ⟨T, hTσ, hTmin⟩ := exists_subset_isMinimalNonFace hσ hσK
    obtain ⟨hTne, hTK, _⟩ := isMinimalNonFace_iff.mp hTmin; exact hTK (hsub hTne hTσ (hcard hTmin))

end FlagAndMinimalNonFace
end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex
section FlagAndMinimalNonFace
variable {ι : Type*}

/-- Minimal finite non-face of `K : AbstractSimplicialComplex ι`, via `K.faceIdeal`. -/
def IsMinimalNonFace (K : AbstractSimplicialComplex ι) (S : Finset ι) : Prop :=
  K.faceIdeal.IsMinimalNonFace S

/-- Definitional unfolding of `AbstractSimplicialComplex.IsMinimalNonFace`. -/
lemma isMinimalNonFace_def (K : AbstractSimplicialComplex ι) (S : Finset ι) :
    K.IsMinimalNonFace S = K.faceIdeal.IsMinimalNonFace S := (rfl)

/-- Characterization of minimal finite non-faces of an `AbstractSimplicialComplex` directly in
terms of nonempty subsets of `S`. -/
@[grind =] lemma isMinimalNonFace_iff {K : AbstractSimplicialComplex ι} {S : Finset ι} :
    K.IsMinimalNonFace S ↔ S.Nonempty ∧ S ∉ K ∧ ∀ ⦃T : Finset ι⦄, T.Nonempty → T ⊂ S → T ∈ K :=
  K.toPreAbstractSimplicialComplex.isMinimalNonFace_iff

/-- Every minimal finite non-face of an `AbstractSimplicialComplex` has cardinality at least `2`. -/
theorem two_le_card_of_isMinimalNonFace {K : AbstractSimplicialComplex ι} {S : Finset ι}
    (hS : K.IsMinimalNonFace S) : 2 ≤ S.card := by
  obtain ⟨hSne, hSK, _⟩ := isMinimalNonFace_iff.mp hS
  have hpos : 0 < S.card := Finset.card_pos.mpr hSne; by_contra! hlt
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1); exact hSK (K.singleton_mem v)

/-- Every nonempty finite non-face `S` of `K` contains a minimal finite non-face `T ⊆ S` of `K`. -/
theorem exists_subset_isMinimalNonFace {K : AbstractSimplicialComplex ι} {S : Finset ι}
    (hSne : S.Nonempty) (hSK : S ∉ K) : ∃ T ⊆ S, K.IsMinimalNonFace T :=
  K.toPreAbstractSimplicialComplex.exists_subset_isMinimalNonFace hSne hSK

/-- `K` is flag if every nonempty `σ` whose `2`-element subsets all belong to `K` lies in `K`. -/
def IsFlag (K : AbstractSimplicialComplex ι) : Prop :=
  ∀ ⦃σ : Finset ι⦄, σ.Nonempty → (∀ ⦃τ : Finset ι⦄, τ ⊆ σ → τ.card = 2 → τ ∈ K) → σ ∈ K

/-- Definitional unfolding of `AbstractSimplicialComplex.IsFlag`. -/
lemma isFlag_def (K : AbstractSimplicialComplex ι) :
    K.IsFlag = (∀ ⦃σ : Finset ι⦄, σ.Nonempty →
      (∀ ⦃τ : Finset ι⦄, τ ⊆ σ → τ.card = 2 → τ ∈ K) → σ ∈ K) := (rfl)

/-- Equivalence unfolding `AbstractSimplicialComplex.IsFlag`. -/
@[grind =] lemma isFlag_iff {K : AbstractSimplicialComplex ι} :
    K.IsFlag ↔ ∀ ⦃σ : Finset ι⦄, σ.Nonempty →
      (∀ ⦃τ : Finset ι⦄, τ ⊆ σ → τ.card = 2 → τ ∈ K) → σ ∈ K := Iff.rfl

/-- An `AbstractSimplicialComplex` is flag iff its underlying precomplex is flag. -/
@[simp high, grind =] theorem toPreAbstractSimplicialComplex_isFlag_iff
    {K : AbstractSimplicialComplex ι} : K.toPreAbstractSimplicialComplex.IsFlag ↔ K.IsFlag := by
  rw [PreAbstractSimplicialComplex.isFlag_iff, isFlag_iff]
  refine ⟨fun h σ hσ h2 ↦ h hσ fun τ hτne hτσ hτle ↦ ?_,
    fun h σ hσ hle ↦ h hσ fun τ hτσ hτ2 ↦ hle (Finset.card_pos.mp (by omega)) hτσ (by omega)⟩
  have hpos : 0 < τ.card := Finset.card_pos.mpr hτne
  rcases (by omega : τ.card = 1 ∨ τ.card = 2) with h1 | h2card
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1; exact K.singleton_mem v
  · exact h2 hτσ h2card

/-- `K : AbstractSimplicialComplex ι` is flag iff every minimal finite non-face has card `2`. -/
theorem isFlag_iff_card_eq_two_of_isMinimalNonFace {K : AbstractSimplicialComplex ι} :
    K.IsFlag ↔ ∀ ⦃S : Finset ι⦄, K.IsMinimalNonFace S → S.card = 2 := by
  rw [← toPreAbstractSimplicialComplex_isFlag_iff,
    PreAbstractSimplicialComplex.isFlag_iff_card_le_two_of_isMinimalNonFace]
  exact ⟨fun h _ hS ↦ le_antisymm (h hS) (two_le_card_of_isMinimalNonFace hS),
    fun h _ hS ↦ (h hS).le⟩

end FlagAndMinimalNonFace
end AbstractSimplicialComplex

namespace MvPolynomial

section SquarefreeAndIdeal
variable (R : Type*) [CommSemiring R] {ι : Type*}

/-- The squarefree monomial `∏ i ∈ S, X i` associated to `S : Finset ι` in `MvPolynomial ι R`. -/
noncomputable def squarefreeMonomial (S : Finset ι) : MvPolynomial ι R := ∏ i ∈ S, X i

/-- Definitional unfolding of `MvPolynomial.squarefreeMonomial`. -/
lemma squarefreeMonomial_def (S : Finset ι) : squarefreeMonomial R S = ∏ i ∈ S, X i := (rfl)

/-- The squarefree monomial of `∅` is `1`. -/
@[simp, grind =] lemma squarefreeMonomial_empty :
    squarefreeMonomial R (∅ : Finset ι) = 1 := Finset.prod_empty

/-- The squarefree monomial of `{i}` is `X i`. -/
@[simp, grind =] lemma squarefreeMonomial_singleton (i : ι) :
    squarefreeMonomial R ({i} : Finset ι) = X i := Finset.prod_singleton _ _

/-- Over `[CommSemiring R]` and `[DecidableEq ι]`, inserting `a ∉ S` multiplies by `X a`. -/
lemma squarefreeMonomial_insert [DecidableEq ι] {a : ι} {S : Finset ι} (ha : a ∉ S) :
    squarefreeMonomial R (insert a S) = X a * squarefreeMonomial R S := Finset.prod_insert ha

/-- Multiplicativity of `squarefreeMonomial` over disjoint unions. -/
@[simp] lemma squarefreeMonomial_union [DecidableEq ι] {S T : Finset ι} (h : Disjoint S T) :
    squarefreeMonomial R (S ∪ T) = squarefreeMonomial R S * squarefreeMonomial R T :=
  Finset.prod_union h

/-- Multiplicativity of `squarefreeMonomial` over `Finset.disjUnion`. -/
@[simp] lemma squarefreeMonomial_disjUnion {S T : Finset ι} (h : Disjoint S T) :
    squarefreeMonomial R (S.disjUnion T h) = squarefreeMonomial R S * squarefreeMonomial R T :=
  Finset.prod_disjUnion h

/-- If `T ⊆ S`, then `squarefreeMonomial R T` divides `squarefreeMonomial R S`. -/
theorem squarefreeMonomial_dvd_of_subset {T S : Finset ι} (hTS : T ⊆ S) :
    squarefreeMonomial R T ∣ squarefreeMonomial R S := by
  classical exact ⟨squarefreeMonomial R (S \ T), by
    rw [← squarefreeMonomial_union R disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hTS]⟩

/-- Evaluating `squarefreeMonomial R S` via `MvPolynomial.aeval v` multiplies `v i` over `S`. -/
@[simp, grind =] lemma aeval_squarefreeMonomial {A : Type*} [CommSemiring A] [Algebra R A]
    (v : ι → A) (S : Finset ι) : aeval v (squarefreeMonomial R S) = ∏ i ∈ S, v i := by
  simp [squarefreeMonomial_def]

/-- Base change along `φ : R →+* S₀` sends `squarefreeMonomial R S` to `squarefreeMonomial S₀ S`. -/
@[simp, grind =] lemma map_squarefreeMonomial {S₀ : Type*} [CommSemiring S₀] (φ : R →+* S₀)
    (S : Finset ι) : map φ (squarefreeMonomial R S) = squarefreeMonomial S₀ S := by
  simp [squarefreeMonomial_def]

/-- Monomial representation of `squarefreeMonomial R S` as `monomial (∑ i ∈ S, single i 1) 1`. -/
theorem squarefreeMonomial_eq_monomial (S : Finset ι) :
    squarefreeMonomial R S = MvPolynomial.monomial (S.sum fun i ↦ Finsupp.single i 1) 1 := by
  classical induction S using Finset.induction with
  | empty => simp [squarefreeMonomial_def]
  | insert a s ha ih =>
    rw [squarefreeMonomial_insert R ha, Finset.sum_insert ha, ih, X, monomial_mul_monomial, one_mul]

private lemma finset_sum_single_one_apply [DecidableEq ι] (S : Finset ι) (i : ι) :
    (S.sum fun j ↦ Finsupp.single j (1 : ℕ)) i = if i ∈ S then 1 else 0 := by
  simp [Finset.sum_apply', Finsupp.single_apply]

/-- The support of the indicator exponent vector `∑ j ∈ S, Finsupp.single j 1` is `S`. -/
@[simp] lemma support_finset_sum_single_one (S : Finset ι) :
    (S.sum fun j ↦ Finsupp.single j (1 : ℕ)).support = S := by
  classical ext i; rw [Finsupp.mem_support_iff, finset_sum_single_one_apply]; split_ifs <;> simp [*]

/-- The indicator exponent vector `∑ j ∈ S, Finsupp.single j 1` is bounded by `m` iff
`(S : Set ι) ⊆ m.support`. -/
lemma finset_sum_single_one_le_iff {S : Finset ι} {m : ι →₀ ℕ} :
    (S.sum fun j ↦ Finsupp.single j (1 : ℕ)) ≤ m ↔ (S : Set ι) ⊆ m.support := by
  classical
  refine Finsupp.le_def.trans ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
  · have hi' := h i; rw [finset_sum_single_one_apply, ite_eq_left (Finset.mem_coe.mp hi),
      Nat.one_le_iff_ne_zero] at hi'; exact Finsupp.mem_support_iff.mpr hi'
  · rw [finset_sum_single_one_apply]; split_ifs with hi
    · exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (h hi))
    · exact Nat.zero_le _

/-- Over `[Nontrivial R]`, `(squarefreeMonomial R S).support = {∑ i ∈ S, Finsupp.single i 1}`. -/
@[simp] theorem support_squarefreeMonomial [Nontrivial R] (S : Finset ι) :
    (squarefreeMonomial R S).support = {S.sum fun i ↦ Finsupp.single i 1} := by
  classical rw [squarefreeMonomial_eq_monomial, support_monomial, ite_eq_right one_ne_zero]

/-- Stanley–Reisner ideal of `F : LowerSet (Set ι)` over `R`, spanned by non-face monomials. -/
noncomputable def stanleyReisnerIdeal (F : LowerSet (Set ι)) : Ideal (MvPolynomial ι R) :=
  Ideal.span ((squarefreeMonomial R) '' {S : Finset ι | (S : Set ι) ∉ F})

/-- Definitional unfolding of `MvPolynomial.stanleyReisnerIdeal`. -/
lemma stanleyReisnerIdeal_def (F : LowerSet (Set ι)) :
    stanleyReisnerIdeal R F =
      Ideal.span ((squarefreeMonomial R) '' {S : Finset ι | (S : Set ι) ∉ F}) := (rfl)

/-- For `(S : Set ι) ∉ F`, `squarefreeMonomial R S` belongs to `stanleyReisnerIdeal R F`. -/
theorem squarefreeMonomial_mem_stanleyReisnerIdeal {F : LowerSet (Set ι)} {S : Finset ι}
    (hS : (S : Set ι) ∉ F) : squarefreeMonomial R S ∈ stanleyReisnerIdeal R F :=
  Ideal.subset_span ⟨S, hS, rfl⟩

private lemma image_squarefreeMonomial (s : Set (Finset ι)) :
    squarefreeMonomial R '' s = (fun d ↦ monomial d (1 : R)) ''
      ((fun S : Finset ι ↦ S.sum fun i ↦ Finsupp.single i 1) '' s) := by
  ext p; simp [Set.mem_image, squarefreeMonomial_eq_monomial]

/-- Monomial support criterion: `f ∈ stanleyReisnerIdeal R F ↔ ∀ m ∈ f.support, ↑m.support ∉ F`. -/
@[grind =] theorem mem_stanleyReisnerIdeal_iff {F : LowerSet (Set ι)} {f : MvPolynomial ι R} :
    f ∈ stanleyReisnerIdeal R F ↔ ∀ m ∈ f.support, (m.support : Set ι) ∉ F := by
  rw [stanleyReisnerIdeal_def, image_squarefreeMonomial, MvPolynomial.mem_ideal_span_monomial_image]
  refine ⟨fun h m hm hmem ↦ ?_, fun h m hm ↦ ?_⟩
  · obtain ⟨_, ⟨S, hSF, rfl⟩, hSm⟩ := h m hm
    exact hSF (F.lower (finset_sum_single_one_le_iff.mp hSm) hmem)
  · exact ⟨_, ⟨m.support, h m hm, rfl⟩, finset_sum_single_one_le_iff.mpr Set.Subset.rfl⟩

/-- `stanleyReisnerIdeal R F` is spanned by minimal finite non-faces of `F`. -/
theorem stanleyReisnerIdeal_eq_span_isMinimalNonFace (F : LowerSet (Set ι)) :
    stanleyReisnerIdeal R F =
      Ideal.span ((squarefreeMonomial R) '' {T : Finset ι | F.IsMinimalNonFace T}) := by
  refine le_antisymm ?_ (Ideal.span_mono (Set.image_mono fun _ hT ↦ hT.1))
  rw [stanleyReisnerIdeal_def, Ideal.span_le]; rintro _ ⟨S, hS, rfl⟩
  obtain ⟨T, hTS, hTmin⟩ := LowerSet.exists_subset_isMinimalNonFace hS
  obtain ⟨q, hq⟩ := squarefreeMonomial_dvd_of_subset R hTS
  rw [SetLike.mem_coe, hq]; exact Ideal.mul_mem_right q _ (Ideal.subset_span ⟨T, hTmin, rfl⟩)

/-- `stanleyReisnerIdeal R` reverses inclusion of lower sets. -/
theorem stanleyReisnerIdeal_anti :
    Antitone (stanleyReisnerIdeal R : LowerSet (Set ι) → Ideal (MvPolynomial ι R)) :=
  fun _ _ hFG _ hf ↦ (mem_stanleyReisnerIdeal_iff R).mpr fun m hm hF ↦
    ((mem_stanleyReisnerIdeal_iff R).mp hf) m hm (hFG hF)

/-- Over any commutative semiring `R`, `stanleyReisnerIdeal R (⊥ : LowerSet (Set ι)) = ⊤`. -/
@[simp, grind =] theorem stanleyReisnerIdeal_bot :
    stanleyReisnerIdeal R (⊥ : LowerSet (Set ι)) = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← squarefreeMonomial_empty R]
  exact squarefreeMonomial_mem_stanleyReisnerIdeal R LowerSet.notMem_bot

/-- Over any commutative semiring `R`, `stanleyReisnerIdeal R (⊤ : LowerSet (Set ι)) = ⊥`. -/
@[simp, grind =] theorem stanleyReisnerIdeal_top :
    stanleyReisnerIdeal R (⊤ : LowerSet (Set ι)) = ⊥ := by
  ext f; rw [mem_stanleyReisnerIdeal_iff, Ideal.mem_bot, ← support_eq_empty,
    Finset.eq_empty_iff_forall_notMem]; simp

/-- Binary union De Morgan law: `stanleyReisnerIdeal R (F ⊔ G)` is the ideal intersection. -/
@[simp, grind =] theorem stanleyReisnerIdeal_sup (F G : LowerSet (Set ι)) :
    stanleyReisnerIdeal R (F ⊔ G) = stanleyReisnerIdeal R F ⊓ stanleyReisnerIdeal R G := by
  ext f; simp only [mem_stanleyReisnerIdeal_iff, LowerSet.mem_sup_iff, not_or, Submodule.mem_inf]
  exact ⟨fun h ↦ ⟨fun m hm ↦ (h m hm).1, fun m hm ↦ (h m hm).2⟩,
    fun ⟨h1, h2⟩ m hm ↦ ⟨h1 m hm, h2 m hm⟩⟩

/-- Binary intersection De Morgan law: `stanleyReisnerIdeal R (F ⊓ G)` is the ideal sum (`⊔`). -/
@[simp, grind =] theorem stanleyReisnerIdeal_inf (F G : LowerSet (Set ι)) :
    stanleyReisnerIdeal R (F ⊓ G) = stanleyReisnerIdeal R F ⊔ stanleyReisnerIdeal R G := by
  have hset : {S : Finset ι | (S : Set ι) ∉ F ⊓ G} =
      {S : Finset ι | (S : Set ι) ∉ F} ∪ {S : Finset ι | (S : Set ι) ∉ G} := by
    ext S; simp only [Set.mem_ofPred_eq, Set.mem_union, LowerSet.mem_inf_iff]; tauto
  simp only [stanleyReisnerIdeal_def, hset, Set.image_union, Ideal.span_union]

/-- Indexed union De Morgan law: `stanleyReisnerIdeal R` maps `⨆` to `⨅`. -/
@[simp, grind =] theorem stanleyReisnerIdeal_iSup {κ : Sort*} (F : κ → LowerSet (Set ι)) :
    stanleyReisnerIdeal R (⨆ k, F k) = ⨅ k, stanleyReisnerIdeal R (F k) := by
  ext f; simp only [mem_stanleyReisnerIdeal_iff, LowerSet.mem_iSup_iff, not_exists, Ideal.mem_iInf]
  exact ⟨fun h k m hm ↦ h m hm k, fun h m hm k ↦ h k m hm⟩

/-- Over `[Nontrivial R]`, `squarefreeMonomial R S ∈ stanleyReisnerIdeal R F ↔ (S : Set ι) ∉ F`. -/
@[simp high, grind =] theorem squarefreeMonomial_mem_stanleyReisnerIdeal_iff [Nontrivial R]
    {F : LowerSet (Set ι)} {S : Finset ι} :
    squarefreeMonomial R S ∈ stanleyReisnerIdeal R F ↔ (S : Set ι) ∉ F := by
  rw [mem_stanleyReisnerIdeal_iff, support_squarefreeMonomial]; simp

/-- Over `[Nontrivial R]`, `squarefreeMonomial R S ∉ stanleyReisnerIdeal R F ↔ (S : Set ι) ∈ F`. -/
theorem squarefreeMonomial_notMem_stanleyReisnerIdeal_iff [Nontrivial R] {F : LowerSet (Set ι)}
    {S : Finset ι} : squarefreeMonomial R S ∉ stanleyReisnerIdeal R F ↔ (S : Set ι) ∈ F := by
  rw [squarefreeMonomial_mem_stanleyReisnerIdeal_iff, not_not]

/-- Over `[Nontrivial R]`, `stanleyReisnerIdeal R F = ⊤` iff `F = ⊥`. -/
@[simp, grind =] theorem stanleyReisnerIdeal_eq_top_iff [Nontrivial R] {F : LowerSet (Set ι)} :
    stanleyReisnerIdeal R F = ⊤ ↔ F = ⊥ := by
  rw [Ideal.eq_top_iff_one, ← squarefreeMonomial_empty R,
    squarefreeMonomial_mem_stanleyReisnerIdeal_iff, Finset.coe_empty, ← not_iff_not, not_not,
    LowerSet.empty_mem_iff_ne_bot]

/-- Coordinate variable-ideal intersection: `stanleyReisnerIdeal R F = ⨅ S ∈ F, span (X '' Sᶜ)`
(each factor prime under `[Nontrivial R] [NoZeroDivisors R]`). -/
theorem stanleyReisnerIdeal_eq_iInf_span_X_compl (F : LowerSet (Set ι)) :
    stanleyReisnerIdeal R F =
      ⨅ S ∈ F, Ideal.span (MvPolynomial.X '' Sᶜ : Set (MvPolynomial ι R)) := by
  ext f; simp only [mem_stanleyReisnerIdeal_iff, Ideal.mem_iInf,
    MvPolynomial.mem_ideal_span_X_image, Set.mem_compl_iff]
  refine ⟨fun hf S hS m hm ↦ ?_, fun hf m hm hmem ↦ ?_⟩
  · by_contra! hsub; refine hf m hm (F.lower (fun i hi ↦ ?_) hS)
    by_contra hiS; exact Finsupp.mem_support_iff.mp hi (hsub i hiS)
  · obtain ⟨i, hi, hmi⟩ := hf (m.support : Set ι) hmem m hm
    exact hi (Finsupp.mem_support_iff.mpr hmi)

end SquarefreeAndIdeal

section FaceRingAndRadical
variable (R : Type*) [CommRing R] {ι : Type*}

/-- Over any reduced commutative ring `R`, `stanleyReisnerIdeal R F` is a radical ideal. -/
theorem stanleyReisnerIdeal_isRadical [IsReduced R] (F : LowerSet (Set ι)) :
    (stanleyReisnerIdeal R F).IsRadical := by
  rintro f ⟨n, hfn⟩; rw [mem_stanleyReisnerIdeal_iff]; intro m hm hmem
  apply Finsupp.mem_support_iff.mp hm
  rw [← Ideal.mem_bot, ← nilradical_eq_bot_iff.mpr ‹IsReduced R›, nilradical_eq_sInf,
    Ideal.mem_sInf]; intro p hp
  have : p.IsPrime := hp; have : IsDomain (R ⧸ p) := Ideal.Quotient.isDomain p
  have hmap_pow : (map (Ideal.Quotient.mk p) f) ^ n ∈ stanleyReisnerIdeal (R ⧸ p) F := by
    rw [← map_pow, mem_stanleyReisnerIdeal_iff]
    exact fun d hd ↦ ((mem_stanleyReisnerIdeal_iff R).mp hfn) d (support_map_subset _ _ hd)
  have hdom_rad : (stanleyReisnerIdeal (R ⧸ p) F).IsRadical := by
    rw [stanleyReisnerIdeal_eq_iInf_span_X_compl]
    exact Ideal.isRadical_iInf _ fun S ↦
      Ideal.isRadical_iInf _ fun _ ↦ (span_X_image_isPrime Sᶜ).isRadical
  have hmap_mem := hdom_rad ⟨n, hmap_pow⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, ← notMem_support_iff]
  exact fun hm_quot ↦ ((mem_stanleyReisnerIdeal_iff (R ⧸ p)).mp hmap_mem) m hm_quot hmem

/-- Over `[IsReduced R]`, `(stanleyReisnerIdeal R F).radical = stanleyReisnerIdeal R F`. -/
@[simp] theorem radical_stanleyReisnerIdeal [IsReduced R] (F : LowerSet (Set ι)) :
    (stanleyReisnerIdeal R F).radical = stanleyReisnerIdeal R F :=
  (stanleyReisnerIdeal_isRadical R F).radical

/-- The Stanley–Reisner face ring `R[F] = MvPolynomial ι R ⧸ stanleyReisnerIdeal R F`. -/
abbrev StanleyReisnerRing (F : LowerSet (Set ι)) := MvPolynomial ι R ⧸ stanleyReisnerIdeal R F

/-- Canonical quotient `R`-algebra homomorphism `MvPolynomial ι R →ₐ[R] StanleyReisnerRing R F`. -/
noncomputable def stanleyReisnerMk (F : LowerSet (Set ι)) :
    MvPolynomial ι R →ₐ[R] StanleyReisnerRing R F := Ideal.Quotient.mkₐ R (stanleyReisnerIdeal R F)

/-- Definitional unfolding of `MvPolynomial.stanleyReisnerMk`. -/
lemma stanleyReisnerMk_def (F : LowerSet (Set ι)) :
    stanleyReisnerMk R F = Ideal.Quotient.mkₐ R (stanleyReisnerIdeal R F) := (rfl)

/-- The `i`-th coordinate generator residue class in `StanleyReisnerRing R F`. -/
noncomputable def stanleyReisnerVar (F : LowerSet (Set ι)) (i : ι) : StanleyReisnerRing R F :=
  stanleyReisnerMk R F (X i)

/-- Definitional unfolding of `MvPolynomial.stanleyReisnerVar`. -/
lemma stanleyReisnerVar_def (F : LowerSet (Set ι)) (i : ι) :
    stanleyReisnerVar R F i = stanleyReisnerMk R F (X i) := (rfl)

/-- `stanleyReisnerMk R F` maps `X i` to `stanleyReisnerVar R F i`. -/
@[simp, grind =] lemma stanleyReisnerMk_X (F : LowerSet (Set ι)) (i : ι) :
    stanleyReisnerMk R F (X i) = stanleyReisnerVar R F i := (rfl)

private lemma quotientEquivAlgOfEq_stanleyReisnerVar {F G : LowerSet (Set ι)} (h : F = G) (i : ι) :
    Ideal.quotientEquivAlgOfEq R (congrArg (stanleyReisnerIdeal R) h) (stanleyReisnerVar R F i) =
      stanleyReisnerVar R G i := by
  rw [stanleyReisnerVar_def, stanleyReisnerMk_def, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.quotientEquivAlgOfEq_mk, ← Ideal.Quotient.mkₐ_eq_mk R, ← stanleyReisnerMk_def,
    ← stanleyReisnerVar_def]

/-- Over any commutative ring `R`, `stanleyReisnerMk R F` is surjective. -/
theorem stanleyReisnerMk_surjective (F : LowerSet (Set ι)) :
    Function.Surjective (stanleyReisnerMk R F) := Ideal.Quotient.mk_surjective

/-- Membership in `stanleyReisnerIdeal R F` is equivalent to vanishing under `stanleyReisnerMk`. -/
@[simp, grind =] theorem stanleyReisnerMk_eq_zero_iff {F : LowerSet (Set ι)}
    {f : MvPolynomial ι R} :
    stanleyReisnerMk R F f = 0 ↔ f ∈ stanleyReisnerIdeal R F := Ideal.Quotient.eq_zero_iff_mem

/-- For `(S : Set ι) ∉ F`, `stanleyReisnerMk R F (squarefreeMonomial R S) = 0`. -/
theorem stanleyReisnerMk_squarefreeMonomial_eq_zero {F : LowerSet (Set ι)} {S : Finset ι}
    (hS : (S : Set ι) ∉ F) : stanleyReisnerMk R F (squarefreeMonomial R S) = 0 :=
  (stanleyReisnerMk_eq_zero_iff R).mpr (squarefreeMonomial_mem_stanleyReisnerIdeal R hS)

/-- Over `[IsReduced R]`, `StanleyReisnerRing R F` is reduced. -/
instance instIsReducedStanleyReisnerRing [IsReduced R] (F : LowerSet (Set ι)) :
    IsReduced (StanleyReisnerRing R F) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (stanleyReisnerIdeal_isRadical R F)

/-- Over `[Nontrivial R]`, `StanleyReisnerRing R F` is nontrivial iff `F ≠ ⊥`. -/
@[grind =] theorem nontrivial_stanleyReisnerRing_iff [Nontrivial R] {F : LowerSet (Set ι)} :
    Nontrivial (StanleyReisnerRing R F) ↔ F ≠ ⊥ := by
  rw [Ideal.Quotient.nontrivial_iff, ne_eq, stanleyReisnerIdeal_eq_top_iff]

/-- Vanishing criterion on `stanleyReisnerIdeal R F` for an `R`-algebra homomorphism. -/
theorem algHom_eq_zero_of_mem_stanleyReisnerIdeal {A : Type*} [Semiring A] [Algebra R A]
    {F : LowerSet (Set ι)} (φ : MvPolynomial ι R →ₐ[R] A)
    (hφ : ∀ S : Finset ι, (S : Set ι) ∉ F → φ (squarefreeMonomial R S) = 0)
    {p : MvPolynomial ι R} (hp : p ∈ stanleyReisnerIdeal R F) : φ p = 0 := by
  rw [stanleyReisnerIdeal_def] at hp
  refine Submodule.span_induction ?_ (map_zero φ)
    (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
    (fun c x _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) hp
  rintro _ ⟨S, hS, rfl⟩; exact hφ S hS

/-- Surjective `R`-algebra map `StanleyReisnerRing R G →ₐ[R] StanleyReisnerRing R F` for `F ≤ G`. -/
noncomputable def stanleyReisnerFactor {F G : LowerSet (Set ι)} (hFG : F ≤ G) :
    StanleyReisnerRing R G →ₐ[R] StanleyReisnerRing R F :=
  Ideal.Quotient.factorₐ R (stanleyReisnerIdeal_anti R hFG)

/-- Definitional unfolding of `MvPolynomial.stanleyReisnerFactor`. -/
lemma stanleyReisnerFactor_def {F G : LowerSet (Set ι)} (hFG : F ≤ G) :
    stanleyReisnerFactor R hFG = Ideal.Quotient.factorₐ R (stanleyReisnerIdeal_anti R hFG) := (rfl)

/-- Action of `stanleyReisnerFactor R hFG` on quotient images `stanleyReisnerMk R G f`. -/
@[simp, grind =] lemma stanleyReisnerFactor_mk {F G : LowerSet (Set ι)} (hFG : F ≤ G)
    (f : MvPolynomial ι R) :
    stanleyReisnerFactor R hFG (stanleyReisnerMk R G f) = stanleyReisnerMk R F f :=
  Ideal.Quotient.factor_mk (stanleyReisnerIdeal_anti R hFG) f

/-- Action of `stanleyReisnerFactor R hFG` on coordinate generators `stanleyReisnerVar R G i`. -/
@[simp, grind =] lemma stanleyReisnerFactor_var {F G : LowerSet (Set ι)} (hFG : F ≤ G) (i : ι) :
    stanleyReisnerFactor R hFG (stanleyReisnerVar R G i) = stanleyReisnerVar R F i :=
  stanleyReisnerFactor_mk R hFG (MvPolynomial.X i)

/-- `stanleyReisnerFactor R hFG` is surjective for every inclusion `F ≤ G`. -/
theorem stanleyReisnerFactor_surjective {F G : LowerSet (Set ι)} (hFG : F ≤ G) :
    Function.Surjective (stanleyReisnerFactor R hFG) := fun x ↦
  let ⟨f, hf⟩ := stanleyReisnerMk_surjective R F x
  ⟨stanleyReisnerMk R G f, hf ▸ stanleyReisnerFactor_mk R hFG f⟩

/-- `stanleyReisnerFactor` on a reflexive inclusion `F ≤ F` is the identity algebra map. -/
@[simp] theorem stanleyReisnerFactor_refl (F : LowerSet (Set ι)) :
    stanleyReisnerFactor R (le_refl F) = AlgHom.id R (StanleyReisnerRing R F) :=
  Ideal.Quotient.algHom_ext R <| algHom_ext fun i ↦ stanleyReisnerFactor_var R (le_refl F) i

/-- Composition of two `stanleyReisnerFactor` maps agrees with `stanleyReisnerFactor` for
transitivity. -/
@[simp] theorem stanleyReisnerFactor_comp {F G H : LowerSet (Set ι)} (hFG : F ≤ G) (hGH : G ≤ H) :
    (stanleyReisnerFactor R hFG).comp (stanleyReisnerFactor R hGH) =
      stanleyReisnerFactor R (hFG.trans hGH) :=
  Ideal.Quotient.algHom_ext R <| algHom_ext fun _ ↦ by simp [← stanleyReisnerMk_def]

end FaceRingAndRadical

section SumJoinTensor
variable (R : Type*) [CommRing R] {α β : Type*}

private lemma liftₐ_stanleyReisnerVar {A : Type*} [Semiring A] [Algebra R A] {ι : Type*}
    {F : LowerSet (Set ι)} (φ : MvPolynomial ι R →ₐ[R] A)
    (hφ : ∀ p ∈ stanleyReisnerIdeal R F, φ p = 0) (i : ι) :
    Ideal.Quotient.liftₐ (stanleyReisnerIdeal R F) φ hφ (stanleyReisnerVar R F i) = φ (X i) := by
  rw [stanleyReisnerVar_def, stanleyReisnerMk_def, ← AlgHom.comp_apply, Ideal.Quotient.liftₐ_comp]

private lemma vanish_embed {ι κ : Type*} {F : LowerSet (Set ι)} {J : LowerSet (Set κ)} (e : ι ↪ κ)
    (he : ∀ S : Finset ι, (S : Set ι) ∉ F → ((S.map e : Finset κ) : Set κ) ∉ J)
    {p : MvPolynomial ι R} (hp : p ∈ stanleyReisnerIdeal R F) :
    aeval (fun i ↦ stanleyReisnerVar R J (e i)) p = 0 := by
  refine algHom_eq_zero_of_mem_stanleyReisnerIdeal R _ (fun S hS ↦ ?_) hp
  rw [squarefreeMonomial_def, map_prod]; simp only [aeval_X, stanleyReisnerVar_def, ← map_prod]
  rw [show (∏ i ∈ S, (X (e i) : MvPolynomial κ R)) = squarefreeMonomial R (S.map e) from
    (Finset.prod_map S e _).symm]; exact stanleyReisnerMk_squarefreeMonomial_eq_zero R (he S hS)

private lemma inl_aeval_eq_zero (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    ∀ p ∈ stanleyReisnerIdeal R F,
      aeval (fun i ↦ stanleyReisnerVar R (F.sumJoin G) (Sum.inl i)) p = 0 := fun _ hp ↦
  vanish_embed R ⟨Sum.inl, Sum.inl_injective⟩ (fun S hS hmem ↦
    hS (by simpa [Set.preimage_image_eq _ Sum.inl_injective] using
      (LowerSet.mem_sumJoin_iff.mp hmem).1)) hp

private lemma inr_aeval_eq_zero (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    ∀ p ∈ stanleyReisnerIdeal R G,
      aeval (fun j ↦ stanleyReisnerVar R (F.sumJoin G) (Sum.inr j)) p = 0 := fun _ hp ↦
  vanish_embed R ⟨Sum.inr, Sum.inr_injective⟩ (fun S hS hmem ↦
    hS (by simpa [Set.preimage_image_eq _ Sum.inr_injective] using
      (LowerSet.mem_sumJoin_iff.mp hmem).2)) hp

/-- Left `R`-algebra map `StanleyReisnerRing R F →ₐ[R] StanleyReisnerRing R (F.sumJoin G)`. -/
noncomputable def stanleyReisnerInl (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    StanleyReisnerRing R F →ₐ[R] StanleyReisnerRing R (F.sumJoin G) :=
  Ideal.Quotient.liftₐ (stanleyReisnerIdeal R F)
    (aeval (fun i ↦ stanleyReisnerVar R (F.sumJoin G) (Sum.inl i))) (inl_aeval_eq_zero R F G)

/-- Definitional unfolding of `MvPolynomial.stanleyReisnerInl`. -/
lemma stanleyReisnerInl_def (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    stanleyReisnerInl R F G = Ideal.Quotient.liftₐ (stanleyReisnerIdeal R F)
      (aeval (fun i ↦ stanleyReisnerVar R (F.sumJoin G) (Sum.inl i)))
      (by exact inl_aeval_eq_zero R F G) := (rfl)

/-- Right `R`-algebra map `StanleyReisnerRing R G →ₐ[R] StanleyReisnerRing R (F.sumJoin G)`. -/
noncomputable def stanleyReisnerInr (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    StanleyReisnerRing R G →ₐ[R] StanleyReisnerRing R (F.sumJoin G) :=
  Ideal.Quotient.liftₐ (stanleyReisnerIdeal R G)
    (aeval (fun j ↦ stanleyReisnerVar R (F.sumJoin G) (Sum.inr j))) (inr_aeval_eq_zero R F G)

/-- Definitional unfolding of `MvPolynomial.stanleyReisnerInr`. -/
lemma stanleyReisnerInr_def (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    stanleyReisnerInr R F G = Ideal.Quotient.liftₐ (stanleyReisnerIdeal R G)
      (aeval (fun j ↦ stanleyReisnerVar R (F.sumJoin G) (Sum.inr j)))
      (by exact inr_aeval_eq_zero R F G) := (rfl)

/-- Action of `stanleyReisnerInl R F G` on coordinate generators `stanleyReisnerVar R F i`. -/
@[simp, grind =] lemma stanleyReisnerInl_var (F : LowerSet (Set α)) (G : LowerSet (Set β)) (i : α) :
    stanleyReisnerInl R F G (stanleyReisnerVar R F i) =
      stanleyReisnerVar R (F.sumJoin G) (Sum.inl i) := by
  rw [stanleyReisnerInl_def, liftₐ_stanleyReisnerVar, aeval_X]

/-- Action of `stanleyReisnerInr R F G` on coordinate generators `stanleyReisnerVar R G j`. -/
@[simp, grind =] lemma stanleyReisnerInr_var (F : LowerSet (Set α)) (G : LowerSet (Set β)) (j : β) :
    stanleyReisnerInr R F G (stanleyReisnerVar R G j) =
      stanleyReisnerVar R (F.sumJoin G) (Sum.inr j) := by
  rw [stanleyReisnerInr_def, liftₐ_stanleyReisnerVar, aeval_X]

private noncomputable abbrev sumJoinEval (F : LowerSet (Set α)) (G : LowerSet (Set β)) :=
  aeval (R := R) (Sum.elim
    (fun i ↦ Algebra.TensorProduct.includeLeft (R := R) (S := R)
      (B := StanleyReisnerRing R G) (stanleyReisnerVar R F i))
    (fun j ↦ Algebra.TensorProduct.includeRight (R := R)
      (A := StanleyReisnerRing R F) (stanleyReisnerVar R G j)))

private lemma sumJoinEval_squarefreeMonomial (F : LowerSet (Set α)) (G : LowerSet (Set β))
    (S : Finset (α ⊕ β)) : sumJoinEval R F G (squarefreeMonomial R S) =
      TensorProduct.tmul R (stanleyReisnerMk R F (squarefreeMonomial R S.toLeft))
        (stanleyReisnerMk R G (squarefreeMonomial R S.toRight)) := by
  classical induction S using Finset.induction with
  | empty =>
    simp [show (∅ : Finset (α ⊕ β)).toLeft = ∅ by ext; simp,
      show (∅ : Finset (α ⊕ β)).toRight = ∅ by ext; simp, Algebra.TensorProduct.one_def]
  | insert x s hx ih =>
    rw [squarefreeMonomial_insert R hx, map_mul, ih, aeval_X]; cases x with
    | inl a => simp [Finset.toLeft_insert_inl, Finset.toRight_insert_inl,
        squarefreeMonomial_insert R (by simpa using hx : a ∉ s.toLeft),
        Algebra.TensorProduct.tmul_mul_tmul]
    | inr b => simp [Finset.toLeft_insert_inr, Finset.toRight_insert_inr,
        squarefreeMonomial_insert R (by simpa using hx : b ∉ s.toRight),
        Algebra.TensorProduct.tmul_mul_tmul]

private lemma sumJoinEval_eq_zero (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    ∀ p ∈ stanleyReisnerIdeal R (F.sumJoin G), sumJoinEval R F G p = 0 := fun _ hp ↦
  algHom_eq_zero_of_mem_stanleyReisnerIdeal R _ (fun S hS ↦ by
    rw [sumJoinEval_squarefreeMonomial]
    rcases not_and_or.mp (mt LowerSet.mem_sumJoin_iff.mpr hS) with hFl | hGr
    · rw [stanleyReisnerMk_squarefreeMonomial_eq_zero R (S := S.toLeft)
        (by rwa [show (S.toLeft : Set α) = Sum.inl ⁻¹' (S : Set (α ⊕ β)) by ext; simp]),
        TensorProduct.zero_tmul]
    · rw [stanleyReisnerMk_squarefreeMonomial_eq_zero R (S := S.toRight)
        (by rwa [show (S.toRight : Set β) = Sum.inr ⁻¹' (S : Set (α ⊕ β)) by ext; simp]),
        TensorProduct.tmul_zero]) hp

private noncomputable def stanleyReisnerSumJoinToTensor (F : LowerSet (Set α))
    (G : LowerSet (Set β)) : StanleyReisnerRing R (F.sumJoin G) →ₐ[R]
      TensorProduct R (StanleyReisnerRing R F) (StanleyReisnerRing R G) :=
  Ideal.Quotient.liftₐ (stanleyReisnerIdeal R (F.sumJoin G)) (sumJoinEval R F G)
    (sumJoinEval_eq_zero R F G)

private lemma stanleyReisnerSumJoinToTensor_var_inl (F : LowerSet (Set α)) (G : LowerSet (Set β))
    (i : α) : stanleyReisnerSumJoinToTensor R F G (stanleyReisnerVar R (F.sumJoin G) (Sum.inl i)) =
      Algebra.TensorProduct.includeLeft (S := R) (stanleyReisnerVar R F i) := by
  rw [stanleyReisnerSumJoinToTensor, liftₐ_stanleyReisnerVar, aeval_X, Sum.elim_inl]

private lemma stanleyReisnerSumJoinToTensor_var_inr (F : LowerSet (Set α)) (G : LowerSet (Set β))
    (j : β) : stanleyReisnerSumJoinToTensor R F G (stanleyReisnerVar R (F.sumJoin G) (Sum.inr j)) =
      Algebra.TensorProduct.includeRight (stanleyReisnerVar R G j) := by
  rw [stanleyReisnerSumJoinToTensor, liftₐ_stanleyReisnerVar, aeval_X, Sum.elim_inr]

/-- `R`-algebra isomorphism of `StanleyReisnerRing R (F.sumJoin G)` with the tensor product. -/
noncomputable def stanleyReisnerSumJoinAlgEquiv (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    StanleyReisnerRing R (F.sumJoin G) ≃ₐ[R]
      TensorProduct R (StanleyReisnerRing R F) (StanleyReisnerRing R G) :=
  AlgEquiv.ofAlgHom (stanleyReisnerSumJoinToTensor R F G)
    (Algebra.TensorProduct.productMap (stanleyReisnerInl R F G) (stanleyReisnerInr R F G))
    (Algebra.TensorProduct.ext
      (Ideal.Quotient.algHom_ext R <| algHom_ext fun _ ↦ by
        simp [AlgHom.comp_apply, ← stanleyReisnerMk_def, stanleyReisnerSumJoinToTensor_var_inl])
      (Ideal.Quotient.algHom_ext R <| algHom_ext fun _ ↦ by
        simp [AlgHom.comp_apply, ← stanleyReisnerMk_def, stanleyReisnerSumJoinToTensor_var_inr]))
    (Ideal.Quotient.algHom_ext R <| algHom_ext fun
      | Sum.inl _ => by
        simp [AlgHom.comp_apply, ← stanleyReisnerMk_def, stanleyReisnerSumJoinToTensor_var_inl]
      | Sum.inr _ => by
        simp [AlgHom.comp_apply, ← stanleyReisnerMk_def, stanleyReisnerSumJoinToTensor_var_inr])

/-- Definitional unfolding of `(stanleyReisnerSumJoinAlgEquiv R F G).toAlgHom`. -/
lemma stanleyReisnerSumJoinAlgEquiv_def (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    (stanleyReisnerSumJoinAlgEquiv R F G).toAlgHom =
      Ideal.Quotient.liftₐ (stanleyReisnerIdeal R (F.sumJoin G))
        (aeval (R := R) (Sum.elim
          (fun i ↦ Algebra.TensorProduct.includeLeft (S := R) (stanleyReisnerVar R F i))
          (fun j ↦ Algebra.TensorProduct.includeRight (stanleyReisnerVar R G j))))
        (by exact sumJoinEval_eq_zero R F G) := (rfl)

/-- Action of `stanleyReisnerSumJoinAlgEquiv R F G` on left coordinate generators. -/
@[simp, grind =] lemma stanleyReisnerSumJoinAlgEquiv_var_inl (F : LowerSet (Set α))
    (G : LowerSet (Set β)) (i : α) :
    stanleyReisnerSumJoinAlgEquiv R F G (stanleyReisnerVar R (F.sumJoin G) (Sum.inl i)) =
      Algebra.TensorProduct.includeLeft (S := R) (stanleyReisnerVar R F i) :=
  stanleyReisnerSumJoinToTensor_var_inl R F G i

/-- Action of `stanleyReisnerSumJoinAlgEquiv R F G` on right coordinate generators. -/
@[simp, grind =] lemma stanleyReisnerSumJoinAlgEquiv_var_inr (F : LowerSet (Set α))
    (G : LowerSet (Set β)) (j : β) :
    stanleyReisnerSumJoinAlgEquiv R F G (stanleyReisnerVar R (F.sumJoin G) (Sum.inr j)) =
      Algebra.TensorProduct.includeRight (stanleyReisnerVar R G j) :=
  stanleyReisnerSumJoinToTensor_var_inr R F G j

/-- Action of `(stanleyReisnerSumJoinAlgEquiv R F G).symm` on pure tensors `x ⊗ₜ[R] y`. -/
@[simp, grind =] lemma stanleyReisnerSumJoinAlgEquiv_symm_tmul (F : LowerSet (Set α))
    (G : LowerSet (Set β)) (x : StanleyReisnerRing R F) (y : StanleyReisnerRing R G) :
    (stanleyReisnerSumJoinAlgEquiv R F G).symm (TensorProduct.tmul R x y) =
      stanleyReisnerInl R F G x * stanleyReisnerInr R F G y := (rfl)

/-- `(stanleyReisnerSumJoinAlgEquiv R F G).symm (includeLeft x) = stanleyReisnerInl R F G x`. -/
@[grind =] lemma stanleyReisnerSumJoinAlgEquiv_symm_includeLeft (F : LowerSet (Set α))
    (G : LowerSet (Set β)) (x : StanleyReisnerRing R F) :
    (stanleyReisnerSumJoinAlgEquiv R F G).symm (Algebra.TensorProduct.includeLeft (S := R) x) =
      stanleyReisnerInl R F G x := Algebra.TensorProduct.productMap_left_apply _ _ x

/-- `(stanleyReisnerSumJoinAlgEquiv R F G).symm (includeRight y) = stanleyReisnerInr R F G y`. -/
@[grind =] lemma stanleyReisnerSumJoinAlgEquiv_symm_includeRight (F : LowerSet (Set α))
    (G : LowerSet (Set β)) (y : StanleyReisnerRing R G) :
    (stanleyReisnerSumJoinAlgEquiv R F G).symm (Algebra.TensorProduct.includeRight y) =
      stanleyReisnerInr R F G y := Algebra.TensorProduct.productMap_right_apply _ _ y

end SumJoinTensor

end MvPolynomial

namespace PreAbstractSimplicialComplex
section StanleyReisner
variable {ι : Type*}

/-- Stanley–Reisner ideal `MvPolynomial.stanleyReisnerIdeal R K.faceIdeal` of `K`. -/
noncomputable def stanleyReisnerIdeal (K : PreAbstractSimplicialComplex ι) (R : Type*)
    [CommSemiring R] : Ideal (MvPolynomial ι R) := MvPolynomial.stanleyReisnerIdeal R K.faceIdeal

/-- Definitional unfolding of `PreAbstractSimplicialComplex.stanleyReisnerIdeal`. -/
lemma stanleyReisnerIdeal_def (K : PreAbstractSimplicialComplex ι) (R : Type*) [CommSemiring R] :
    K.stanleyReisnerIdeal R = MvPolynomial.stanleyReisnerIdeal R K.faceIdeal := (rfl)

/-- Monomial support criterion for membership in `PreAbstractSimplicialComplex.stanleyReisnerIdeal`.
-/
@[grind =] theorem mem_stanleyReisnerIdeal_iff {K : PreAbstractSimplicialComplex ι}
    {R : Type*} [CommSemiring R] {f : MvPolynomial ι R} :
    f ∈ K.stanleyReisnerIdeal R ↔ ∀ m ∈ f.support, m.support.Nonempty ∧ m.support ∉ K := by
  rw [stanleyReisnerIdeal_def, MvPolynomial.mem_stanleyReisnerIdeal_iff]
  refine forall₂_congr fun m _ ↦ by
    rw [coe_mem_faceIdeal_iff, not_or, ← ne_eq, ← Finset.nonempty_iff_ne_empty]

/-- Over `[Nontrivial R]`, `L.stanleyReisnerIdeal R ≤ K.stanleyReisnerIdeal R ↔ K ≤ L`. -/
@[simp, grind =] theorem stanleyReisnerIdeal_le_stanleyReisnerIdeal_iff
    {K L : PreAbstractSimplicialComplex ι} (R : Type*) [CommSemiring R] [Nontrivial R] :
    L.stanleyReisnerIdeal R ≤ K.stanleyReisnerIdeal R ↔ K ≤ L := by
  refine ⟨fun h σ hσK ↦ ?_, fun hKL ↦ MvPolynomial.stanleyReisnerIdeal_anti R (faceIdeal_mono hKL)⟩
  have hnotK : MvPolynomial.squarefreeMonomial R σ ∉ K.stanleyReisnerIdeal R := by
    rw [stanleyReisnerIdeal_def, MvPolynomial.squarefreeMonomial_notMem_stanleyReisnerIdeal_iff,
      coe_mem_faceIdeal_iff]; exact Or.inr hσK
  have hnotL : MvPolynomial.squarefreeMonomial R σ ∉ L.stanleyReisnerIdeal R :=
    fun hmem ↦ hnotK (h hmem)
  rw [stanleyReisnerIdeal_def, MvPolynomial.squarefreeMonomial_notMem_stanleyReisnerIdeal_iff,
    coe_mem_faceIdeal_iff] at hnotL
  exact hnotL.resolve_left (K.isRelLowerSet_faces hσK).1.ne_empty

/-- Over `[CommSemiring R] [Nontrivial R]`, `stanleyReisnerIdeal` is injective on precomplexes. -/
@[simp, grind =] theorem stanleyReisnerIdeal_inj {K L : PreAbstractSimplicialComplex ι}
    (R : Type*) [CommSemiring R] [Nontrivial R] :
    K.stanleyReisnerIdeal R = L.stanleyReisnerIdeal R ↔ K = L :=
  ⟨fun h ↦ le_antisymm ((stanleyReisnerIdeal_le_stanleyReisnerIdeal_iff R).mp h.ge)
      ((stanleyReisnerIdeal_le_stanleyReisnerIdeal_iff R).mp h.le), fun h ↦ h ▸ rfl⟩

/-- The Stanley–Reisner face ring `R[K]` of `K : PreAbstractSimplicialComplex ι` over `R`. -/
abbrev StanleyReisnerRing (K : PreAbstractSimplicialComplex ι) (R : Type*) [CommRing R] :=
  MvPolynomial.StanleyReisnerRing R K.faceIdeal

/-- `K.StanleyReisnerRing R` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivialStanleyReisnerRing (K : PreAbstractSimplicialComplex ι) (R : Type*)
    [CommRing R] [Nontrivial R] : Nontrivial (K.StanleyReisnerRing R) :=
  (MvPolynomial.nontrivial_stanleyReisnerRing_iff R).mpr K.faceIdeal_ne_bot

/-- `R`-algebra isomorphism of `(K.join L).StanleyReisnerRing R` with the tensor product. -/
noncomputable def stanleyReisnerJoinAlgEquiv {α β : Type*} (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β) (R : Type*) [CommRing R] :
    (K.join L).StanleyReisnerRing R ≃ₐ[R]
      TensorProduct R (K.StanleyReisnerRing R) (L.StanleyReisnerRing R) :=
  (Ideal.quotientEquivAlgOfEq R
    (congrArg (MvPolynomial.stanleyReisnerIdeal R) (faceIdeal_join K L))).trans
    (MvPolynomial.stanleyReisnerSumJoinAlgEquiv R K.faceIdeal L.faceIdeal)

/-- Definitional unfolding of `PreAbstractSimplicialComplex.stanleyReisnerJoinAlgEquiv`. -/
lemma stanleyReisnerJoinAlgEquiv_def {α β : Type*} (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β) (R : Type*) [CommRing R] :
    K.stanleyReisnerJoinAlgEquiv L R =
      (Ideal.quotientEquivAlgOfEq R
        (congrArg (MvPolynomial.stanleyReisnerIdeal R) (faceIdeal_join K L))).trans
        (MvPolynomial.stanleyReisnerSumJoinAlgEquiv R K.faceIdeal L.faceIdeal) := (rfl)

/-- Action of `PreAbstractSimplicialComplex.stanleyReisnerJoinAlgEquiv` on left generators. -/
@[simp, grind =] lemma stanleyReisnerJoinAlgEquiv_var_inl {α β : Type*}
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β)
    (R : Type*) [CommRing R] (i : α) :
    K.stanleyReisnerJoinAlgEquiv L R
      (MvPolynomial.stanleyReisnerVar R (K.join L).faceIdeal (Sum.inl i)) =
      Algebra.TensorProduct.includeLeft (S := R)
        (MvPolynomial.stanleyReisnerVar R K.faceIdeal i) := by
  rw [stanleyReisnerJoinAlgEquiv_def, AlgEquiv.trans_apply,
    MvPolynomial.quotientEquivAlgOfEq_stanleyReisnerVar R (faceIdeal_join K L)]
  exact MvPolynomial.stanleyReisnerSumJoinAlgEquiv_var_inl R K.faceIdeal L.faceIdeal i

/-- Action of `PreAbstractSimplicialComplex.stanleyReisnerJoinAlgEquiv` on right generators. -/
@[simp, grind =] lemma stanleyReisnerJoinAlgEquiv_var_inr {α β : Type*}
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β)
    (R : Type*) [CommRing R] (j : β) :
    K.stanleyReisnerJoinAlgEquiv L R
      (MvPolynomial.stanleyReisnerVar R (K.join L).faceIdeal (Sum.inr j)) =
      Algebra.TensorProduct.includeRight (MvPolynomial.stanleyReisnerVar R L.faceIdeal j) := by
  rw [stanleyReisnerJoinAlgEquiv_def, AlgEquiv.trans_apply,
    MvPolynomial.quotientEquivAlgOfEq_stanleyReisnerVar R (faceIdeal_join K L)]
  exact MvPolynomial.stanleyReisnerSumJoinAlgEquiv_var_inr R K.faceIdeal L.faceIdeal j

/-- Action of `(PreAbstractSimplicialComplex.stanleyReisnerJoinAlgEquiv K L R).symm` on pure
tensors. -/
@[simp, grind =] lemma stanleyReisnerJoinAlgEquiv_symm_tmul {α β : Type*}
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β)
    (R : Type*) [CommRing R] (x : K.StanleyReisnerRing R) (y : L.StanleyReisnerRing R) :
    (K.stanleyReisnerJoinAlgEquiv L R).symm (TensorProduct.tmul R x y) =
      Ideal.quotientEquivAlgOfEq R
        (congrArg (MvPolynomial.stanleyReisnerIdeal R) (faceIdeal_join K L).symm)
        (MvPolynomial.stanleyReisnerInl R K.faceIdeal L.faceIdeal x *
          MvPolynomial.stanleyReisnerInr R K.faceIdeal L.faceIdeal y) := by
  rw [stanleyReisnerJoinAlgEquiv_def, AlgEquiv.symm_trans_apply,
    MvPolynomial.stanleyReisnerSumJoinAlgEquiv_symm_tmul, Ideal.quotientEquivAlgOfEq_symm]

end StanleyReisner
end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

section StanleyReisnerAndFlag
variable {ι : Type*}

/-- Stanley–Reisner ideal `MvPolynomial.stanleyReisnerIdeal R K.faceIdeal` of `K`. -/
noncomputable def stanleyReisnerIdeal (K : AbstractSimplicialComplex ι) (R : Type*)
    [CommSemiring R] : Ideal (MvPolynomial ι R) := MvPolynomial.stanleyReisnerIdeal R K.faceIdeal

/-- Definitional unfolding of `AbstractSimplicialComplex.stanleyReisnerIdeal`. -/
lemma stanleyReisnerIdeal_def (K : AbstractSimplicialComplex ι) (R : Type*) [CommSemiring R] :
    K.stanleyReisnerIdeal R = MvPolynomial.stanleyReisnerIdeal R K.faceIdeal := (rfl)

/-- Coercion to `PreAbstractSimplicialComplex` preserves `stanleyReisnerIdeal`. -/
@[simp] lemma toPreAbstractSimplicialComplex_stanleyReisnerIdeal
    (K : AbstractSimplicialComplex ι) (R : Type*) [CommSemiring R] :
    K.toPreAbstractSimplicialComplex.stanleyReisnerIdeal R = K.stanleyReisnerIdeal R := (rfl)

/-- Monomial support criterion for membership in `AbstractSimplicialComplex.stanleyReisnerIdeal`.
-/
@[grind =] theorem mem_stanleyReisnerIdeal_iff {K : AbstractSimplicialComplex ι}
    {R : Type*} [CommSemiring R] {f : MvPolynomial ι R} :
    f ∈ K.stanleyReisnerIdeal R ↔ ∀ m ∈ f.support, m.support.Nonempty ∧ m.support ∉ K :=
  K.toPreAbstractSimplicialComplex.mem_stanleyReisnerIdeal_iff

/-- Over `[Nontrivial R]`, `L.stanleyReisnerIdeal R ≤ K.stanleyReisnerIdeal R ↔ K ≤ L`. -/
@[simp, grind =] theorem stanleyReisnerIdeal_le_stanleyReisnerIdeal_iff
    {K L : AbstractSimplicialComplex ι} (R : Type*) [CommSemiring R] [Nontrivial R] :
    L.stanleyReisnerIdeal R ≤ K.stanleyReisnerIdeal R ↔ K ≤ L :=
  PreAbstractSimplicialComplex.stanleyReisnerIdeal_le_stanleyReisnerIdeal_iff R

/-- Over `[CommSemiring R] [Nontrivial R]`, `stanleyReisnerIdeal` is injective on complexes. -/
@[simp, grind =] theorem stanleyReisnerIdeal_inj {K L : AbstractSimplicialComplex ι}
    (R : Type*) [CommSemiring R] [Nontrivial R] :
    K.stanleyReisnerIdeal R = L.stanleyReisnerIdeal R ↔ K = L :=
  ⟨fun h ↦ toPreAbstractSimplicialComplex_injective
      ((PreAbstractSimplicialComplex.stanleyReisnerIdeal_inj R).mp h), fun h ↦ h ▸ rfl⟩

/-- Quadratic Stanley–Reisner characterization of flag complexes: over a nontrivial commutative
semiring `R`, `K` is flag iff `K.stanleyReisnerIdeal R` is spanned by two-element non-faces. -/
theorem isFlag_iff_stanleyReisnerIdeal_eq_span_card_two {K : AbstractSimplicialComplex ι}
    (R : Type*) [CommSemiring R] [Nontrivial R] :
    K.IsFlag ↔ K.stanleyReisnerIdeal R =
      Ideal.span ((MvPolynomial.squarefreeMonomial R) '' {τ : Finset ι | τ.card = 2 ∧ τ ∉ K}) := by
  have hle : Ideal.span ((MvPolynomial.squarefreeMonomial R) ''
      {τ : Finset ι | τ.card = 2 ∧ τ ∉ K}) ≤ K.stanleyReisnerIdeal R := by
    rw [Ideal.span_le]; rintro _ ⟨τ, ⟨hcard, hnotK⟩, rfl⟩
    refine MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal R
      (coe_mem_faceIdeal_iff.not.mpr (not_or.mpr ⟨(Finset.card_pos.mp (by omega)).ne_empty, hnotK⟩))
  refine ⟨fun hflag ↦ le_antisymm ?_ hle, fun heq ↦ isFlag_iff.mpr fun σ hσ h2 ↦ ?_⟩
  · rw [stanleyReisnerIdeal_def, MvPolynomial.stanleyReisnerIdeal_eq_span_isMinimalNonFace,
      Ideal.span_le]; rintro _ ⟨S, hSmin, rfl⟩
    exact Ideal.subset_span ⟨S, ⟨isFlag_iff_card_eq_two_of_isMinimalNonFace.mp hflag hSmin,
      (isMinimalNonFace_iff.mp hSmin).2.1⟩, rfl⟩
  · by_contra hσK
    have hmem : MvPolynomial.squarefreeMonomial R σ ∈ Ideal.span
        ((MvPolynomial.squarefreeMonomial R) '' {τ : Finset ι | τ.card = 2 ∧ τ ∉ K}) := by
      rw [← heq, stanleyReisnerIdeal_def,
        MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal_iff, coe_mem_faceIdeal_iff, not_or]
      exact ⟨hσ.ne_empty, hσK⟩
    rw [MvPolynomial.image_squarefreeMonomial, MvPolynomial.mem_ideal_span_monomial_image,
      MvPolynomial.support_squarefreeMonomial] at hmem
    obtain ⟨_, ⟨τ, ⟨hτcard, hτnotK⟩, rfl⟩, hle_exp⟩ := hmem _ (Finset.mem_singleton_self _)
    have hsub : (τ : Set ι) ⊆ (σ : Set ι) := by
      simpa [MvPolynomial.support_finset_sum_single_one] using
        MvPolynomial.finset_sum_single_one_le_iff.mp hle_exp
    exact hτnotK (h2 (Finset.coe_subset.mp hsub) hτcard)

/-- The Stanley–Reisner face ring `R[K]` of `K : AbstractSimplicialComplex ι` over `R`. -/
abbrev StanleyReisnerRing (K : AbstractSimplicialComplex ι) (R : Type*) [CommRing R] :=
  MvPolynomial.StanleyReisnerRing R K.faceIdeal

/-- `K.StanleyReisnerRing R` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivialStanleyReisnerRing (K : AbstractSimplicialComplex ι) (R : Type*)
    [CommRing R] [Nontrivial R] : Nontrivial (K.StanleyReisnerRing R) :=
  K.toPreAbstractSimplicialComplex.instNontrivialStanleyReisnerRing R

private lemma faceIdeal_join_toPre {α β : Type*} (K : AbstractSimplicialComplex α)
    (L : AbstractSimplicialComplex β) : (K.join L).faceIdeal =
      (K.toPreAbstractSimplicialComplex.join L.toPreAbstractSimplicialComplex).faceIdeal := by
  rw [faceIdeal_def, join_toPreAbstractSimplicialComplex]

/-- `R`-algebra isomorphism of `(K.join L).StanleyReisnerRing R` with the tensor product. -/
noncomputable def stanleyReisnerJoinAlgEquiv {α β : Type*} (K : AbstractSimplicialComplex α)
    (L : AbstractSimplicialComplex β) (R : Type*) [CommRing R] :
    (K.join L).StanleyReisnerRing R ≃ₐ[R]
      TensorProduct R (K.StanleyReisnerRing R) (L.StanleyReisnerRing R) :=
  (Ideal.quotientEquivAlgOfEq R (congrArg _ (faceIdeal_join_toPre K L))).trans
    (K.toPreAbstractSimplicialComplex.stanleyReisnerJoinAlgEquiv L.toPreAbstractSimplicialComplex R)

/-- Definitional unfolding of `AbstractSimplicialComplex.stanleyReisnerJoinAlgEquiv`. -/
lemma stanleyReisnerJoinAlgEquiv_def {α β : Type*} (K : AbstractSimplicialComplex α)
    (L : AbstractSimplicialComplex β) (R : Type*) [CommRing R] :
    K.stanleyReisnerJoinAlgEquiv L R =
      (Ideal.quotientEquivAlgOfEq R
        (congrArg (MvPolynomial.stanleyReisnerIdeal R) (faceIdeal_join K L))).trans
        (MvPolynomial.stanleyReisnerSumJoinAlgEquiv R K.faceIdeal L.faceIdeal) := by
  ext x; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine (congrArg (K.toPreAbstractSimplicialComplex.stanleyReisnerJoinAlgEquiv _ R)
    (Ideal.quotientEquivAlgOfEq_mk R (congrArg _ (faceIdeal_join_toPre K L)) f)).trans ?_
  simp only [PreAbstractSimplicialComplex.stanleyReisnerJoinAlgEquiv_def]; rfl

/-- Action of `AbstractSimplicialComplex.stanleyReisnerJoinAlgEquiv` on left generators. -/
@[simp, grind =] lemma stanleyReisnerJoinAlgEquiv_var_inl {α β : Type*}
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β)
    (R : Type*) [CommRing R] (i : α) :
    K.stanleyReisnerJoinAlgEquiv L R
      (MvPolynomial.stanleyReisnerVar R (K.join L).faceIdeal (Sum.inl i)) =
      Algebra.TensorProduct.includeLeft (S := R)
        (MvPolynomial.stanleyReisnerVar R K.faceIdeal i) :=
  (congrArg _ (MvPolynomial.quotientEquivAlgOfEq_stanleyReisnerVar R
    (faceIdeal_join_toPre K L) _)).trans
    (K.toPreAbstractSimplicialComplex.stanleyReisnerJoinAlgEquiv_var_inl _ R i)

/-- Action of `AbstractSimplicialComplex.stanleyReisnerJoinAlgEquiv` on right generators. -/
@[simp, grind =] lemma stanleyReisnerJoinAlgEquiv_var_inr {α β : Type*}
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β)
    (R : Type*) [CommRing R] (j : β) :
    K.stanleyReisnerJoinAlgEquiv L R
      (MvPolynomial.stanleyReisnerVar R (K.join L).faceIdeal (Sum.inr j)) =
      Algebra.TensorProduct.includeRight (MvPolynomial.stanleyReisnerVar R L.faceIdeal j) :=
  (congrArg _ (MvPolynomial.quotientEquivAlgOfEq_stanleyReisnerVar R
    (faceIdeal_join_toPre K L) _)).trans
    (K.toPreAbstractSimplicialComplex.stanleyReisnerJoinAlgEquiv_var_inr _ R j)

/-- Action of `(AbstractSimplicialComplex.stanleyReisnerJoinAlgEquiv K L R).symm` on pure
tensors. -/
@[simp, grind =] lemma stanleyReisnerJoinAlgEquiv_symm_tmul {α β : Type*}
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β)
    (R : Type*) [CommRing R] (x : K.StanleyReisnerRing R) (y : L.StanleyReisnerRing R) :
    (K.stanleyReisnerJoinAlgEquiv L R).symm (TensorProduct.tmul R x y) =
      Ideal.quotientEquivAlgOfEq R
        (congrArg (MvPolynomial.stanleyReisnerIdeal R) (faceIdeal_join K L).symm)
        (MvPolynomial.stanleyReisnerInl R K.faceIdeal L.faceIdeal x *
          MvPolynomial.stanleyReisnerInr R K.faceIdeal L.faceIdeal y) := by
  refine (congrArg (Ideal.quotientEquivAlgOfEq R (congrArg _ (faceIdeal_join_toPre K L))).symm
    (K.toPreAbstractSimplicialComplex.stanleyReisnerJoinAlgEquiv_symm_tmul _ R x y)).trans ?_
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective
    (MvPolynomial.stanleyReisnerInl R K.faceIdeal L.faceIdeal x *
      MvPolynomial.stanleyReisnerInr R K.faceIdeal L.faceIdeal y)
  rw [Ideal.quotientEquivAlgOfEq_symm, ← hf, Ideal.quotientEquivAlgOfEq_mk]
  exact (congrArg _ ((congrArg _ hf.symm).trans (Ideal.quotientEquivAlgOfEq_mk R _ f))).trans
    (Ideal.quotientEquivAlgOfEq_mk R _ f)

end StanleyReisnerAndFlag

section FinThreeWitnesses

/-- The discrete three-vertex abstract simplicial complex `⊥` on `Fin 3` is a flag complex. -/
theorem isFlag_bot_fin_three : (⊥ : AbstractSimplicialComplex (Fin 3)).IsFlag := by
  rw [isFlag_iff]; intro σ ⟨v, hv⟩ h2; refine TauCeti.AbstractSimplicialComplex.mem_bot.mpr ?_
  by_cases hsub : σ ⊆ {v}
  · exact ⟨v, Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hv)⟩
  · obtain ⟨w, hwσ, hwv⟩ := Finset.not_subset.mp hsub
    have hne : v ≠ w := fun h ↦ hwv (Finset.mem_singleton.mpr h.symm)
    obtain ⟨u, hu⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp
      (h2 (Finset.insert_subset_iff.mpr ⟨hv, Finset.singleton_subset_iff.mpr hwσ⟩)
        (Finset.card_pair hne))
    have hc := congrArg Finset.card hu
    rw [Finset.card_pair hne, Finset.card_singleton] at hc; omega

/-- Over `[CommSemiring R] [Nontrivial R]`, the Stanley–Reisner ideal of `⊥` on `Fin 3` equals
`Ideal.span {X 0 * X 1, X 0 * X 2, X 1 * X 2}`. -/
theorem stanleyReisnerIdeal_bot_fin_three (R : Type*) [CommSemiring R] [Nontrivial R] :
    (⊥ : AbstractSimplicialComplex (Fin 3)).stanleyReisnerIdeal R =
      Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 2,
        MvPolynomial.X 1 * MvPolynomial.X 2} : Set (MvPolynomial (Fin 3) R)) := by
  rw [(isFlag_iff_stanleyReisnerIdeal_eq_span_card_two R).mp isFlag_bot_fin_three]; congr 1
  have hpairs : {τ : Finset (Fin 3) | τ.card = 2 ∧
      τ ∉ (⊥ : AbstractSimplicialComplex (Fin 3))} = {{0, 1}, {0, 2}, {1, 2}} := by
    ext τ; simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff,
      TauCeti.AbstractSimplicialComplex.mem_bot, not_exists]
    refine ⟨fun ⟨hcard, _⟩ ↦ by revert τ hcard; decide, ?_⟩
    · rintro (rfl | rfl | rfl) <;> refine ⟨by decide, fun v hv ↦ ?_⟩ <;>
        have hc := congrArg Finset.card hv <;> simp at hc
  have hpair_prod : ∀ {i j : Fin 3}, i ≠ j →
      MvPolynomial.squarefreeMonomial R ({i, j} : Finset (Fin 3)) =
        MvPolynomial.X i * MvPolynomial.X j := fun hij ↦ Finset.prod_pair hij
  rw [hpairs, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
    hpair_prod (by decide), hpair_prod (by decide), hpair_prod (by decide)]

/-- Over `[CommRing R] [Nontrivial R]`, the face ring of `⊥` on `Fin 3` is nontrivial. -/
theorem nontrivial_stanleyReisnerRing_bot_fin_three (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial ((⊥ : AbstractSimplicialComplex (Fin 3)).StanleyReisnerRing R) := inferInstance

/-- The boundary complex `simplexBoundaryUniv (Fin 3)` of the `2`-simplex is not a flag complex. -/
theorem not_isFlag_simplexBoundaryUniv_fin_three : ¬ (simplexBoundaryUniv (Fin 3)).IsFlag := by
  rw [isFlag_iff]; intro hflag
  have huniv : (Finset.univ : Finset (Fin 3)) ∈ simplexBoundaryUniv (Fin 3) := by
    refine hflag Finset.univ_nonempty fun τ _ hτcard ↦ mem_simplexBoundaryUniv_iff.mpr
      ⟨Finset.card_pos.mp (by omega), Finset.ssubset_univ_iff.mpr fun hu ↦ ?_⟩
    have hc := congrArg Finset.card hu; simp [hτcard] at hc
  exact (mem_simplexBoundaryUniv_iff.mp huniv).2.ne rfl

/-- The unique minimal finite non-face of `simplexBoundaryUniv (Fin 3)` is `Finset.univ`. -/
@[grind =] theorem isMinimalNonFace_simplexBoundaryUniv_fin_three_iff {S : Finset (Fin 3)} :
    (simplexBoundaryUniv (Fin 3)).IsMinimalNonFace S ↔ S = Finset.univ := by
  rw [isMinimalNonFace_iff]; refine ⟨fun ⟨hSne, hnot, _⟩ ↦ by_contra fun hne ↦
    hnot (mem_simplexBoundaryUniv_iff.mpr ⟨hSne, Finset.ssubset_univ_iff.mpr hne⟩), fun h ↦ ?_⟩
  · subst h; exact ⟨Finset.univ_nonempty, fun hu ↦ (mem_simplexBoundaryUniv_iff.mp hu).2.ne rfl,
      fun T hTne hTsub ↦ mem_simplexBoundaryUniv_iff.mpr ⟨hTne, hTsub⟩⟩

/-- Negative witness for `IsMinimalNonFace`: a face `{0, 1}` of `simplexBoundaryUniv (Fin 3)` is
not a minimal finite non-face. -/
theorem not_isMinimalNonFace_pair_simplexBoundaryUniv_fin_three :
    ¬ (simplexBoundaryUniv (Fin 3)).IsMinimalNonFace ({0, 1} : Finset (Fin 3)) := by
  rw [isMinimalNonFace_simplexBoundaryUniv_fin_three_iff]
  decide

/-- Negative witness for `IsMinimalNonFace`: on `⊥ : AbstractSimplicialComplex (Fin 3)`, the full
triple `Finset.univ` is a non-face that fails to be minimal because `{0, 1}` is a proper non-face.
-/
theorem not_isMinimalNonFace_univ_bot_fin_three :
    ¬ (⊥ : AbstractSimplicialComplex (Fin 3)).IsMinimalNonFace Finset.univ := by
  rw [isMinimalNonFace_iff]
  rintro ⟨_, _, hprop⟩
  have hmem : ({0, 1} : Finset (Fin 3)) ∈ (⊥ : AbstractSimplicialComplex (Fin 3)) :=
    hprop ⟨0, by simp⟩ (by decide)
  obtain ⟨v, hv⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hmem
  have hc := congrArg Finset.card hv
  simp at hc

/-- Over any `[CommSemiring R]`, `(simplexBoundaryUniv (Fin 3)).stanleyReisnerIdeal R` is
`Ideal.span {X 0 * X 1 * X 2}`. -/
theorem stanleyReisnerIdeal_simplexBoundaryUniv_fin_three (R : Type*) [CommSemiring R] :
    (simplexBoundaryUniv (Fin 3)).stanleyReisnerIdeal R =
      Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2} :
        Set (MvPolynomial (Fin 3) R)) := by
  rw [stanleyReisnerIdeal_def, MvPolynomial.stanleyReisnerIdeal_eq_span_isMinimalNonFace]
  have hmin : {T : Finset (Fin 3) | (simplexBoundaryUniv (Fin 3)).faceIdeal.IsMinimalNonFace T} =
      {Finset.univ} := by ext T; exact isMinimalNonFace_simplexBoundaryUniv_fin_three_iff
  rw [hmin, Set.image_singleton, MvPolynomial.squarefreeMonomial_def, Fin.prod_univ_three]

/-- Over `[CommSemiring R]`, the quadratic ideal of `simplexBoundaryUniv (Fin 3)` equals `⊥`. -/
theorem span_card_two_simplexBoundaryUniv_fin_three_eq_bot (R : Type*) [CommSemiring R] :
    Ideal.span ((MvPolynomial.squarefreeMonomial R) ''
      {τ : Finset (Fin 3) | τ.card = 2 ∧ τ ∉ simplexBoundaryUniv (Fin 3)}) = ⊥ := by
  have hemp : {τ : Finset (Fin 3) | τ.card = 2 ∧ τ ∉ simplexBoundaryUniv (Fin 3)} = ∅ := by
    ext τ; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_and]
    intro hcard hnot; refine hnot (mem_simplexBoundaryUniv_iff.mpr ⟨Finset.card_pos.mp (by omega),
      Finset.ssubset_univ_iff.mpr fun hu ↦ ?_⟩)
    have hc := congrArg Finset.card hu; simp [hcard] at hc
  rw [hemp, Set.image_empty, Ideal.span_empty]

/-- Over `[CommSemiring R] [Nontrivial R]`, the quadratic non-edge ideal of
`simplexBoundaryUniv (Fin 3)` is distinct from its Stanley–Reisner ideal (`⊥ ≠ I_K`). -/
theorem span_card_two_simplexBoundaryUniv_fin_three_ne_stanleyReisnerIdeal
    (R : Type*) [CommSemiring R] [Nontrivial R] :
    Ideal.span ((MvPolynomial.squarefreeMonomial R) ''
      {τ : Finset (Fin 3) | τ.card = 2 ∧ τ ∉ simplexBoundaryUniv (Fin 3)}) ≠
      (simplexBoundaryUniv (Fin 3)).stanleyReisnerIdeal R :=
  fun heq ↦ not_isFlag_simplexBoundaryUniv_fin_three
    ((isFlag_iff_stanleyReisnerIdeal_eq_span_card_two R).mpr heq.symm)

/-- Positive non-vacuity witness: there exists a flag `AbstractSimplicialComplex (Fin 3)`. -/
theorem exists_isFlag_fin_three :
    ∃ K : AbstractSimplicialComplex (Fin 3), K.IsFlag := ⟨⊥, isFlag_bot_fin_three⟩

/-- Negative non-tautology witness: there exists a non-flag `AbstractSimplicialComplex (Fin 3)`. -/
theorem exists_not_isFlag_fin_three : ∃ K : AbstractSimplicialComplex (Fin 3), ¬ K.IsFlag :=
  ⟨_, not_isFlag_simplexBoundaryUniv_fin_three⟩

end FinThreeWitnesses
end AbstractSimplicialComplex
