/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Ideal
public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.PiNat
public import LeanPool.TopologyByExample.Axioms.BinarySouslinTree
public import LeanPool.TopologyByExample.Axioms.ClubGuessingStar
public import LeanPool.TopologyByExample.Axioms.Diamond
public import LeanPool.TopologyByExample.Axioms.TowerNumber
public import LeanPool.TopologyByExample.Theorems.DiamondLadders
public import LeanPool.TopologyByExample.Theorems.EventualBounds
public import LeanPool.TopologyByExample.Theorems.SplittingNumber

/-!
# Combinatorial set theory foundation: cardinal characteristics and set-theoretic principles

This file establishes a self-contained ZFC foundation for the combinatorial set theory used across
general topology (in particular the theory of compact Hausdorff spaces), bridging cleanly to the
repository's existing canonical definitions (`TopologyByExample.towerNumber`,
`TopologyByExample.CardinalCharacteristics.boundingNumber`,
`TopologyByExample.CardinalCharacteristics.dominatingNumber`,
`TopologyByExample.OrdinalCombinatorics.Diamond`, and
`TopologyByExample.SuslinLine.ExistsBinarySouslinTree`).

## Main definitions

Under `TopologyByExample.CardinalCharacteristics`:
* `pseudoIntersectionNumber` (`𝔭`): least cardinality of a family with the strong finite
  intersection property (`HasSFIP`) and no infinite pseudo-intersection (`HasPseudoIntersection`).
* `splittingNumber` (`𝔰`): least cardinality of a splitting family (`IsSplittingFamily`).
* `reapingNumber` (`𝔯`): least cardinality of a reaping family (`IsReapingFamily`).
* `almostDisjointNumber` (`𝔞`): least cardinality of a MAD family (`IsMADFamily`).
* (Aligned with `boundingNumber` `𝔟` and `dominatingNumber` `𝔡` from `EventualBounds`, and
  `TopologyByExample.towerNumber` `𝔱` from `TowerNumber`.)

Under `TopologyByExample.SetTheory`:
* `Compatible`, `IsForcingAntichain`, `CCC`, `IsCentred`, `IsSigmaCentred`, `IsPosetFilter`,
  `IsGenericFilter`: forcing poset vocabulary.
* `MartinsAxiomKappa`, `MartinsAxiomSigmaCentred`, `MartinsAxiomSigmaCentredFull`, `MartinsAxiom`:
  Martin's Axiom and its `σ`-centred restriction.
* `IsFreeUltrafilter`, `IsIndexedPartition`, `IsPPointUltrafilter`, `ExistsPPointUltrafilter`:
  P-point ultrafilters on `ℕ`.
* `IsLuzinSet`, `ExistsLuzinSet`: Luzin sets in the Baire space (and generally in topological
  spaces).

## Main statements

* **van Douwen's diagram** (ZFC inequalities):
  `ℵ₁ ≤ 𝔭 ≤ 𝔱 ≤ 𝔟 ≤ 𝔡 ≤ 𝔠`, `𝔱 ≤ 𝔰 ≤ 𝔡`, `𝔟 ≤ 𝔯 ≤ 𝔠`, `𝔟 ≤ 𝔞 ≤ 𝔠`, plus CH collapse (`= ℵ₁`)
  and `𝔭 = 𝔠` collapse (`= 𝔠`) corollaries.
* **Δ-system lemma**: `exists_uncountable_delta_system`.
* **Axiom implication graph** (ZFC):
  * `ch_of_diamond`: `◇ → CH`.
  * `existsBinarySouslinTree_of_diamond`: `◇ → ExistsBinarySouslinTree` (Jensen's construction).
  * `martinsAxiom_of_ch`: `CH → MA`.
  * `martinsAxiomSigmaCentred_of_martinsAxiom`: `MA → MA(σ-centred)`.
  * `martinsAxiomKappa_aleph_one_of_martinsAxiom_not_ch`: `MA ∧ ¬CH → MA(ℵ₁)`.
  * `pseudoIntersectionNumber_eq_continuum_of_maSigmaCentred`: `MA(σ-centred) → 𝔭 = 𝔠`.
  * `two_pow_eq_continuum_of_maSigmaCentred`: `MA(σ-centred) → ∀ κ, ℵ₀ ≤ κ → κ < 𝔠 → 2^κ = 𝔠`.
  * `not_existsBinarySouslinTree_of_maAlephOne`: `MA(ℵ₁) → ¬ExistsBinarySouslinTree`.
  * `existsPPointUltrafilter_of_dominatingNumber_eq_continuum`: `𝔡 = 𝔠 → ExistsPPointUltrafilter`.
  * `existsLuzinSet_of_ch`: `CH → ExistsLuzinSet` (and `exists_luzinSet_real_of_ch` on `ℝ`).

## References

* E. K. van Douwen, *The integers and topology*, in *Handbook of Set-Theoretic Topology*
  (K. Kunen, J. E. Vaughan, eds.), North-Holland, 1984.
* L. J. Halbeisen, *Combinatorial Set Theory*, 2nd ed., Springer, 2017 (several ZFC proofs are
  adapted from the repository's Tier-2 formalization of Chapters 9, 11, 14, and 29).
* K. Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland, 1980.

This file was written by Gemini (Google's AI model) working under the direction of David R. MacIver,
who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Cardinal Ordinal Order
open scoped TopologyByExample

/-!
## Part 1: Cardinal characteristics of the continuum and van Douwen's diagram
-/

namespace TopologyByExample.CardinalCharacteristics

/-! ### Bridges to `EventualBounds` (`≤ᶠ[atTop]` vs `<ᶠ[atTop]`) -/

/-- Eventual boundedness for `≤ᶠ[atTop]` is equivalent to eventual strict boundedness. -/
theorem isEventuallyBounded_iff_eventuallyLT {F : Set (ℕ → ℕ)} :
    IsEventuallyBounded F ↔ ∃ g : ℕ → ℕ, ∀ f ∈ F, ∀ᶠ k in atTop, f k < g k := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨fun n ↦ g n + 1, fun f hf ↦ ?_⟩
    filter_upwards [hg f hf] with k hk
    exact Nat.lt_succ_of_le hk
  · rintro ⟨g, hg⟩
    refine ⟨g, fun f hf ↦ ?_⟩
    filter_upwards [hg f hf] with k hk
    exact hk.le

/-- Unboundedness for `≤ᶠ[atTop]` is equivalent to unboundedness for strict eventual domination. -/
theorem isUnbounded_iff_eventuallyLT {F : Set (ℕ → ℕ)} :
    IsUnbounded F ↔ ∀ g : ℕ → ℕ, ∃ f ∈ F, ¬∀ᶠ k in atTop, f k < g k := by
  unfold IsUnbounded
  rw [isEventuallyBounded_iff_eventuallyLT]
  push Not
  rfl

/-- Dominance for `≤ᶠ[atTop]` is equivalent to strict eventual dominance. -/
theorem isDominating_iff_eventuallyLT {F : Set (ℕ → ℕ)} :
    IsDominating F ↔ ∀ g : ℕ → ℕ, ∃ f ∈ F, ∀ᶠ k in atTop, g k < f k := by
  constructor
  · intro h g
    obtain ⟨f, hf, hgf⟩ := h (fun n ↦ g n + 1)
    refine ⟨f, hf, ?_⟩
    filter_upwards [hgf] with k hk
    exact Nat.lt_of_succ_le hk
  · intro h g
    obtain ⟨f, hf, hgf⟩ := h g
    refine ⟨f, hf, ?_⟩
    filter_upwards [hgf] with k hk
    exact hk.le

/-! ### Pseudo-intersection number `𝔭` -/

/-- A family `F` of subsets of `ℕ` has the *strong finite intersection property* (SFIP) when every
finite subfamily has infinite intersection. -/
def HasSFIP (F : Set (Set ℕ)) : Prop :=
  ∀ G : Finset (Set ℕ), (G : Set (Set ℕ)) ⊆ F → (⋂ x ∈ G, x).Infinite

/-- Every member of a family with the SFIP is infinite. -/
theorem HasSFIP.infinite {F : Set (Set ℕ)} (h : HasSFIP F) {x : Set ℕ} (hx : x ∈ F) :
    x.Infinite := by
  have hG := h {x} (by simpa using hx)
  simpa using hG

/-- `S` is an infinite *pseudo-intersection* of `F` when `S` is infinite and `S ⊆* A` for every
`A ∈ F`. -/
def HasPseudoIntersection (F : Set (Set ℕ)) : Prop :=
  ∃ S : Set ℕ, S.Infinite ∧ ∀ A ∈ F, S ⊆* A

/-- The *pseudo-intersection number* `𝔭`: the least cardinality of a family of subsets of `ℕ`
with the strong finite intersection property and no infinite pseudo-intersection. -/
def pseudoIntersectionNumber : Cardinal.{0} :=
  sInf {κ | ∃ F : Set (Set ℕ), HasSFIP F ∧ ¬HasPseudoIntersection F ∧ #F = κ}

/-- Every family with the SFIP and no pseudo-intersection has cardinality at least `𝔭`. -/
theorem pseudoIntersectionNumber_le_of_witness {F : Set (Set ℕ)} (hs : HasSFIP F)
    (hn : ¬HasPseudoIntersection F) : pseudoIntersectionNumber ≤ #F :=
  csInf_le' ⟨F, hs, hn, rfl⟩

/-- Every infinite subset of `ℕ` is split by one of its subsets. -/
theorem exists_subset_splits_of_infinite {y : Set ℕ} (hy : y.Infinite) :
    ∃ x ⊆ y, (y ∩ x).Infinite ∧ (y \ x).Infinite := by
  obtain ⟨t, ht, hti, htd⟩ := exists_infinite_subset_infinite_sdiff hy
  exact ⟨t, ht, by rwa [inter_eq_right.2 ht], htd⟩

/-- An ultrafilter on `ℕ` is non-principal (below `cofinite`) iff all its members are infinite. -/
theorem ultrafilter_le_cofinite_iff (U : Ultrafilter ℕ) :
    (U : Filter ℕ) ≤ Filter.cofinite ↔ ∀ s ∈ U, s.Infinite := by
  constructor
  · intro h s hs hfin
    have hc : sᶜ ∈ (U : Filter ℕ) :=
      Filter.le_def.1 h sᶜ (Filter.mem_cofinite.2 (by rwa [compl_compl]))
    have h0 : (∅ : Set ℕ) ∈ (U : Filter ℕ) := by
      have := Filter.inter_mem (show s ∈ (U : Filter ℕ) from hs) hc
      rwa [inter_compl_self] at this
    exact Filter.empty_notMem (U : Filter ℕ) h0
  · intro h s hs
    rw [Filter.mem_cofinite] at hs
    by_contra hsU
    exact h sᶜ ((U.compl_mem_iff_notMem).2 hsU) hs

/-- The members of a non-principal ultrafilter have the SFIP. -/
theorem hasSFIP_ultrafilter_sets {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ Filter.cofinite) :
    HasSFIP (U : Filter ℕ).sets := by
  intro G hG
  have hmem : (⋂ x ∈ G, x) ∈ (U : Filter ℕ) :=
    (Filter.biInter_finset_mem (s := fun x : Set ℕ ↦ x) G).2 fun x hx ↦ hG hx
  exact (ultrafilter_le_cofinite_iff U).1 hU _ hmem

/-- A non-principal ultrafilter has no infinite pseudo-intersection. -/
theorem not_hasPseudoIntersection_ultrafilter_sets (U : Ultrafilter ℕ) :
    ¬HasPseudoIntersection (U : Filter ℕ).sets := by
  rintro ⟨y, hy, hsub⟩
  obtain ⟨t, -, hti, htd⟩ := exists_subset_splits_of_infinite hy
  rcases U.mem_or_compl_mem t with ht | ht
  · exact htd (hsub t ht)
  · have h := hsub tᶜ ht
    rw [almostSubset_iff, sdiff_compl] at h
    exact hti h

/-- The minimum defining `𝔭` is attained. -/
theorem pseudoIntersectionNumber_exists_witness :
    ∃ F : Set (Set ℕ), HasSFIP F ∧ ¬HasPseudoIntersection F ∧ #F = pseudoIntersectionNumber := by
  have hU := Filter.hyperfilter_le_cofinite (α := ℕ)
  change pseudoIntersectionNumber ∈
    {κ | ∃ F : Set (Set ℕ), HasSFIP F ∧ ¬HasPseudoIntersection F ∧ #F = κ}
  exact csInf_mem ⟨_, _, hasSFIP_ultrafilter_sets hU,
    not_hasPseudoIntersection_ultrafilter_sets _, rfl⟩

/-- **`𝔭 ≤ 𝔠`**: witnessed by any non-principal ultrafilter on `ℕ`. -/
theorem pseudoIntersectionNumber_le_continuum : pseudoIntersectionNumber ≤ 𝔠 := by
  have hU := Filter.hyperfilter_le_cofinite (α := ℕ)
  exact (pseudoIntersectionNumber_le_of_witness (hasSFIP_ultrafilter_sets hU)
    (not_hasPseudoIntersection_ultrafilter_sets _)).trans
    ((Cardinal.mk_set_le _).trans (le_of_eq Cardinal.mk_set_nat))

/-- Every countable family with the SFIP has an infinite pseudo-intersection. -/
theorem hasPseudoIntersection_of_countable {F : Set (Set ℕ)} (hs : HasSFIP F)
    (hc : F.Countable) : HasPseudoIntersection F := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨univ, infinite_univ, by simp⟩
  obtain ⟨X, hX⟩ := hc.exists_eq_range hne
  have hT : ∀ n, (⋂ k ≤ n, X k).Infinite := fun n ↦ by
    have hsub : (((Finset.range (n + 1)).image X : Finset (Set ℕ)) : Set (Set ℕ)) ⊆ F := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      rw [hX]
      exact mem_range_self i
    refine (hs ((Finset.range (n + 1)).image X) hsub).mono ?_
    intro m hm
    refine mem_iInter₂.2 fun k hk ↦ ?_
    exact mem_iInter₂.1 hm (X k)
      (Finset.mem_image_of_mem X (Finset.mem_range.2 (Nat.lt_succ_of_le hk)))
  obtain ⟨S, hS, hSX⟩ := exists_infinite_forall_almostSubset_of_nat hT
  refine ⟨S, hS, fun x hx ↦ ?_⟩
  rw [hX] at hx
  obtain ⟨n, rfl⟩ := hx
  exact hSX n

/-- **`ℵ₁ ≤ 𝔭`**: every countable family with the SFIP has a pseudo-intersection. -/
theorem aleph_one_le_pseudoIntersectionNumber : ℵ₁ ≤ pseudoIntersectionNumber := by
  obtain ⟨F, hs, hn, hF⟩ := pseudoIntersectionNumber_exists_witness
  rw [← hF]
  by_contra hlt
  rw [not_le, Cardinal.lt_aleph_one_iff] at hlt
  exact hn (hasPseudoIntersection_of_countable hs (Cardinal.mk_le_aleph0_iff.1 hlt))

/-! ### Splitting number `𝔰` and reaping number `𝔯` -/

/-- If `x` splits `y`, then `y` is infinite. -/
theorem Splits.infinite {x y : Set ℕ} (h : Splits x y) : y.Infinite :=
  h.1.mono inter_subset_left

/-- A *splitting family* is a family of infinite subsets of `ℕ` such that every infinite subset of
`ℕ` is split by some member of the family. -/
def IsSplittingFamily (S : Set (Set ℕ)) : Prop :=
  (∀ x ∈ S, x.Infinite) ∧ ∀ y : Set ℕ, y.Infinite → ∃ x ∈ S, Splits x y

/-- Every splitting family has cardinality at least `𝔰`. -/
theorem splittingNumber_le_of_witness {S : Set (Set ℕ)} (hS : IsSplittingFamily S) :
    splittingNumber ≤ #S :=
  IsSplitting.splittingNumber_le hS.2

/-- The family of all infinite subsets of `ℕ` is a splitting family. -/
theorem isSplittingFamily_infinite : IsSplittingFamily {x : Set ℕ | x.Infinite} := by
  refine ⟨fun _ hx ↦ hx, fun y hy ↦ ?_⟩
  obtain ⟨x, -, h1, h2⟩ := exists_subset_splits_of_infinite hy
  exact ⟨x, h1.mono inter_subset_right, h1, h2⟩

/-- The minimum defining `𝔰` is attained by a splitting family of infinite subsets. -/
theorem splittingNumber_exists_witness :
    ∃ S : Set (Set ℕ), IsSplittingFamily S ∧ #S = splittingNumber := by
  obtain ⟨S, hS, hcard⟩ := exists_splitting_cardinal_eq
  let S' : Set (Set ℕ) := {x ∈ S | x.Infinite}
  have hS' : IsSplittingFamily S' := ⟨fun _ hx ↦ hx.2, hS.infinite_members⟩
  refine ⟨S', hS', le_antisymm ?_ (splittingNumber_le_of_witness hS')⟩
  exact (Cardinal.mk_le_mk_of_subset (Set.sep_subset S _)).trans hcard.le

/-- A *reaping family* (or unsplittable family) is a family of infinite subsets of `ℕ` such that
no single infinite subset of `ℕ` splits every member of the family. -/
def IsReapingFamily (R : Set (Set ℕ)) : Prop :=
  (∀ y ∈ R, y.Infinite) ∧ ¬∃ x : Set ℕ, x.Infinite ∧ ∀ y ∈ R, Splits x y

/-- The *reaping number* `𝔯`: the least cardinality of a reaping family. -/
def reapingNumber : Cardinal.{0} :=
  sInf {κ | ∃ R : Set (Set ℕ), IsReapingFamily R ∧ #R = κ}

/-- Every reaping family has cardinality at least `𝔯`. -/
theorem reapingNumber_le_of_witness {R : Set (Set ℕ)} (hR : IsReapingFamily R) :
    reapingNumber ≤ #R :=
  csInf_le' ⟨R, hR, rfl⟩

/-- The family of all infinite subsets of `ℕ` is reaping (no set splits itself). -/
theorem isReapingFamily_infinite : IsReapingFamily {x : Set ℕ | x.Infinite} := by
  refine ⟨fun _ hx ↦ hx, ?_⟩
  rintro ⟨x, hx, h⟩
  have hxx := (h x hx).2
  rw [sdiff_self] at hxx
  exact hxx finite_empty

/-- The minimum defining `𝔯` is attained. -/
theorem reapingNumber_exists_witness :
    ∃ R : Set (Set ℕ), IsReapingFamily R ∧ #R = reapingNumber := by
  change reapingNumber ∈ {κ | ∃ R : Set (Set ℕ), IsReapingFamily R ∧ #R = κ}
  exact csInf_mem ⟨_, _, isReapingFamily_infinite, rfl⟩

/-- **`𝔯 ≤ 𝔠`**. -/
theorem reapingNumber_le_continuum : reapingNumber ≤ 𝔠 :=
  (reapingNumber_le_of_witness isReapingFamily_infinite).trans
    ((Cardinal.mk_set_le _).trans (le_of_eq Cardinal.mk_set_nat))

/-! ### Almost disjoint families, MAD families, and `𝔞` -/

/-- Two subsets of `ℕ` are *almost disjoint* when their intersection is finite. -/
def AlmostDisjoint (x y : Set ℕ) : Prop :=
  (x ∩ y).Finite

/-- An *almost disjoint family* is a family of infinite subsets of `ℕ` whose distinct members are
pairwise almost disjoint. -/
def IsAlmostDisjointFamily (A : Set (Set ℕ)) : Prop :=
  (∀ x ∈ A, x.Infinite) ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → AlmostDisjoint x y

/-- A *maximal almost disjoint (MAD) family* is an infinite almost disjoint family with no proper
almost disjoint extension. -/
def IsMADFamily (A : Set (Set ℕ)) : Prop :=
  A.Infinite ∧ IsAlmostDisjointFamily A ∧
    ∀ A' : Set (Set ℕ), IsAlmostDisjointFamily A' → A ⊆ A' → A' = A

/-- The *almost disjointness number* `𝔞`: the least cardinality of a MAD family. -/
def almostDisjointNumber : Cardinal.{0} :=
  sInf {κ | ∃ A : Set (Set ℕ), IsMADFamily A ∧ #A = κ}

/-- Every MAD family has cardinality at least `𝔞`. -/
theorem almostDisjointNumber_le_of_witness {A : Set (Set ℕ)} (hA : IsMADFamily A) :
    almostDisjointNumber ≤ #A :=
  csInf_le' ⟨A, hA, rfl⟩

section MADExistence

private def prefixList (f : ℕ → ℕ) (n : ℕ) : List ℕ :=
  (List.range n).map f

private def prefixCode (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Encodable.encode (prefixList f n)

private def prefixSet (f : ℕ → ℕ) : Set ℕ :=
  range (prefixCode f)

private lemma prefixCode_injective (f : ℕ → ℕ) : Function.Injective (prefixCode f) := by
  intro n m h
  have hl : prefixList f n = prefixList f m := Encodable.encode_injective h
  have hlen := congrArg List.length hl
  simpa [prefixList] using hlen

private lemma prefixCode_eq_imp {f g : ℕ → ℕ} {k m : ℕ} (h : prefixCode f k = prefixCode g m) :
    k = m ∧ ∀ j < m, g j = f j := by
  have hl : prefixList f k = prefixList g m := Encodable.encode_injective h
  have hkm : k = m := by
    have hlen := congrArg List.length hl
    simpa [prefixList] using hlen
  refine ⟨hkm, fun j hj ↦ ?_⟩
  have hjk : j < k := lt_of_lt_of_eq hj hkm.symm
  have h2 : (prefixList f k)[j]? = (prefixList g m)[j]? := by rw [hl]
  simp only [prefixList, List.getElem?_map, List.getElem?_range hjk, List.getElem?_range hj,
    Option.map_some] at h2
  exact (Option.some_injective _ h2).symm

private lemma prefixSet_inter_finite {f g : ℕ → ℕ} (hfg : f ≠ g) :
    (prefixSet f ∩ prefixSet g).Finite := by
  obtain ⟨n0, hn0⟩ : ∃ n0, f n0 ≠ g n0 := by
    by_contra h
    exact hfg (funext fun n ↦ by_contra fun hn ↦ h ⟨n, hn⟩)
  refine ((finite_Iic n0).image (prefixCode f)).subset ?_
  rintro i ⟨⟨k, rfl⟩, ⟨m, hm⟩⟩
  obtain ⟨hmk, hagree⟩ := prefixCode_eq_imp hm
  refine ⟨k, mem_Iic.2 ?_, rfl⟩
  by_contra hlt
  exact hn0 (hagree n0 (by omega))

private lemma prefixSet_injective : Function.Injective prefixSet := by
  intro f g h
  by_contra hfg
  have hfin := prefixSet_inter_finite hfg
  rw [h, inter_self] at hfin
  exact infinite_range_of_injective (prefixCode_injective g) hfin

end MADExistence

/-- There exists a MAD family of subsets of `ℕ` of cardinality `𝔠` (adapted from Halbeisen 9.5). -/
theorem exists_mad_family_card_continuum :
    ∃ A : Set (Set ℕ), IsMADFamily A ∧ #A = 𝔠 := by
  let P0 : Set (Set ℕ) := range prefixSet
  have hP0ad : IsAlmostDisjointFamily P0 := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨f, rfl⟩
      exact infinite_range_of_injective (prefixCode_injective f)
    · rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩ hne
      exact prefixSet_inter_finite (fun h ↦ hne (congrArg prefixSet h))
  have hP0card : #P0 = 𝔠 := by
    have h := Cardinal.mk_range_eq_of_injective prefixSet_injective
    rw [Cardinal.lift_id, Cardinal.lift_id] at h
    change #(range prefixSet) = 𝔠
    rw [h, ← Cardinal.power_def ℕ ℕ, Cardinal.mk_nat, Cardinal.aleph0_power_aleph0]
  have hP0inf : P0.Infinite := by
    have : Infinite P0 := Cardinal.infinite_iff.2 (hP0card ▸ Cardinal.aleph0_le_continuum)
    exact infinite_coe_iff.1 this
  obtain ⟨M, hMsub, hmax⟩ := zorn_subset_nonempty
    {A : Set (Set ℕ) | IsAlmostDisjointFamily A ∧ P0 ⊆ A}
    (fun c hcS hchain ⟨s0, hs0⟩ ↦ by
      refine ⟨⋃₀ c, ⟨⟨?_, ?_⟩, (hcS hs0).2.trans (subset_sUnion_of_mem hs0)⟩,
        fun s hs ↦ subset_sUnion_of_mem hs⟩
      · rintro x ⟨s, hs, hxs⟩
        exact (hcS hs).1.1 x hxs
      · rintro x ⟨s, hs, hxs⟩ y ⟨t, ht, hyt⟩ hne
        rcases hchain.total hs ht with h | h
        · exact (hcS ht).1.2 x (h hxs) y hyt hne
        · exact (hcS hs).1.2 x hxs y (h hyt) hne)
    P0 ⟨hP0ad, subset_rfl⟩
  refine ⟨M, ⟨hP0inf.mono hMsub, hmax.1.1, fun A' hA' hsub ↦
    Subset.antisymm (hmax.2 ⟨hA', hMsub.trans hsub⟩ hsub) hsub⟩, le_antisymm ?_ ?_⟩
  · exact (Cardinal.mk_set_le M).trans (le_of_eq Cardinal.mk_set_nat)
  · rw [← hP0card]
    exact Cardinal.mk_le_mk_of_subset hMsub

/-- The minimum defining `𝔞` is attained. -/
theorem almostDisjointNumber_exists_witness :
    ∃ A : Set (Set ℕ), IsMADFamily A ∧ #A = almostDisjointNumber := by
  obtain ⟨A, hA, -⟩ := exists_mad_family_card_continuum
  change almostDisjointNumber ∈ {κ | ∃ A : Set (Set ℕ), IsMADFamily A ∧ #A = κ}
  exact csInf_mem ⟨_, A, hA, rfl⟩

/-- **`𝔞 ≤ 𝔠`**. -/
theorem almostDisjointNumber_le_continuum : almostDisjointNumber ≤ 𝔠 := by
  obtain ⟨A, hA, hAc⟩ := exists_mad_family_card_continuum
  exact hAc ▸ almostDisjointNumber_le_of_witness hA

/-! ### van Douwen's diagram: ZFC inequalities -/

/-- **`𝔭 ≤ 𝔱`**: every tower has the strong finite intersection property and no infinite
pseudo-intersection. -/
theorem pseudoIntersectionNumber_le_towerNumber :
    pseudoIntersectionNumber ≤ TopologyByExample.towerNumber := by
  classical
  let T := TopologyByExample.tower
  have hT := TopologyByExample.isTower_tower
  have hSFIP : HasSFIP (range T) := by
    intro G hG
    rcases G.eq_empty_or_nonempty with rfl | hne
    · simpa using infinite_univ
    have hex : ∀ x : G, ∃ i, T i = x.val := fun x ↦ hG x.property
    choose idx hidx using hex
    let S : Finset towerLength.ToType := G.attach.image idx
    have hSne : S.Nonempty := by
      obtain ⟨x, hx⟩ := hne
      exact ⟨idx ⟨x, hx⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _)⟩
    let m := S.max' hSne
    refine AlmostSubset.infinite (s := T m) ?_ (hT.infinite m)
    refine almostSubset_biInter G.finite_toSet fun x hx ↦ ?_
    have hxG : x ∈ G := hx
    have hm : idx ⟨x, hxG⟩ ≤ m :=
      Finset.le_max' S _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨x, hxG⟩))
    have hxEq : T (idx ⟨x, hxG⟩) = x := hidx ⟨x, hxG⟩
    rw [← hxEq]
    exact hT.almostSubset_of_le hm
  have hno : ¬HasPseudoIntersection (range T) := by
    rintro ⟨Y, hY, hsub⟩
    obtain ⟨i, hi⟩ := hT.exists_not_almostSubset Y hY
    exact hi (hsub (T i) (mem_range_self i))
  calc pseudoIntersectionNumber ≤ #(range T) := pseudoIntersectionNumber_le_of_witness hSFIP hno
    _ ≤ #towerLength.ToType := Cardinal.mk_range_le
    _ = TopologyByExample.towerNumber := TopologyByExample.mk_toType_towerLength

/-- Transfinite tower-recursion helper: if `ι` is a well order of cardinality `< 𝔱` and at every
stage `α` any infinite set `A` can be thinned to an infinite subset `B ⊆ A` with `A \ B` infinite
satisfying `P α B`, then there is a single infinite set `Y` almost contained in a witness `B` of
`P α` for every `α : ι`. -/
private theorem exists_pseudoIntersection_of_step {ι : Type} [LinearOrder ι] [WellFoundedLT ι]
    (hι : #ι < TopologyByExample.towerNumber) (P : ι → Set ℕ → Prop)
    (hstep : ∀ (α : ι) (A : Set ℕ), A.Infinite →
      ∃ B ⊆ A, B.Infinite ∧ (A \ B).Infinite ∧ P α B) :
    ∃ Y : Set ℕ, Y.Infinite ∧ ∀ α : ι, ∃ B : Set ℕ, P α B ∧ Y ⊆* B := by
  classical
  let stepFn (α : ι) (F : Set (Set ℕ)) : Set ℕ :=
    if h : HasPseudoIntersection F then
      (hstep α h.choose h.choose_spec.1).choose
    else ∅
  let seq : ι → Set ℕ :=
    wellFounded_lt.fix fun α rec ↦ stepFn α {A | ∃ β, ∃ h : β < α, rec β h = A}
  have seq_eq (α : ι) : seq α = stepFn α (seq '' Iio α) := by
    dsimp only [seq]
    rw [WellFounded.fix_eq]
    congr 1
    ext A
    simp only [mem_ofPred_eq, mem_image, mem_Iio]
    constructor <;> rintro ⟨β, hβ, rfl⟩ <;> exact ⟨β, hβ, rfl⟩
  have hvalid : ∀ α : ι, (seq α).Infinite ∧ P α (seq α) ∧
      ∀ β < α, seq α ⊆* seq β ∧ (seq β \ seq α).Infinite := by
    intro α
    induction α using WellFoundedLT.induction with
    | _ α ih =>
      have hPI : HasPseudoIntersection (seq '' Iio α) := by
        by_contra hno
        have hTow : IsTower (fun β : Iio α ↦ seq β.val) :=
          ⟨fun β ↦ (ih β.val β.property).1,
           fun β γ hle ↦ by
             rcases hle.eq_or_lt with rfl | hlt
             · exact .rfl
             · exact ((ih γ.val γ.property).2.2 β.val hlt).1,
           fun β γ hlt ↦ ((ih γ.val γ.property).2.2 β.val hlt).2,
           fun S hS ↦ by
             by_contra! H
             exact hno ⟨S, hS, by rintro _ ⟨β, hβ, rfl⟩; exact H ⟨β, hβ⟩⟩⟩
        have hcard : TopologyByExample.towerNumber ≤ #(Iio α) :=
          TopologyByExample.towerNumber_le_mk hTow
        exact hι.not_ge (hcard.trans (Cardinal.mk_subtype_le _))
      have hspec := (hstep α hPI.choose hPI.choose_spec.1).choose_spec
      have heq : seq α = (hstep α hPI.choose hPI.choose_spec.1).choose := by
        rw [seq_eq α]
        simp only [stepFn, hPI, ↓reduceDIte]
      rw [heq]
      refine ⟨hspec.2.1, hspec.2.2.2, fun β hβ ↦ ?_⟩
      have hA : hPI.choose ⊆* seq β := hPI.choose_spec.2 (seq β) (mem_image_of_mem _ hβ)
      exact ⟨(almostSubset_of_subset hspec.1).trans hA, hA.infinite_sdiff hspec.2.2.1⟩
  have hPIall : HasPseudoIntersection (range seq) := by
    by_contra hno
    have hTow : IsTower seq :=
      ⟨fun α ↦ (hvalid α).1,
       fun α β hle ↦ by
         rcases hle.eq_or_lt with rfl | hlt
         · exact .rfl
         · exact ((hvalid β).2.2 α hlt).1,
       fun α β hlt ↦ ((hvalid β).2.2 α hlt).2,
       fun S hS ↦ by
         by_contra! H
         exact hno ⟨S, hS, by rintro _ ⟨α, rfl⟩; exact H α⟩⟩
    exact hι.not_ge (TopologyByExample.towerNumber_le_mk hTow)
  obtain ⟨Y, hY, hYsub⟩ := hPIall
  exact ⟨Y, hY, fun α ↦ ⟨seq α, (hvalid α).2.1, hYsub (seq α) (mem_range_self α)⟩⟩

/-- **`𝔱 ≤ 𝔟`**: every family of fewer than `𝔱` functions `ℕ → ℕ` is eventually bounded. -/
theorem towerNumber_le_boundingNumber : TopologyByExample.towerNumber ≤ boundingNumber := by
  classical
  obtain ⟨F, hFunb, hFcard⟩ := exists_unbounded_cardinal_eq
  rw [← hFcard]
  by_contra hlt
  rw [not_le] at hlt
  have hFne : F.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hFunb ⟨fun _ ↦ 0, by simp [h]⟩
  let ι : Type := (#F).ord.ToType
  have hιcard : #ι = #F := Cardinal.mk_ord_toType _
  obtain ⟨e⟩ := Cardinal.eq.1 hιcard
  let f : ι → ℕ → ℕ := fun α ↦ (e α).val
  let f' : ι → ℕ → ℕ := fun α n ↦ ∑ i ∈ Finset.range (n + 1), f α i
  have hf'_mono (α : ι) : Monotone (f' α) := monotone_nat_of_le_succ fun n ↦ by
    dsimp only [f']
    rw [Finset.sum_range_succ (f α) (n + 1)]
    exact Nat.le_add_right _ _
  have hf_le_f' (α : ι) (n : ℕ) : f α n ≤ f' α n :=
    Finset.single_le_sum (f := f α) (fun _ _ ↦ Nat.zero_le _) (Finset.self_mem_range_succ n)
  let P (α : ι) (B : Set ℕ) : Prop :=
    B.Infinite ∧ ∀ n, f' α (Nat.nth (· ∈ B) n) < Nat.nth (· ∈ B) (n + 1)
  have hstep : ∀ (α : ι) (A : Set ℕ), A.Infinite →
      ∃ B ⊆ A, B.Infinite ∧ (A \ B).Infinite ∧ P α B := by
    intro α A hA
    let next1 (m : ℕ) : ℕ := (hA.exists_gt (max m (f' α m))).choose
    have hnext1 (m : ℕ) : next1 m ∈ A ∧ max m (f' α m) < next1 m :=
      (hA.exists_gt (max m (f' α m))).choose_spec
    let next2 (m : ℕ) : ℕ := (hA.exists_gt (next1 m)).choose
    have hnext2 (m : ℕ) : next2 m ∈ A ∧ next1 m < next2 m :=
      (hA.exists_gt (next1 m)).choose_spec
    let a : ℕ → ℕ := Nat.rec hA.nonempty.some (fun _ cur ↦ next2 cur)
    have haA : ∀ n, a n ∈ A := fun n ↦ by
      cases n with
      | zero => exact hA.nonempty.some_mem
      | succ n => exact (hnext2 (a n)).1
    have ha_skip (n : ℕ) : a n < next1 (a n) ∧ f' α (a n) < next1 (a n) ∧
        next1 (a n) < a (n + 1) := by
      have h1 := (hnext1 (a n)).2
      have h2 := (hnext2 (a n)).2
      exact ⟨(le_max_left _ _).trans_lt h1, (le_max_right _ _).trans_lt h1, h2⟩
    have ha_sm : StrictMono a := strictMono_nat_of_lt_succ fun n ↦
      (ha_skip n).1.trans (ha_skip n).2.2
    have hBinf : (range a).Infinite := infinite_range_of_injective ha_sm.injective
    have hnth : Nat.nth (· ∈ range a) = a :=
      (Set.range_injOn_strictMono_of_wellFoundedLT ha_sm (Nat.nth_strictMono hBinf)
        (Nat.range_nth_of_infinite (p := (· ∈ range a)) hBinf).symm).symm
    refine ⟨range a, ?_, hBinf, ?_, hBinf, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact haA n
    · refine infinite_of_injective_forall_mem (f := fun n ↦ next1 (a n)) ?_ ?_
      · intro i j hij
        dsimp only at hij
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have h1 : next1 (a i) < a j :=
            (ha_skip i).2.2.trans_le (ha_sm.monotone (Nat.succ_le_of_lt h))
          have h2 : next1 (a i) < next1 (a j) := h1.trans (ha_skip j).1
          rw [hij] at h2
          exact lt_irrefl _ h2
        · have h1 : next1 (a j) < a i :=
            (ha_skip j).2.2.trans_le (ha_sm.monotone (Nat.succ_le_of_lt h))
          have h2 : next1 (a j) < next1 (a i) := h1.trans (ha_skip i).1
          rw [hij] at h2
          exact lt_irrefl _ h2
      · intro n
        refine ⟨(hnext1 (a n)).1, ?_⟩
        rintro ⟨k, hk⟩
        rcases le_or_gt k n with hkn | hnk
        · have : a k ≤ a n := ha_sm.monotone hkn
          have : a n < next1 (a n) := (ha_skip n).1
          omega
        · have : a (n + 1) ≤ a k := ha_sm.monotone (Nat.succ_le_of_lt hnk)
          have : next1 (a n) < a (n + 1) := (ha_skip n).2.2
          omega
    · intro n
      rw [hnth]
      exact (ha_skip n).2.1.trans (ha_skip n).2.2
  obtain ⟨Y, hY, hYP⟩ := exists_pseudoIntersection_of_step (hιcard.symm ▸ hlt) P hstep
  apply hFunb
  refine ⟨fun k ↦ Nat.nth (· ∈ Y) (k + 1), fun g hg ↦ ?_⟩
  let α : ι := e.symm ⟨g, hg⟩
  have hfα : f α = g := by simp [f, α]
  obtain ⟨B, ⟨hBinf, hBgap⟩, hYB⟩ := hYP α
  obtain ⟨M, hM⟩ := hYB.bddAbove
  filter_upwards [eventually_ge_atTop (M + 1)] with k hk
  have hYk_ge : M < Nat.nth (· ∈ Y) k :=
    lt_of_lt_of_le (Nat.lt_of_succ_le hk) ((Nat.nth_strictMono hY).id_le k)
  have hYk1_ge : M < Nat.nth (· ∈ Y) (k + 1) :=
    hYk_ge.trans (Nat.nth_strictMono hY (Nat.lt_succ_self k))
  have hYkB : Nat.nth (· ∈ Y) k ∈ B := by
    by_contra hnot
    exact hYk_ge.not_ge (hM ⟨Nat.nth_mem_of_infinite hY k, hnot⟩)
  have hYk1B : Nat.nth (· ∈ Y) (k + 1) ∈ B := by
    by_contra hnot
    exact hYk1_ge.not_ge (hM ⟨Nat.nth_mem_of_infinite hY (k + 1), hnot⟩)
  obtain ⟨j, hj⟩ : ∃ j, Nat.nth (· ∈ B) j = Nat.nth (· ∈ Y) k := by
    have hmem : Nat.nth (· ∈ Y) k ∈ range (Nat.nth (· ∈ B)) := by
      rwa [Nat.range_nth_of_infinite (p := (· ∈ B)) hBinf]
    exact hmem
  obtain ⟨j1, hj1⟩ : ∃ j1, Nat.nth (· ∈ B) j1 = Nat.nth (· ∈ Y) (k + 1) := by
    have hmem : Nat.nth (· ∈ Y) (k + 1) ∈ range (Nat.nth (· ∈ B)) := by
      rwa [Nat.range_nth_of_infinite (p := (· ∈ B)) hBinf]
    exact hmem
  have hjj1 : j < j1 := (Nat.nth_strictMono hBinf).lt_iff_lt.1 (by
    change Nat.nth (· ∈ B) j < Nat.nth (· ∈ B) j1
    rw [hj, hj1]
    exact Nat.nth_strictMono hY (Nat.lt_succ_self k))
  have hstep_le : Nat.nth (· ∈ B) (j + 1) ≤ Nat.nth (· ∈ Y) (k + 1) := by
    rw [← hj1]
    exact (Nat.nth_strictMono hBinf).monotone (Nat.succ_le_of_lt hjj1)
  have hkj : k ≤ Nat.nth (· ∈ B) j := by
    rw [hj]
    exact (Nat.nth_strictMono hY).id_le k
  rw [← hfα]
  exact ((hf_le_f' α k).trans (hf'_mono α hkj)).trans ((hBgap j).le.trans hstep_le)

/-- **`𝔱 ≤ 𝔰`**: no family of fewer than `𝔱` sets can split every infinite subset of `ℕ`. -/
theorem towerNumber_le_splittingNumber : TopologyByExample.towerNumber ≤ splittingNumber := by
  classical
  obtain ⟨S, hS, hScard⟩ := splittingNumber_exists_witness
  rw [← hScard]
  by_contra hlt
  rw [not_le] at hlt
  let ι : Type := (#S).ord.ToType
  have hιcard : #ι = #S := Cardinal.mk_ord_toType _
  obtain ⟨e⟩ := Cardinal.eq.1 hιcard
  let s : ι → Set ℕ := fun α ↦ (e α).val
  let P (α : ι) (B : Set ℕ) : Prop := B ⊆ s α ∨ B ⊆ (s α)ᶜ
  have hstep : ∀ (α : ι) (A : Set ℕ), A.Infinite →
      ∃ B ⊆ A, B.Infinite ∧ (A \ B).Infinite ∧ P α B := by
    intro α A hA
    by_cases h1 : (A ∩ s α).Infinite
    · obtain ⟨B, hBsub, hBinf, hBdiff⟩ := exists_infinite_subset_infinite_sdiff h1
      exact ⟨B, hBsub.trans inter_subset_left, hBinf,
        hBdiff.mono (sdiff_subset_sdiff_left inter_subset_left),
        Or.inl (hBsub.trans inter_subset_right)⟩
    · have h2 : (A \ s α).Infinite := fun hfin ↦
        hA (((not_infinite.1 h1).union hfin).subset fun x hx ↦ by
          by_cases hx' : x ∈ s α
          · exact Or.inl ⟨hx, hx'⟩
          · exact Or.inr ⟨hx, hx'⟩)
      obtain ⟨B, hBsub, hBinf, hBdiff⟩ := exists_infinite_subset_infinite_sdiff h2
      refine ⟨B, hBsub.trans sdiff_subset, hBinf,
        hBdiff.mono (sdiff_subset_sdiff_left sdiff_subset), Or.inr ?_⟩
      intro x hx
      exact (hBsub hx).2
  obtain ⟨Y, hY, hYP⟩ := exists_pseudoIntersection_of_step (hιcard.symm ▸ hlt) P hstep
  obtain ⟨x, hxS, hxsp⟩ := hS.2 Y hY
  let α : ι := e.symm ⟨x, hxS⟩
  have hsα : s α = x := by simp [s, α]
  obtain ⟨B, hPB, hYB⟩ := hYP α
  dsimp only [P] at hPB
  rw [hsα] at hPB
  rcases hPB with hB | hB
  · exact hxsp.2 (hYB.subset (sdiff_subset_sdiff_right hB))
  · refine hxsp.1 (hYB.subset ?_)
    rintro m ⟨hmY, hmx⟩
    exact ⟨hmY, fun hmB ↦ hB hmB hmx⟩

/-- **`𝔭 ≤ 𝔰`**. -/
theorem pseudoIntersectionNumber_le_splittingNumber :
    pseudoIntersectionNumber ≤ splittingNumber :=
  pseudoIntersectionNumber_le_towerNumber.trans towerNumber_le_splittingNumber

/-- **`𝔭 ≤ 𝔟`**. -/
theorem pseudoIntersectionNumber_le_boundingNumber :
    pseudoIntersectionNumber ≤ boundingNumber :=
  pseudoIntersectionNumber_le_towerNumber.trans towerNumber_le_boundingNumber

section SplittingLeDominating

private def blk (g : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (g i + 1)

private def sigmaSet (g : ℕ → ℕ) : Set ℕ :=
  {m | ∃ n, g^[2 * n] 0 ≤ m ∧ m < g^[2 * n + 1] 0}

private lemma blk_gt (g : ℕ → ℕ) (k : ℕ) : g k < blk g k := by
  unfold blk
  have h : g k + 1 ≤ ∑ i ∈ Finset.range (k + 1), (g i + 1) :=
    Finset.single_le_sum (f := fun i ↦ g i + 1) (fun _ _ ↦ Nat.zero_le _)
      (Finset.self_mem_range_succ k)
  omega

private lemma blk_pos (g : ℕ → ℕ) : 0 < blk g 0 :=
  lt_of_le_of_lt (Nat.zero_le _) (blk_gt g 0)

private lemma blk_strictMono (g : ℕ → ℕ) : StrictMono (blk g) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have h : blk g (n + 1) = blk g n + (g (n + 1) + 1) :=
    Finset.sum_range_succ (fun i ↦ g i + 1) (n + 1)
  omega

private lemma lt_self_of_strictMono {g : ℕ → ℕ} (hg : StrictMono g) (h0 : 0 < g 0) (m : ℕ) :
    m < g m := by
  induction m with
  | zero => exact h0
  | succ m ih => exact lt_of_le_of_lt (Nat.succ_le_of_lt ih) (hg (Nat.lt_succ_self m))

private lemma iter_strictMono {g : ℕ → ℕ} (hg : StrictMono g) (h0 : 0 < g 0) :
    StrictMono (fun k ↦ g^[k] 0) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [Function.iterate_succ_apply']
  exact lt_self_of_strictMono hg h0 _

private lemma mem_sigmaSet_iff {g : ℕ → ℕ} (hg : StrictMono g) (h0 : 0 < g 0) {m k : ℕ}
    (hk : g^[k] 0 ≤ m) (hm : m < g^[k + 1] 0) : m ∈ sigmaSet g ↔ Even k := by
  have ha := iter_strictMono hg h0
  simp only [sigmaSet, mem_ofPred_eq]
  constructor
  · rintro ⟨n, h1, h2⟩
    have hA : 2 * n = k := by
      rcases lt_trichotomy (2 * n) k with h | h | h
      · have : g^[2 * n + 1] 0 ≤ g^[k] 0 := ha.monotone (by omega)
        omega
      · exact h
      · have : g^[k + 1] 0 ≤ g^[2 * n] 0 := ha.monotone (by omega)
        omega
    exact ⟨n, by omega⟩
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_, ?_⟩
    · have e : 2 * r = k := by omega
      rwa [e]
    · have e : 2 * r + 1 = k + 1 := by omega
      rwa [e]

private lemma sigmaSet_infinite {g : ℕ → ℕ} (hg : StrictMono g) (h0 : 0 < g 0) :
    (sigmaSet g).Infinite := by
  have ha := iter_strictMono hg h0
  refine infinite_of_injective_forall_mem (f := fun n : ℕ ↦ g^[2 * n] 0) ?_ ?_
  · intro i j hij
    have h1 : 2 * i = 2 * j := ha.injective hij
    omega
  · intro n
    exact ⟨n, le_rfl, ha (Nat.lt_succ_self _)⟩

private lemma splits_sigmaSet {g : ℕ → ℕ} (hg : StrictMono g) (h0 : 0 < g 0) {y : Set ℕ}
    {f : ℕ → ℕ} (hf : StrictMono f) (hfy : ∀ k, f k ∈ y) {n0 : ℕ}
    (hdom : ∀ k, n0 ≤ k → f k < g k) : Splits (sigmaSet g) y := by
  have ha := iter_strictMono hg h0
  have key : ∀ k, n0 ≤ k → (f (g^[k] 0) ∈ sigmaSet g ↔ Even k) := by
    intro k hk
    apply mem_sigmaSet_iff hg h0
    · exact hf.id_le (g^[k] 0)
    · rw [Function.iterate_succ_apply']
      exact hdom _ (le_trans hk (ha.id_le k))
  constructor
  · refine infinite_of_injective_forall_mem (f := fun j : ℕ ↦ f (g^[2 * (j + n0)] 0)) ?_ ?_
    · intro i j hij
      have h1 : 2 * (i + n0) = 2 * (j + n0) := ha.injective (hf.injective hij)
      omega
    · intro j
      exact ⟨hfy _, (key _ (by omega)).2 ⟨j + n0, by omega⟩⟩
  · refine infinite_of_injective_forall_mem (f := fun j : ℕ ↦ f (g^[2 * (j + n0) + 1] 0)) ?_ ?_
    · intro i j hij
      have h1 : 2 * (i + n0) + 1 = 2 * (j + n0) + 1 := ha.injective (hf.injective hij)
      omega
    · intro j
      refine ⟨hfy _, fun hmem ↦ ?_⟩
      obtain ⟨r, hr⟩ := (key _ (by omega)).1 hmem
      omega

end SplittingLeDominating

/-- **`𝔰 ≤ 𝔡`**: from a dominating family one constructs a splitting family of at most the same
cardinality (adapted from Halbeisen 9.3). -/
theorem splittingNumber_le_dominatingNumber : splittingNumber ≤ dominatingNumber := by
  obtain ⟨D, hD, hcard⟩ := exists_dominating_cardinal_eq
  rw [isDominating_iff_eventuallyLT] at hD
  have hS : IsSplittingFamily ((fun g ↦ sigmaSet (blk g)) '' D) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨g, -, rfl⟩
      exact sigmaSet_infinite (blk_strictMono g) (blk_pos g)
    · intro y hy
      obtain ⟨g, hgD, hfg⟩ := hD (Nat.nth (· ∈ y))
      rw [Filter.eventually_atTop] at hfg
      obtain ⟨n0, hn0⟩ := hfg
      exact ⟨sigmaSet (blk g), ⟨g, hgD, rfl⟩,
        splits_sigmaSet (blk_strictMono g) (blk_pos g) (Nat.nth_strictMono hy)
          (Nat.nth_mem_of_infinite hy) (fun k hk ↦ (hn0 k hk).trans (blk_gt g k))⟩
  calc splittingNumber ≤ #((fun g ↦ sigmaSet (blk g)) '' D) := splittingNumber_le_of_witness hS
    _ ≤ #D := Cardinal.mk_image_le
    _ = dominatingNumber := hcard

section BoundingLeReaping

private def stairSeq (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => f (stairSeq f k) + stairSeq f k + 1

private lemma stairSeq_strictMono (f : ℕ → ℕ) : StrictMono (stairSeq f) :=
  strictMono_nat_of_lt_succ fun n ↦ by dsimp [stairSeq]; omega

private def stairSet (f : ℕ → ℕ) : Set ℕ :=
  {m | ∃ j, stairSeq f (2 * j) ≤ m ∧ m < stairSeq f (2 * j + 1)}

private lemma stairSet_infinite (f : ℕ → ℕ) : (stairSet f).Infinite := by
  refine infinite_of_forall_exists_gt fun M ↦ ?_
  have hlt : stairSeq f (2 * (M + 1)) < stairSeq f (2 * (M + 1) + 1) :=
    stairSeq_strictMono f (by omega)
  have hle : 2 * (M + 1) ≤ stairSeq f (2 * (M + 1)) :=
    (stairSeq_strictMono f).id_le (2 * (M + 1))
  exact ⟨stairSeq f (2 * (M + 1)), ⟨M + 1, le_rfl, hlt⟩, by omega⟩

private lemma stairSet_splits {f : ℕ → ℕ} {y : Set ℕ} (hy : y.Infinite)
    (hf : ∀ᶠ n in atTop, Nat.nth (· ∈ y) n < f n) : Splits (stairSet f) y := by
  rw [Filter.eventually_atTop] at hf
  obtain ⟨N, hN⟩ := hf
  have hmeet : ∀ k, N ≤ k → ∃ m ∈ y, stairSeq f k ≤ m ∧ m < stairSeq f (k + 1) := by
    intro k hk
    refine ⟨Nat.nth (· ∈ y) (stairSeq f k), Nat.nth_mem_of_infinite hy _,
      (Nat.nth_strictMono hy).id_le _, ?_⟩
    have h1 := hN (stairSeq f k) (le_trans hk ((stairSeq_strictMono f).id_le k))
    dsimp [stairSeq]
    omega
  constructor
  · refine infinite_of_forall_exists_gt fun M ↦ ?_
    obtain ⟨m, hmy, hlo, hhi⟩ := hmeet (2 * (M + N + 1)) (by omega)
    have hle : 2 * (M + N + 1) ≤ stairSeq f (2 * (M + N + 1)) :=
      (stairSeq_strictMono f).id_le (2 * (M + N + 1))
    exact ⟨m, ⟨hmy, M + N + 1, hlo, hhi⟩, by omega⟩
  · refine infinite_of_forall_exists_gt fun M ↦ ?_
    obtain ⟨m, hmy, hlo, hhi⟩ := hmeet (2 * (M + N + 1) + 1) (by omega)
    have hle : 2 * (M + N + 1) + 1 ≤ stairSeq f (2 * (M + N + 1) + 1) :=
      (stairSeq_strictMono f).id_le (2 * (M + N + 1) + 1)
    refine ⟨m, ⟨hmy, ?_⟩, by omega⟩
    rintro ⟨j, hj1, hj2⟩
    rcases le_or_gt (2 * j + 1) (2 * (M + N + 1) + 1) with h | h
    · have := (stairSeq_strictMono f).monotone h; omega
    · have := (stairSeq_strictMono f).monotone (show 2 * (M + N + 1) + 1 + 1 ≤ 2 * j by omega)
      omega

end BoundingLeReaping

/-- **`𝔟 ≤ 𝔯`**: no family of fewer than `𝔟` infinite subsets of `ℕ` can be reaping (adapted from
Halbeisen 9.4). -/
theorem boundingNumber_le_reapingNumber : boundingNumber ≤ reapingNumber := by
  obtain ⟨R, hR, hcard⟩ := reapingNumber_exists_witness
  rw [← hcard]
  by_contra hlt
  rw [not_le] at hlt
  have hGcard : #((fun y : Set ℕ ↦ Nat.nth (· ∈ y)) '' R) < boundingNumber :=
    lt_of_le_of_lt Cardinal.mk_image_le hlt
  obtain ⟨f, hf⟩ := isEventuallyBounded_iff_eventuallyLT.1
    (isEventuallyBounded_of_cardinal_lt hGcard)
  exact hR.2 ⟨stairSet f, stairSet_infinite f,
    fun y hy ↦ stairSet_splits (hR.1 y hy) (hf _ (mem_image_of_mem _ hy))⟩

section BoundingLeAlmostDisjoint

private def cumCols (z : Set ℕ) (E : ℕ → Set ℕ) : ℕ → Set ℕ
  | 0 => ∅
  | n + 1 => cumCols z E n ∪ ((E n ∪ (z ∪ {n})) \ cumCols z E n)

private def madColumn (z : Set ℕ) (E : ℕ → Set ℕ) (n : ℕ) : Set ℕ :=
  (E n ∪ (z ∪ {n})) \ cumCols z E n

private lemma cumCols_mono (z : Set ℕ) (E : ℕ → Set ℕ) : Monotone (cumCols z E) :=
  monotone_nat_of_le_succ fun _ ↦ subset_union_left

private lemma cumCols_inter_finite (z : Set ℕ) (E : ℕ → Set ℕ) (hz : z.Finite)
    (hE : ∀ j k, j ≠ k → (E j ∩ E k).Finite) (n : ℕ) :
    ∀ j, n ≤ j → (E j ∩ cumCols z E n).Finite := by
  induction n with
  | zero => intro j _; simp [cumCols]
  | succ n ih =>
    intro j hj
    have hsub : E j ∩ cumCols z E (n + 1) ⊆
        (((E j ∩ cumCols z E n) ∪ (E j ∩ E n)) ∪ z) ∪ {n} := by
      rintro x ⟨hxj, hx⟩
      rcases hx with hx | ⟨h1, -⟩
      · exact Or.inl (Or.inl (Or.inl ⟨hxj, hx⟩))
      · rcases h1 with h | h | h
        · exact Or.inl (Or.inl (Or.inr ⟨hxj, h⟩))
        · exact Or.inl (Or.inr h)
        · exact Or.inr (mem_singleton_iff.2 h)
    exact ((((ih j (by omega)).union (hE j n (by omega))).union hz).union
      (finite_singleton n)).subset hsub

private def madGfun (z : Set ℕ) (E : ℕ → Set ℕ) (x : Set ℕ) (n : ℕ) : ℕ :=
  sSup {k | Nat.nth (· ∈ madColumn z E n) k ∈ x}

private lemma le_madGfun (z : Set ℕ) (E : ℕ → Set ℕ) (hinf : ∀ n, (madColumn z E n).Infinite)
    (x : Set ℕ) (n k : ℕ) (hfin : (x ∩ madColumn z E n).Finite)
    (hk : Nat.nth (· ∈ madColumn z E n) k ∈ x) : k ≤ madGfun z E x n := by
  have hpre : {k | Nat.nth (· ∈ madColumn z E n) k ∈ x}.Finite :=
    (hfin.preimage (Nat.nth_injective (hinf n)).injOn).subset fun j hj ↦
      ⟨hj, Nat.nth_mem_of_infinite (hinf n) j⟩
  exact le_csSup hpre.bddAbove hk

end BoundingLeAlmostDisjoint

/-- **`𝔟 ≤ 𝔞`**: every MAD family has cardinality at least `𝔟` (adapted from Halbeisen 9.6). -/
theorem boundingNumber_le_almostDisjointNumber : boundingNumber ≤ almostDisjointNumber := by
  obtain ⟨A, ⟨hAinf, hAAD, hmax⟩, hAcard⟩ := almostDisjointNumber_exists_witness
  rw [← hAcard]
  let emb := hAinf.natEmbedding A
  let E : ℕ → Set ℕ := fun n ↦ (emb n).val
  have hEmem : ∀ n, E n ∈ A := fun n ↦ (emb n).property
  have hEinj : Function.Injective E := fun n k h ↦ emb.injective (Subtype.ext h)
  have hE_AD : ∀ j k, j ≠ k → (E j ∩ E k).Finite := fun j k hjk ↦
    hAAD.2 _ (hEmem j) _ (hEmem k) (fun h ↦ hjk (hEinj h))
  let z : Set ℕ := (⋃₀ A)ᶜ
  have hzdisj : ∀ x ∈ A, z ∩ x = ∅ := fun x hx ↦
    eq_empty_of_forall_notMem fun m hm ↦ hm.1 ⟨x, hx, hm.2⟩
  have hzfin : z.Finite := by
    by_contra hzinf
    have hAD' : IsAlmostDisjointFamily (insert z A) := by
      refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
      · rcases hx with rfl | hx
        · exact hzinf
        · exact hAAD.1 x hx
      · rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact absurd rfl hxy
        · simp [AlmostDisjoint, hzdisj y hy]
        · rw [AlmostDisjoint, inter_comm, hzdisj x hx]; exact finite_empty
        · exact hAAD.2 x hx y hy hxy
    have hzA : z ∈ A := hmax (insert z A) hAD' (subset_insert z A) ▸ mem_insert z A
    have hzz := hzdisj z hzA
    rw [inter_self] at hzz
    exact hzinf (hzz ▸ finite_empty)
  have hcol_inf : ∀ n, (madColumn z E n).Infinite := fun n hfin ↦ by
    have hEfin : (E n).Finite :=
      (hfin.union (cumCols_inter_finite z E hzfin hE_AD n n le_rfl)).subset fun x hx ↦ by
        by_cases hxc : x ∈ cumCols z E n
        · exact Or.inr ⟨hx, hxc⟩
        · exact Or.inl ⟨Or.inl hx, hxc⟩
    exact hAAD.1 (E n) (hEmem n) hEfin
  have hcol_ne : ∀ n k, n ≠ k → ∀ x, x ∈ madColumn z E n → x ∈ madColumn z E k → False := by
    have hsep : ∀ n k, n < k → ∀ x ∈ madColumn z E n, x ∉ madColumn z E k := fun n k hnk x hx hxk ↦
      hxk.2 (cumCols_mono z E (Nat.succ_le_of_lt hnk) (Or.inr hx))
    intro n k hnk x hxn hxk
    rcases lt_or_gt_of_ne hnk with h | h
    · exact hsep n k h x hxn hxk
    · exact hsep k n h x hxk hxn
  have hEcum : ∀ k, E k ⊆ cumCols z E (k + 1) := fun k x hx ↦ by
    by_cases hxc : x ∈ cumCols z E k
    · exact cumCols_mono z E (Nat.le_succ k) hxc
    · exact Or.inr ⟨Or.inl hx, hxc⟩
  have hxcol : ∀ x ∈ A, (∀ k, x ≠ E k) → ∀ n, (x ∩ madColumn z E n).Finite := by
    intro x hx hxne n
    refine (((hAAD.2 x hx (E n) (hEmem n) (hxne n)).union hzfin).union
      (finite_singleton n)).subset ?_
    rintro m ⟨hmx, h1, -⟩
    rcases h1 with h | h | h
    · exact Or.inl (Or.inl ⟨hmx, h⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (mem_singleton_iff.2 h)
  let B : Set (ℕ → ℕ) := madGfun z E '' {x | x ∈ A ∧ ∀ k, x ≠ E k}
  have hBunb : IsUnbounded B := by
    rw [isUnbounded_iff_eventuallyLT]
    intro f
    by_contra hcon
    push Not at hcon
    let Y : Set ℕ := range fun n ↦ Nat.nth (· ∈ madColumn z E n) (f n)
    have hYinj : Function.Injective (fun n ↦ Nat.nth (· ∈ madColumn z E n) (f n)) := by
      intro a b hab
      dsimp only at hab
      by_contra hne
      have ha : Nat.nth (· ∈ madColumn z E a) (f a) ∈ madColumn z E a :=
        Nat.nth_mem_of_infinite (hcol_inf a) (f a)
      have hb : Nat.nth (· ∈ madColumn z E b) (f b) ∈ madColumn z E b :=
        Nat.nth_mem_of_infinite (hcol_inf b) (f b)
      exact hcol_ne a b hne _ ha (hab ▸ hb)
    have hYinf : Y.Infinite := infinite_range_of_injective hYinj
    have hfinY : ∀ x ∈ A, (Y ∩ x).Finite := by
      intro x hx
      by_cases hxE : ∃ k, x = E k
      · obtain ⟨k, rfl⟩ := hxE
        refine ((finite_Iic k).image (fun n ↦ Nat.nth (· ∈ madColumn z E n) (f n))).subset ?_
        rintro m ⟨⟨n, rfl⟩, hm⟩
        refine ⟨n, ?_, rfl⟩
        by_contra hlt
        exact (Nat.nth_mem_of_infinite (hcol_inf n) (f n)).2
          (cumCols_mono z E (Nat.succ_le_of_lt (not_le.1 hlt)) (hEcum k hm))
      · have hxE' : ∀ k, x ≠ E k := fun k h ↦ hxE ⟨k, h⟩
        have hdom := hcon (madGfun z E x) ⟨x, ⟨hx, hxE'⟩, rfl⟩
        rw [Filter.eventually_atTop] at hdom
        obtain ⟨N, hN⟩ := hdom
        refine ((finite_Iio N).image (fun n ↦ Nat.nth (· ∈ madColumn z E n) (f n))).subset ?_
        rintro m ⟨⟨n, rfl⟩, hm⟩
        refine ⟨n, ?_, rfl⟩
        by_contra hge
        have h1 := le_madGfun z E hcol_inf x n (f n) (hxcol x hx hxE' n) hm
        have h2 := hN n (not_lt.1 hge)
        omega
    have hYAD : IsAlmostDisjointFamily (insert Y A) := by
      refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
      · rcases hx with rfl | hx
        · exact hYinf
        · exact hAAD.1 x hx
      · rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact absurd rfl hxy
        · exact hfinY y hy
        · rw [AlmostDisjoint, inter_comm]; exact hfinY x hx
        · exact hAAD.2 x hx y hy hxy
    have hYA : Y ∈ A := hmax (insert Y A) hYAD (subset_insert Y A) ▸ mem_insert Y A
    have hYY := hfinY Y hYA
    rw [inter_self] at hYY
    exact hYinf hYY
  exact hBunb.boundingNumber_le.trans
    (Cardinal.mk_image_le.trans (Cardinal.mk_le_mk_of_subset fun _ hx ↦ hx.1))

/-- **`ℵ₁ ≤ 𝔡`**. -/
theorem aleph_one_le_dominatingNumber : ℵ₁ ≤ dominatingNumber :=
  aleph_one_le_boundingNumber.trans boundingNumber_le_dominatingNumber

/-- **`ℵ₁ ≤ 𝔯`**. -/
theorem aleph_one_le_reapingNumber : ℵ₁ ≤ reapingNumber :=
  aleph_one_le_boundingNumber.trans boundingNumber_le_reapingNumber

/-- **`ℵ₁ ≤ 𝔞`**. -/
theorem aleph_one_le_almostDisjointNumber : ℵ₁ ≤ almostDisjointNumber :=
  aleph_one_le_boundingNumber.trans boundingNumber_le_almostDisjointNumber

/-- **`𝔱 ≤ 𝔠`** (re-exported in `CardinalCharacteristics`). -/
theorem towerNumber_le_continuum : TopologyByExample.towerNumber ≤ 𝔠 :=
  TopologyByExample.towerNumber_le_continuum

/-! ### CH collapse corollaries -/

/-- Under CH, `𝔭 = ℵ₁`. -/
theorem pseudoIntersectionNumber_eq_aleph_one_of_ch (hCH : Cardinal.continuum.{0} = ℵ₁) :
    pseudoIntersectionNumber = ℵ₁ :=
  (pseudoIntersectionNumber_le_continuum.trans hCH.le).antisymm
    aleph_one_le_pseudoIntersectionNumber

/-- Under CH, `𝔱 = ℵ₁`. -/
theorem towerNumber_eq_aleph_one_of_ch (hCH : Cardinal.continuum.{0} = ℵ₁) :
    TopologyByExample.towerNumber = ℵ₁ :=
  TopologyByExample.towerNumber_eq_aleph_one_of_continuum_eq hCH

/-- Under CH, `𝔟 = ℵ₁`. -/
theorem boundingNumber_eq_aleph_one_of_ch (hCH : Cardinal.continuum.{0} = ℵ₁) :
    boundingNumber = ℵ₁ :=
  (boundingNumber_le_continuum.trans hCH.le).antisymm aleph_one_le_boundingNumber

/-- Under CH, `𝔰 = ℵ₁`. -/
theorem splittingNumber_eq_aleph_one_of_ch (hCH : Cardinal.continuum.{0} = ℵ₁) :
    splittingNumber = ℵ₁ :=
  (splittingNumber_le_continuum.trans hCH.le).antisymm aleph_one_le_splittingNumber

/-- Under CH, `𝔡 = ℵ₁`. -/
theorem dominatingNumber_eq_aleph_one_of_ch (hCH : Cardinal.continuum.{0} = ℵ₁) :
    dominatingNumber = ℵ₁ :=
  (dominatingNumber_le_continuum.trans hCH.le).antisymm aleph_one_le_dominatingNumber

/-- Under CH, `𝔯 = ℵ₁`. -/
theorem reapingNumber_eq_aleph_one_of_ch (hCH : Cardinal.continuum.{0} = ℵ₁) :
    reapingNumber = ℵ₁ :=
  (reapingNumber_le_continuum.trans hCH.le).antisymm aleph_one_le_reapingNumber

/-- Under CH, `𝔞 = ℵ₁`. -/
theorem almostDisjointNumber_eq_aleph_one_of_ch (hCH : Cardinal.continuum.{0} = ℵ₁) :
    almostDisjointNumber = ℵ₁ :=
  (almostDisjointNumber_le_continuum.trans hCH.le).antisymm aleph_one_le_almostDisjointNumber

/-! ### `𝔭 = 𝔠` collapse corollaries -/

/-- Under `𝔭 = 𝔠`, `𝔱 = 𝔠`. -/
theorem towerNumber_eq_continuum_of_p_eq_c (hp : pseudoIntersectionNumber = 𝔠) :
    TopologyByExample.towerNumber = 𝔠 :=
  towerNumber_le_continuum.antisymm (hp ▸ pseudoIntersectionNumber_le_towerNumber)

/-- Under `𝔭 = 𝔠`, `𝔟 = 𝔠`. -/
theorem boundingNumber_eq_continuum_of_p_eq_c (hp : pseudoIntersectionNumber = 𝔠) :
    boundingNumber = 𝔠 :=
  boundingNumber_le_continuum.antisymm (hp ▸ pseudoIntersectionNumber_le_boundingNumber)

/-- Under `𝔭 = 𝔠`, `𝔰 = 𝔠`. -/
theorem splittingNumber_eq_continuum_of_p_eq_c (hp : pseudoIntersectionNumber = 𝔠) :
    splittingNumber = 𝔠 :=
  splittingNumber_le_continuum.antisymm (hp ▸ pseudoIntersectionNumber_le_splittingNumber)

/-- Under `𝔭 = 𝔠`, `𝔡 = 𝔠`. -/
theorem dominatingNumber_eq_continuum_of_p_eq_c (hp : pseudoIntersectionNumber = 𝔠) :
    dominatingNumber = 𝔠 :=
  dominatingNumber_le_continuum.antisymm
    ((hp ▸ pseudoIntersectionNumber_le_boundingNumber).trans boundingNumber_le_dominatingNumber)

/-- Under `𝔭 = 𝔠`, `𝔯 = 𝔠`. -/
theorem reapingNumber_eq_continuum_of_p_eq_c (hp : pseudoIntersectionNumber = 𝔠) :
    reapingNumber = 𝔠 :=
  reapingNumber_le_continuum.antisymm
    ((hp ▸ pseudoIntersectionNumber_le_boundingNumber).trans boundingNumber_le_reapingNumber)

/-- Under `𝔭 = 𝔠`, `𝔞 = 𝔠`. -/
theorem almostDisjointNumber_eq_continuum_of_p_eq_c (hp : pseudoIntersectionNumber = 𝔠) :
    almostDisjointNumber = 𝔠 :=
  almostDisjointNumber_le_continuum.antisymm
    ((hp ▸ pseudoIntersectionNumber_le_boundingNumber).trans
      boundingNumber_le_almostDisjointNumber)

end TopologyByExample.CardinalCharacteristics

/-!
## Part 2: Set-theoretic principles, Δ-system lemma, and ZFC implication graph
-/

namespace TopologyByExample.SetTheory

open CardinalCharacteristics

/-! ### The Δ-system lemma -/

section DeltaSystem

private lemma insert_diff_singleton_eq_of_mem {β : Type*} {t : β} {x : Set β} (h : t ∈ x) :
    insert t (x \ {t}) = x := by
  ext z
  by_cases hz : z = t <;> simp [hz, h]

private theorem delta_system_bounded {α : Type*} (n : ℕ) :
    ∀ E : Set (Set α), (∀ x ∈ E, x.Finite ∧ x.ncard ≤ n) → ¬E.Countable →
      ∃ C ⊆ E, ¬C.Countable ∧ ∃ Δ : Set α, Δ.Finite ∧
        ∀ x ∈ C, ∀ y ∈ C, x ≠ y → x ∩ y = Δ := by
  induction n with
  | zero =>
    intro E hE hnc
    exfalso
    apply hnc
    refine (countable_singleton (∅ : Set α)).mono fun x hx ↦ ?_
    obtain ⟨hfin, hcard⟩ := hE x hx
    exact (Set.ncard_eq_zero hfin).1 (by omega)
  | succ n ih =>
    intro E hE hnc
    let E₁ : Set (Set α) := {x | x ∈ E ∧ x.Nonempty}
    have hE₁E : E₁ ⊆ E := fun _ hx ↦ hx.1
    have hE₁ : ¬E₁.Countable := fun h ↦ hnc <| (h.insert (∅ : Set α)).mono fun x hx ↦ by
      rcases eq_empty_or_nonempty x with rfl | hne
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨hx, hne⟩
    obtain ⟨D, hDmax⟩ : ∃ D, Maximal
        (· ∈ {D : Set (Set α) | D ⊆ E₁ ∧ ∀ x ∈ D, ∀ y ∈ D, x ≠ y → Disjoint x y}) D := by
      apply zorn_subset
      intro c hcS hc
      refine ⟨⋃₀ c, ⟨fun x ⟨s, hs, hxs⟩ ↦ (hcS hs).1 hxs, ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
      rintro x ⟨s, hs, hxs⟩ y ⟨t, ht, hyt⟩ hxy
      rcases eq_or_ne s t with rfl | hst
      · exact (hcS hs).2 x hxs y hyt hxy
      · rcases hc hs ht hst with h | h
        · exact (hcS ht).2 x (h hxs) y hyt hxy
        · exact (hcS hs).2 x hxs y (h hyt) hxy
    obtain ⟨hDsub, hDdisj⟩ := hDmax.1
    by_cases hDc : D.Countable
    · have hT : (⋃₀ D).Countable := hDc.sUnion fun d hd ↦ (hE d (hE₁E (hDsub hd))).1.countable
      have hcover : ∀ x ∈ E₁, ∃ t ∈ x, t ∈ ⋃₀ D := by
        intro x hx
        by_cases hxD : x ∈ D
        · obtain ⟨t, ht⟩ := hx.2
          exact ⟨t, ht, mem_sUnion.2 ⟨x, hxD, ht⟩⟩
        · by_contra hno
          apply hxD
          have hdisj : ∀ d ∈ D, Disjoint x d := fun d hd ↦ disjoint_left.2 fun t ht htd ↦
            hno ⟨t, ht, mem_sUnion.2 ⟨d, hd, htd⟩⟩
          have hins : insert x D ∈ {D : Set (Set α) | D ⊆ E₁ ∧
              ∀ a ∈ D, ∀ b ∈ D, a ≠ b → Disjoint a b} := by
            refine ⟨insert_subset_iff.2 ⟨hx, hDsub⟩, fun a ha b hb hab ↦ ?_⟩
            rcases ha with rfl | ha <;> rcases hb with rfl | hb
            · exact absurd rfl hab
            · exact hdisj b hb
            · exact (hdisj a ha).symm
            · exact hDdisj a ha b hb hab
          exact hDmax.2 hins (subset_insert x D) (mem_insert x D)
      have hfind : ∃ t ∈ ⋃₀ D, ¬{x | x ∈ E₁ ∧ t ∈ x}.Countable := by
        by_contra hcon
        push Not at hcon
        apply hE₁
        refine (hT.biUnion fun t ht ↦ hcon t ht).mono fun x hx ↦ ?_
        obtain ⟨t, htx, ht⟩ := hcover x hx
        exact mem_iUnion₂.2 ⟨t, ht, ⟨hx, htx⟩⟩
      obtain ⟨t, -, htc⟩ := hfind
      let Et : Set (Set α) := {x | x ∈ E₁ ∧ t ∈ x}
      let F : Set (Set α) := (fun x ↦ x \ {t}) '' Et
      have hF_prop : ∀ y ∈ F, y.Finite ∧ y.ncard ≤ n := by
        rintro _ ⟨x, ⟨hxE₁, htx⟩, rfl⟩
        have hx := hE x (hE₁E hxE₁)
        refine ⟨hx.1.sdiff, ?_⟩
        rw [Set.ncard_sdiff_singleton_of_mem htx]
        omega
      have hFnc : ¬F.Countable := fun hFc ↦ by
        have hsub : Et ⊆ insert t '' F := fun x hx ↦
          ⟨x \ {t}, mem_image_of_mem _ hx, insert_diff_singleton_eq_of_mem hx.2⟩
        exact htc ((hFc.image (insert t)).mono hsub)
      obtain ⟨C', hC'F, hC'nc, Δ', hΔ'fin, hΔ'⟩ := ih F hF_prop hFnc
      refine ⟨{x | x ∈ Et ∧ x \ {t} ∈ C'}, fun _ hx ↦ hE₁E hx.1.1, ?_, insert t Δ',
        hΔ'fin.insert t, ?_⟩
      · intro hCc
        apply hC'nc
        refine (hCc.image (fun x ↦ x \ {t})).mono fun y hy ↦ ?_
        obtain ⟨x, hxEt, rfl⟩ := hC'F hy
        exact ⟨x, ⟨hxEt, hy⟩, rfl⟩
      · intro x hx y hy hxy
        have hne : x \ {t} ≠ y \ {t} := fun h ↦ hxy <| by
          rw [← insert_diff_singleton_eq_of_mem hx.1.2, ← insert_diff_singleton_eq_of_mem hy.1.2, h]
        have key : x ∩ y = insert t ((x \ {t}) ∩ (y \ {t})) := by
          ext z
          by_cases hz : z = t <;> simp [hz, hx.1.2, hy.1.2]
        rw [key, hΔ' (x \ {t}) hx.2 (y \ {t}) hy.2 hne]
    · exact ⟨D, fun _ hx ↦ hE₁E (hDsub hx), hDc, ∅, finite_empty, fun x hx y hy hxy ↦
        disjoint_iff_inter_eq_empty.1 (hDdisj x hx y hy hxy)⟩

end DeltaSystem

/-- **The Δ-system lemma**: every uncountable family of finite sets contains an uncountable
subfamily any two distinct members of which intersect in a fixed finite kernel `Δ` (adapted from
Halbeisen 14.2). -/
theorem exists_uncountable_delta_system {α : Type*} (E : Set (Set α))
    (hfin : ∀ x ∈ E, x.Finite) (hE : ¬E.Countable) :
    ∃ C ⊆ E, ¬C.Countable ∧ ∃ Δ : Set α, Δ.Finite ∧
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → x ∩ y = Δ := by
  have hbig : ∃ n : ℕ, ¬{x | x ∈ E ∧ x.ncard ≤ n}.Countable := by
    by_contra h
    push Not at h
    apply hE
    have hsub : E ⊆ ⋃ n : ℕ, {x | x ∈ E ∧ x.ncard ≤ n} := fun x hx ↦
      mem_iUnion.2 ⟨x.ncard, hx, le_rfl⟩
    exact (countable_iUnion h).mono hsub
  obtain ⟨n, hn⟩ := hbig
  obtain ⟨C, hCsub, hC, Δ, hΔ, hpair⟩ :=
    delta_system_bounded n {x | x ∈ E ∧ x.ncard ≤ n} (fun x hx ↦ ⟨hfin x hx.1, hx.2⟩) hn
  exact ⟨C, fun _ hx ↦ (hCsub hx).1, hC, Δ, hΔ, hpair⟩

/-! ### Forcing posets and Martin's Axiom -/

/-- Two conditions in a forcing poset are *compatible* when they have a common upper bound
(stronger extension, following Halbeisen's convention where larger elements are stronger). -/
def Compatible {P : Type*} [Preorder P] (p q : P) : Prop :=
  ∃ r : P, p ≤ r ∧ q ≤ r

/-- A *forcing antichain* is a set of pairwise incompatible conditions. -/
def IsForcingAntichain {P : Type*} [Preorder P] (A : Set P) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬Compatible p q

/-- A forcing poset satisfies the *countable chain condition* (ccc) when every forcing antichain is
countable. -/
def CCC (P : Type*) [Preorder P] : Prop :=
  ∀ A : Set P, IsForcingAntichain A → A.Countable

/-- A subset `Q` of a forcing poset is *centred* when every finite subset of `Q` has a common
upper bound in `P`. -/
def IsCentred {P : Type*} [Preorder P] (Q : Set P) : Prop :=
  ∀ F : Finset P, (F : Set P) ⊆ Q → ∃ p : P, ∀ q ∈ F, q ≤ p

/-- A forcing poset is *`σ`-centred* when it is a countable union of centred subsets. -/
def IsSigmaCentred (P : Type*) [Preorder P] : Prop :=
  ∃ C : Set (Set P), C.Countable ∧ (∀ c ∈ C, IsCentred c) ∧ ⋃₀ C = Set.univ

/-- A *poset filter* (in the upward-extension forcing order) is a nonempty, upward-directed,
downward-closed subset of `P` (Mathlib's `Order.IsIdeal`). -/
def IsPosetFilter {P : Type*} [Preorder P] (G : Set P) : Prop :=
  G.Nonempty ∧ DirectedOn (· ≤ ·) G ∧ IsLowerSet G

/-- `G` is a *`D`-generic filter* when `G` is a poset filter meeting every member of `D`. -/
def IsGenericFilter {P : Type*} [Preorder P] (D : Set (Set P)) (G : Set P) : Prop :=
  IsPosetFilter G ∧ ∀ d ∈ D, (G ∩ d).Nonempty

/-- **Martin's Axiom at cardinal `κ`**, `MA(κ)`: for every nonempty ccc poset `P : Type 0` and
every family `D` of at most `κ` open dense subsets of `P`, there exists a `D`-generic filter. -/
def MartinsAxiomKappa (κ : Cardinal.{0}) : Prop :=
  ∀ (P : Type) [Preorder P] [Nonempty P], CCC P → ∀ D : Set (Set P),
    (∀ d ∈ D, IsUpperSet d ∧ IsCofinal d) → #D ≤ κ →
      ∃ G : Set P, IsGenericFilter D G

/-- **`MA(σ-centred)` at cardinal `κ`**: the same for nonempty `σ`-centred posets. -/
def MartinsAxiomSigmaCentred (κ : Cardinal.{0}) : Prop :=
  ∀ (P : Type) [Preorder P] [Nonempty P], IsSigmaCentred P → ∀ D : Set (Set P),
    (∀ d ∈ D, IsUpperSet d ∧ IsCofinal d) → #D ≤ κ →
      ∃ G : Set P, IsGenericFilter D G

/-- **Full `MA(σ-centred)`**: `MA(σ-centred)` at every cardinal `κ < 𝔠`. -/
def MartinsAxiomSigmaCentredFull : Prop :=
  ∀ κ : Cardinal.{0}, κ < 𝔠 → MartinsAxiomSigmaCentred κ

/-- **Martin's Axiom** (`MA`): `MA(κ)` for every cardinal `κ < 𝔠`. -/
def MartinsAxiom : Prop :=
  ∀ κ : Cardinal.{0}, κ < 𝔠 → MartinsAxiomKappa κ

/-- `MA(κ)` is equivalent to the version requiring only dense (`IsCofinal`) subsets, since a
downward-closed filter meeting the upward closure of `d` meets `d`. -/
theorem martinsAxiomKappa_iff_cofinal (κ : Cardinal.{0}) :
    MartinsAxiomKappa κ ↔
      ∀ (P : Type) [Preorder P] [Nonempty P], CCC P → ∀ D : Set (Set P),
        (∀ d ∈ D, IsCofinal d) → #D ≤ κ → ∃ G : Set P, IsGenericFilter D G := by
  constructor
  · intro h P _ _ hccc D hD hle
    let up (d : Set P) : Set P := {p | ∃ q ∈ d, q ≤ p}
    have hD' : ∀ d' ∈ up '' D, IsUpperSet d' ∧ IsCofinal d' := by
      rintro _ ⟨d, hd, rfl⟩
      exact ⟨fun p q hpq ⟨r, hrd, hrp⟩ ↦ ⟨r, hrd, hrp.trans hpq⟩,
        fun p ↦ by obtain ⟨q, hqd, hpq⟩ := hD d hd p; exact ⟨q, ⟨q, hqd, le_rfl⟩, hpq⟩⟩
    obtain ⟨G, hG, hmeet⟩ := h P hccc (up '' D) hD' (Cardinal.mk_image_le.trans hle)
    refine ⟨G, hG, fun d hd ↦ ?_⟩
    obtain ⟨p, hpG, q, hqd, hqp⟩ := hmeet (up d) (mem_image_of_mem up hd)
    exact ⟨q, hG.2.2 hqp hpG, hqd⟩
  · intro h P _ _ hccc D hD hle
    exact h P hccc D (fun d hd ↦ (hD d hd).2) hle

/-- `MA(κ)` passes downward to smaller cardinals. -/
theorem martinsAxiomKappa_of_le {κ μ : Cardinal.{0}} (h : MartinsAxiomKappa κ) (hμ : μ ≤ κ) :
    MartinsAxiomKappa μ :=
  fun P _ _ hccc D hD hle ↦ h P hccc D hD (hle.trans hμ)

/-- **Rasiowa–Sikorski lemma (`MA(ℵ₀)`)**: every countable family of dense subsets of a nonempty
poset admits a generic filter (without ccc). -/
theorem martinsAxiomKappa_aleph0 : MartinsAxiomKappa ℵ₀ := by
  intro P _ _ _ D hD hle
  have hc : D.Countable := countable_coe_iff.1 (Cardinal.mk_le_aleph0_iff.1 hle)
  have : Encodable D := hc.toEncodable
  let 𝒟 : D → Order.Cofinal P := fun d ↦ ⟨d.val, (hD d.val d.property).2⟩
  let p : P := Classical.arbitrary P
  have hid := (Order.idealOfCofinals p 𝒟).isIdeal
  refine ⟨(Order.idealOfCofinals p 𝒟 : Set P), ⟨hid.Nonempty, hid.Directed, hid.IsLowerSet⟩,
    fun d hd ↦ ?_⟩
  obtain ⟨x, hxd, hxG⟩ := Order.cofinal_meets_idealOfCofinals p 𝒟 ⟨d, hd⟩
  exact ⟨x, hxG, hxd⟩

/-- Every `σ`-centred poset satisfies the countable chain condition (adapted from Halbeisen
14.S.ma_implications). -/
theorem isSigmaCentred_ccc {P : Type*} [Preorder P] (hP : IsSigmaCentred P) : CCC P := by
  classical
  obtain ⟨C, hCc, hCcen, hCcov⟩ := hP
  intro A hA
  have hsub : ∀ c ∈ C, (A ∩ c).Subsingleton := by
    intro c hc a ha b hb
    by_contra hab
    obtain ⟨p, hp⟩ := hCcen c hc ({a, b} : Finset P) fun x hx ↦ by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha.2
      · exact hb.2
    exact hA a ha.1 b hb.1 hab ⟨p, hp a (by simp), hp b (by simp)⟩
  have hcover : A ⊆ ⋃ c ∈ C, A ∩ c := fun a ha ↦ by
    have hmem : a ∈ ⋃₀ C := hCcov ▸ mem_univ a
    obtain ⟨c, hc, hac⟩ := mem_sUnion.1 hmem
    exact mem_biUnion hc ⟨ha, hac⟩
  exact (hCc.biUnion fun c hc ↦ (hsub c hc).countable).mono hcover

/-- **CH implies Martin's Axiom**: under CH every cardinal below `𝔠` is at most `ℵ₀`. -/
theorem martinsAxiom_of_ch (hCH : Cardinal.continuum.{0} = ℵ₁) : MartinsAxiom := by
  intro κ hκ
  rw [hCH, Cardinal.lt_aleph_one_iff] at hκ
  exact martinsAxiomKappa_of_le martinsAxiomKappa_aleph0 hκ

/-- **Martin's Axiom implies `MA(σ-centred)`**. -/
theorem martinsAxiomSigmaCentred_of_martinsAxiom (hMA : MartinsAxiom) :
    MartinsAxiomSigmaCentredFull :=
  fun κ hκ P _ _ hσ D hD hle ↦ hMA κ hκ P (isSigmaCentred_ccc hσ) D hD hle

/-- **`MA ∧ ¬CH` implies `MA(ℵ₁)`**. -/
theorem martinsAxiomKappa_aleph_one_of_martinsAxiom_not_ch (hMA : MartinsAxiom)
    (hnotCH : Cardinal.continuum.{0} ≠ ℵ₁) : MartinsAxiomKappa ℵ₁ :=
  hMA ℵ₁ (lt_of_le_of_ne Cardinal.aleph_one_le_continuum hnotCH.symm)

/-! ### Consequences of `MA(σ-centred)`: `𝔭 = 𝔠` and `2^κ = 𝔠` -/

section MASigmaCentredP

private structure PCond (F : Set (Set ℕ)) where
  s : Finset ℕ
  E : Finset ↥F

private instance instPreorderPCond (F : Set (Set ℕ)) : Preorder (PCond F) where
  le p q := p.s ⊆ q.s ∧ p.E ⊆ q.E ∧ ∀ n ∈ q.s, n ∉ p.s → ∀ x ∈ p.E, n ∈ (x : Set ℕ)
  le_refl _ := ⟨subset_rfl, subset_rfl, fun _ hn hn' ↦ absurd hn hn'⟩
  le_trans _ q _ h1 h2 :=
    ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, fun n hn hnp x hx ↦ by
      by_cases hnq : n ∈ q.s
      · exact h1.2.2 n hnq hnp x hx
      · exact h2.2.2 n hn hnq x (h1.2.1 hx)⟩

private instance instNonemptyPCond (F : Set (Set ℕ)) : Nonempty (PCond F) := ⟨⟨∅, ∅⟩⟩

private def pDset (F : Set (Set ℕ)) (x : ↥F) (n : ℕ) : Set (PCond F) :=
  {p | x ∈ p.E ∧ n < p.s.card}

private lemma pCond_sigmaCentred (F : Set (Set ℕ)) : IsSigmaCentred (PCond F) := by
  classical
  refine ⟨range (fun s : Finset ℕ ↦ {p : PCond F | p.s = s}), countable_range _, ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩ G hG
    have hqs : ∀ q ∈ G, q.s = s := fun q hq ↦ hG (Finset.mem_coe.2 hq)
    refine ⟨⟨s, G.biUnion (fun q ↦ q.E)⟩, fun q hq ↦ ⟨?_, Finset.subset_biUnion_of_mem _ hq, ?_⟩⟩
    · exact (hqs q hq).subset
    · intro m hm hmq _ _; exact (hmq (by rw [hqs q hq]; exact hm)).elim
  · exact eq_univ_of_forall fun p ↦ mem_sUnion.2 ⟨{q : PCond F | q.s = p.s}, ⟨p.s, rfl⟩, rfl⟩

end MASigmaCentredP

/-- **`MA(σ-centred)` implies `𝔭 = 𝔠`** (adapted from Halbeisen 14.5). -/
theorem pseudoIntersectionNumber_eq_continuum_of_maSigmaCentred
    (hMA : MartinsAxiomSigmaCentredFull) :
    pseudoIntersectionNumber = 𝔠 := by
  classical
  refine le_antisymm pseudoIntersectionNumber_le_continuum ?_
  obtain ⟨F, hs, hn, hcard⟩ := pseudoIntersectionNumber_exists_witness
  rw [← hcard]
  by_contra hlt
  rw [not_le] at hlt
  apply hn
  rcases F.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · exact ⟨univ, infinite_univ, by simp⟩
  let D : Set (Set (PCond F)) := range (fun xn : ↥F × ℕ ↦ pDset F xn.1 xn.2)
  have hD : ∀ d ∈ D, IsUpperSet d ∧ IsCofinal d := by
    rintro _ ⟨⟨x, n⟩, rfl⟩
    refine ⟨fun p q hpq hp ↦ ⟨hpq.2.1 hp.1, lt_of_lt_of_le hp.2 (Finset.card_le_card hpq.1)⟩,
      fun p ↦ ?_⟩
    have hA : (⋂ y ∈ p.E, (y : Set ℕ)).Infinite := by
      have h := hs (p.E.image Subtype.val) fun z hz ↦ by
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
        exact y.property
      simpa [Finset.set_biInter_finset_image] using h
    obtain ⟨T, hT, hTcard⟩ := (hA.sdiff p.s.finite_toSet).exists_subset_card_eq (n + 1)
    refine ⟨⟨p.s ∪ T, insert x p.E⟩, ⟨Finset.mem_insert_self _ _, ?_⟩, Finset.subset_union_left,
      Finset.subset_insert _ _, fun m hm hmp y hy ↦ ?_⟩
    · have hle : T.card ≤ (p.s ∪ T).card := Finset.card_le_card Finset.subset_union_right
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
        (by change n + 1 ≤ (p.s ∪ T).card; rw [← hTcard]; exact hle)
    · have hmT : m ∈ T := (Finset.mem_union.1 hm).resolve_left hmp
      exact mem_iInter₂.1 (hT (Finset.mem_coe.2 hmT)).1 y hy
  have hDcard : #D < 𝔠 :=
    calc #D ≤ #(↥F × ℕ) := Cardinal.mk_range_le
      _ = #F * ℵ₀ := by simp [Cardinal.mk_prod]
      _ < 𝔠 := Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hlt Cardinal.aleph0_lt_continuum
  obtain ⟨G, hGf, hmeet⟩ := hMA #D hDcard (PCond F) (pCond_sigmaCentred F) D hD le_rfl
  refine ⟨{n | ∃ p ∈ G, n ∈ p.s}, ?_, fun x hx ↦ ?_⟩
  · refine infinite_of_forall_exists_gt fun a ↦ ?_
    obtain ⟨p, hpG, hpd⟩ := hmeet (pDset F ⟨x0, hx0⟩ (a + 1)) ⟨(⟨x0, hx0⟩, a + 1), rfl⟩
    have hcardp : a + 1 < p.s.card := hpd.2
    by_contra hcon
    push Not at hcon
    have hsub : p.s ⊆ Finset.range (a + 1) := fun b hb ↦
      Finset.mem_range.2 (Nat.lt_succ_of_le (hcon b ⟨p, hpG, hb⟩))
    have := Finset.card_le_card hsub
    simp only [Finset.card_range] at this
    omega
  · obtain ⟨p, hpG, hpd⟩ := hmeet (pDset F ⟨x, hx⟩ 0) ⟨(⟨x, hx⟩, 0), rfl⟩
    refine p.s.finite_toSet.subset fun n ⟨⟨r, hrG, hnr⟩, hnx⟩ ↦ ?_
    by_contra hnp
    obtain ⟨q, -, hpq, hrq⟩ := hGf.2.1 p hpG r hrG
    exact hnx (hpq.2.2 n (hrq.1 hnr) (fun h ↦ hnp (Finset.mem_coe.2 h)) ⟨x, hx⟩ hpd.1)

section MASigmaCentredTwoPow

private structure CodeCond (A B : Set (Set ℕ)) where
  s : Finset ℕ
  G : Finset (Set ℕ)
  hG : ∀ z ∈ G, z ∈ A

private instance instPreorderCodeCond (A B : Set (Set ℕ)) : Preorder (CodeCond A B) where
  le p q := p.s ⊆ q.s ∧ p.G ⊆ q.G ∧ ∀ m ∈ q.s, m ∉ p.s → ∀ z ∈ p.G, z ∉ B → m ∉ z
  le_refl _ := ⟨subset_rfl, subset_rfl, fun _ hm hmp ↦ (hmp hm).elim⟩
  le_trans _ q _ h1 h2 :=
    ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, fun m hm hmp z hz hzB hmz ↦ by
      by_cases hmq : m ∈ q.s
      · exact h1.2.2 m hmq hmp z hz hzB hmz
      · exact h2.2.2 m hm hmq z (h1.2.1 hz) hzB hmz⟩

private instance instNonemptyCodeCond (A B : Set (Set ℕ)) : Nonempty (CodeCond A B) :=
  ⟨⟨∅, ∅, fun _ hz ↦ by simp at hz⟩⟩

private lemma code_exists (hMA : MartinsAxiomSigmaCentredFull) {A B : Set (Set ℕ)}
    (hA : IsAlmostDisjointFamily A) (hcard : #A < 𝔠) :
    ∃ c : Set ℕ, ∀ x ∈ A, (c ∩ x).Infinite ↔ x ∈ B := by
  classical
  have hσ : IsSigmaCentred (CodeCond A B) := by
    refine ⟨range (fun s : Finset ℕ ↦ {p : CodeCond A B | p.s = s}), countable_range _, ?_, ?_⟩
    · rintro _ ⟨s, rfl⟩ F hF
      refine ⟨⟨s, F.biUnion (fun p ↦ p.G), fun z hz ↦ ?_⟩, fun q hq ↦ ?_⟩
      · obtain ⟨p, -, hzp⟩ := Finset.mem_biUnion.1 hz
        exact p.hG z hzp
      · have hqs : q.s = s := hF (Finset.mem_coe.2 hq)
        exact ⟨hqs.subset, fun z hz ↦ Finset.mem_biUnion.2 ⟨q, hq, hz⟩,
          fun _ hm hmq ↦ (hmq (hqs ▸ hm)).elim⟩
    · exact eq_univ_of_forall fun p ↦
        mem_sUnion.2 ⟨{q : CodeCond A B | q.s = p.s}, mem_range_self p.s, rfl⟩
  let codeDG (x : Set ℕ) : Set (CodeCond A B) := {p | x ∈ p.G}
  let codeDS (x : Set ℕ) (n : ℕ) : Set (CodeCond A B) := {p | ∃ m ∈ p.s, m ∈ x ∧ n ≤ m}
  let f : ↥A × ℕ → Set (CodeCond A B) := fun xn ↦
    if (xn.1 : Set ℕ) ∈ B then codeDS xn.1 xn.2 else codeDG xn.1
  let D : Set (Set (CodeCond A B)) := range f
  have hD : ∀ d ∈ D, IsUpperSet d ∧ IsCofinal d := by
    rintro _ ⟨⟨⟨x, hxA⟩, n⟩, rfl⟩
    by_cases hxB : x ∈ B
    · have hfx : f (⟨x, hxA⟩, n) = codeDS x n := by simp [f, hxB]
      rw [hfx]
      refine ⟨fun _ _ hpq ⟨m, hm, hmx, hnm⟩ ↦ ⟨m, hpq.1 hm, hmx, hnm⟩, fun p ↦ ?_⟩
      have hfin : ({k | ∃ z ∈ p.G, z ∉ B ∧ k ∈ x ∧ k ∈ z} : Set ℕ).Finite := by
        have hidx : ({z | z ∈ p.G ∧ z ∉ B} : Set (Set ℕ)).Finite :=
          p.G.finite_toSet.subset fun _ hz ↦ Finset.mem_coe.2 hz.1
        refine (hidx.biUnion fun z hz ↦ hA.2 x hxA z (p.hG z hz.1)
          (fun h ↦ hz.2 (h ▸ hxB))).subset fun k ⟨z, hz, hzB, hkx, hkz⟩ ↦
            mem_iUnion₂.2 ⟨z, ⟨hz, hzB⟩, ⟨hkx, hkz⟩⟩
      obtain ⟨m, ⟨hmx, hmK⟩, hnm⟩ := ((hA.1 x hxA).sdiff hfin).exists_gt n
      refine ⟨⟨insert m p.s, p.G, p.hG⟩, ⟨m, Finset.mem_insert_self _ _, hmx, hnm.le⟩,
        Finset.subset_insert _ _, subset_rfl, fun k hk hkp z hz hzB hkz ↦ ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk'
      · exact hmK ⟨z, hz, hzB, hmx, hkz⟩
      · exact (hkp hk').elim
    · have hfx : f (⟨x, hxA⟩, n) = codeDG x := by simp [f, hxB]
      rw [hfx]
      refine ⟨fun _ _ hpq hp ↦ hpq.2.1 hp, fun p ↦ ?_⟩
      refine ⟨⟨p.s, insert x p.G, fun z hz ↦ (Finset.mem_insert.1 hz).elim
        (fun h ↦ h ▸ hxA) (p.hG z)⟩, Finset.mem_insert_self _ _, subset_rfl,
        Finset.subset_insert _ _, fun _ hm hmp ↦ (hmp hm).elim⟩
  have hDlt : #D < 𝔠 :=
    calc #D ≤ #(↥A × ℕ) := Cardinal.mk_range_le
      _ = #A * ℵ₀ := by simp [Cardinal.mk_prod]
      _ < 𝔠 := Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hcard Cardinal.aleph0_lt_continuum
  obtain ⟨G, hGf, hmeet⟩ := hMA #D hDlt (CodeCond A B) hσ D hD le_rfl
  refine ⟨{k | ∃ p ∈ G, k ∈ p.s}, fun x hxA ↦ ⟨fun hinf ↦ ?_, fun hxB ↦ ?_⟩⟩
  · by_contra hxB
    obtain ⟨p, hpG, hxp⟩ := hmeet (codeDG x) ⟨(⟨x, hxA⟩, 0), by simp [f, hxB]⟩
    refine hinf (p.s.finite_toSet.subset ?_)
    rintro k ⟨⟨r, hrG, hkr⟩, hkx⟩
    obtain ⟨t, -, hrt, hpt⟩ := hGf.2.1 r hrG p hpG
    by_contra hkp
    exact hpt.2.2 k (hrt.1 hkr) hkp x hxp hxB hkx
  · refine infinite_of_forall_exists_gt fun a ↦ ?_
    obtain ⟨p, hpG, m, hm, hmx, hma⟩ :=
      hmeet (codeDS x (a + 1)) ⟨(⟨x, hxA⟩, a + 1), by simp [f, hxB]⟩
    exact ⟨m, ⟨⟨p, hpG, hm⟩, hmx⟩, by omega⟩

end MASigmaCentredTwoPow

/-- **`MA(σ-centred)` implies `2^κ = 𝔠` for every infinite cardinal `κ < 𝔠`** (adapted from
Halbeisen 14.7). -/
theorem two_pow_eq_continuum_of_maSigmaCentred (hMA : MartinsAxiomSigmaCentredFull)
    {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (hlt : κ < 𝔠) : (2 : Cardinal.{0}) ^ κ = 𝔠 := by
  classical
  obtain ⟨A, hMAD, hAcard⟩ := exists_mad_family_card_continuum
  obtain ⟨A', hA'sub, hA'card⟩ := Cardinal.le_mk_iff_exists_subset.1 (hAcard ▸ hlt.le)
  have hA' : IsAlmostDisjointFamily A' :=
    ⟨fun x hx ↦ hMAD.2.1.1 x (hA'sub hx),
     fun x hx y hy hxy ↦ hMAD.2.1.2 x (hA'sub hx) y (hA'sub hy) hxy⟩
  have hcode : ∀ B' : Set ↥A', ∃ c : Set ℕ, ∀ x ∈ A', (c ∩ x).Infinite ↔ x ∈ Subtype.val '' B' :=
    fun B' ↦ code_exists hMA hA' (hA'card ▸ hlt)
  choose g hg using hcode
  have hinj : Function.Injective g := by
    intro B1 B2 hEq
    ext y
    have hmem : ∀ (S : Set ↥A'), y ∈ S ↔ y.val ∈ Subtype.val '' S := fun S ↦
      ⟨fun h ↦ ⟨y, h, rfl⟩, fun ⟨z, hz, hzy⟩ ↦ Subtype.ext hzy ▸ hz⟩
    rw [hmem B1, hmem B2, ← hg B1 y.val y.property, ← hg B2 y.val y.property, hEq]
  refine le_antisymm ?_ ?_
  · have hup : #(Set ↥A') ≤ #(Set ℕ) := Cardinal.mk_le_of_injective hinj
    rwa [Cardinal.mk_set, Cardinal.mk_set_nat, hA'card] at hup
  · rw [← Cardinal.two_power_aleph0]
    exact Cardinal.power_le_power_left two_ne_zero hκ

/-- Under `MA(σ-centred) ∧ ¬CH`, `2 ^ ℵ₁ = 𝔠`. -/
theorem two_pow_aleph_one_eq_continuum_of_maSigmaCentred_not_ch
    (hMA : MartinsAxiomSigmaCentredFull) (hnotCH : Cardinal.continuum.{0} ≠ ℵ₁) :
    (2 : Cardinal.{0}) ^ ℵ₁ = 𝔠 :=
  two_pow_eq_continuum_of_maSigmaCentred hMA Cardinal.aleph0_lt_aleph_one.le
    (lt_of_le_of_ne Cardinal.aleph_one_le_continuum hnotCH.symm)

/-- Under `MA(σ-centred)`, the continuum `𝔠` is a regular cardinal (adapted from Halbeisen 14.7). -/
theorem isRegular_continuum_of_maSigmaCentred (hMA : MartinsAxiomSigmaCentredFull) :
    Cardinal.IsRegular Cardinal.continuum.{0} := by
  have hω : ℵ₀ ≤ Cardinal.continuum.{0} := Cardinal.aleph0_le_continuum
  refine ⟨hω, ?_⟩
  by_contra hcon
  have hlt' : (Cardinal.ord Cardinal.continuum.{0}).cof < Cardinal.continuum.{0} :=
    lt_of_not_ge hcon
  have hκω : ℵ₀ ≤ (Cardinal.ord Cardinal.continuum.{0}).cof :=
    Ordinal.aleph0_le_cof_iff.2 (Ordinal.one_lt_cof_iff.2 (Cardinal.isSuccLimit_ord hω))
  have h2 := two_pow_eq_continuum_of_maSigmaCentred hMA hκω hlt'
  have h3 := Cardinal.lt_power_cof_ord hω
  have h4 : Cardinal.continuum.{0} ^ (Cardinal.ord Cardinal.continuum.{0}).cof =
      Cardinal.continuum.{0} := by
    calc Cardinal.continuum.{0} ^ (Cardinal.ord Cardinal.continuum.{0}).cof
        = ((2 : Cardinal.{0}) ^ (Cardinal.ord Cardinal.continuum.{0}).cof) ^
            (Cardinal.ord Cardinal.continuum.{0}).cof := by rw [h2]
      _ = (2 : Cardinal.{0}) ^
            ((Cardinal.ord Cardinal.continuum.{0}).cof *
              (Cardinal.ord Cardinal.continuum.{0}).cof) := Cardinal.power_mul.symm
      _ = (2 : Cardinal.{0}) ^ (Cardinal.ord Cardinal.continuum.{0}).cof := by
            rw [Cardinal.mul_eq_self hκω]
      _ = Cardinal.continuum.{0} := h2
  rw [h4] at h3
  exact lt_irrefl _ h3

/-! ### `MA(ℵ₁)` excludes binary Suslin trees -/

section NoSuslinFromMA

private structure TreePoset (T : SuslinLine.BinarySouslinTree) where
  val : T.Node

private instance instPreorderTreePoset (T : SuslinLine.BinarySouslinTree) :
    Preorder (TreePoset T) where
  le p q := T.Prefix p.val q.val
  le_refl p := T.prefix_refl p.val
  le_trans _ _ _ h1 h2 := T.prefix_trans h1 h2

private instance instNonemptyTreePoset (T : SuslinLine.BinarySouslinTree) :
    Nonempty (TreePoset T) :=
  ⟨⟨Classical.arbitrary T.Node⟩⟩

end NoSuslinFromMA

/-- **`MA(ℵ₁)` implies there is no normal binary Suslin tree**: forcing with the tree ordered by
extension is ccc and has `ℵ₁` open dense level sets; a generic filter yields a cofinal branch,
whose off-branch children form an uncountable antichain. -/
theorem not_existsBinarySouslinTree_of_maAlephOne (hMA : MartinsAxiomKappa ℵ₁) :
    ¬SuslinLine.ExistsBinarySouslinTree := by
  classical
  rintro ⟨T⟩
  have hccc : CCC (TreePoset T) := by
    intro A hA
    have hanti : ∀ s ∈ TreePoset.val '' A, ∀ t ∈ TreePoset.val '' A, s ≠ t → ¬T.Prefix s t := by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne hpre
      exact hA p hp q hq (fun h ↦ hne (congrArg TreePoset.val h)) ⟨q, hpre, T.prefix_refl q.val⟩
    have hinj : Function.Injective (TreePoset.val (T := T)) := fun p q h ↦ by
      cases p; cases q; cases h; rfl
    exact ((T.antichains _ hanti).preimage hinj).mono (subset_preimage_image _ _)
  let D (α : OmegaOne) : Set (TreePoset T) := {p | α ≤ T.height p.val}
  have hD : ∀ d ∈ range D, IsUpperSet d ∧ IsCofinal d := by
    rintro _ ⟨α, rfl⟩
    refine ⟨fun _ _ hpq hp ↦ hp.trans hpq.1, fun p ↦ ?_⟩
    rcases le_total α (T.height p.val) with hle | hle
    · exact ⟨p, hle, T.prefix_refl p.val⟩
    · obtain ⟨q, hqht, hpre⟩ := T.normal p.val α hle
      exact ⟨⟨q⟩, hqht.ge, hpre⟩
  have hDcard : #(range D) ≤ ℵ₁ := by
    refine Cardinal.mk_range_le.trans ?_
    change #((ω₁ : Ordinal.{0}).ToType) ≤ ℵ₁
    rw [Cardinal.mk_toType, Ordinal.card_omega]
  obtain ⟨G, hGf, hmeet⟩ := hMA (TreePoset T) hccc (range D) hD hDcard
  -- For every `α : OmegaOne`, extract the unique node of height `α` along the generic branch.
  have hbranch_ex : ∀ α : OmegaOne, ∃ b : T.Node, T.height b = α ∧ ∃ p ∈ G, T.Prefix b p.val := by
    intro α
    obtain ⟨p, hpG, hαp⟩ := hmeet (D α) (mem_range_self α)
    obtain ⟨b, hbht, hbp⟩ := T.initial p.val α hαp
    exact ⟨b, hbht, p, hpG, hbp⟩
  choose b hbht hbp using hbranch_ex
  -- Any two nodes on the branch are compatible by prefix.
  have hb_pre : ∀ {α β : OmegaOne}, α ≤ β → T.Prefix (b α) (b β) := by
    intro α β hαβ
    obtain ⟨p, hpG, hbp1⟩ := hbp α
    obtain ⟨q, hqG, hbq1⟩ := hbp β
    obtain ⟨r, -, hpr, hqr⟩ := hGf.2.1 p hpG q hqG
    have hbr1 := T.prefix_trans hbp1 hpr
    have hbr2 := T.prefix_trans hbq1 hqr
    refine ⟨by rw [hbht α, hbht β]; exact hαβ, fun γ hγ ↦ ?_⟩
    rw [hbht α] at hγ
    have h1 := hbr1.2 γ (by rw [hbht α]; exact hγ)
    have h2 := hbr2.2 γ (by rw [hbht β]; exact hγ.trans_le hαβ)
    exact h1.trans h2.symm
  -- At each `α`, pick the child of `b α` that disagrees with `b (Order.succ α)` at `α`.
  let off (α : OmegaOne) : T.Node :=
    if (b (Order.succ α)).val α = -1 then T.right (b α) else T.left (b α)
  have hoff_ht (α : OmegaOne) : T.height (off α) = Order.succ α := by
    dsimp only [off]
    split_ifs <;> simp [T.height_right, T.height_left, hbht]
  have hoff_ne (α : OmegaOne) : (off α).val α ≠ (b (Order.succ α)).val α := by
    dsimp only [off]
    split_ifs with h
    · have hr : (T.right (b α)).val α = 1 := by
        simpa [hbht α] using T.right_value (b α)
      rw [hr, h]; norm_num
    · have hl : (T.left (b α)).val α = -1 := by
        simpa [hbht α] using T.left_value (b α)
      rw [hl]
      have hαlt : α < T.height (b (Order.succ α)) := by rw [hbht]; exact Order.lt_succ α
      rcases T.binary (b (Order.succ α)) α hαlt with h1 | h1
      · exact (h h1).elim
      · rw [h1]; norm_num
  have hoff_inj : Function.Injective off := fun α β h ↦
    Order.succ_injective (by rw [← hoff_ht α, ← hoff_ht β, h])
  have hoff_anti : ∀ s ∈ range off, ∀ t ∈ range off, s ≠ t → ¬T.Prefix s t := by
    rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩ hne hpre
    have hαβ : α ≠ β := fun h ↦ hne (congrArg off h)
    have hlt : α < β := by
      have hle : Order.succ α ≤ Order.succ β := by
        rw [← hoff_ht α, ← hoff_ht β]; exact hpre.1
      exact (Order.succ_le_succ_iff.1 hle).lt_of_ne hαβ
    have hα_ht : α < T.height (off α) := by rw [hoff_ht]; exact Order.lt_succ α
    have h1 : (off α).val α = (off β).val α := hpre.2 α hα_ht
    have hβ_pre : T.Prefix (b β) (off β) := by
      dsimp only [off]
      split_ifs
      · exact T.prefix_right (b β)
      · exact T.prefix_left (b β)
    have h2 : (b β).val α = (off β).val α := hβ_pre.2 α (by rw [hbht]; exact hlt)
    have h3 : (b (Order.succ α)).val α = (b β).val α :=
      (hb_pre (Order.succ_le_of_lt hlt)).2 α (by rw [hbht]; exact Order.lt_succ α)
    exact hoff_ne α (h1.trans (h2.symm.trans h3.symm))
  have hcnt : (range off).Countable := T.antichains _ hoff_anti
  have hω1 : (univ : Set OmegaOne).Countable := by
    rw [← preimage_range (f := off)]
    exact hcnt.preimage hoff_inj
  exact not_countable_univ hω1

/-! ### Diamond implies CH and a normal binary Suslin tree -/

/-- **`◇` implies the Continuum Hypothesis** (re-exporting
`OrdinalCombinatorics.Diamond.continuum_hypothesis`). -/
theorem ch_of_diamond (h : OrdinalCombinatorics.Diamond) : Cardinal.continuum.{0} = ℵ₁ :=
  h.continuum_hypothesis

section DiamondToBinarySouslinTree

open OrdinalCombinatorics

private abbrev I := OrdinalCombinatorics.OmegaOne

private local instance : OrderBot I := WellFoundedLT.toOrderBot I
private local instance : SuccOrder I := SuccOrder.ofLinearWellFoundedLT I

/-- Order isomorphism between `TopologyByExample.OmegaOne` and `OrdinalCombinatorics.OmegaOne`. -/
private def omegaOneEquiv : TopologyByExample.OmegaOne ≃o I :=
  TopologyByExample.OmegaOne.mk.symm.trans <|
    ({ toFun := fun x ↦
         ⟨x.val, by simpa only [Nat.cast_zero, zero_add, Nat.cast_one] using x.property⟩
       invFun := fun x ↦
         ⟨x.val, by simpa only [Nat.cast_zero, zero_add, Nat.cast_one] using x.property⟩
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl
       map_rel_iff' := Iff.rfl } :
      Iio (ω₁ : Ordinal.{0}) ≃o Iio (Ordinal.omega (0 + 1 : ℕ))).trans Ordinal.ToType.mk

/-- Padded binary sequence restriction to an initial segment `Iio α`. -/
private def restrictSeq (α : I) (f : I → ℤ) : I → ℤ :=
  fun γ ↦ if γ < α then f γ else 0

/-- A sequence `f : I → ℤ` is a padded binary sequence of length `α`. -/
private def IsBinSeq (α : I) (f : I → ℤ) : Prop :=
  (∀ γ < α, f γ = -1 ∨ f γ = 1) ∧ ∀ γ, α ≤ γ → f γ = 0

private lemma restrictSeq_isBinSeq {α β : I} {f : I → ℤ} (hβα : β ≤ α) (hf : IsBinSeq α f) :
    IsBinSeq β (restrictSeq β f) := by
  refine ⟨fun γ hγ ↦ ?_, fun γ hγ ↦ ?_⟩
  · simp only [restrictSeq, hγ, ↓reduceIte]
    exact hf.1 γ (hγ.trans_le hβα)
  · simp only [restrictSeq, not_lt.2 hγ, ↓reduceIte]

private lemma restrictSeq_self {α : I} {f : I → ℤ} (hf : IsBinSeq α f) :
    restrictSeq α f = f := by
  funext γ
  by_cases hγ : γ < α
  · simp [restrictSeq, hγ]
  · simp [restrictSeq, hγ, hf.2 γ (not_lt.1 hγ)]

private lemma restrictSeq_restrictSeq {α β : I} (hβα : β ≤ α) (f : I → ℤ) :
    restrictSeq β (restrictSeq α f) = restrictSeq β f := by
  funext γ
  by_cases hγ : γ < β
  · simp [restrictSeq, hγ, hγ.trans_le hβα]
  · simp [restrictSeq, hγ]

private lemma isBinSeq_unique_height {α β : I} {f : I → ℤ} (h1 : IsBinSeq α f)
    (h2 : IsBinSeq β f) : α = β := by
  rcases lt_trichotomy α β with h | h | h
  · have hz := h1.2 α le_rfl
    rcases h2.1 α h with hb | hb <;> omega
  · exact h
  · have hz := h2.2 β le_rfl
    rcases h1.1 β h with hb | hb <;> omega

private lemma update_isBinSeq {β : I} {f : I → ℤ} (hf : IsBinSeq β f) {e : ℤ}
    (he : e = -1 ∨ e = 1) : IsBinSeq (Order.succ β) (Function.update f β e) := by
  refine ⟨fun γ hγ ↦ ?_, fun γ hγ ↦ ?_⟩
  · rw [Order.lt_succ_iff] at hγ
    rcases hγ.lt_or_eq with hlt | rfl
    · rw [Function.update_of_ne hlt.ne]
      exact hf.1 γ hlt
    · rw [Function.update_self]
      exact he
  · have hne : γ ≠ β := (Order.lt_succ_of_le (le_refl β) |>.trans_le hγ).ne'
    rw [Function.update_of_ne hne]
    exact hf.2 γ ((Order.lt_succ β).le.trans hγ)

private lemma restrictSeq_update {β : I} {f : I → ℤ} (hf : IsBinSeq β f) (e : ℤ) :
    restrictSeq β (Function.update f β e) = f := by
  funext γ
  by_cases hγ : γ < β
  · simp [restrictSeq, hγ, Function.update_of_ne hγ.ne]
  · simp [restrictSeq, hγ, hf.2 γ (not_lt.1 hγ)]

/-- A Diamond sequence for subsets of `I × ℕ`: every subset `S ⊆ I × ℕ` is guessed at
stationarily many nonzero limit stages. -/
private lemma exists_diamond_pair (d : DiamondSequence) :
    ∃ g : I → Set (I × ℕ), ∀ S : Set (I × ℕ),
      IsStationary {α : I | IsSuccLimit α ∧ g α = S ∩ (Iio α ×ˢ Set.univ)} := by
  classical
  have hcard : #(I × ℕ) = #I := by
    rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_id, Cardinal.lift_id,
      RudinDowker.cardinal_index]
    simp only [Nat.cast_zero, zero_add]
    exact Cardinal.mul_eq_left Cardinal.aleph0_lt_aleph_one.le Cardinal.aleph0_lt_aleph_one.le
      Cardinal.aleph0_ne_zero
  obtain ⟨φ⟩ := Cardinal.eq.1 hcard
  let bound (b : I) : I :=
    (exists_bound_of_countable
      ((countable_range (fun n : ℕ ↦ φ (b, n))).insert (φ.symm b).1)).choose
  have hbound (b : I) : (∀ n : ℕ, φ (b, n) < bound b) ∧ (φ.symm b).1 < bound b := by
    have hs := (exists_bound_of_countable
      ((countable_range (fun n : ℕ ↦ φ (b, n))).insert (φ.symm b).1)).choose_spec
    exact ⟨fun n ↦ hs (mem_insert_of_mem _ (mem_range_self n)), hs (mem_insert _ _)⟩
  have hC : IsClub {α : I | ∀ b < α, bound b < α} :=
    IsClub.diag omegaOne_cof_ne_aleph0 fun b ↦ isClub_Ioi (bound b)
  refine ⟨fun α ↦ φ ⁻¹' d.guess α, fun S D hD ↦ ?_⟩
  have hclub : IsClub (D ∩ ({α : I | IsSuccLimit α} ∩ {α : I | ∀ b < α, bound b < α})) :=
    hD.inter omegaOne_cof_ne_aleph0 (isClub_limitStages.inter omegaOne_cof_ne_aleph0 hC)
  obtain ⟨α, hαg, hαD, hαlim, hαcl⟩ := d.stationary (φ '' S) hclub
  refine ⟨α, ⟨hαlim, ?_⟩, hαD⟩
  ext ⟨β, n⟩
  simp only [mem_preimage, mem_inter_iff, mem_prod, mem_Iio, mem_univ, and_true]
  rw [hαg]
  simp only [mem_inter_iff, mem_image, mem_Iio]
  constructor
  · rintro ⟨⟨p, hpS, hpφ⟩, hφα⟩
    have hp : p = (β, n) := φ.injective hpφ
    subst hp
    refine ⟨hpS, ?_⟩
    have h1 : (φ.symm (φ (β, n))).1 < bound (φ (β, n)) := (hbound (φ (β, n))).2
    rw [Equiv.symm_apply_apply] at h1
    exact h1.trans (hαcl _ hφα)
  · rintro ⟨hS, hβα⟩
    exact ⟨⟨(β, n), hS, rfl⟩, (hbound β).1 n |>.trans (hαcl β hβα)⟩

/-- Predense condition for a guessed set at stage `α` relative to the earlier levels `prev`. -/
private def IsPredenseAt (α : I) (prev : ∀ β < α, ℕ → (I → ℤ))
    (G : Set (I × ℕ)) : Prop :=
  ∀ (β : I) (hβ : β < α) (n : ℕ),
    ∃ (γ : I) (hγ : γ < α) (k : ℕ) (δ : I) (hδ : δ < α) (m : ℕ),
      β ≤ γ ∧ δ ≤ γ ∧ (δ, m) ∈ G ∧
      restrictSeq β (prev γ hγ k) = prev β hβ n ∧
      restrictSeq δ (prev γ hγ k) = prev δ hδ m

/-- Normality & coherence invariant on the strict initial segment `Iio α`. -/
private def PrevGood (α : I) (prev : ∀ β < α, ℕ → (I → ℤ)) : Prop :=
  (∀ β (hβ : β < α) n, IsBinSeq β (prev β hβ n)) ∧
  (∀ β (hβ : β < α) γ (hγ : γ < α), β ≤ γ → ∀ k,
    ∃ n, prev β hβ n = restrictSeq β (prev γ hγ k)) ∧
  (∀ β (hβ : β < α) γ (hγ : γ < α), β ≤ γ → ∀ n,
    ∃ k, restrictSeq β (prev γ hγ k) = prev β hβ n)

/-- Given a coherent normal partial tree strictly below a nonzero limit stage `α`, construct a
branch of length `α` extending `prev β hβ n` (and meeting the guessed set `G` if it is predense). -/
private lemma exists_limit_branch {α : I} (hlim : IsSuccLimit α)
    (prev : ∀ β < α, ℕ → (I → ℤ)) (hgood : PrevGood α prev) (G : Set (I × ℕ))
    (β : I) (hβ : β < α) (n : ℕ) :
    ∃ f : I → ℤ, IsBinSeq α f ∧
      (∀ γ (hγ : γ < α), ∃ k, prev γ hγ k = restrictSeq γ f) ∧
      restrictSeq β f = prev β hβ n ∧
      (IsPredenseAt α prev G →
        ∃ (δ : I) (hδ : δ < α) (m : ℕ), (δ, m) ∈ G ∧ restrictSeq δ f = prev δ hδ m) := by
  classical
  obtain ⟨L⟩ := exists_ladder ⟨α, hlim⟩
  -- Step 0: jump to a node extending `prev β hβ n` and (if predense) some element of `G`.
  have hstep0 : ∃ (γ0 : I) (hγ0 : γ0 < α) (k0 : ℕ),
      β ≤ γ0 ∧ restrictSeq β (prev γ0 hγ0 k0) = prev β hβ n ∧
      (IsPredenseAt α prev G →
        ∃ (δ : I) (hδ : δ < α) (m : ℕ), δ ≤ γ0 ∧ (δ, m) ∈ G ∧
          restrictSeq δ (prev γ0 hγ0 k0) = prev δ hδ m) := by
    by_cases hp : IsPredenseAt α prev G
    · obtain ⟨γ0, hγ0, k0, δ, hδ, m, hβγ, hδγ, hG, h1, h2⟩ := hp β hβ n
      exact ⟨γ0, hγ0, k0, hβγ, h1, fun _ ↦ ⟨δ, hδ, m, hδγ, hG, h2⟩⟩
    · exact ⟨β, hβ, n, le_rfl, restrictSeq_self (hgood.1 β hβ n), fun h ↦ (hp h).elim⟩
  obtain ⟨γ0, hγ0, k0, hβγ0, hres0, hseal0⟩ := hstep0
  -- Build a cofinal chain `c : ℕ → {γ : I // γ < α} × ℕ` above `(γ0, k0)`.
  let extStep (j : ℕ) (cur : {γ : I // γ < α} × ℕ) : {γ : I // γ < α} × ℕ :=
    let γ' : I := max cur.1.val (L.point j)
    have hγ' : γ' < α := max_lt cur.1.property (L.below j)
    let k' := (hgood.2.2 cur.1.val cur.1.property γ' hγ' (le_max_left _ _) cur.2).choose
    (⟨γ', hγ'⟩, k')
  let chain : ℕ → {γ : I // γ < α} × ℕ :=
    Nat.rec (⟨γ0, hγ0⟩, k0) extStep
  have hchain_succ (j : ℕ) :
      (chain j).1.val ≤ (chain (j + 1)).1.val ∧
      L.point j ≤ (chain (j + 1)).1.val ∧
      restrictSeq (chain j).1.val
          (prev (chain (j + 1)).1.val (chain (j + 1)).1.property (chain (j + 1)).2) =
        prev (chain j).1.val (chain j).1.property (chain j).2 := by
    refine ⟨le_max_left _ _, le_max_right _ _, ?_⟩
    exact (hgood.2.2 (chain j).1.val (chain j).1.property _ _ (le_max_left _ _)
      (chain j).2).choose_spec
  have hchain_mono : Monotone (fun j ↦ (chain j).1.val) :=
    monotone_nat_of_le_succ fun j ↦ (hchain_succ j).1
  have hchain_coh : ∀ {i j : ℕ}, i ≤ j →
      restrictSeq (chain i).1.val (prev (chain j).1.val (chain j).1.property (chain j).2) =
        prev (chain i).1.val (chain i).1.property (chain i).2 := by
    intro i j hij
    induction hij with
    | refl => exact restrictSeq_self (hgood.1 _ _ _)
    | @step m hm ih =>
      rw [← ih, ← (hchain_succ m).2.2, restrictSeq_restrictSeq (hchain_mono hm)]
  have hchain_cof (γ : I) (hγ : γ < α) : ∃ j, γ < (chain j).1.val := by
    obtain ⟨j, hj⟩ := L.cofinal γ hγ
    exact ⟨j + 1, hj.trans_le (hchain_succ j).2.1⟩
  let f : I → ℤ := fun ξ ↦
    if hξ : ξ < α then
      let j := (hchain_cof ξ hξ).choose
      prev (chain j).1.val (chain j).1.property (chain j).2 ξ
    else 0
  have hf_agree (j : ℕ) : restrictSeq (chain j).1.val f =
      prev (chain j).1.val (chain j).1.property (chain j).2 := by
    funext ξ
    by_cases hξ : ξ < (chain j).1.val
    · have hξα : ξ < α := hξ.trans (chain j).1.property
      simp only [restrictSeq, hξ, ↓reduceIte, f, hξα, ↓reduceDIte]
      set i := (hchain_cof ξ hξα).choose
      have hi : ξ < (chain i).1.val := (hchain_cof ξ hξα).choose_spec
      rcases le_total i j with hij | hji
      · have h := congrFun (hchain_coh hij) ξ
        simpa [restrictSeq, hi] using h.symm
      · have h := congrFun (hchain_coh hji) ξ
        simpa [restrictSeq, hξ] using h
    · simp only [restrictSeq, hξ, ↓reduceIte]
      exact ((hgood.1 _ _ _).2 ξ (not_lt.1 hξ)).symm
  have hf_bin : IsBinSeq α f := by
    refine ⟨fun ξ hξ ↦ ?_, fun ξ hξ ↦ by simp [f, not_lt.2 hξ]⟩
    obtain ⟨j, hj⟩ := hchain_cof ξ hξ
    have h := congrFun (hf_agree j) ξ
    simp only [restrictSeq, hj, ↓reduceIte] at h
    rw [h]
    exact (hgood.1 _ _ _).1 ξ hj
  have hf0 : restrictSeq γ0 f = prev γ0 hγ0 k0 := hf_agree 0
  refine ⟨f, hf_bin, fun γ hγ ↦ ?_, ?_, fun hp ↦ ?_⟩
  · obtain ⟨j, hj⟩ := hchain_cof γ hγ
    obtain ⟨k, hk⟩ := hgood.2.1 γ hγ (chain j).1.val (chain j).1.property hj.le (chain j).2
    refine ⟨k, ?_⟩
    rw [hk, ← hf_agree j, restrictSeq_restrictSeq hj.le]
  · rw [← hres0, ← hf0, restrictSeq_restrictSeq hβγ0]
  · obtain ⟨δ, hδ, m, hδγ0, hG, hresδ⟩ := hseal0 hp
    exact ⟨δ, hδ, m, hG, by rw [← hresδ, ← hf0, restrictSeq_restrictSeq hδγ0]⟩

/-- One limit-stage step: enumerate the branches extending every earlier node. -/
private lemma exists_limit_level {α : I} (hlim : IsSuccLimit α)
    (prev : ∀ β < α, ℕ → (I → ℤ)) (hgood : PrevGood α prev) (G : Set (I × ℕ)) :
    ∃ lev : ℕ → (I → ℤ),
      (∀ n, IsBinSeq α (lev n)) ∧
      (∀ γ (hγ : γ < α) k, ∃ n, prev γ hγ n = restrictSeq γ (lev k)) ∧
      (∀ β (hβ : β < α) n, ∃ k, restrictSeq β (lev k) = prev β hβ n) ∧
      (IsPredenseAt α prev G → ∀ k,
        ∃ (δ : I) (hδ : δ < α) (m : ℕ), (δ, m) ∈ G ∧ restrictSeq δ (lev k) = prev δ hδ m) := by
  classical
  have hne : Nonempty (Iio α × ℕ) := ⟨(⟨⊥, hlim.bot_lt⟩, 0)⟩
  obtain ⟨surj, hsurj⟩ := exists_surjective_nat (Iio α × ℕ)
  let branch (p : Iio α × ℕ) : I → ℤ :=
    (exists_limit_branch hlim prev hgood G p.1.val p.1.property p.2).choose
  have hbr (p : Iio α × ℕ) :=
    (exists_limit_branch hlim prev hgood G p.1.val p.1.property p.2).choose_spec
  refine ⟨fun k ↦ branch (surj k), fun k ↦ (hbr (surj k)).1,
    fun γ hγ k ↦ (hbr (surj k)).2.1 γ hγ, fun β hβ n ↦ ?_,
    fun hp k ↦ (hbr (surj k)).2.2.2 hp⟩
  obtain ⟨k, hk⟩ := hsurj (⟨β, hβ⟩, n)
  exact ⟨k, by dsimp only; rw [hk]; exact (hbr (⟨β, hβ⟩, n)).2.2.1⟩

open Classical in
/-- One recursive step of Jensen's `◇`-tree construction on `I`: at `⊥` use the constant zero
sequence; at a limit stage seal the diamond guess; at a successor stage split every node. -/
private def diamondTreeStep (g : I → Set (I × ℕ)) (α : I)
    (prev : ∀ β < α, ℕ → (I → ℤ)) : ℕ → (I → ℤ) :=
  if hbot : α = ⊥ then
    fun _ _ ↦ 0
  else if hlim : IsSuccLimit α then
    if hgood : PrevGood α prev then
      (exists_limit_level hlim prev hgood (g α)).choose
    else fun _ _ ↦ 0
  else
    have hsucc : ∃ β, β < α ∧ Order.succ β = α := by
      have hnotpre : ¬IsSuccPrelimit α := fun hp ↦
        hlim ⟨not_isMin_of_lt (bot_lt_iff_ne_bot.2 hbot), hp⟩
      rw [isSuccPrelimit_iff_succ_lt] at hnotpre
      push Not at hnotpre
      obtain ⟨β, hβα, hαβ⟩ := hnotpre
      exact ⟨β, hβα, le_antisymm (Order.succ_le_of_lt hβα) hαβ⟩
    let β := hsucc.choose
    have hβ : β < α := hsucc.choose_spec.1
    fun k ↦
      if k % 2 = 0 then Function.update (prev β hβ (k / 2)) β (-1)
      else Function.update (prev β hβ (k / 2)) β 1

/-- Level enumeration of Jensen's `◇`-tree built by transfinite recursion along `I`. -/
private def diamondTreeNode (g : I → Set (I × ℕ)) : I → ℕ → (I → ℤ) :=
  wellFounded_lt.fix (diamondTreeStep g)

private lemma diamondTreeNode_eq (g : I → Set (I × ℕ)) (α : I) :
    diamondTreeNode g α = diamondTreeStep g α (fun β _ ↦ diamondTreeNode g β) := by
  dsimp only [diamondTreeNode]; rw [WellFounded.fix_eq]

private lemma diamondTreeNode_inv (g : I → Set (I × ℕ)) (α : I) :
    (∀ n, IsBinSeq α (diamondTreeNode g α n)) ∧
    (∀ β ≤ α, ∀ k, ∃ n, diamondTreeNode g β n = restrictSeq β (diamondTreeNode g α k)) ∧
    (∀ β ≤ α, ∀ n, ∃ k, restrictSeq β (diamondTreeNode g α k) = diamondTreeNode g β n) := by
  classical
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    have hpg : PrevGood α (fun β _ ↦ diamondTreeNode g β) :=
      ⟨fun β hβ n ↦ (ih β hβ).1 n,
       fun β hβ γ hγ hβγ k ↦ (ih γ hγ).2.1 β hβγ k,
       fun β hβ γ hγ hβγ n ↦ (ih γ hγ).2.2 β hβγ n⟩
    by_cases hbot : α = ⊥
    · subst hbot
      have heq : diamondTreeNode g ⊥ = fun _ _ ↦ 0 := by
        rw [diamondTreeNode_eq]; simp [diamondTreeStep]
      refine ⟨fun k ↦ by rw [heq]; exact ⟨fun _ h ↦ (not_lt_bot h).elim, fun _ _ ↦ rfl⟩,
        fun β hβ k ↦ ?_, fun β hβ n ↦ ?_⟩
      · have hβ0 : β = ⊥ := le_bot_iff.1 hβ
        subst hβ0
        exact ⟨0, by rw [heq]; funext γ; simp [restrictSeq, not_lt_bot]⟩
      · have hβ0 : β = ⊥ := le_bot_iff.1 hβ
        subst hβ0
        exact ⟨0, by rw [heq]; funext γ; simp [restrictSeq, not_lt_bot]⟩
    · by_cases hlim : IsSuccLimit α
      · have heq : diamondTreeNode g α =
            (exists_limit_level hlim (fun β _ ↦ diamondTreeNode g β) hpg (g α)).choose := by
          rw [diamondTreeNode_eq]
          simp only [diamondTreeStep, hbot, ↓reduceDIte, hlim, hpg]
        have hspec :=
          (exists_limit_level hlim (fun β _ ↦ diamondTreeNode g β) hpg (g α)).choose_spec
        refine ⟨fun k ↦ heq ▸ hspec.1 k, fun β hβα k ↦ ?_, fun β hβα n ↦ ?_⟩
        · rcases hβα.eq_or_lt with rfl | hlt
          · exact ⟨k, (restrictSeq_self (heq ▸ hspec.1 k)).symm⟩
          · rw [heq]; exact hspec.2.1 β hlt k
        · rcases hβα.eq_or_lt with rfl | hlt
          · exact ⟨n, restrictSeq_self (heq ▸ hspec.1 n)⟩
          · rw [heq]; exact hspec.2.2.1 β hlt n
      · have hsucc : ∃ β, β < α ∧ Order.succ β = α := by
          have hnotpre : ¬IsSuccPrelimit α := fun hp ↦
            hlim ⟨not_isMin_of_lt (bot_lt_iff_ne_bot.2 hbot), hp⟩
          rw [isSuccPrelimit_iff_succ_lt] at hnotpre
          push Not at hnotpre
          obtain ⟨β, hβα, hαβ⟩ := hnotpre
          exact ⟨β, hβα, le_antisymm (Order.succ_le_of_lt hβα) hαβ⟩
        set β := hsucc.choose
        have hβα : β < α := hsucc.choose_spec.1
        have hsuccβ : Order.succ β = α := hsucc.choose_spec.2
        have heq : diamondTreeNode g α = fun k ↦
            if k % 2 = 0 then Function.update (diamondTreeNode g β (k / 2)) β (-1)
            else Function.update (diamondTreeNode g β (k / 2)) β 1 := by
          rw [diamondTreeNode_eq]
          simp only [diamondTreeStep, hbot, ↓reduceDIte, hlim]
          rfl
        have hbinα : ∀ k, IsBinSeq α (diamondTreeNode g α k) := fun k ↦ by
          rw [heq, ← hsuccβ]
          dsimp only
          split_ifs
          · exact update_isBinSeq ((ih β hβα).1 (k / 2)) (Or.inl rfl)
          · exact update_isBinSeq ((ih β hβα).1 (k / 2)) (Or.inr rfl)
        have hresβ : ∀ k, restrictSeq β (diamondTreeNode g α k) = diamondTreeNode g β (k / 2) :=
          fun k ↦ by
            rw [heq]
            dsimp only
            split_ifs <;> exact restrictSeq_update ((ih β hβα).1 (k / 2)) _
        refine ⟨hbinα, fun γ hγα k ↦ ?_, fun γ hγα n ↦ ?_⟩
        · rcases hγα.eq_or_lt with rfl | hlt
          · exact ⟨k, (restrictSeq_self (hbinα k)).symm⟩
          · have hγβ : γ ≤ β := Order.lt_succ_iff.1 (hsuccβ.symm ▸ hlt)
            obtain ⟨m, hm⟩ := (ih β hβα).2.1 γ hγβ (k / 2)
            exact ⟨m, by rw [hm, ← hresβ k, restrictSeq_restrictSeq hγβ]⟩
        · rcases hγα.eq_or_lt with rfl | hlt
          · exact ⟨n, restrictSeq_self (hbinα n)⟩
          · have hγβ : γ ≤ β := Order.lt_succ_iff.1 (hsuccβ.symm ▸ hlt)
            obtain ⟨m, hm⟩ := (ih β hβα).2.2 γ hγβ n
            refine ⟨2 * m, ?_⟩
            rw [← hm, ← restrictSeq_restrictSeq hγβ (diamondTreeNode g α (2 * m)), hresβ (2 * m)]
            have : 2 * m / 2 = m := by omega
            rw [this]

private lemma diamondTreeNode_split (g : I → Set (I × ℕ)) (β : I) (n : ℕ) (e : ℤ)
    (he : e = -1 ∨ e = 1) :
    ∃ k, diamondTreeNode g (Order.succ β) k = Function.update (diamondTreeNode g β n) β e := by
  classical
  have hbot : Order.succ β ≠ ⊥ := (bot_le.trans_lt (Order.lt_succ β)).ne'
  have hlim : ¬IsSuccLimit (Order.succ β) := fun hl ↦ (hl.succ_lt (Order.lt_succ β)).false
  have hsucc : ∃ γ, γ < Order.succ β ∧ Order.succ γ = Order.succ β := ⟨β, Order.lt_succ β, rfl⟩
  have heq : diamondTreeNode g (Order.succ β) = fun k ↦
      if k % 2 = 0 then Function.update (diamondTreeNode g β (k / 2)) β (-1)
      else Function.update (diamondTreeNode g β (k / 2)) β 1 := by
    have hne : diamondTreeStep g (Order.succ β) (fun γ _ ↦ diamondTreeNode g γ) = fun k ↦
        if k % 2 = 0 then
          Function.update (diamondTreeNode g hsucc.choose (k / 2)) hsucc.choose (-1)
        else
          Function.update (diamondTreeNode g hsucc.choose (k / 2)) hsucc.choose 1 := by
      simp only [diamondTreeStep, hbot, ↓reduceDIte, hlim]
    have hch : hsucc.choose = β := Order.succ_injective hsucc.choose_spec.2
    rw [diamondTreeNode_eq, hne, hch]
  rcases he with rfl | rfl
  · refine ⟨2 * n, ?_⟩
    rw [heq]
    have h1 : 2 * n % 2 = 0 := by omega
    have h2 : 2 * n / 2 = n := by omega
    simp [h1, h2]
  · refine ⟨2 * n + 1, ?_⟩
    rw [heq]
    have h2 : (2 * n + 1) / 2 = n := by omega
    simp [h2]

private lemma diamondTreeNode_seal (g : I → Set (I × ℕ)) {α : I} (hlim : IsSuccLimit α)
    (hpred : IsPredenseAt α (fun β _ ↦ diamondTreeNode g β) (g α)) (k : ℕ) :
    ∃ (δ : I) (_ : δ < α) (m : ℕ),
      (δ, m) ∈ g α ∧ restrictSeq δ (diamondTreeNode g α k) = diamondTreeNode g δ m := by
  classical
  have hbot : α ≠ ⊥ := hlim.bot_lt.ne'
  have hpg : PrevGood α (fun β _ ↦ diamondTreeNode g β) :=
    ⟨fun β _ n ↦ (diamondTreeNode_inv g β).1 n,
     fun β _ γ _ hβγ k ↦ (diamondTreeNode_inv g γ).2.1 β hβγ k,
     fun β _ γ _ hβγ n ↦ (diamondTreeNode_inv g γ).2.2 β hβγ n⟩
  have heq : diamondTreeNode g α =
      (exists_limit_level hlim (fun β _ ↦ diamondTreeNode g β) hpg (g α)).choose := by
    rw [diamondTreeNode_eq]
    simp only [diamondTreeStep, hbot, ↓reduceDIte, hlim, hpg]
  rw [heq]
  exact (exists_limit_level hlim (fun β _ ↦ diamondTreeNode g β) hpg (g α)).choose_spec.2.2.2
    hpred k

private lemma diamondTreeNode_antichain_countable (g : I → Set (I × ℕ))
    (hg : ∀ S : Set (I × ℕ),
      IsStationary {α : I | IsSuccLimit α ∧ g α = S ∩ (Iio α ×ˢ (Set.univ : Set ℕ))})
    (A : Set {f : I → ℤ | ∃ α n, diamondTreeNode g α n = f})
    (hA : ∀ s ∈ A, ∀ t ∈ A, s ≠ t →
      ¬(s.property.choose ≤ t.property.choose ∧
        restrictSeq s.property.choose t.val = s.val)) :
    A.Countable := by
  classical
  let node := diamondTreeNode g
  let Tset : Set (I → ℤ) := {f | ∃ α n, node α n = f}
  let htI (f : Tset) : I := f.property.choose
  have hhtI_bin (f : Tset) : IsBinSeq (htI f) f.val := by
    obtain ⟨n, hn⟩ := f.property.choose_spec
    rw [← hn]
    exact (diamondTreeNode_inv g _).1 n
  have hhtI_eq {α : I} {n : ℕ} {f : Tset} (hf : node α n = f.val) : htI f = α :=
    isBinSeq_unique_height (hhtI_bin f) (hf ▸ (diamondTreeNode_inv g α).1 n)
  let PreI (s t : Tset) : Prop := htI s ≤ htI t ∧ restrictSeq (htI s) t.val = s.val
  let Anti : Set (Set Tset) := {M | ∀ s ∈ M, ∀ t ∈ M, s ≠ t → ¬PreI s t}
  obtain ⟨M, hAM, hMmax⟩ := zorn_subset_nonempty Anti
    (fun c hc hch _ ↦ ⟨⋃₀ c, fun s ⟨u, hu, hsu⟩ t ⟨v, hv, htv⟩ hne ↦ by
      rcases hch.total hu hv with h | h
      · exact hc hv s (h hsu) t htv hne
      · exact hc hu s hsu t (h htv) hne, fun _ hs ↦ subset_sUnion_of_mem hs⟩) A hA
  have hM : ∀ s ∈ M, ∀ t ∈ M, s ≠ t → ¬PreI s t := hMmax.1
  have hMpred : ∀ (β : I) (n : ℕ), ∃ (γ : I) (k : ℕ) (δ : I) (m : ℕ),
      β ≤ γ ∧ δ ≤ γ ∧ (⟨node δ m, ⟨δ, m, rfl⟩⟩ : Tset) ∈ M ∧
      restrictSeq β (node γ k) = node β n ∧ restrictSeq δ (node γ k) = node δ m := by
    intro β n
    let s : Tset := ⟨node β n, ⟨β, n, rfl⟩⟩
    by_cases hsM : s ∈ M
    · exact ⟨β, n, β, n, le_rfl, le_rfl, hsM,
        restrictSeq_self ((diamondTreeNode_inv g β).1 n),
        restrictSeq_self ((diamondTreeNode_inv g β).1 n)⟩
    · have hnot : ¬insert s M ∈ Anti := fun h ↦
        hsM (hMmax.2 h (subset_insert s M) (mem_insert s M))
      have hcomp : ∃ t ∈ M, PreI s t ∨ PreI t s := by
        by_contra hno
        push Not at hno
        apply hnot
        intro u hu v hv huv
        rcases hu with rfl | hu <;> rcases hv with rfl | hv
        · exact absurd rfl huv
        · exact (hno v hv).1
        · exact (hno u hu).2
        · exact hM u hu v hv huv
      obtain ⟨t, htM, hst | hts⟩ := hcomp
      · obtain ⟨δ, m, htm⟩ := t.property
        have hht_s : htI s = β := hhtI_eq (f := s) rfl
        have hht_t : htI t = δ := hhtI_eq (f := t) htm
        have hβδ : β ≤ δ := hht_s ▸ hht_t ▸ hst.1
        have hres : restrictSeq β (node δ m) = node β n := by
          have := hst.2; rwa [hht_s, ← htm] at this
        have htEq : (⟨node δ m, ⟨δ, m, rfl⟩⟩ : Tset) = t := Subtype.ext htm
        exact ⟨δ, m, δ, m, hβδ, le_rfl, htEq ▸ htM, hres,
          restrictSeq_self ((diamondTreeNode_inv g δ).1 m)⟩
      · obtain ⟨δ, m, htm⟩ := t.property
        have hht_s : htI s = β := hhtI_eq (f := s) rfl
        have hht_t : htI t = δ := hhtI_eq (f := t) htm
        have hδβ : δ ≤ β := hht_s ▸ hht_t ▸ hts.1
        have hres : restrictSeq δ (node β n) = node δ m := by
          have := hts.2; rwa [hht_t, ← htm] at this
        have htEq : (⟨node δ m, ⟨δ, m, rfl⟩⟩ : Tset) = t := Subtype.ext htm
        exact ⟨β, n, δ, m, le_rfl, hδβ, htEq ▸ htM,
          restrictSeq_self ((diamondTreeNode_inv g β).1 n), hres⟩
  choose γw kw δw mw hβγw hδγw hMw hres1w hres2w using hMpred
  let bnd (β : I) : I :=
    (exists_bound_of_countable
      ((countable_range (fun n ↦ γw β n)).union (countable_range (fun n ↦ δw β n)))).choose
  have hbnd (β : I) (n : ℕ) : γw β n < bnd β ∧ δw β n < bnd β := by
    have hs := (exists_bound_of_countable
      ((countable_range (fun n ↦ γw β n)).union (countable_range (fun n ↦ δw β n)))).choose_spec
    exact ⟨hs (Or.inl (mem_range_self n)), hs (Or.inr (mem_range_self n))⟩
  have hCM : IsClub {α : I | ∀ β < α, bnd β < α} :=
    IsClub.diag omegaOne_cof_ne_aleph0 fun β ↦ isClub_Ioi (bnd β)
  let S : Set (I × ℕ) := {p | (⟨node p.1 p.2, ⟨p.1, p.2, rfl⟩⟩ : Tset) ∈ M}
  obtain ⟨α, ⟨hαlim, hαg⟩, hαcl⟩ := hg S hCM
  have hpred : IsPredenseAt α (fun β _ ↦ node β) (g α) := by
    intro β hβ n
    have hγlt : γw β n < α := (hbnd β n).1.trans (hαcl β hβ)
    have hδlt : δw β n < α := (hbnd β n).2.trans (hαcl β hβ)
    refine ⟨γw β n, hγlt, kw β n, δw β n, hδlt, mw β n, hβγw β n, hδγw β n, ?_,
      hres1w β n, hres2w β n⟩
    rw [hαg]
    exact ⟨hMw β n, hδlt, trivial⟩
  have hMsub : M ⊆ {t : Tset | htI t < α} := by
    intro t htM
    by_contra hge
    change ¬htI t < α at hge
    rw [not_lt] at hge
    obtain ⟨β, n, htn⟩ := t.property
    have hht : htI t = β := hhtI_eq htn
    have hαβ : α ≤ β := hht ▸ hge
    obtain ⟨k, hk⟩ := (diamondTreeNode_inv g β).2.1 α hαβ n
    obtain ⟨δ, hδα, m, hδg, hresδ⟩ := diamondTreeNode_seal g hαlim hpred k
    rw [hαg] at hδg
    let v : Tset := ⟨node δ m, ⟨δ, m, rfl⟩⟩
    have hvM : v ∈ M := hδg.1
    have hvht : htI v = δ := hhtI_eq (f := v) rfl
    have hvt_ne : v ≠ t := fun h ↦ by
      have := congrArg htI h
      rw [hvht, hht] at this
      exact (hδα.trans_le hαβ).ne this
    have hvt_pre : PreI v t := by
      refine ⟨by rw [hvht, hht]; exact hδα.le.trans hαβ, ?_⟩
      rw [hvht, ← htn]
      change restrictSeq δ (diamondTreeNode g β n) = diamondTreeNode g δ m
      rw [← hresδ, hk, restrictSeq_restrictSeq hδα.le]
    exact hM v hvM t htM hvt_ne hvt_pre
  have hcnt_lt : {t : Tset | htI t < α}.Countable := by
    have hsub : {t : Tset | htI t < α} ⊆
        range (fun p : Iio α × ℕ ↦ (⟨node p.1.val p.2, ⟨p.1.val, p.2, rfl⟩⟩ : Tset)) := by
      intro t ht
      obtain ⟨β, n, htn⟩ := t.property
      have hht : htI t = β := hhtI_eq htn
      exact ⟨(⟨β, hht ▸ ht⟩, n), Subtype.ext htn⟩
    exact (countable_range _).mono hsub
  exact hcnt_lt.mono (hAM.trans hMsub)

/-- **`◇` implies the existence of a normal binary Suslin tree** (Jensen's 1968 construction):
levels are built by transfinite recursion on `ω₁` as countable families of padded binary sequences,
splitting at successor stages and sealing every diamond-guessed predense set at limit stages. -/
theorem existsBinarySouslinTree_of_diamond (hD : OrdinalCombinatorics.Diamond) :
    SuslinLine.ExistsBinarySouslinTree := by
  classical
  obtain ⟨d⟩ := hD
  obtain ⟨g, hg⟩ := exists_diamond_pair d
  let node := diamondTreeNode g
  have hInv := diamondTreeNode_inv g
  let Tset : Set (I → ℤ) := {f | ∃ α n, node α n = f}
  let htI (f : Tset) : I := f.property.choose
  have hhtI_bin (f : Tset) : IsBinSeq (htI f) f.val := by
    obtain ⟨n, hn⟩ := f.property.choose_spec
    rw [← hn]
    exact (hInv _).1 n
  have hhtI_eq {α : I} {n : ℕ} {f : Tset} (hf : node α n = f.val) : htI f = α :=
    isBinSeq_unique_height (hhtI_bin f) (hf ▸ (hInv α).1 n)
  let PreI (s t : Tset) : Prop := htI s ≤ htI t ∧ restrictSeq (htI s) t.val = s.val
  have hPreI_iff (s t : Tset) :
      PreI s t ↔ htI s ≤ htI t ∧ ∀ a < htI s, s.val a = t.val a := by
    constructor
    · rintro ⟨hle, hres⟩
      refine ⟨hle, fun a ha ↦ ?_⟩
      have := congrFun hres a
      simpa [restrictSeq, ha] using this.symm
    · rintro ⟨hle, hag⟩
      refine ⟨hle, ?_⟩
      funext a
      by_cases ha : a < htI s
      · simp [restrictSeq, ha, hag a ha]
      · simp [restrictSeq, ha, (hhtI_bin s).2 a (not_lt.1 ha)]
  -- Transport `Tset` from `I` to `TopologyByExample.OmegaOne` via `omegaOneEquiv`.
  let toNode (f : I → ℤ) : Lex (TopologyByExample.OmegaOne → ℤ) := toLex (f ∘ omegaOneEquiv)
  have htoNode_inj : Function.Injective toNode := fun f g h ↦ by
    funext x
    have h' := congrFun (congrArg ofLex h) (omegaOneEquiv.symm x)
    simpa [toNode] using h'
  let nodes : Set (Lex (TopologyByExample.OmegaOne → ℤ)) := toNode '' Tset
  let liftT (t : nodes) : Tset := ⟨t.property.choose, t.property.choose_spec.1⟩
  have hlift_eq (t : nodes) : toNode (liftT t).val = t.val := t.property.choose_spec.2
  have hlift_inj : Function.Injective liftT := fun s t h ↦ by
    apply Subtype.ext
    rw [← hlift_eq s, ← hlift_eq t, h]
  let ht (t : nodes) : TopologyByExample.OmegaOne := omegaOneEquiv.symm (htI (liftT t))
  have hht_val (t : nodes) (a : TopologyByExample.OmegaOne) :
      t.val a = (liftT t).val (omegaOneEquiv a) := by
    have := congrArg ofLex (hlift_eq t)
    exact (congrFun this a).symm
  have hpre_iff (s t : nodes) :
      SuslinLine.IsPrefix ht s t ↔ PreI (liftT s) (liftT t) := by
    rw [hPreI_iff]
    constructor
    · rintro ⟨hle, hag⟩
      refine ⟨omegaOneEquiv.symm.le_iff_le.1 hle, fun a ha ↦ ?_⟩
      have h1 := hag (omegaOneEquiv.symm a) (by
        change omegaOneEquiv.symm a < omegaOneEquiv.symm (htI (liftT s))
        exact omegaOneEquiv.symm.lt_iff_lt.2 ha)
      simpa [hht_val] using h1
    · rintro ⟨hle, hag⟩
      refine ⟨omegaOneEquiv.symm.le_iff_le.2 hle, fun a ha ↦ ?_⟩
      rw [hht_val s a, hht_val t a]
      exact hag (omegaOneEquiv a) (by
        have : omegaOneEquiv a < omegaOneEquiv (ht s) := omegaOneEquiv.lt_iff_lt.2 ha
        simpa [ht] using this)
  have hmk_ht (f : Tset) :
      ht ⟨toNode f.val, ⟨f.val, f.property, rfl⟩⟩ = omegaOneEquiv.symm (htI f) := by
    have heq : liftT ⟨toNode f.val, ⟨f.val, f.property, rfl⟩⟩ = f :=
      Subtype.ext (htoNode_inj (hlift_eq ⟨toNode f.val, ⟨f.val, f.property, rfl⟩⟩))
    simp [ht, heq]
  refine ⟨{
    nodes := nodes
    nonempty := ⟨toNode (node ⊥ 0), node ⊥ 0, ⟨⊥, 0, rfl⟩, rfl⟩
    height := ht
    binary := fun t a ha ↦ by
      rw [hht_val]
      have ha' : omegaOneEquiv a < htI (liftT t) := by
        have := omegaOneEquiv.lt_iff_lt.2 ha
        simpa [ht] using this
      exact (hhtI_bin (liftT t)).1 _ ha'
    zero := fun t a ha ↦ by
      rw [hht_val]
      have ha' : htI (liftT t) ≤ omegaOneEquiv a := by
        have := omegaOneEquiv.le_iff_le.2 ha
        simpa [ht] using this
      exact (hhtI_bin (liftT t)).2 _ ha'
    initial := fun t a ha ↦ by
      obtain ⟨β, n, htn⟩ := (liftT t).property
      have hht : htI (liftT t) = β := hhtI_eq htn
      have haβ : omegaOneEquiv a ≤ β := by
        have := omegaOneEquiv.le_iff_le.2 ha
        simpa [ht, hht] using this
      obtain ⟨m, hm⟩ := (hInv β).2.1 (omegaOneEquiv a) haβ n
      let f : Tset := ⟨node (omegaOneEquiv a) m, ⟨omegaOneEquiv a, m, rfl⟩⟩
      let s : nodes := ⟨toNode f.val, ⟨f.val, f.property, rfl⟩⟩
      have hfht : htI f = omegaOneEquiv a := hhtI_eq (f := f) rfl
      refine ⟨s, by simp [s, hmk_ht f, hfht], (hpre_iff s t).2 ?_⟩
      have hls : liftT s = f := Subtype.ext (htoNode_inj (hlift_eq s))
      rw [hls]
      exact ⟨by rw [hfht, hht]; exact haβ, by rw [hfht, ← htn]; exact hm.symm⟩
    split := fun t e he ↦ by
      obtain ⟨β, n, htn⟩ := (liftT t).property
      have hht : htI (liftT t) = β := hhtI_eq htn
      obtain ⟨k, hk⟩ := diamondTreeNode_split g β n e he
      let f : Tset := ⟨node (Order.succ β) k, ⟨Order.succ β, k, rfl⟩⟩
      let s : nodes := ⟨toNode f.val, ⟨f.val, f.property, rfl⟩⟩
      have hfht : htI f = Order.succ β := hhtI_eq (f := f) rfl
      have hls : liftT s = f := Subtype.ext (htoNode_inj (hlift_eq s))
      refine ⟨s, ?_, (hpre_iff t s).2 ?_, ?_⟩
      · simp only [s, hmk_ht f, hfht, ht, hht]
        exact OrderIso.map_succ omegaOneEquiv.symm β
      · rw [hls]
        refine ⟨by rw [hht, hfht]; exact (Order.lt_succ β).le, ?_⟩
        rw [hht, ← htn]
        change restrictSeq β (diamondTreeNode g (Order.succ β) k) = diamondTreeNode g β n
        rw [hk]
        exact restrictSeq_update ((hInv β).1 n) e
      · rw [hht_val s (ht t), hls]
        have hβ : omegaOneEquiv (ht t) = β := by simp [ht, hht]
        rw [hβ]
        change diamondTreeNode g (Order.succ β) k β = e
        rw [hk, Function.update_self]
    normal := fun t a ha ↦ by
      obtain ⟨β, n, htn⟩ := (liftT t).property
      have hht : htI (liftT t) = β := hhtI_eq htn
      have hβa : β ≤ omegaOneEquiv a := by
        have := omegaOneEquiv.le_iff_le.2 ha
        simpa [ht, hht] using this
      obtain ⟨k, hk⟩ := (hInv (omegaOneEquiv a)).2.2 β hβa n
      let f : Tset := ⟨node (omegaOneEquiv a) k, ⟨omegaOneEquiv a, k, rfl⟩⟩
      let s : nodes := ⟨toNode f.val, ⟨f.val, f.property, rfl⟩⟩
      have hfht : htI f = omegaOneEquiv a := hhtI_eq (f := f) rfl
      have hls : liftT s = f := Subtype.ext (htoNode_inj (hlift_eq s))
      refine ⟨s, by simp [s, hmk_ht f, hfht], (hpre_iff t s).2 ?_⟩
      rw [hls]
      exact ⟨by rw [hht, hfht]; exact hβa, by rw [hht, ← htn]; exact hk⟩
    antichains := fun A hA ↦ by
      have hA' : ∀ u ∈ liftT '' A, ∀ v ∈ liftT '' A, u ≠ v → ¬PreI u v := by
        rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht', rfl⟩ hne hpre
        exact hA s hs t ht' (fun h ↦ hne (congrArg liftT h)) ((hpre_iff s t).2 hpre)
      exact ((diamondTreeNode_antichain_countable g hg _ hA').preimage hlift_inj).mono
        (subset_preimage_image _ _)
  }⟩

end DiamondToBinarySouslinTree

/-! ### P-point ultrafilters from `𝔡 = 𝔠` -/

/-- An ultrafilter on `ℕ` is *free* (non-principal) when it contains every cofinite set. -/
def IsFreeUltrafilter (U : Ultrafilter ℕ) : Prop :=
  (U : Filter ℕ) ≤ Filter.cofinite

/-- A sequence `u : ℕ → Set ℕ` is an *indexed partition* of `ℕ` when its pieces cover `ℕ` and are
pairwise disjoint. -/
def IsIndexedPartition (u : ℕ → Set ℕ) : Prop :=
  (⋃ n, u n) = Set.univ ∧ ∀ m n, m ≠ n → u m ∩ u n = ∅

/-- A free ultrafilter on `ℕ` is a *P-point* when for every indexed partition of `ℕ`, either a
unique piece belongs to `U`, or some member of `U` meets every piece in a finite set. -/
def IsPPointUltrafilter (U : Ultrafilter ℕ) : Prop :=
  IsFreeUltrafilter U ∧
    ∀ u : ℕ → Set ℕ, IsIndexedPartition u →
      ((∃! n, u n ∈ U) ∨ ∃ x ∈ U, ∀ n, (x ∩ u n).Finite)

/-- Existence of a P-point ultrafilter on `ℕ`. -/
def ExistsPPointUltrafilter : Prop :=
  ∃ U : Ultrafilter ℕ, IsPPointUltrafilter U

section PPointFromDominating

private abbrev Hnd : Prop :=
  ∀ D : Set (ℕ → ℕ), #D < 𝔠 → ∃ f : ℕ → ℕ, ∀ g ∈ D, ¬∀ᶠ k in atTop, f k < g k

private def gstar (G : Set (Set ℕ)) : Set (Set ℕ) :=
  {w | ∃ t : Set (Set ℕ), t.Finite ∧ t ⊆ G ∧ w = ⋂₀ t}

private lemma card_gstar_lt (G : Set (Set ℕ)) (hG : #G < 𝔠) : #(gstar G) < 𝔠 := by
  have hfin : #(Finset G) < 𝔠 := by
    by_cases hi : Finite G
    · have : Finite G := hi
      have : Finite (Finset G) :=
        Finite.of_injective (fun s : Finset G ↦ (s : Set G)) Finset.coe_injective
      exact (Cardinal.lt_aleph0_of_finite _).trans_le Cardinal.aleph0_le_continuum
    · have : Infinite G := not_finite_iff_infinite.1 hi
      rwa [Cardinal.mk_finset_of_infinite]
  refine lt_of_le_of_lt ?_ hfin
  let Φ : Finset G → gstar G := fun T ↦
    ⟨⋂₀ ((Subtype.val : G → Set ℕ) '' (T : Set G)),
      ⟨_, T.finite_toSet.image _, by rintro _ ⟨g, -, rfl⟩; exact g.property, rfl⟩⟩
  refine Cardinal.mk_le_of_surjective (f := Φ) fun ⟨w, t, ht, htG, hw⟩ ↦ ?_
  have hS : ((Subtype.val : G → Set ℕ) ⁻¹' t : Set G).Finite :=
    ht.preimage Subtype.val_injective.injOn
  refine ⟨hS.toFinset, Subtype.ext ?_⟩
  change ⋂₀ ((Subtype.val : G → Set ℕ) '' ((hS.toFinset : Finset G) : Set G)) = w
  rw [hS.coe_toFinset, Subtype.image_preimage_coe, inter_eq_right.2 htG, hw]

private lemma claim_pseudo (G : Set (Set ℕ)) (hG : #G < 𝔠)
    (hF : ∀ s ∈ Filter.generate G, s.Infinite)
    (hcof : ∀ s : Set ℕ, sᶜ.Finite → s ∈ Filter.generate G)
    (hnd : Hnd) (s : ℕ → Set ℕ) (hs : ∀ n, s n ∈ Filter.generate G) :
    ∃ x : Set ℕ, (∀ n, (x \ s n).Finite) ∧ ∀ y ∈ Filter.generate G, (x ∩ y).Infinite := by
  let Y : ℕ → Set ℕ := fun n ↦ ⋂ k ∈ Iic n, s k
  have hY : ∀ n, Y n ∈ Filter.generate G := fun n ↦
    (Filter.biInter_mem (finite_Iic n)).2 fun k _ ↦ hs k
  have hgstar_mem : ∀ w ∈ gstar G, w ∈ Filter.generate G := by
    rintro w ⟨t, ht, htG, rfl⟩
    exact (Filter.sInter_mem ht).2 fun U hU ↦ Filter.GenerateSets.basic (htG hU)
  have hgne : ∀ w ∈ gstar G, ∀ n, (w ∩ Y n).Nonempty := fun w hw n ↦
    (hF _ (Filter.inter_mem (hgstar_mem w hw) (hY n))).nonempty
  let g : Set ℕ → ℕ → ℕ := fun w n ↦ sInf (w ∩ Y n)
  obtain ⟨f, hf⟩ := hnd (g '' gstar G) (lt_of_le_of_lt Cardinal.mk_image_le (card_gstar_lt G hG))
  have hex : ∀ w ∈ gstar G, ∃ n, g w n ≤ f n := fun w hw ↦ by
    by_contra hcon
    push Not at hcon
    exact hf (g w) ⟨w, hw, rfl⟩ (Eventually.of_forall hcon)
  refine ⟨⋃ n, Y n ∩ {p | p ≤ f n}, fun m ↦ ?_, fun y hy ↦ ?_⟩
  · refine ((finite_Iio m).biUnion fun k _ ↦ finite_Iic (f k)).subset ?_
    rintro p ⟨hp, hpm⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hp
    rcases lt_or_ge k m with hkm | hkm
    · exact mem_biUnion hkm hk.2
    · exact absurd ((biInter_subset_of_mem hkm) hk.1) hpm
  · refine infinite_of_not_bddAbove fun ⟨M, hM⟩ ↦ ?_
    have hz : y ∩ Ioi M ∈ Filter.generate G :=
      Filter.inter_mem hy (hcof _ (by rw [compl_Ioi]; exact finite_Iic M))
    obtain ⟨t, htG, ht, hsub⟩ := Filter.mem_generate_iff.1 hz
    have hw : ⋂₀ t ∈ gstar G := ⟨t, ht, htG, rfl⟩
    obtain ⟨n, hn⟩ := hex _ hw
    have hp := Nat.sInf_mem (hgne _ hw n)
    have hpz : sInf ((⋂₀ t) ∩ Y n) ∈ y ∩ Ioi M := hsub hp.1
    have hpx : sInf ((⋂₀ t) ∩ Y n) ∈ ⋃ n, Y n ∩ {p | p ≤ f n} := mem_iUnion.2 ⟨n, hp.2, hn⟩
    exact absurd hpz.2 (not_lt.2 (hM ⟨hpx, hpz.1⟩))

private lemma gen_mono {A B : Set (Set ℕ)} (h : A ⊆ B) {s : Set ℕ}
    (hs : s ∈ Filter.generate A) : s ∈ Filter.generate B := by
  obtain ⟨t, ht, hfin, hsub⟩ := Filter.mem_generate_iff.1 hs
  exact Filter.mem_generate_iff.2 ⟨t, ht.trans h, hfin, hsub⟩

private abbrev PCondP (Gs : Set (Set ℕ)) (σ : ℕ → Set ℕ) : Prop :=
  #Gs < 𝔠 ∧ (∀ s ∈ Filter.generate Gs, s.Infinite) ∧
    (∀ s : Set ℕ, sᶜ.Finite → s ∈ Filter.generate Gs) ∧ ∀ n, σ n ∈ Gs

private def pickX (hnd : Hnd) (Gs : Set (Set ℕ)) (σ : ℕ → Set ℕ) : Set ℕ :=
  open Classical in
  if h : PCondP Gs σ then
    (claim_pseudo Gs h.1 h.2.1 h.2.2.1 hnd σ
      (fun n ↦ Filter.GenerateSets.basic (h.2.2.2 n))).choose
  else univ

private def FamP (G : Set (Set ℕ)) (xs : Ordinal.{0} → Set ℕ) (β : Ordinal.{0}) : Set (Set ℕ) :=
  G ∪ {w | ∃ γ < β, w = xs γ}

private def GsetP (G : Set (Set ℕ)) (E : Ordinal.{0} → ℕ → Set ℕ) (xs : Ordinal.{0} → Set ℕ)
    (β : Ordinal.{0}) : Set (Set ℕ) :=
  FamP G xs β ∪ range (E β)

private lemma famP_mono (G : Set (Set ℕ)) (xs : Ordinal.{0} → Set ℕ) {β β' : Ordinal.{0}}
    (h : β ≤ β') : FamP G xs β ⊆ FamP G xs β' := by
  rintro w (hw | ⟨γ, hγ, rfl⟩)
  · exact Or.inl hw
  · exact Or.inr ⟨γ, lt_of_lt_of_le hγ h, rfl⟩

private lemma famP_free (hnd : Hnd) (G : Set (Set ℕ)) (E : Ordinal.{0} → ℕ → Set ℕ)
    (hF0 : ∀ s ∈ Filter.generate G, s.Infinite) (xs : Ordinal.{0} → Set ℕ)
    (hxs : ∀ β, xs β = pickX hnd (GsetP G E xs β) (E β)) :
    ∀ β, ∀ y ∈ Filter.generate (FamP G xs β), y.Infinite := by
  classical
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    rcases Ordinal.zero_or_succ_or_isSuccLimit β with rfl | ⟨γ, rfl⟩ | hlim
    · intro y hy
      have hsub : FamP G xs 0 ⊆ G := by
        rintro w (hw | ⟨_, hδ, _⟩)
        · exact hw
        · exact (not_lt_of_ge zero_le hδ).elim
      exact hF0 y (gen_mono hsub hy)
    · have hstep : ∀ z ∈ Filter.generate (FamP G xs γ), (xs γ ∩ z).Infinite := by
        intro z hz
        rw [hxs γ]
        dsimp only [pickX]
        split_ifs with hP
        · exact (claim_pseudo _ hP.1 hP.2.1 hP.2.2.1 hnd (E γ)
            (fun n ↦ Filter.GenerateSets.basic (hP.2.2.2 n))).choose_spec.2
            z (gen_mono subset_union_left hz)
        · rw [univ_inter]; exact ih γ (Order.lt_succ γ) z hz
      intro y hy
      obtain ⟨t, htF, htfin, hsub⟩ := Filter.mem_generate_iff.1 hy
      have hsucc_sub : ∀ w ∈ FamP G xs (Order.succ γ), w ∈ FamP G xs γ ∨ w = xs γ := by
        rintro w (hw | ⟨δ, hδ, rfl⟩)
        · exact Or.inl (Or.inl hw)
        · rcases (Order.lt_succ_iff.1 hδ).lt_or_eq with h | rfl
          · exact Or.inl (Or.inr ⟨δ, h, rfl⟩)
          · exact Or.inr rfl
      by_cases hx : xs γ ∈ t
      · have hz : ⋂₀ (t \ {xs γ}) ∈ Filter.generate (FamP G xs γ) :=
          (Filter.sInter_mem htfin.sdiff).2 fun U ⟨hU, hUx⟩ ↦
            Filter.GenerateSets.basic ((hsucc_sub U (htF hU)).resolve_right hUx)
        refine (hstep _ hz).mono (Subset.trans ?_ hsub)
        rintro p ⟨hpx, hpz⟩ s hs
        by_cases hsx : s = xs γ
        · exact hsx ▸ hpx
        · exact hpz s ⟨hs, hsx⟩
      · have hz : ⋂₀ t ∈ Filter.generate (FamP G xs γ) :=
          (Filter.sInter_mem htfin).2 fun U hU ↦
            Filter.GenerateSets.basic ((hsucc_sub U (htF hU)).resolve_right (fun h ↦ hx (h ▸ hU)))
        exact (ih γ (Order.lt_succ γ) _ hz).mono hsub
    · have hbelow : ∀ a ∈ FamP G xs β, ∃ δ < β, a ∈ FamP G xs δ := by
        rintro a (ha | ⟨δ, hδ, rfl⟩)
        · exact ⟨0, hlim.pos, Or.inl ha⟩
        · exact ⟨Order.succ δ, hlim.succ_lt hδ, Or.inr ⟨δ, Order.lt_succ δ, rfl⟩⟩
      have key : ∀ t : Set (Set ℕ), t.Finite → t ⊆ FamP G xs β → ∃ γ < β, t ⊆ FamP G xs γ := by
        intro t ht
        induction t, ht using Set.Finite.induction_on with
        | empty => intro _; exact ⟨0, hlim.pos, empty_subset _⟩
        | @insert a s _ _ IH =>
          intro hsub
          obtain ⟨γ1, hγ1, hs1⟩ := IH (fun u hu ↦ hsub (mem_insert_of_mem a hu))
          obtain ⟨δ, hδ, ha1⟩ := hbelow a (hsub (mem_insert a s))
          refine ⟨max γ1 δ, max_lt hγ1 hδ, fun u hu ↦ ?_⟩
          rcases hu with rfl | hu
          · exact famP_mono G xs (le_max_right _ _) ha1
          · exact famP_mono G xs (le_max_left _ _) (hs1 hu)
      intro y hy
      obtain ⟨t, htF, htfin, hsub⟩ := Filter.mem_generate_iff.1 hy
      obtain ⟨γ, hγ, htγ⟩ := key t htfin htF
      have hz : ⋂₀ t ∈ Filter.generate (FamP G xs γ) :=
        (Filter.sInter_mem htfin).2 fun U hU ↦ Filter.GenerateSets.basic (htγ hU)
      exact (ih γ hγ _ hz).mono hsub

private lemma card_GsetP_lt (G : Set (Set ℕ)) (hG : #G < 𝔠)
    (E : Ordinal.{0} → ℕ → Set ℕ) (xs : Ordinal.{0} → Set ℕ) (β : Ordinal.{0})
    (hβ : β < Cardinal.ord 𝔠) : #(GsetP G E xs β) < 𝔠 := by
  have hIio : Cardinal.lift.{1} β.card < Cardinal.lift.{1} 𝔠 :=
    Cardinal.lift_lt.2 (Cardinal.lt_ord.1 hβ)
  have hR : #{w | ∃ γ < β, w = xs γ} < 𝔠 := by
    have hset : {w | ∃ γ < β, w = xs γ} = range (fun γ : Iio β ↦ xs γ.val) := by
      ext w; simp [eq_comm]
    rw [hset]
    have h := Cardinal.mk_range_le_lift (f := fun γ : Iio β ↦ xs γ.val)
    rw [Ordinal.cardinalMk_Iio, Cardinal.lift_lift] at h
    exact Cardinal.lift_lt.1 (lt_of_le_of_lt h hIio)
  have hFam : #(FamP G xs β) < 𝔠 :=
    (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hG hR)
  exact (Cardinal.mk_union_le _ _).trans_lt
    (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hFam
      (Cardinal.mk_range_le.trans_lt (by rw [Cardinal.mk_nat]; exact Cardinal.aleph0_lt_continuum)))

end PPointFromDominating

/-- **`𝔡 = 𝔠` implies the existence of a P-point ultrafilter on `ℕ`** (adapted from Halbeisen
11.15). -/
theorem existsPPointUltrafilter_of_dominatingNumber_eq_continuum (hd : dominatingNumber = 𝔠) :
    ExistsPPointUltrafilter := by
  classical
  have hnd : Hnd := fun D hD ↦ by
    have hD' : #D < dominatingNumber := hd.symm ▸ hD
    have hnot : ¬IsDominating D := fun h ↦ hD'.not_ge h.dominatingNumber_le
    rw [isDominating_iff_eventuallyLT] at hnot
    obtain ⟨f, hf⟩ := not_forall.1 hnot
    exact ⟨f, fun g hg hlt ↦ hf ⟨g, hg, hlt⟩⟩
  let G : Set (Set ℕ) := range fun p : ℕ ↦ ({p}ᶜ : Set ℕ)
  have hGcard : #G < 𝔠 :=
    Cardinal.mk_range_le.trans_lt (by rw [Cardinal.mk_nat]; exact Cardinal.aleph0_lt_continuum)
  have hcof_eq : Filter.generate G = Filter.cofinite := by
    ext s
    constructor
    · intro hs
      change Filter.GenerateSets G s at hs
      rw [Filter.mem_cofinite]
      induction hs with
      | basic h => obtain ⟨p, rfl⟩ := h; simp
      | univ => simp
      | superset _ hst ih => exact ih.subset (compl_subset_compl.2 hst)
      | inter _ _ ih1 ih2 => rw [compl_inter]; exact ih1.union ih2
    · intro hs
      rw [Filter.mem_cofinite] at hs
      refine Filter.mem_generate_iff.2 ⟨(fun p : ℕ ↦ ({p}ᶜ : Set ℕ)) '' sᶜ,
        by rintro _ ⟨p, -, rfl⟩; exact ⟨p, rfl⟩, hs.image _, ?_⟩
      intro x hx
      by_contra hxs
      exact (hx ({x}ᶜ) ⟨x, hxs, rfl⟩) rfl
  have hcof0 : ∀ s : Set ℕ, sᶜ.Finite → s ∈ Filter.generate G := fun s hs ↦
    hcof_eq.symm ▸ Filter.mem_cofinite.2 hs
  have hF0 : ∀ s ∈ Filter.generate G, s.Infinite := fun s hs hfin ↦
    infinite_univ ((Filter.mem_cofinite.1 (hcof_eq ▸ hs)).union hfin |>.subset fun k _ ↦ by
      by_cases hk : k ∈ s
      · exact Or.inr hk
      · exact Or.inl hk)
  -- Enumerate all countable sequences `ℕ → Set ℕ` below `Cardinal.ord 𝔠`.
  have henum : ∃ E : Ordinal.{0} → ℕ → Set ℕ, ∀ σ : ℕ → Set ℕ, ∃ β < Cardinal.ord 𝔠, E β = σ := by
    have hc : #(ℕ → Set ℕ) = 𝔠 := by
      rw [← Cardinal.power_def, Cardinal.mk_set, Cardinal.mk_nat, Cardinal.two_power_aleph0,
        Cardinal.continuum_power_aleph0]
    have hle : Cardinal.lift.{1} #(ℕ → Set ℕ) ≤ Cardinal.lift.{0} #(Iio (Cardinal.ord 𝔠)) := by
      rw [hc, Ordinal.cardinalMk_Iio, Cardinal.card_ord]; simp
    obtain ⟨ι⟩ := Cardinal.lift_mk_le'.1 hle
    refine ⟨fun β ↦ if h : ∃ σ, (ι σ).val = β then h.choose else fun _ ↦ ∅, fun σ ↦
      ⟨(ι σ).val, (ι σ).property, ?_⟩⟩
    have hex : ∃ σ', (ι σ').val = (ι σ).val := ⟨σ, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact ι.injective (Subtype.ext hex.choose_spec)
  obtain ⟨E, hEsurj⟩ := henum
  let xs : Ordinal.{0} → Set ℕ :=
    WellFounded.fix Ordinal.lt_wf fun β ih ↦
      pickX hnd (G ∪ {w | ∃ γ, ∃ h : γ < β, w = ih γ h} ∪ range (E β)) (E β)
  have hxs (β : Ordinal.{0}) : xs β = pickX hnd (GsetP G E xs β) (E β) := by
    dsimp only [xs]
    rw [WellFounded.fix_eq]
    congr 2
    ext w
    simp [FamP]
  have hfree := famP_free hnd G E hF0 xs hxs
  let finF : Filter ℕ := Filter.generate (G ∪ range xs)
  have hfam_sub (β : Ordinal.{0}) : FamP G xs β ⊆ G ∪ range xs := by
    rintro w (hw | ⟨γ, -, rfl⟩)
    · exact Or.inl hw
    · exact Or.inr ⟨γ, rfl⟩
  have hfin_inf : ∀ s ∈ finF, s.Infinite := fun s hs ↦ by
    obtain ⟨t, htsub, htfin, hsub⟩ := Filter.mem_generate_iff.1 hs
    have hfin_sub : ∀ u : Set (Set ℕ), u.Finite → u ⊆ G ∪ range xs → ∃ β, u ⊆ FamP G xs β := by
      intro u hu
      induction u, hu using Set.Finite.induction_on with
      | empty => intro _; exact ⟨0, empty_subset _⟩
      | @insert a s _ _ IH =>
        intro husub
        obtain ⟨γ1, hγ1⟩ := IH (fun v hv ↦ husub (mem_insert_of_mem a hv))
        obtain ⟨δ, hδ⟩ : ∃ δ, a ∈ FamP G xs δ := by
          rcases husub (mem_insert a s) with ha | ⟨δ, rfl⟩
          · exact ⟨0, Or.inl ha⟩
          · exact ⟨Order.succ δ, Or.inr ⟨δ, Order.lt_succ δ, rfl⟩⟩
        refine ⟨max γ1 δ, fun v hv ↦ ?_⟩
        rcases hv with rfl | hv
        · exact famP_mono G xs (le_max_right _ _) hδ
        · exact famP_mono G xs (le_max_left _ _) (hγ1 hv)
    obtain ⟨β, hβ⟩ := hfin_sub t htfin htsub
    have hmem : ⋂₀ t ∈ Filter.generate (FamP G xs β) :=
      (Filter.sInter_mem htfin).2 fun U hU ↦ Filter.GenerateSets.basic (hβ hU)
    exact (hfree β _ hmem).mono hsub
  have hultra : ∀ s : Set ℕ, s ∈ finF ∨ sᶜ ∈ finF := fun s ↦ by
    obtain ⟨β, hβ, hEβ⟩ := hEsurj (fun _ ↦ s)
    by_cases hP : PCondP (GsetP G E xs β) (E β)
    · left
      have hsp := (claim_pseudo _ hP.1 hP.2.1 hP.2.2.1 hnd (E β)
        (fun n ↦ Filter.GenerateSets.basic (hP.2.2.2 n))).choose_spec
      have hxsβ : xs β = (claim_pseudo _ hP.1 hP.2.1 hP.2.2.1 hnd (E β)
          (fun n ↦ Filter.GenerateSets.basic (hP.2.2.2 n))).choose := by
        rw [hxs β]; dsimp only [pickX]; rw [dite_eq_left hP]
      have hfin : (xs β \ s).Finite := by rw [hxsβ]; simpa [hEβ] using hsp.1 0
      have hx : xs β ∈ finF := Filter.GenerateSets.basic (Or.inr ⟨β, rfl⟩)
      have hc : (xs β \ s)ᶜ ∈ finF :=
        gen_mono subset_union_left (hcof0 _ (by rw [compl_compl]; exact hfin))
      refine Filter.mem_of_superset (Filter.inter_mem hx hc) fun p ⟨hpx, hpn⟩ ↦ by
        by_contra hps; exact hpn ⟨hpx, hps⟩
    · right
      have hcard := card_GsetP_lt G hGcard E xs β hβ
      have hnotfree : ¬∀ s' ∈ Filter.generate (GsetP G E xs β), s'.Infinite := fun h ↦
        hP ⟨hcard, h,
          fun s' hs' ↦ gen_mono (subset_union_left.trans subset_union_left) (hcof0 s' hs'),
          fun n ↦ Or.inr ⟨n, rfl⟩⟩
      push Not at hnotfree
      obtain ⟨s', hs', hfs'⟩ := hnotfree
      obtain ⟨t, htG, htfin, htsub⟩ := Filter.mem_generate_iff.1 hs'
      have htfin' : (⋂₀ t).Finite := hfs'.subset htsub
      have hmemFam : ∀ u ∈ t, u ≠ s → u ∈ FamP G xs β := fun u hu hus ↦ by
        rcases htG hu with hu' | ⟨n, hn⟩
        · exact hu'
        · exact absurd (by rw [← hn, hEβ]) hus
      by_cases hst : s ∈ t
      · have hy : ⋂₀ (t \ {s}) ∈ Filter.generate (FamP G xs β) :=
          (Filter.sInter_mem htfin.sdiff).2 fun U hU ↦
            Filter.GenerateSets.basic (hmemFam U hU.1 hU.2)
        have hysfin : (⋂₀ (t \ {s}) ∩ s).Finite := htfin'.subset fun p ⟨hpy, hps⟩ u hu ↦ by
          by_cases hus : u = s
          · exact hus ▸ hps
          · exact hpy u ⟨hu, hus⟩
        have hcomp : (⋂₀ (t \ {s}) ∩ s)ᶜ ∈ Filter.generate (FamP G xs β) :=
          gen_mono subset_union_left (hcof0 _ (by rw [compl_compl]; exact hysfin))
        exact Filter.mem_of_superset (gen_mono (hfam_sub β) (Filter.inter_mem hy hcomp))
          fun p hp hps ↦ hp.2 ⟨hp.1, hps⟩
      · exfalso
        have hmem : ⋂₀ t ∈ Filter.generate (FamP G xs β) :=
          (Filter.sInter_mem htfin).2 fun U hU ↦
            Filter.GenerateSets.basic (hmemFam U hU fun h ↦ hst (h ▸ hU))
        exact hfree β _ hmem htfin'
  have hiff : ∀ s : Set ℕ, sᶜ ∉ finF ↔ s ∈ finF := fun s ↦
    ⟨fun h ↦ (hultra s).resolve_right h, fun hs hsc ↦
      hfin_inf ∅ (by rw [← inter_compl_self s]; exact Filter.inter_mem hs hsc) finite_empty⟩
  let U : Ultrafilter ℕ := Ultrafilter.ofComplNotMemIff finF hiff
  refine ⟨U, fun s hs ↦ gen_mono subset_union_left (hcof0 s (Filter.mem_cofinite.1 hs)),
    fun w ⟨_, hdisj⟩ ↦ ?_⟩
  by_cases hex : ∃ n, w n ∈ finF
  · obtain ⟨n, hn⟩ := hex
    refine Or.inl ⟨n, hn, fun m hm ↦ ?_⟩
    by_contra hne
    exact hfin_inf ∅ (by rw [← hdisj m n hne]; exact Filter.inter_mem hm hn) finite_empty
  · right
    have hsig : ∀ n, (w n)ᶜ ∈ finF := fun n ↦ (hultra (w n)).resolve_left fun h ↦ hex ⟨n, h⟩
    obtain ⟨β, hβ, hEβ⟩ := hEsurj (fun n ↦ (w n)ᶜ)
    by_cases hP : PCondP (GsetP G E xs β) (E β)
    · have hsp := (claim_pseudo _ hP.1 hP.2.1 hP.2.2.1 hnd (E β)
        (fun n ↦ Filter.GenerateSets.basic (hP.2.2.2 n))).choose_spec
      have hxsβ : xs β = (claim_pseudo _ hP.1 hP.2.1 hP.2.2.1 hnd (E β)
          (fun n ↦ Filter.GenerateSets.basic (hP.2.2.2 n))).choose := by
        rw [hxs β]; dsimp only [pickX]; rw [dite_eq_left hP]
      refine ⟨xs β, Filter.GenerateSets.basic (Or.inr ⟨β, rfl⟩), fun n ↦ ?_⟩
      have hn : (xs β \ (w n)ᶜ).Finite := by rw [hxsβ]; simpa [hEβ] using hsp.1 n
      exact hn.subset fun p ⟨hpx, hpw⟩ ↦ ⟨hpx, fun h ↦ h hpw⟩
    · exfalso
      have hsubF : ∀ a ∈ GsetP G E xs β, a ∈ finF := by
        rintro u (hu | ⟨n, rfl⟩)
        · exact Filter.GenerateSets.basic (hfam_sub β hu)
        · exact hEβ.symm ▸ hsig n
      have hfreeβ : ∀ s' ∈ Filter.generate (GsetP G E xs β), s'.Infinite := fun s' hs' ↦ by
        obtain ⟨t, htG, htfin, htsub⟩ := Filter.mem_generate_iff.1 hs'
        exact hfin_inf s' (Filter.mem_of_superset
          ((Filter.sInter_mem htfin).2 fun U hU ↦ hsubF U (htG hU)) htsub)
      exact hP ⟨card_GsetP_lt G hGcard E xs β hβ, hfreeβ,
        fun s' hs' ↦ gen_mono (subset_union_left.trans subset_union_left) (hcof0 s' hs'),
        fun n ↦ Or.inr ⟨n, rfl⟩⟩

/-- Under CH, a P-point ultrafilter on `ℕ` exists. -/
theorem existsPPointUltrafilter_of_ch (hCH : Cardinal.continuum.{0} = ℵ₁) :
    ExistsPPointUltrafilter :=
  existsPPointUltrafilter_of_dominatingNumber_eq_continuum
    ((dominatingNumber_eq_aleph_one_of_ch hCH).trans hCH.symm)

/-- Under `MA(σ-centred)`, a P-point ultrafilter on `ℕ` exists. -/
theorem existsPPointUltrafilter_of_maSigmaCentred (hMA : MartinsAxiomSigmaCentredFull) :
    ExistsPPointUltrafilter :=
  existsPPointUltrafilter_of_dominatingNumber_eq_continuum
    (dominatingNumber_eq_continuum_of_p_eq_c
      (pseudoIntersectionNumber_eq_continuum_of_maSigmaCentred hMA))

/-! ### Luzin sets from CH -/

/-- A subset `L` of a topological space `X` is a *Luzin set* when `L` is uncountable and meets
every meagre set in a countable set. -/
def IsLuzinSet {X : Type*} [TopologicalSpace X] (L : Set X) : Prop :=
  ¬L.Countable ∧ ∀ M : Set X, IsMeagre M → (L ∩ M).Countable

/-- Existence of a Luzin set in the Baire space `ℕ → ℕ`. -/
def ExistsLuzinSet : Prop :=
  ∃ L : Set (ℕ → ℕ), IsLuzinSet L

/-- Under CH, every nonempty second-countable Baire space with no isolated points (in `Type 0`)
contains a Luzin set. -/
theorem exists_luzinSet_of_ch {X : Type} [TopologicalSpace X] [Nonempty X] [BaireSpace X]
    [SecondCountableTopology X]
    (hsingle : ∀ x : X, IsNowhereDense ({x} : Set X)) (hCH : Cardinal.continuum.{0} = ℵ₁) :
    ∃ L : Set X, IsLuzinSet L := by
  classical
  -- A second-countable space has at most `𝔠` closed sets, hence at most `ℵ₁` closed nowhere
  -- dense sets under CH.
  let B := TopologicalSpace.countableBasis X
  have hBcnt : B.Countable := TopologicalSpace.countable_countableBasis X
  have hBbasis := TopologicalSpace.isBasis_countableBasis X
  let CND : Set (Set X) := {F : Set X | IsClosed F ∧ IsNowhereDense F}
  have hCND_card : #CND ≤ ℵ₁ := by
    have hinj : Function.Injective (fun F : CND ↦ {U : B | U.val ⊆ F.valᶜ}) := by
      intro F1 F2 hEq
      apply Subtype.ext
      rw [← compl_inj_iff]
      have hopen_eq : ∀ U : Set X, IsOpen U → U = ⋃₀ {V ∈ B | V ⊆ U} := fun U hU ↦
        Subset.antisymm (fun x hx ↦ by
          obtain ⟨V, hVB, hxV, hVU⟩ := hBbasis.mem_nhds_iff.1 (hU.mem_nhds hx)
          exact ⟨V, ⟨hVB, hVU⟩, hxV⟩) (sUnion_subset fun _ h ↦ h.2)
      have heq1 := hopen_eq F1.valᶜ F1.property.1.isOpen_compl
      have heq2 := hopen_eq F2.valᶜ F2.property.1.isOpen_compl
      dsimp only at hEq
      rw [heq1, heq2]
      ext x
      simp only [mem_sUnion, mem_ofPred_eq]
      constructor <;> rintro ⟨V, ⟨hVB, hVF⟩, hxV⟩
      · have hmem : (⟨V, hVB⟩ : B) ∈ {U : B | U.val ⊆ F2.valᶜ} := hEq ▸ hVF
        exact ⟨V, ⟨hVB, hmem⟩, hxV⟩
      · have hmem : (⟨V, hVB⟩ : B) ∈ {U : B | U.val ⊆ F1.valᶜ} := hEq.symm ▸ hVF
        exact ⟨V, ⟨hVB, hmem⟩, hxV⟩
    have h1 : #CND ≤ #(Set B) := Cardinal.mk_le_of_injective hinj
    have h2 : #(Set B) ≤ 𝔠 := by
      rw [Cardinal.mk_set, ← Cardinal.two_power_aleph0]
      exact Cardinal.power_le_power_left two_ne_zero (Cardinal.le_aleph0_iff_set_countable.2 hBcnt)
    exact (h1.trans h2).trans hCH.le
  -- Enumerate `CND` by `OmegaOne`.
  have hCNDne : CND.Nonempty := ⟨∅, isClosed_empty, isNowhereDense_empty⟩
  have : Nonempty CND := hCNDne.to_subtype
  have hΩcard : #OmegaOne = ℵ₁ := by
    change #((ω₁ : Ordinal.{0}).ToType) = ℵ₁
    rw [Cardinal.mk_toType, Ordinal.card_omega]
  obtain ⟨emb⟩ := (Cardinal.le_def _ _).1 (hCND_card.trans hΩcard.ge)
  let N : OmegaOne → Set X := fun α ↦ (Function.invFun emb α : CND).val
  have hN_cnd (α : OmegaOne) : IsClosed (N α) ∧ IsNowhereDense (N α) :=
    (Function.invFun emb α).property
  have hN_surj : ∀ F : Set X, IsClosed F → IsNowhereDense F → ∃ α : OmegaOne, N α = F := by
    intro F hFc hFn
    obtain ⟨α, hα⟩ := Function.invFun_surjective emb.injective ⟨F, hFc, hFn⟩
    exact ⟨α, congrArg Subtype.val hα⟩
  -- Pick `x α` recursively outside `⋃ β < α, N β` and outside `{x β | β < α}`.
  have hpick : ∀ (α : OmegaOne) (prev : ∀ β < α, X),
      ∃ x : X, (∀ β < α, x ∉ N β) ∧ ∀ β (hβ : β < α), x ≠ prev β hβ := by
    intro α prev
    have hM1 : IsMeagre (⋃ β : Iio α, N β.val) := by
      have : Countable (Iio α) := (OmegaOne.countable_Iio α).to_subtype
      exact isMeagre_iUnion fun β ↦ (hN_cnd β.val).2.isMeagre
    have hM2 : IsMeagre (⋃ β : Iio α, ({prev β.val β.property} : Set X)) := by
      have : Countable (Iio α) := (OmegaOne.countable_Iio α).to_subtype
      exact isMeagre_iUnion fun β ↦ (hsingle _).isMeagre
    have hM : IsMeagre ((⋃ β : Iio α, N β.val) ∪ (⋃ β : Iio α, {prev β.val β.property})) :=
      hM1.union hM2
    have hne : ((⋃ β : Iio α, N β.val) ∪ (⋃ β : Iio α, {prev β.val β.property}))ᶜ.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
      rw [h] at hM
      exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty hM
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, fun β hβ hxN ↦ hx (Or.inl (mem_iUnion.2 ⟨⟨β, hβ⟩, hxN⟩)),
      fun β hβ hxeq ↦ hx (Or.inr (mem_iUnion.2 ⟨⟨β, hβ⟩, hxeq⟩))⟩
  let x : OmegaOne → X := wellFounded_lt.fix fun α prev ↦ (hpick α prev).choose
  have hx_spec (α : OmegaOne) : (∀ β < α, x α ∉ N β) ∧ ∀ β < α, x α ≠ x β := by
    have h := (hpick α (fun β _ ↦ x β)).choose_spec
    have heq : x α = (hpick α (fun β _ ↦ x β)).choose := by
      dsimp only [x]; rw [WellFounded.fix_eq]
    rwa [← heq] at h
  have hx_inj : Function.Injective x := fun α β h ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (hx_spec β).2 α hlt h.symm
    · exact (hx_spec α).2 β hlt h
  refine ⟨range x, ?_, fun M hM ↦ ?_⟩
  · intro hcnt
    have hω1 : (Set.univ : Set OmegaOne).Countable := by
      rw [← preimage_range (f := x)]
      exact hcnt.preimage hx_inj
    exact not_countable_univ hω1
  · rw [isMeagre_iff_eq_countable_union_isNowhereDense] at hM
    obtain ⟨S, hSnd, hScnt, rfl⟩ := hM
    have hpiece : ∀ A ∈ S, (range x ∩ A).Countable := fun A hA ↦ by
      obtain ⟨β, hβ⟩ := hN_surj (closure A) isClosed_closure (hSnd A hA).closure
      have hsub : range x ∩ A ⊆ x '' Iic β := by
        rintro _ ⟨⟨α, rfl⟩, hxA⟩
        refine ⟨α, ?_, rfl⟩
        by_contra hlt
        exact (hx_spec α).1 β (not_le.1 hlt) (hβ.symm ▸ subset_closure hxA)
      exact ((OmegaOne.countable_Iic β).image x).mono hsub
    have hcov : range x ∩ ⋃₀ S ⊆ ⋃ A ∈ S, range x ∩ A := by
      rintro y ⟨hy, A, hAS, hyA⟩
      exact mem_biUnion hAS ⟨hy, hyA⟩
    exact (hScnt.biUnion hpiece).mono hcov

/-- Every singleton in the Baire space `ℕ → ℕ` is nowhere dense. -/
theorem isNowhereDense_singleton_baire (f : ℕ → ℕ) : IsNowhereDense ({f} : Set (ℕ → ℕ)) := by
  rw [isClosed_singleton.isNowhereDense_iff]
  refine eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
  have hxf : x = f := interior_subset hx
  subst hxf
  have hnhds : ({x} : Set (ℕ → ℕ)) ∈ nhds x := mem_interior_iff_mem_nhds.1 hx
  let g : ℕ → ℕ → ℕ := fun n ↦ Function.update x n (x n + 1)
  have hg : Tendsto g atTop (nhds x) := tendsto_pi_nhds.2 fun k ↦
    tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_gt_atTop k] with n hn
      simp [g, Function.update_of_ne (ne_of_gt hn).symm]
  obtain ⟨n, hn⟩ := (hg.eventually hnhds).exists
  have := congrFun (mem_singleton_iff.1 hn) n
  simp [g] at this

/-- **CH implies the existence of a Luzin set in the Baire space `ℕ → ℕ`**. -/
theorem existsLuzinSet_of_ch (hCH : Cardinal.continuum.{0} = ℵ₁) : ExistsLuzinSet :=
  exists_luzinSet_of_ch isNowhereDense_singleton_baire hCH

/-- **CH implies the existence of a Luzin set in `ℝ`**. -/
theorem exists_luzinSet_real_of_ch (hCH : Cardinal.continuum.{0} = ℵ₁) :
    ∃ L : Set ℝ, IsLuzinSet L := by
  refine exists_luzinSet_of_ch (fun x ↦ ?_) hCH
  rw [isClosed_singleton.isNowhereDense_iff]
  refine eq_empty_iff_forall_notMem.2 fun y hy ↦ ?_
  have hyx : y = x := interior_subset hy
  subst hyx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy)
  have hmem : y + ε / 2 ∈ ({y} : Set ℝ) :=
    hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      linarith)
  simp only [mem_singleton_iff] at hmem
  linarith

end TopologyByExample.SetTheory
