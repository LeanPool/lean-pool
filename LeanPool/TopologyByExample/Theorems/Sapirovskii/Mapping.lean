/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.Sapirovskii.Splitting
public import LeanPool.TopologyByExample.Theorems.Sapirovskii.Dyadic

/-!
# Šapirovskii's mapping theorem

**Theorem (Šapirovskii, 1980).** If every point of a nonempty compact Hausdorff space `X` has
`π`-character at least `κ`, then `X` maps continuously onto the Tychonoff cube `[0,1]^κ`.

Here it is proved for regular uncountable `κ`, presented by a regular index `ι` (a well order of
order type `κ`, see `IsRegularIndex`); the cases used most are `κ = ω₁` (`ι = OmegaOne`) and
successor cardinals `κ = λ⁺` (`ι = Stage λ`). The hypothesis is the one of Šapirovskii's
Theorem 1°: the `π`-character of `X` at each of its points (not a hereditary condition).

## Main results

General regular index `ι`:
* `exists_isDyadicSystem_of_le_topPiCharacterAt`: a dyadic system indexed by `ι`.
* `exists_continuous_surjective_cube_of_le_topPiCharacterAt`: `X` maps onto `ι → unitInterval`.
* `exists_isClosed_surjective_cantorCube_of_le_topPiCharacterAt`: a closed subset of `X` maps onto
  `ι → Bool`.
* `exists_continuous_surjective_cube_of_isClosed`: the same conclusion for `X` when some nonempty
  closed `F ⊆ X` has all its points of `π`-character at least `#ι` relative to `F`.
* `exists_isLocalPiBase_mk_lt_of_not_surjective_cube`: contrapositive: if `X` does not map onto
  `ι → unitInterval`, every nonempty closed `F ⊆ X` has a point with a local `π`-base in `F` of
  fewer than `#ι` sets.

The case `κ = ω₁` (`X : Type`), with countable `π`-character in the library's `topPiCharacterAt`
form and in plain form:
* `exists_isDyadicSystem_omegaOne`, `exists_continuous_surjective_cube_omegaOne`,
  `exists_isClosed_surjective_cantorCube_omegaOne`;
* `exists_countable_isLocalPiBase_of_not_surjective_cube_omegaOne`,
  `exists_topPiCharacterAt_le_aleph0_of_not_surjective_cube_omegaOne` and
  `exists_topPiCharacterAt_le_aleph0_of_not_isClosed_surjective_cantorCube_omegaOne`: a compact
  Hausdorff space that does not map onto `[0,1]^{ω₁}` (or no closed subset of which maps onto
  `2^{ω₁}`) has, in each nonempty closed subset `F`, a point of countable `π`-character relative to
  `F`.
* `exists_isEmbedding_betaNatRemainder_or_topPiCharacterAt_le_aleph0` (and the `βℕ` form
  `exists_isClosedEmbedding_ultrafilter_or_topPiCharacterAt_le_aleph0`): under CH, every nonempty
  compact Hausdorff space contains `ℕ*` (indeed `βℕ`) or a point of countable `π`-character
  (Šapirovskii's Corollary 1′, the direction from CH).

## References

* B. E. Šapirovskii, *Maps onto Tikhonov cubes*, Russian Math. Surveys 35:3 (1980), 145–156,
  Theorem 1° and Theorem 1.
* I. Juhász, *Cardinal functions in topology — ten years later*, Mathematical Centre Tracts 123
  (1980), 3.18–3.20.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public noncomputable section

open Set Topology Function Cardinal

namespace TopologyByExample.Sapirovskii

universe u

section General

variable {X : Type u} [TopologicalSpace X] {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]

/-- **Šapirovskii's splitting theorem**, local `π`-base form: if every local `π`-base at every
point of a nonempty compact Hausdorff space `X` has at least `#ι` members (`ι` a regular index),
then `X` has a dyadic system indexed by `ι`. -/
theorem exists_isDyadicSystem_of_forall_isLocalPiBase [CompactSpace X] [T2Space X] [Nonempty X]
    (hι : IsRegularIndex ι) (h : ∀ (x : X) (𝒱 : Set (Set X)), IsLocalPiBase x 𝒱 → #ι ≤ #𝒱) :
    ∃ A B : ι → Set X, IsDyadicSystem A B :=
  exists_isDyadicSystem_of_forall_not_subset hι fun x ℬ hℬ hℬo ↦
    exists_open_not_subset_of_not_isLocalPiBase hℬo fun hb ↦ (h x ℬ hb).not_gt hℬ

/-- **Šapirovskii's splitting theorem**: if every point of a nonempty compact Hausdorff space `X`
has `π`-character at least `#ι` (`ι` a regular index), then `X` has a dyadic system indexed by
`ι`. -/
theorem exists_isDyadicSystem_of_le_topPiCharacterAt [CompactSpace X] [T2Space X] [Nonempty X]
    (hι : IsRegularIndex ι) (h : ∀ x : X, #ι ≤ OpenProblems.topPiCharacterAt X x) :
    ∃ A B : ι → Set X, IsDyadicSystem A B :=
  exists_isDyadicSystem_of_forall_isLocalPiBase hι fun x _ h𝒱 ↦ le_topPiCharacterAt_iff.1 (h x) _ h𝒱

/-- **Šapirovskii's mapping theorem** (regular case): if every point of a nonempty compact
Hausdorff space `X` has `π`-character at least `#ι`, `ι` a regular index, then `X` maps continuously
onto the Tychonoff cube `ι → unitInterval`. -/
theorem exists_continuous_surjective_cube_of_le_topPiCharacterAt [CompactSpace X] [T2Space X]
    [Nonempty X] (hι : IsRegularIndex ι) (h : ∀ x : X, #ι ≤ OpenProblems.topPiCharacterAt X x) :
    ∃ f : X → ι → unitInterval, Continuous f ∧ Surjective f := by
  have := hι.infinite
  obtain ⟨A, B, hAB⟩ := exists_isDyadicSystem_of_le_topPiCharacterAt hι h
  exact hAB.exists_continuous_surjective_cube

/-- **Šapirovskii's mapping theorem**, Cantor cube form: under the same hypothesis some closed
subset of `X` maps continuously onto the Cantor cube `ι → Bool`. -/
theorem exists_isClosed_surjective_cantorCube_of_le_topPiCharacterAt [CompactSpace X] [T2Space X]
    [Nonempty X] (hι : IsRegularIndex ι) (h : ∀ x : X, #ι ≤ OpenProblems.topPiCharacterAt X x) :
    ∃ Y : Set X, IsClosed Y ∧ ∃ φ : Y → ι → Bool, Continuous φ ∧ Surjective φ := by
  obtain ⟨A, B, hAB⟩ := exists_isDyadicSystem_of_le_topPiCharacterAt hι h
  exact hAB.exists_isClosed_surjective

/-- **Šapirovskii's mapping theorem**, closed subspace form: if a nonempty closed subset `F` of a
compact Hausdorff space `X` has all its points of `π`-character at least `#ι` relative to `F`,
then `X` maps continuously onto `ι → unitInterval`. -/
theorem exists_continuous_surjective_cube_of_isClosed [CompactSpace X] [T2Space X]
    (hι : IsRegularIndex ι) {F : Set X} (hF : IsClosed F) (hne : F.Nonempty)
    (h : ∀ x : F, #ι ≤ OpenProblems.topPiCharacterAt F x) :
    ∃ f : X → ι → unitInterval, Continuous f ∧ Surjective f := by
  have := hι.infinite
  have : CompactSpace F := isCompact_iff_compactSpace.1 hF.isCompact
  have : Nonempty F := hne.to_subtype
  obtain ⟨A, B, hAB⟩ := exists_isDyadicSystem_of_le_topPiCharacterAt hι h
  obtain ⟨Y, hY, φ, hφ, hs⟩ := hAB.exists_isClosed_surjective
  exact exists_continuous_surjective_cube_of_isClosedEmbedding
    (hF.isClosedEmbedding_subtypeVal.comp hY.isClosedEmbedding_subtypeVal) hφ hs

/-- **Šapirovskii's theorem, contrapositive form**: if a compact Hausdorff space `X` does not map
continuously onto `ι → unitInterval` (`ι` a regular index), then every nonempty closed `F ⊆ X` has a
point with a local `π`-base in `F` of fewer than `#ι` sets. -/
theorem exists_isLocalPiBase_mk_lt_of_not_surjective_cube [CompactSpace X] [T2Space X]
    (hι : IsRegularIndex ι) (hX : ¬ ∃ f : X → ι → unitInterval, Continuous f ∧ Surjective f)
    {F : Set X} (hF : IsClosed F) (hne : F.Nonempty) :
    ∃ x : F, ∃ 𝒱 : Set (Set F), IsLocalPiBase x 𝒱 ∧ #𝒱 < #ι := by
  by_contra hno
  push Not at hno
  exact hX (exists_continuous_surjective_cube_of_isClosed hι hF hne fun x ↦
    le_topPiCharacterAt_iff.2 fun 𝒱 h𝒱 ↦ hno x 𝒱 h𝒱)

end General

section OmegaOne

variable {X : Type} [TopologicalSpace X]

/-- `ℵ₁ ≤ πχ(x, X)` iff the `π`-character at `x` is uncountable. -/
theorem mk_omegaOne_le_topPiCharacterAt_iff {x : X} :
    #OmegaOne ≤ OpenProblems.topPiCharacterAt X x ↔
      ¬ OpenProblems.topPiCharacterAt X x ≤ ℵ₀ := by
  have hmk : #OmegaOne = aleph 1 := by
    change #(Ordinal.omega 1).ToType = _
    rw [mk_toType, Ordinal.card_omega]
  rw [hmk, not_le, ← succ_aleph0, Order.succ_le_iff]

/-- **Šapirovskii, `ω₁` case**: a nonempty compact Hausdorff space with no point of countable
`π`-character has a dyadic system indexed by `ω₁`. -/
theorem exists_isDyadicSystem_omegaOne [CompactSpace X] [T2Space X] [Nonempty X]
    (h : ∀ x : X, ¬ OpenProblems.topPiCharacterAt X x ≤ ℵ₀) :
    ∃ A B : OmegaOne → Set X, IsDyadicSystem A B :=
  exists_isDyadicSystem_of_le_topPiCharacterAt isRegularIndex_omegaOne fun x ↦
    mk_omegaOne_le_topPiCharacterAt_iff.2 (h x)

/-- **Šapirovskii, `ω₁` case**: a nonempty compact Hausdorff space with no point of countable
`π`-character maps continuously onto the Tychonoff cube `[0,1]^{ω₁}`. -/
theorem exists_continuous_surjective_cube_omegaOne [CompactSpace X] [T2Space X] [Nonempty X]
    (h : ∀ x : X, ¬ OpenProblems.topPiCharacterAt X x ≤ ℵ₀) :
    ∃ f : X → OmegaOne → unitInterval, Continuous f ∧ Surjective f :=
  exists_continuous_surjective_cube_of_le_topPiCharacterAt isRegularIndex_omegaOne fun x ↦
    mk_omegaOne_le_topPiCharacterAt_iff.2 (h x)

/-- **Šapirovskii, `ω₁` case**, Cantor cube form: a nonempty compact Hausdorff space with no point
of countable `π`-character has a closed subset mapping continuously onto `2^{ω₁}`. -/
theorem exists_isClosed_surjective_cantorCube_omegaOne [CompactSpace X] [T2Space X] [Nonempty X]
    (h : ∀ x : X, ¬ OpenProblems.topPiCharacterAt X x ≤ ℵ₀) :
    ∃ Y : Set X, IsClosed Y ∧ ∃ φ : Y → OmegaOne → Bool, Continuous φ ∧ Surjective φ :=
  exists_isClosed_surjective_cantorCube_of_le_topPiCharacterAt isRegularIndex_omegaOne fun x ↦
    mk_omegaOne_le_topPiCharacterAt_iff.2 (h x)

/-- **Šapirovskii, `ω₁` case**, plain form: if a compact Hausdorff space `X` does not map
continuously onto `[0,1]^{ω₁}`, then every nonempty closed `F ⊆ X` contains a point with a countable
local `π`-base in `F`. -/
theorem exists_countable_isLocalPiBase_of_not_surjective_cube_omegaOne [CompactSpace X]
    [T2Space X] (hX : ¬ ∃ f : X → OmegaOne → unitInterval, Continuous f ∧ Surjective f)
    {F : Set X} (hF : IsClosed F) (hne : F.Nonempty) :
    ∃ x : F, ∃ 𝒱 : Set (Set F), IsLocalPiBase x 𝒱 ∧ 𝒱.Countable := by
  by_contra hno
  push Not at hno
  refine hX (exists_continuous_surjective_cube_of_isClosed isRegularIndex_omegaOne hF hne
    fun x ↦ mk_omegaOne_le_topPiCharacterAt_iff.2 fun hle ↦ ?_)
  obtain ⟨𝒱, h𝒱, hc⟩ := topPiCharacterAt_le_aleph0_iff.1 hle
  exact hno x 𝒱 h𝒱 hc

/-- **Šapirovskii, `ω₁` case**, `topPiCharacterAt` form: if a compact Hausdorff space `X` does not
map continuously onto `[0,1]^{ω₁}`, then every nonempty closed `F ⊆ X` contains a point of countable
`π`-character relative to `F`. -/
theorem exists_topPiCharacterAt_le_aleph0_of_not_surjective_cube_omegaOne [CompactSpace X]
    [T2Space X] (hX : ¬ ∃ f : X → OmegaOne → unitInterval, Continuous f ∧ Surjective f)
    {F : Set X} (hF : IsClosed F) (hne : F.Nonempty) :
    ∃ x : F, OpenProblems.topPiCharacterAt F x ≤ ℵ₀ := by
  obtain ⟨x, 𝒱, h𝒱, hc⟩ := exists_countable_isLocalPiBase_of_not_surjective_cube_omegaOne hX hF hne
  exact ⟨x, topPiCharacterAt_le_aleph0_iff.2 ⟨𝒱, h𝒱, hc⟩⟩

/-- **Šapirovskii, `ω₁` case**, Cantor cube form: if no closed subset of a
compact Hausdorff space `X` maps continuously onto `2^{ω₁}`, then every nonempty closed `F ⊆ X`
contains a point of countable `π`-character relative to `F`. -/
theorem exists_topPiCharacterAt_le_aleph0_of_not_isClosed_surjective_cantorCube_omegaOne
    [CompactSpace X] [T2Space X]
    (hX : ¬ ∃ Y : Set X, IsClosed Y ∧ ∃ φ : Y → OmegaOne → Bool, Continuous φ ∧ Surjective φ)
    {F : Set X} (hF : IsClosed F) (hne : F.Nonempty) :
    ∃ x : F, OpenProblems.topPiCharacterAt F x ≤ ℵ₀ :=
  exists_topPiCharacterAt_le_aleph0_of_not_surjective_cube_omegaOne
    (not_surjective_cube_of_not_isClosed_surjective_cantorCube hX) hF hne

/-- **Šapirovskii, Corollary 1′ (the direction from CH), `βℕ` form.** Under the continuum
hypothesis `𝔠 = ℵ₁`, every nonempty compact Hausdorff space contains a closed copy of
`βℕ = Ultrafilter ℕ` or a point of countable `π`-character. -/
theorem exists_isClosedEmbedding_ultrafilter_or_topPiCharacterAt_le_aleph0
    (hCH : Cardinal.continuum.{0} = aleph 1) [CompactSpace X] [T2Space X] [Nonempty X] :
    (∃ g : Ultrafilter ℕ → X, IsClosedEmbedding g) ∨
      ∃ x : X, OpenProblems.topPiCharacterAt X x ≤ ℵ₀ := by
  by_cases h : ∃ x : X, OpenProblems.topPiCharacterAt X x ≤ ℵ₀
  · exact Or.inr h
  push Not at h
  obtain ⟨A, B, hAB⟩ := exists_isDyadicSystem_omegaOne fun x ↦ (h x).not_ge
  refine Or.inl (hAB.exists_isClosedEmbedding_ultrafilter_of_continuum_le ?_)
  rw [hCH]
  change aleph 1 ≤ #(Ordinal.omega 1).ToType
  rw [mk_toType, Ordinal.card_omega]

/-- **Šapirovskii, Corollary 1′ (the direction from CH).** Under the continuum hypothesis
`𝔠 = ℵ₁`, every nonempty compact Hausdorff space contains a copy of the Stone–Čech remainder
`ℕ* = BetaNatRemainder` or a point of countable `π`-character. -/
theorem exists_isEmbedding_betaNatRemainder_or_topPiCharacterAt_le_aleph0
    (hCH : Cardinal.continuum.{0} = aleph 1) [CompactSpace X] [T2Space X] [Nonempty X] :
    (∃ e : OpenProblems.BetaNatRemainder → X, IsEmbedding e) ∨
      ∃ x : X, OpenProblems.topPiCharacterAt X x ≤ ℵ₀ :=
  (exists_isClosedEmbedding_ultrafilter_or_topPiCharacterAt_le_aleph0 hCH).imp
    (fun ⟨g, hg⟩ ↦ ⟨g ∘ Subtype.val, hg.isEmbedding.comp IsEmbedding.subtypeVal⟩) id

end OmegaOne

end TopologyByExample.Sapirovskii
