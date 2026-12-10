/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.Sapirovskii.Mapping

/-!
# `π`-character is bounded by tightness in compact Hausdorff spaces

**Theorem (Šapirovskii, 1975).** If `X` is compact Hausdorff, then `πχ(x, X) ≤ t(X)` for every
`x ∈ X`. (Šapirovskii's Theorem 1 states more: the tightness of a compact Hausdorff space equals
its hereditary `π`-character, the supremum of `πχ(y, Y)` over subspaces `Y` and points `y ∈ Y`.
Only the inequality above is proved here.)

The proof follows Juhász (*Cardinal functions in topology — ten years later*, 3.18–3.21), with
the mapping theorem of `Sapirovskii/Mapping.lean` in place of Juhász's 3.18. Let `κ ≥ t(X)` be
infinite.

* The Cantor cube `2^{κ⁺}` has tightness `> κ` (`not_isTightnessLE_cantorCube`): the constant
  function `1` is in the closure of the indicators of the initial segments, but not in the closure
  of any `κ` of them.
* Tightness `≤ κ` passes to subspaces and to images under closed continuous surjections.
* Hence no closed subset of `X` maps onto `2^{κ⁺}`, and by the mapping theorem (with the regular
  index `κ⁺`) every nonempty closed `F ⊆ X` has a point with a local `π`-base in `F` of at most `κ`
  sets (`exists_isLocalPiBase_mk_le_of_isClosed`).
* Applied to the closures of open sets, this shows that the points of `π`-character `≤ κ` are
  dense in `X`; and a point in the closure of at most `κ` of them has a local `π`-base of at most
  `κ · κ = κ` sets.

## Main results

* `IsTightnessLE X κ`: every point in the closure of a set is in the closure of at most `κ` of
  its points.
* `exists_isLocalPiBase_mk_le_of_isTightnessLE`: `t(X) ≤ κ`, `κ` infinite, gives a local `π`-base of
  at most `κ` sets at each point.
* `topPiCharacterAt_le_topTightness`, `topPiCharacter_le_topTightness`: the library forms
  `πχ(x, X) ≤ t(X)` and `πχ(X) ≤ t(X)`; `localPiCharacter_le_tightness` and
  `piCharacter_le_tightness`: the same for the floored invariants of `TopologyByExample.Cardinals`.
* `exists_countable_isLocalPiBase_of_countablyTightSpace`,
  `topPiCharacterAt_le_aleph0_of_countablyTightSpace`: countably tight compact Hausdorff spaces have
  countable `π`-character at every point.
* `exists_countable_isLocalPiBase_of_isClosed_of_countablyTightSpace`: and every nonempty closed
  subset has a point of countable `π`-character relative to it.

## References

* B. E. Šapirovskii, *On the `π`-character and `π`-weight of compact Hausdorff spaces*, Dokl.
  Akad. Nauk SSSR 223:4 (1975) (in Russian; English translation in Soviet Math. Dokl. 16 (1975)),
  Theorem 1.
* I. Juhász, *Cardinal functions in topology — ten years later*, Mathematical Centre Tracts 123
  (1980), 3.20–3.21.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public noncomputable section

open Set Topology Function Cardinal Order

namespace TopologyByExample.Sapirovskii

universe u

/-- A space has *tightness at most `κ`* if every point in the closure of a set `A` is in the
closure of a subset of `A` of at most `κ` points. -/
def IsTightnessLE (X : Type u) [TopologicalSpace X] (κ : Cardinal.{u}) : Prop :=
  ∀ (A : Set X) (x : X), x ∈ closure A → ∃ B ⊆ A, #B ≤ κ ∧ x ∈ closure B

variable {X : Type u} [TopologicalSpace X]

/-- Every space has tightness at most `topTightness X`. -/
theorem isTightnessLE_topTightness : IsTightnessLE X (OpenProblems.topTightness X) :=
  csInf_mem (s := {κ : Cardinal.{u} | ∀ (A : Set X) (x : X), x ∈ closure A →
    ∃ B ⊆ A, #B ≤ κ ∧ x ∈ closure B}) ⟨#X, fun A _ hx ↦ ⟨A, Subset.rfl, mk_set_le A, hx⟩⟩

/-- A countably tight space has tightness at most `ℵ₀`. -/
theorem isTightnessLE_aleph0 [CountablyTightSpace X] : IsTightnessLE X ℵ₀ := fun A x hx ↦ by
  obtain ⟨C, hCA, hC, hxC⟩ := CountablyTightSpace.out A x hx
  exact ⟨C, hCA, le_aleph0_iff_set_countable.2 hC, hxC⟩

/-- Tightness at most `κ` passes to subspaces. -/
theorem IsTightnessLE.subtype {κ : Cardinal.{u}} (h : IsTightnessLE X κ) (s : Set X) :
    IsTightnessLE s κ := by
  intro A x hx
  have hxX : x.val ∈ closure (Subtype.val '' A) :=
    image_closure_subset_closure_image continuous_subtype_val ⟨x, hx, rfl⟩
  obtain ⟨B, hBA, hB, hxB⟩ := h _ _ hxX
  refine ⟨A ∩ Subtype.val ⁻¹' B, inter_subset_left, ?_, ?_⟩
  · exact (mk_le_mk_of_subset inter_subset_right).trans
      ((mk_preimage_of_injective _ _ Subtype.val_injective).trans hB)
  · have himg : Subtype.val '' (A ∩ Subtype.val ⁻¹' B) = B := by
      ext y
      constructor
      · rintro ⟨z, ⟨-, hz⟩, rfl⟩; exact hz
      · intro hy
        obtain ⟨z, hz, rfl⟩ := hBA hy
        exact ⟨z, ⟨hz, hy⟩, rfl⟩
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, himg]
    exact hxB

/-- Tightness at most `κ` passes to images under closed continuous surjections. -/
theorem IsTightnessLE.of_isClosedMap {Y : Type u} [TopologicalSpace Y] {κ : Cardinal.{u}}
    (h : IsTightnessLE X κ) {f : X → Y} (hf : Continuous f) (hc : IsClosedMap f)
    (hs : Surjective f) : IsTightnessLE Y κ := by
  intro A y hy
  have hsub : A ⊆ f '' closure (f ⁻¹' A) := fun a ha ↦ by
    obtain ⟨x, rfl⟩ := hs a
    exact ⟨x, subset_closure ha, rfl⟩
  obtain ⟨x, hx, rfl⟩ := closure_minimal hsub (hc _ isClosed_closure) hy
  obtain ⟨B, hBA, hB, hxB⟩ := h _ _ hx
  refine ⟨f '' B, fun _ ⟨b, hb, hbe⟩ ↦ hbe ▸ hBA hb, mk_image_le.trans hB, ?_⟩
  exact image_closure_subset_closure_image hf ⟨x, hxB, rfl⟩

/-- The Cantor cube `ι → Bool` over a regular index `ι` has tightness greater than every
`κ < #ι`: the constant function `true` lies in the closure of the indicators of the initial
segments `Iio α`, but not in the closure of any fewer than `#ι` of them. -/
theorem not_isTightnessLE_cantorCube {ι : Type u} [LinearOrder ι] (hι : IsRegularIndex ι)
    {κ : Cardinal.{u}} (hκ : κ < #ι) : ¬ IsTightnessLE (ι → Bool) κ := by
  classical
  intro h
  let x : ι → ι → Bool := fun α β ↦ decide (β < α)
  have hcl : (fun _ ↦ true) ∈ closure (range x) := by
    rw [mem_closure_iff]
    intro U hU hpU
    obtain ⟨I, u, hu, hIU⟩ := isOpen_pi_iff.1 hU _ hpU
    obtain ⟨α, hα⟩ := hι.exists_gt_finset I
    refine ⟨x α, hIU fun β hβ ↦ ?_, α, rfl⟩
    simpa [x, hα β hβ] using (hu β hβ).2
  obtain ⟨B, hBx, hB, hpB⟩ := h _ _ hcl
  have hidx : ∀ b : B, ∃ α, x α = b.val := fun b ↦ hBx b.property
  choose idx hidx using hidx
  obtain ⟨γ, hγ⟩ := hι.exists_gt_range (hB.trans_lt hκ) idx
  have hclosed : IsClosed {f : ι → Bool | f γ = false} :=
    isClosed_eq (continuous_apply γ) continuous_const
  have hBsub : B ⊆ {f : ι → Bool | f γ = false} := fun b hb ↦ by
    have e : x (idx ⟨b, hb⟩) = b := hidx ⟨b, hb⟩
    have : x (idx ⟨b, hb⟩) γ = false := by simpa [x] using (hγ ⟨b, hb⟩).le
    rw [e] at this
    exact this
  have := closure_minimal hBsub hclosed hpB
  simp at this

variable [CompactSpace X] [T2Space X]

/-- **Šapirovskii.** In a compact Hausdorff space of tightness at most `κ` (`κ` infinite), every
nonempty closed set `F` contains a point with a local `π`-base in `F` of at most `κ` sets. -/
theorem exists_isLocalPiBase_mk_le_of_isClosed {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (ht : IsTightnessLE X κ) {F : Set X} (hF : IsClosed F) (hne : F.Nonempty) :
    ∃ x : F, ∃ 𝒱 : Set (Set F), IsLocalPiBase x 𝒱 ∧ #𝒱 ≤ κ := by
  by_contra hno
  push Not at hno
  have hι := isRegularIndex_stage hκ
  have : CompactSpace F := isCompact_iff_compactSpace.1 hF.isCompact
  have : Nonempty F := hne.to_subtype
  obtain ⟨A, B, hAB⟩ := exists_isDyadicSystem_of_forall_isLocalPiBase hι fun x 𝒱 h𝒱 ↦ by
    rw [CardinalFunctions.SuccessorStages.cardinal_stage]
    exact succ_le_of_lt (hno x 𝒱 h𝒱)
  obtain ⟨Y, hY, φ, hφ, hs⟩ := hAB.exists_isClosed_surjective
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hY.isCompact
  refine not_isTightnessLE_cantorCube hι
    (by rw [CardinalFunctions.SuccessorStages.cardinal_stage]; exact lt_succ κ)
    (((ht.subtype F).subtype Y).of_isClosedMap hφ hφ.isClosedMap hs)

/-- In a compact Hausdorff space of tightness at most `κ` (`κ` infinite), every nonempty open set
contains a point with a local `π`-base of at most `κ` sets. -/
theorem exists_mem_isLocalPiBase_mk_le_of_isOpen {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (ht : IsTightnessLE X κ) {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, ∃ 𝒱 : Set (Set X), IsLocalPiBase x 𝒱 ∧ #𝒱 ≤ κ := by
  obtain ⟨x₀, hx₀U⟩ := hne
  obtain ⟨K, hKnhds, hKc, hKU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hx₀U)
  obtain ⟨V, hVK, hVo, hx₀V⟩ := mem_nhds_iff.1 hKnhds
  have hFU : closure V ⊆ U := (closure_minimal hVK hKc).trans hKU
  obtain ⟨p, 𝒱F, h𝒱F, hcard⟩ :=
    exists_isLocalPiBase_mk_le_of_isClosed hκ ht isClosed_closure ⟨x₀, subset_closure hx₀V⟩
  have hopenF : ∀ P : 𝒱F, ∃ O : Set X, IsOpen O ∧ Subtype.val ⁻¹' O = P.val := fun P ↦
    isOpen_induced_iff.1 (h𝒱F.1 P.val P.property).1
  choose O hO hPO using hopenF
  refine ⟨p.val, hFU p.property, range fun P : 𝒱F ↦ O P ∩ V, ⟨?_, ?_⟩,
    mk_range_le.trans hcard⟩
  · rintro _ ⟨P, rfl⟩
    refine ⟨(hO P).inter hVo, ?_⟩
    obtain ⟨⟨z, hzF⟩, hzP⟩ := (h𝒱F.1 P.val P.property).2
    have hzO : z ∈ O P := by
      have : (⟨z, hzF⟩ : closure V) ∈ Subtype.val ⁻¹' O P := (hPO P).symm ▸ hzP
      exact this
    exact mem_closure_iff.1 hzF (O P) (hO P) hzO
  · intro W hW hpW
    obtain ⟨P, hP, hPW⟩ := h𝒱F.2 (Subtype.val ⁻¹' W) (hW.preimage continuous_subtype_val) hpW
    refine ⟨O ⟨P, hP⟩ ∩ V, ⟨⟨P, hP⟩, rfl⟩, fun z ⟨hzO, hzV⟩ ↦ ?_⟩
    have hzP : (⟨z, subset_closure hzV⟩ : closure V) ∈ P := by
      change (⟨z, subset_closure hzV⟩ : closure V) ∈ (⟨P, hP⟩ : 𝒱F).val
      rw [← hPO ⟨P, hP⟩]
      exact hzO
    exact hPW hzP

/-- **Šapirovskii's theorem, `πχ ≤ t`.** In a compact Hausdorff space of tightness at most `κ`
(`κ` infinite), every point has a local `π`-base of at most `κ` sets. -/
theorem exists_isLocalPiBase_mk_le_of_isTightnessLE {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (ht : IsTightnessLE X κ) (p : X) :
    ∃ 𝒱 : Set (Set X), IsLocalPiBase p 𝒱 ∧ #𝒱 ≤ κ := by
  classical
  let D : Set X := {q | ∃ 𝒱 : Set (Set X), IsLocalPiBase q 𝒱 ∧ #𝒱 ≤ κ}
  have hD : Dense D := by
    rw [dense_iff_inter_open]
    intro U hU hne
    obtain ⟨x, hxU, h⟩ := exists_mem_isLocalPiBase_mk_le_of_isOpen hκ ht hU hne
    exact ⟨x, hxU, h⟩
  obtain ⟨B, hBD, hB, hpB⟩ := ht D p (hD.closure_eq ▸ mem_univ p)
  choose 𝒱 h𝒱 hc using fun q : B ↦ hBD q.property
  refine ⟨⋃ q : B, 𝒱 q, ⟨fun V hV ↦ ?_, fun U hU hpU ↦ ?_⟩, ?_⟩
  · obtain ⟨q, hq⟩ := mem_iUnion.1 hV
    exact (h𝒱 q).1 V hq
  · obtain ⟨q, hqU, hqB⟩ := mem_closure_iff.1 hpB U hU hpU
    obtain ⟨V, hV, hVU⟩ := (h𝒱 ⟨q, hqB⟩).2 U hU hqU
    exact ⟨V, mem_iUnion.2 ⟨_, hV⟩, hVU⟩
  · calc #(⋃ q : B, 𝒱 q) ≤ #B * ⨆ q : B, #(𝒱 q) := mk_iUnion_le _
      _ ≤ κ * κ := mul_le_mul' hB (ciSup_le' hc)
      _ = κ := mul_eq_self hκ

/-- **Šapirovskii's theorem**: in a compact Hausdorff space, `πχ(x, X) ≤ t(X)` for every point
(library forms `topPiCharacterAt` and `topTightness`, neither floored at `ℵ₀`). -/
theorem topPiCharacterAt_le_topTightness (x : X) :
    OpenProblems.topPiCharacterAt X x ≤ OpenProblems.topTightness X := by
  set κ := OpenProblems.topTightness X
  have ht : IsTightnessLE X κ := isTightnessLE_topTightness
  rcases le_or_gt ℵ₀ κ with hκ | hκ
  · obtain ⟨𝒱, h𝒱, hc⟩ := exists_isLocalPiBase_mk_le_of_isTightnessLE hκ ht x
    exact (topPiCharacterAt_le_mk h𝒱).trans hc
  · by_cases hx : IsOpen ({x} : Set X)
    · have h1 : IsLocalPiBase x {({x} : Set X)} :=
        ⟨fun V hV ↦ by rw [mem_singleton_iff.1 hV]; exact ⟨hx, singleton_nonempty x⟩,
          fun U _ hxU ↦ ⟨{x}, mem_singleton _, singleton_subset_iff.2 hxU⟩⟩
      refine (topPiCharacterAt_le_mk h1).trans ?_
      rw [mk_singleton]
      obtain ⟨B, hB, hBc, hxB⟩ := ht {x} x (subset_closure rfl)
      have hBne : B.Nonempty := by
        by_contra hBe
        rw [not_nonempty_iff_eq_empty.1 hBe, closure_empty] at hxB
        exact hxB
      exact (Cardinal.one_le_iff_ne_zero.2 (mk_ne_zero_iff.2 hBne.to_subtype)).trans hBc
    · exfalso
      have hxcl : x ∈ closure ({x}ᶜ : Set X) := by
        by_contra hncl
        apply hx
        have : closure ({x}ᶜ : Set X) = {x}ᶜ :=
          (subset_closure).antisymm' fun y hy hyx ↦ hncl (mem_singleton_iff.1 hyx ▸ hy)
        rw [← isClosed_compl_iff, ← this]
        exact isClosed_closure
      obtain ⟨B, hB, hBc, hxB⟩ := ht _ x hxcl
      have hfin : B.Finite := lt_aleph0_iff_set_finite.1 (hBc.trans_lt hκ)
      rw [hfin.isClosed.closure_eq] at hxB
      exact hB hxB rfl

/-- **Šapirovskii's theorem**: in a compact Hausdorff space, `πχ(X) ≤ t(X)`. -/
theorem topPiCharacter_le_topTightness :
    OpenProblems.topPiCharacter X ≤ OpenProblems.topTightness X :=
  ciSup_le' topPiCharacterAt_le_topTightness

/-- **Šapirovskii's theorem** for the floored invariants of `TopologyByExample.Cardinals`:
`πχ(x, X) ≤ t(X)`. -/
theorem localPiCharacter_le_tightness (x : X) :
    Cardinals.localPiCharacter X x ≤ Cardinals.tightness X :=
  (topPiCharacterAt_le_topTightness x).trans (le_max_right _ _)

/-- **Šapirovskii's theorem** for the floored invariants of `TopologyByExample.Cardinals`:
`πχ(X) ≤ t(X)`. -/
theorem piCharacter_le_tightness : Cardinals.piCharacter X ≤ Cardinals.tightness X :=
  max_le (le_max_left _ _) (ciSup_le' localPiCharacter_le_tightness)

/-- **Šapirovskii**: every point of a countably tight compact Hausdorff space has a countable
local `π`-base. -/
theorem exists_countable_isLocalPiBase_of_countablyTightSpace [CountablyTightSpace X] (x : X) :
    ∃ 𝒱 : Set (Set X), IsLocalPiBase x 𝒱 ∧ 𝒱.Countable := by
  obtain ⟨𝒱, h𝒱, hc⟩ := exists_isLocalPiBase_mk_le_of_isTightnessLE le_rfl isTightnessLE_aleph0 x
  exact ⟨𝒱, h𝒱, le_aleph0_iff_set_countable.1 hc⟩

/-- **Šapirovskii**: every point of a countably tight compact Hausdorff space has countable
`π`-character. -/
theorem topPiCharacterAt_le_aleph0_of_countablyTightSpace [CountablyTightSpace X] (x : X) :
    OpenProblems.topPiCharacterAt X x ≤ ℵ₀ :=
  topPiCharacterAt_le_aleph0_iff.2 (exists_countable_isLocalPiBase_of_countablyTightSpace x)

/-- **Šapirovskii**: every nonempty closed subset of a countably tight compact Hausdorff space has
a point with a countable local `π`-base relative to it. (Closed subspaces are again countably tight
compact Hausdorff spaces.) -/
theorem exists_countable_isLocalPiBase_of_isClosed_of_countablyTightSpace [CountablyTightSpace X]
    {F : Set X} (hF : IsClosed F) (hne : F.Nonempty) :
    ∃ x : F, ∃ 𝒱 : Set (Set F), IsLocalPiBase x 𝒱 ∧ 𝒱.Countable := by
  obtain ⟨x, 𝒱, h𝒱, hc⟩ := exists_isLocalPiBase_mk_le_of_isClosed le_rfl isTightnessLE_aleph0 hF hne
  exact ⟨x, 𝒱, h𝒱, le_aleph0_iff_set_countable.1 hc⟩

end TopologyByExample.Sapirovskii
