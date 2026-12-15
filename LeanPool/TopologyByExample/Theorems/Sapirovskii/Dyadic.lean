/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.Sapirovskii.Basic
public import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Topology.Compactification.StoneCech

/-!
# Dyadic systems, Cantor cubes and Tychonoff cubes

This file relates dyadic systems (`IsDyadicSystem`) in a compact Hausdorff space `X` to continuous
maps onto Cantor cubes `ι → Bool` and Tychonoff cubes `ι → unitInterval` (the first half of
Šapirovskii's Assertion 1°, after Aleksandrov–Ponomarev and Efimov), and to copies of `βℕ`.

## Main results

* `IsDyadicSystem.exists_isClosed_surjective`: a dyadic system indexed by `ι` in a compact space
  gives a closed `Y ⊆ X` and a continuous surjection `Y → (ι → Bool)`.
* `exists_continuous_surjective_cube_of_isClosedEmbedding`: if a closed subspace of a compact
  Hausdorff space maps continuously onto `ι → Bool` (`ι` infinite), the whole space maps
  continuously onto `ι → unitInterval`.
* `IsDyadicSystem.exists_continuous_surjective_cube`: the composite.
* `exists_isClosed_surjective_of_surjective_cube`: conversely, a continuous surjection onto
  `ι → unitInterval` restricts to a closed set mapping onto `ι → Bool`.
* `IsDyadicSystem.exists_isClosedEmbedding_ultrafilter`: a dyadic system indexed by `Set ℕ` (or by
  any type into which `Set ℕ` injects) gives a closed copy of `βℕ = Ultrafilter ℕ`, hence also of
  `ℕ* = BetaNatRemainder` (`IsDyadicSystem.exists_isEmbedding_betaNatRemainder`).

## References

* B. E. Šapirovskii, *Maps onto Tikhonov cubes*, Russian Math. Surveys 35:3 (1980), 145–156.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public noncomputable section

open Set Filter Topology Function Cardinal

namespace TopologyByExample.Sapirovskii

universe u v w

variable {X : Type u} [TopologicalSpace X] {ι : Type v}

/-- A dyadic system indexed by `ι` in a compact space yields a closed set `Y` and a continuous
surjection from `Y` onto the Cantor cube `ι → Bool`: `Y` is the intersection of the sets
`A i ∪ B i`, and a point of `Y` is sent to the indicator of the indices `i` with `y ∈ B i`. -/
theorem IsDyadicSystem.exists_isClosed_surjective [CompactSpace X] {A B : ι → Set X}
    (h : IsDyadicSystem A B) :
    ∃ Y : Set X, IsClosed Y ∧ ∃ φ : Y → ι → Bool, Continuous φ ∧ Surjective φ := by
  classical
  let Y : Set X := ⋂ i, (A i ∪ B i)
  have hY : IsClosed Y := isClosed_iInter fun i ↦ (h.isClosed_left i).union (h.isClosed_right i)
  let φ : Y → ι → Bool := fun y i ↦ decide (y.val ∈ B i)
  refine ⟨Y, hY, φ, continuous_pi fun i ↦ ?_, fun g ↦ ?_⟩
  · rw [continuous_discrete_rng]
    intro b
    have hpre : (fun y : Y ↦ φ y i) ⁻¹' {b} =
        Subtype.val ⁻¹' (if b then (A i)ᶜ else (B i)ᶜ) := by
      ext ⟨y, hy⟩
      have hyAB : y ∈ A i ∪ B i := mem_iInter.1 hy i
      cases b
      · simp [φ]
      · simp only [φ, mem_preimage, mem_singleton_iff, decide_eq_true_eq, ↓reduceIte,
          mem_compl_iff]
        exact ⟨fun hB hA ↦ disjoint_left.1 (h.disjoint i) hA hB,
          fun hA ↦ hyAB.resolve_left hA⟩
    rw [hpre]
    split_ifs
    · exact (h.isClosed_left i).isOpen_compl.preimage continuous_subtype_val
    · exact (h.isClosed_right i).isOpen_compl.preimage continuous_subtype_val
  · let C : ι → Set X := fun i ↦ if g i then B i else A i
    have hCc : ∀ i, IsClosed (C i) := fun i ↦ by
      simp only [C]; split_ifs
      · exact h.isClosed_right i
      · exact h.isClosed_left i
    let K : Finset ι → Set X := fun t ↦ ⋂ i ∈ t, C i
    have hKne : ∀ t, (K t).Nonempty := fun t ↦ by
      obtain ⟨z, hzA, hzB⟩ := h.nonempty (t.filter fun i ↦ g i = false)
        (t.filter fun i ↦ g i = true) (Finset.disjoint_filter.2 fun i _ h1 h2 ↦ by simp_all)
      refine ⟨z, mem_iInter₂.2 fun i hi ↦ ?_⟩
      simp only [C]
      split_ifs with hg
      · exact mem_iInter₂.1 hzB i (Finset.mem_filter.2 ⟨hi, hg⟩)
      · exact mem_iInter₂.1 hzA i (Finset.mem_filter.2 ⟨hi, by simpa using hg⟩)
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K
      (fun t₁ t₂ ↦ ⟨t₁ ∪ t₂,
        fun z hz ↦ mem_iInter₂.2 fun i hi ↦ mem_iInter₂.1 hz i (Finset.mem_union_left _ hi),
        fun z hz ↦ mem_iInter₂.2 fun i hi ↦ mem_iInter₂.1 hz i (Finset.mem_union_right _ hi)⟩)
      hKne (fun t ↦ (isClosed_biInter fun i _ ↦ hCc i).isCompact)
      (fun t ↦ isClosed_biInter fun i _ ↦ hCc i)
    have hyC : ∀ i, y ∈ C i := fun i ↦
      mem_iInter₂.1 (mem_iInter.1 hy {i}) i (Finset.mem_singleton_self i)
    have hyY : y ∈ Y := mem_iInter.2 fun i ↦ by
      have := hyC i
      simp only [C] at this
      split_ifs at this
      · exact Or.inr this
      · exact Or.inl this
    refine ⟨⟨y, hyY⟩, funext fun i ↦ ?_⟩
    have := hyC i
    simp only [C] at this
    simp only [φ]
    cases hg : g i
    · rw [hg] at this
      simpa using fun hB ↦ disjoint_left.1 (h.disjoint i) this hB
    · rw [hg] at this
      simpa using this

/-- The Cantor cube `ι → Bool` maps continuously onto the Tychonoff cube `ι → unitInterval` when
`ι` is infinite: identify `ι` with `ι × ℕ` and apply the binary expansion map in each coordinate. -/
theorem exists_continuous_surjective_bool_cube [Infinite ι] :
    ∃ c : (ι → Bool) → ι → unitInterval, Continuous c ∧ Surjective c := by
  have hmk : #(ι × ℕ) = #ι := by
    rw [mk_prod, lift_uzero, mk_nat, lift_aleph0, mul_aleph0_eq (aleph0_le_mk ι)]
  obtain ⟨e⟩ : Nonempty (ι ≃ ι × ℕ) := Cardinal.eq.1 hmk.symm
  refine ⟨fun x i ↦ Real.fromBinary fun n ↦ x (e.symm (i, n)),
    continuous_pi fun i ↦ Real.fromBinary_continuous.comp
      (continuous_pi fun n ↦ continuous_apply _), fun g ↦ ?_⟩
  choose b hb using fun i ↦ Real.fromBinary_surjective (g i)
  refine ⟨fun j ↦ b (e j).1 (e j).2, funext fun i ↦ ?_⟩
  simp only [Equiv.apply_symm_apply]
  exact hb i

/-- **Tietze for Tychonoff cubes.** If a closed subspace (given by a closed embedding
`e : Z → X`) of a compact Hausdorff space `X` maps continuously onto the Cantor cube `ι → Bool`,
`ι` infinite, then `X` maps continuously onto the Tychonoff cube `ι → unitInterval`. -/
theorem exists_continuous_surjective_cube_of_isClosedEmbedding [CompactSpace X] [T2Space X]
    [Infinite ι] {Z : Type w} [TopologicalSpace Z] {e : Z → X} (he : IsClosedEmbedding e)
    {φ : Z → ι → Bool} (hφ : Continuous φ) (hsurj : Surjective φ) :
    ∃ f : X → ι → unitInterval, Continuous f ∧ Surjective f := by
  obtain ⟨c, hc, hcs⟩ := exists_continuous_surjective_bool_cube (ι := ι)
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extension he ⟨c ∘ φ, hc.comp hφ⟩
  refine ⟨g, g.continuous, fun z ↦ ?_⟩
  obtain ⟨b, rfl⟩ := hcs z
  obtain ⟨w, rfl⟩ := hsurj b
  exact ⟨e w, congrArg (fun k : C(Z, ι → unitInterval) ↦ k w) hg⟩

/-- **Šapirovskii's Assertion 1° (sufficiency).** A compact Hausdorff space with a dyadic system
indexed by an infinite type `ι` maps continuously onto the Tychonoff cube `ι → unitInterval`. -/
theorem IsDyadicSystem.exists_continuous_surjective_cube [CompactSpace X] [T2Space X]
    [Infinite ι] {A B : ι → Set X} (h : IsDyadicSystem A B) :
    ∃ f : X → ι → unitInterval, Continuous f ∧ Surjective f := by
  obtain ⟨Y, hY, φ, hφ, hs⟩ := h.exists_isClosed_surjective
  exact exists_continuous_surjective_cube_of_isClosedEmbedding hY.isClosedEmbedding_subtypeVal hφ hs

/-- A continuous surjection onto the Tychonoff cube `ι → unitInterval` restricts to a closed set
mapping continuously onto the Cantor cube `ι → Bool` (the preimage of the vertices `{0, 1}^ι`). -/
theorem exists_isClosed_surjective_of_surjective_cube {f : X → ι → unitInterval}
    (hf : Continuous f) (hs : Surjective f) :
    ∃ Y : Set X, IsClosed Y ∧ ∃ φ : Y → ι → Bool, Continuous φ ∧ Surjective φ := by
  classical
  let Y : Set X := ⋂ i, {x | f x i = 0 ∨ f x i = 1}
  have hY : IsClosed Y :=
    isClosed_iInter fun i ↦
      (isClosed_eq ((continuous_apply i).comp hf) continuous_const).union
        (isClosed_eq ((continuous_apply i).comp hf) continuous_const)
  refine ⟨Y, hY, fun y i ↦ decide (f y.val i = 1), continuous_pi fun i ↦ ?_, fun b ↦ ?_⟩
  · rw [continuous_discrete_rng]
    have hfi : Continuous fun y : Y ↦ f y.val i :=
      (continuous_apply i).comp (hf.comp continuous_subtype_val)
    intro c
    cases c
    · have : (fun y : Y ↦ decide (f y.val i = 1)) ⁻¹' {false} =
          (fun y : Y ↦ f y.val i) ⁻¹' {1}ᶜ := by
        ext y; simp
      rw [this]; exact isOpen_compl_singleton.preimage hfi
    · have : (fun y : Y ↦ decide (f y.val i = 1)) ⁻¹' {true} =
          (fun y : Y ↦ f y.val i) ⁻¹' {0}ᶜ := by
        ext ⟨y, hy⟩
        rcases mem_iInter.1 hy i with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [this]; exact isOpen_compl_singleton.preimage hfi
  · obtain ⟨x, hx⟩ := hs fun i ↦ if b i then 1 else 0
    have hxY : x ∈ Y := mem_iInter.2 fun i ↦ by
      cases hb : b i <;> simp [hx, hb]
    refine ⟨⟨x, hxY⟩, funext fun i ↦ ?_⟩
    simp only [hx]
    cases b i <;> simp

/-- If no closed subset of a space `X` maps continuously onto `ι → Bool`, then
`X` does not map continuously onto `ι → unitInterval`. -/
theorem not_surjective_cube_of_not_isClosed_surjective_cantorCube
    (hX : ¬ ∃ Y : Set X, IsClosed Y ∧ ∃ φ : Y → ι → Bool, Continuous φ ∧ Surjective φ) :
    ¬ ∃ f : X → ι → unitInterval, Continuous f ∧ Surjective f :=
  fun ⟨_, hf, hs⟩ ↦ hX (exists_isClosed_surjective_of_surjective_cube hf hs)

/-- An independent family of disjoint closed pairs indexed by `Set ℕ` in a compact Hausdorff space
gives a closed embedding of `βℕ = Ultrafilter ℕ`: send `n` to a point of
`⋂_S (if n ∈ S then A S else B S)` and extend to ultrafilters. -/
theorem IsDyadicSystem.exists_isClosedEmbedding_ultrafilter_of_setNat [CompactSpace X]
    [T2Space X] {A B : Set ℕ → Set X} (h : IsDyadicSystem A B) :
    ∃ g : Ultrafilter ℕ → X, IsClosedEmbedding g := by
  classical
  have hx_ex : ∀ n : ℕ, ∃ x : X, ∀ S : Set ℕ, x ∈ (if n ∈ S then A S else B S) := by
    intro n
    let C : Set ℕ → Set X := fun S ↦ if n ∈ S then A S else B S
    have hCc : ∀ S, IsClosed (C S) := fun S ↦ by
      dsimp only [C]; split_ifs
      · exact h.isClosed_left S
      · exact h.isClosed_right S
    let Kfin : Finset (Set ℕ) → Set X := fun t ↦ ⋂ S ∈ t, C S
    have hKfin_cl : ∀ t, IsClosed (Kfin t) := fun t ↦ isClosed_biInter fun S _ ↦ hCc S
    have hKfin_ne : ∀ t : Finset (Set ℕ), (Kfin t).Nonempty := by
      intro t
      let F : Finset (Set ℕ) := t.filter (fun S ↦ n ∈ S)
      let G : Finset (Set ℕ) := t.filter (fun S ↦ n ∉ S)
      have hFG : Disjoint F G := Finset.disjoint_left.2 fun S hSF hSG ↦
        (Finset.mem_filter.1 hSG).2 (Finset.mem_filter.1 hSF).2
      obtain ⟨z, hzF, hzG⟩ := h.nonempty F G hFG
      refine ⟨z, mem_iInter₂.2 fun S hSt ↦ ?_⟩
      dsimp only [C]
      split_ifs with hnS
      · exact mem_iInter₂.1 hzF S (Finset.mem_filter.2 ⟨hSt, hnS⟩)
      · exact mem_iInter₂.1 hzG S (Finset.mem_filter.2 ⟨hSt, hnS⟩)
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Kfin
      (fun t₁ t₂ ↦ ⟨t₁ ∪ t₂,
        fun z hz ↦ mem_iInter₂.2 fun S hS ↦ mem_iInter₂.1 hz S (Finset.mem_union_left _ hS),
        fun z hz ↦ mem_iInter₂.2 fun S hS ↦ mem_iInter₂.1 hz S (Finset.mem_union_right _ hS)⟩)
      hKfin_ne (fun t ↦ (hKfin_cl t).isCompact) hKfin_cl
    exact ⟨x, fun S ↦ mem_iInter₂.1 (mem_iInter.1 hx {S}) S (Finset.mem_singleton_self S)⟩
  choose x hx using hx_ex
  let g : Ultrafilter ℕ → X := Ultrafilter.extend x
  have hg_cont : Continuous g := continuous_ultrafilter_extend x
  have hmem_closure_pure : ∀ (w : Ultrafilter ℕ) (T : Set ℕ),
      T ∈ w → w ∈ closure ((pure : ℕ → Ultrafilter ℕ) '' T) := by
    intro w T hTw
    rw [mem_closure_iff]
    intro O hOo hwO
    obtain ⟨U, ⟨s, rfl⟩, hws, hsO⟩ := ultrafilterBasis_is_basis.isOpen_iff.1 hOo w hwO
    obtain ⟨n, hns, hnT⟩ := w.nonempty_of_mem (Filter.inter_mem hws hTw)
    exact ⟨pure n, hsO (by simpa [ultrafilterBasis] using hns), ⟨n, hnT, rfl⟩⟩
  have hg_inj : Injective g := by
    intro u v huv
    by_contra hne
    have hex : ∃ S : Set ℕ, S ∈ u ∧ S ∉ v := by
      by_contra hall
      push Not at hall
      exact hne (Ultrafilter.ext fun S ↦ ⟨fun h ↦ hall S h, fun h ↦ by
        by_contra hnot
        exact Ultrafilter.compl_notMem_iff.2 h
          (hall Sᶜ (Ultrafilter.compl_mem_iff_notMem.2 hnot))⟩)
    obtain ⟨S, hSu, hSv⟩ := hex
    have hgu : g u ∈ A S := by
      have h1 : g u ∈ closure (g '' ((pure : ℕ → Ultrafilter ℕ) '' S)) :=
        image_closure_subset_closure_image hg_cont ⟨u, hmem_closure_pure u S hSu, rfl⟩
      refine closure_minimal ?_ (h.isClosed_left S) h1
      rintro _ ⟨_, ⟨n, hnS, rfl⟩, rfl⟩
      have hext : g (pure n) = x n := congrFun (ultrafilter_extend_extends x) n
      rw [hext]
      simpa only [hnS, ↓reduceIte] using hx n S
    have hgv : g v ∈ B S := by
      have h1 : g v ∈ closure (g '' ((pure : ℕ → Ultrafilter ℕ) '' Sᶜ)) :=
        image_closure_subset_closure_image hg_cont
          ⟨v, hmem_closure_pure v Sᶜ (Ultrafilter.compl_mem_iff_notMem.2 hSv), rfl⟩
      refine closure_minimal ?_ (h.isClosed_right S) h1
      rintro _ ⟨_, ⟨n, hnSc, rfl⟩, rfl⟩
      have hext : g (pure n) = x n := congrFun (ultrafilter_extend_extends x) n
      rw [hext]
      have hnot : n ∉ S := hnSc
      simpa only [hnot, ↓reduceIte] using hx n S
    exact (disjoint_left.1 (h.disjoint S)) hgu (huv ▸ hgv)
  exact ⟨g, hg_cont.isClosedEmbedding hg_inj⟩

/-- A dyadic system indexed by a type into which `Set ℕ` injects gives a closed embedding of
`βℕ = Ultrafilter ℕ`. -/
theorem IsDyadicSystem.exists_isClosedEmbedding_ultrafilter [CompactSpace X] [T2Space X]
    {A B : ι → Set X} (h : IsDyadicSystem A B) {e : Set ℕ → ι} (he : Injective e) :
    ∃ g : Ultrafilter ℕ → X, IsClosedEmbedding g :=
  (h.comp he).exists_isClosedEmbedding_ultrafilter_of_setNat

/-- A dyadic system indexed by a type of cardinality at least `𝔠` gives a closed embedding of
`βℕ = Ultrafilter ℕ`. -/
theorem IsDyadicSystem.exists_isClosedEmbedding_ultrafilter_of_continuum_le [CompactSpace X]
    [T2Space X] {ι : Type v} {A B : ι → Set X} (h : IsDyadicSystem A B) (hc : 𝔠 ≤ #ι) :
    ∃ g : Ultrafilter ℕ → X, IsClosedEmbedding g := by
  have : lift.{v} #(Set ℕ) ≤ lift.{0} #ι := by
    rw [mk_set, mk_nat, two_power_aleph0, lift_continuum, lift_uzero]; exact hc
  obtain ⟨e⟩ := lift_mk_le'.1 this
  exact h.exists_isClosedEmbedding_ultrafilter e.injective

/-- A dyadic system indexed by a type of cardinality at least `𝔠` gives an embedding of the
Stone–Čech remainder `ℕ* = BetaNatRemainder`. -/
theorem IsDyadicSystem.exists_isEmbedding_betaNatRemainder [CompactSpace X] [T2Space X]
    {ι : Type v} {A B : ι → Set X} (h : IsDyadicSystem A B) (hc : 𝔠 ≤ #ι) :
    ∃ e : OpenProblems.BetaNatRemainder → X, IsEmbedding e := by
  obtain ⟨g, hg⟩ := h.exists_isClosedEmbedding_ultrafilter_of_continuum_le hc
  exact ⟨g ∘ Subtype.val, hg.isEmbedding.comp IsEmbedding.subtypeVal⟩

end TopologyByExample.Sapirovskii
