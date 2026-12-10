/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Connected.PathConnected
public import LeanPool.TopologyByExample.Theorems.Connectedness
public import LeanPool.TopologyByExample.Theorems.DispersionPoint
public import LeanPool.TopologyByExample.Theorems.GridProperties
public import LeanPool.TopologyByExample.Theorems.Metacompactness

/-!
# Obstructions for locally connected spaces with a dispersion point

This file proves two ZFC obstruction families for locally connected spaces that admit a
dispersion point:

1. Without any separation assumption, every locally connected space with a dispersion point is
   path connected, locally path connected, and strongly connected. The core observation is that
   for a dispersion point `p`, every point `x ≠ p` satisfies either `p ∈ closure {x}` or
   `x ∈ closure {p}` (otherwise `x` lies in the open locally connected totally disconnected
   subspace `(closure {p})ᶜ`, making `{x}` clopen).
2. Assuming `T0Space` and `NormalSpace`, a locally connected space with a dispersion point has
   `|closure {p}| ≤ 2` and every point outside `closure {p}` is isolated. Consequently the space
   is completely normal, scattered, and countably metacompact (in fact metacompact).

## Main statements

* `TopologyByExample.pathConnectedSpace_of_hasDispersionPoint_locallyConnected`
* `TopologyByExample.locallyPathConnectedSpace_of_hasDispersionPoint_locallyConnected`
* `TopologyByExample.stronglyConnectedSpace_of_hasDispersionPoint_locallyConnected`
* `TopologyByExample.completelyNormalSpace_of_t0_normal_hasDispersionPoint_locallyConnected`
* `TopologyByExample.scatteredSpace_of_t0_normal_hasDispersionPoint_locallyConnected`
* `TopologyByExample.countablyMetacompactSpace_of_t0_normal_hasDispersionPoint_locallyConnected`

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace unitInterval

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X]

/-! ### Helper lemmas for specialization paths and dispersion points -/

/-- If `y ∈ closure {x}`, then `x` and `y` are joined by a path inside any set containing both. -/
private theorem joinedIn_of_mem_closure {U : Set X} {x y : X}
    (hxU : x ∈ U) (hyU : y ∈ U) (hxy : y ∈ closure ({x} : Set X)) :
    JoinedIn U x y := by
  classical
  let f : I → X := fun t ↦ if t = 1 then y else x
  have hf_cont : Continuous f := by
    rw [continuous_def]
    intro W hW
    by_cases hyW : y ∈ W
    · have hxW : x ∈ W := by
        obtain ⟨z, hzW, hzx⟩ := mem_closure_iff.mp hxy W hW hyW
        exact mem_singleton_iff.mp hzx ▸ hzW
      have hpre : f ⁻¹' W = univ := by
        ext t
        simp only [mem_preimage, mem_univ, iff_true, f]
        split_ifs <;> assumption
      rw [hpre]
      exact isOpen_univ
    · by_cases hxW : x ∈ W
      · have hpre : f ⁻¹' W = ({(1 : I)} : Set I)ᶜ := by
          ext t
          simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, f]
          by_cases ht : t = 1
          · simp [ht, hyW]
          · simp [ht, hxW]
        rw [hpre]
        exact isClosed_singleton.isOpen_compl
      · have hpre : f ⁻¹' W = ∅ := by
          ext t
          simp only [mem_preimage, mem_empty_iff_false, iff_false, f]
          split_ifs <;> assumption
        rw [hpre]
        exact isOpen_empty
  refine ⟨⟨⟨f, hf_cont⟩, ?_, ?_⟩, fun t ↦ ?_⟩
  · change f 0 = x
    simp [f]
  · change f 1 = y
    simp [f]
  · change f t ∈ U
    dsimp [f]
    split_ifs <;> assumption

/-- In a space with a dispersion point `p`, every singleton `{x}` with `x ≠ p` has
`closure {x} ⊆ {x, p}`. -/
private theorem closure_singleton_subset_pair {p x : X}
    (hp : IsTotallyDisconnected ({p}ᶜ : Set X)) (hxp : x ≠ p) :
    closure ({x} : Set X) ⊆ {x, p} := by
  intro y hy
  by_cases hyp : y = p
  · exact Or.inr hyp
  · left
    have hpre : IsPreconnected ({x, y} : Set X) := by
      refine (isPreconnected_singleton (x := x)).subset_closure (by simp) ?_
      exact insert_subset (subset_closure (mem_singleton x)) (singleton_subset_iff.mpr hy)
    have hsub : ({x, y} : Set X) ⊆ {p}ᶜ := by
      intro z hz
      rcases hz with rfl | rfl <;> simp [hxp, hyp]
    exact (hp _ hsub hpre (by simp) (by simp)).symm

/-- Every point outside `closure {p}` in a locally connected space with dispersion point `p` is
isolated. -/
private theorem isOpen_singleton_of_notMem_closure [LocallyConnectedSpace X] {p x : X}
    (hp : IsTotallyDisconnected ({p}ᶜ : Set X)) (hx : x ∉ closure ({p} : Set X)) :
    IsOpen ({x} : Set X) := by
  have hV_open : IsOpen (closure ({p} : Set X))ᶜ := isClosed_closure.isOpen_compl
  have hV_sub : (closure ({p} : Set X))ᶜ ⊆ {p}ᶜ :=
    compl_subset_compl.mpr (singleton_subset_iff.mpr (subset_closure (mem_singleton p)))
  have hcomp_open : IsOpen (connectedComponentIn (closure ({p} : Set X))ᶜ x) :=
    hV_open.connectedComponentIn
  have hcomp_eq : connectedComponentIn (closure ({p} : Set X))ᶜ x = {x} := by
    apply Set.Subset.antisymm
    · intro y hy
      exact hp _ (connectedComponentIn_subset _ _ |>.trans hV_sub)
        isPreconnected_connectedComponentIn hy (mem_connectedComponentIn hx)
    · exact singleton_subset_iff.mpr (mem_connectedComponentIn hx)
  rwa [← hcomp_eq]

/-- In a locally connected space with a dispersion point `p`, every point `x` is comparable to `p`
in the specialization preorder: `p ∈ closure {x}` or `x ∈ closure {p}`. -/
private theorem mem_closure_or_mem_closure_of_dispersion [HasDispersionPoint X]
    [LocallyConnectedSpace X] {p : X} (hp : IsTotallyDisconnected ({p}ᶜ : Set X)) (x : X) :
    p ∈ closure ({x} : Set X) ∨ x ∈ closure ({p} : Set X) := by
  by_cases hxp : x = p
  · subst hxp
    exact Or.inl (subset_closure (mem_singleton _))
  by_contra h
  push Not at h
  obtain ⟨hpx, hxp_cl⟩ := h
  have h_open : IsOpen ({x} : Set X) := isOpen_singleton_of_notMem_closure hp hxp_cl
  have h_closed : IsClosed ({x} : Set X) := by
    rw [← closure_eq_iff_isClosed]
    apply Set.Subset.antisymm _ subset_closure
    intro y hy
    rcases closure_singleton_subset_pair hp hxp hy with hyx | hyp
    · exact mem_singleton_iff.mpr hyx
    · exact absurd (hyp ▸ hy) hpx
  have h_univ : ({x} : Set X) = univ :=
    IsClopen.eq_univ ⟨h_closed, h_open⟩ (singleton_nonempty x)
  have hp_mem : p ∈ ({x} : Set X) := h_univ.symm ▸ mem_univ p
  exact hxp (mem_singleton_iff.mp hp_mem).symm

/-! ### Part 1: No separation assumptions needed -/

/-- Every locally connected space with a dispersion point is path connected. -/
theorem pathConnectedSpace_of_hasDispersionPoint_locallyConnected
    [HasDispersionPoint X] [LocallyConnectedSpace X] :
    PathPreconnectedSpace X := by
  obtain ⟨p, hp⟩ := HasDispersionPoint.exists_point (X := X)
  have hjoin_p : ∀ x : X, Joined x p := fun x ↦ by
    rcases mem_closure_or_mem_closure_of_dispersion hp x with hpx | hxp
    · exact (joinedIn_of_mem_closure (mem_univ x) (mem_univ p) hpx).joined
    · exact (joinedIn_of_mem_closure (mem_univ p) (mem_univ x) hxp).joined.symm
  exact ⟨fun x y ↦ (hjoin_p x).trans (hjoin_p y).symm⟩

/-- Every locally connected space with a dispersion point is locally path connected. -/
theorem locallyPathConnectedSpace_of_hasDispersionPoint_locallyConnected
    [HasDispersionPoint X] [LocallyConnectedSpace X] :
    LocallyPathConnectedSpace X := by
  obtain ⟨p, hp⟩ := HasDispersionPoint.exists_point (X := X)
  rw [locallyPathConnectedSpace_iff_isOpen_pathComponentIn]
  intro x U hU
  by_cases hxU : x ∈ U
  · have hEq : pathComponentIn U x = connectedComponentIn U x := by
      apply Set.Subset.antisymm
      · intro y hy
        obtain ⟨γ, hγ⟩ := hy
        exact (isPreconnected_range γ.continuous).subset_connectedComponentIn
          ⟨0, γ.source⟩ (range_subset_iff.mpr hγ) ⟨1, γ.target⟩
      intro y hy
      have hcomp_sub : connectedComponentIn U x ⊆ U := connectedComponentIn_subset U x
      by_cases hpC : p ∈ connectedComponentIn U x
      · have hjoin : ∀ z ∈ connectedComponentIn U x, JoinedIn U z p := fun z hz ↦ by
          rcases mem_closure_or_mem_closure_of_dispersion hp z with hpz | hzp
          · exact joinedIn_of_mem_closure (hcomp_sub hz) (hcomp_sub hpC) hpz
          · exact (joinedIn_of_mem_closure (hcomp_sub hpC) (hcomp_sub hz) hzp).symm
        exact (hjoin x (mem_connectedComponentIn hxU)).trans (hjoin y hy).symm
      · have hsub_compl : connectedComponentIn U x ⊆ {p}ᶜ :=
          fun z hz hzp ↦ hpC (mem_singleton_iff.mp hzp ▸ hz)
        have hyx : y = x := hp _ hsub_compl isPreconnected_connectedComponentIn
          hy (mem_connectedComponentIn hxU)
        rw [hyx]
        exact JoinedIn.refl hxU
    rw [hEq]
    exact hU.connectedComponentIn
  · have hemp : pathComponentIn U x = ∅ := by
      ext y
      simp only [mem_empty_iff_false, iff_false]
      intro hy
      exact hxU hy.source_mem
    rw [hemp]
    exact isOpen_empty

/-- Every locally connected space with a dispersion point is strongly connected. -/
theorem stronglyConnectedSpace_of_hasDispersionPoint_locallyConnected
    [HasDispersionPoint X] [LocallyConnectedSpace X] :
    StronglyConnectedSpace X := by
  obtain ⟨p, hp⟩ := HasDispersionPoint.exists_point (X := X)
  refine ⟨fun f x y ↦ ?_⟩
  have hval : ∀ z : X, f z = f p := fun z ↦ by
    rcases mem_closure_or_mem_closure_of_dispersion hp z with hpz | hzp
    · have hmem : f p ∈ closure ({f z} : Set ℝ) := by
        simpa [image_singleton] using mem_closure_image f.continuous.continuousAt hpz
      rw [isClosed_singleton.closure_eq, mem_singleton_iff] at hmem
      exact hmem.symm
    · have hmem : f z ∈ closure ({f p} : Set ℝ) := by
        simpa [image_singleton] using mem_closure_image f.continuous.continuousAt hzp
      rw [isClosed_singleton.closure_eq, mem_singleton_iff] at hmem
      exact hmem
  exact (hval x).trans (hval y).symm

/-! ### Part 2: `T0Space` and `NormalSpace` force `|closure {p}| ≤ 2` -/

/-- In a `T0`, normal space with a dispersion point `p`, `closure {p} \ {p}` has at most one
point. -/
private theorem subsingleton_closure_diff_singleton [T0Space X] [NormalSpace X] {p : X}
    (hp : IsTotallyDisconnected ({p}ᶜ : Set X)) :
    (closure ({p} : Set X) \ {p}).Subsingleton := by
  intro q₁ hq₁ q₂ hq₂
  by_contra hne
  have hclosed : ∀ q ∈ closure ({p} : Set X) \ {p}, IsClosed ({q} : Set X) := by
    intro q ⟨hq_cl, hqp⟩
    have hqp' : q ≠ p := hqp
    have hp_notMem : p ∉ closure ({q} : Set X) := by
      intro hpq
      have hind : Inseparable p q := by
        rw [inseparable_iff_closure_eq]
        exact Set.Subset.antisymm
          (closure_minimal (singleton_subset_iff.mpr hpq) isClosed_closure)
          (closure_minimal (singleton_subset_iff.mpr hq_cl) isClosed_closure)
      exact hqp' hind.eq.symm
    rw [← closure_eq_iff_isClosed]
    apply Set.Subset.antisymm _ subset_closure
    intro z hz
    rcases closure_singleton_subset_pair hp hqp' hz with hzq | hzp
    · exact mem_singleton_iff.mpr hzq
    · exact absurd (hzp ▸ hz) hp_notMem
  have hdis : Disjoint ({q₁} : Set X) {q₂} := disjoint_singleton.mpr hne
  obtain ⟨U₁, U₂, hU₁, hU₂, hq₁U₁, hq₂U₂, hU_dis⟩ :=
    normal_separation (hclosed q₁ hq₁) (hclosed q₂ hq₂) hdis
  have hpU₁ : p ∈ U₁ := by
    obtain ⟨z, hzU₁, hzp⟩ := mem_closure_iff.mp hq₁.1 U₁ hU₁ (hq₁U₁ (mem_singleton q₁))
    exact mem_singleton_iff.mp hzp ▸ hzU₁
  have hpU₂ : p ∈ U₂ := by
    obtain ⟨z, hzU₂, hzp⟩ := mem_closure_iff.mp hq₂.1 U₂ hU₂ (hq₂U₂ (mem_singleton q₂))
    exact mem_singleton_iff.mp hzp ▸ hzU₂
  exact Set.disjoint_left.mp hU_dis hpU₁ hpU₂

/-- Every subset disjoint from `closure {p}` in a locally connected space with dispersion point `p`
is open. -/
private theorem isOpen_of_disjoint_closure [LocallyConnectedSpace X] {p : X}
    (hp : IsTotallyDisconnected ({p}ᶜ : Set X)) {A : Set X}
    (hA : Disjoint A (closure ({p} : Set X))) : IsOpen A := by
  rw [isOpen_iff_forall_mem_open]
  intro x hxA
  exact ⟨{x}, singleton_subset_iff.mpr hxA,
    isOpen_singleton_of_notMem_closure hp (Set.disjoint_left.mp hA hxA), mem_singleton x⟩

/-- Every `T0`, normal, locally connected space with a dispersion point is completely normal. -/
theorem completelyNormalSpace_of_t0_normal_hasDispersionPoint_locallyConnected
    [T0Space X] [NormalSpace X] [HasDispersionPoint X] [LocallyConnectedSpace X] :
    CompletelyNormalSpace X := by
  obtain ⟨p, hp⟩ := HasDispersionPoint.exists_point (X := X)
  have hsub := subsingleton_closure_diff_singleton hp
  refine ⟨fun A B hAB hBA ↦ ?_⟩
  have hnot_both : Disjoint A (closure ({p} : Set X)) ∨ Disjoint B (closure ({p} : Set X)) := by
    by_contra h
    push Not at h
    rw [Set.not_disjoint_iff, Set.not_disjoint_iff] at h
    obtain ⟨⟨a, haA, ha_cl⟩, ⟨b, hbB, hb_cl⟩⟩ := h
    have hab : a ≠ b := fun heq ↦
      Set.disjoint_left.mp hAB (heq ▸ subset_closure haA) hbB
    by_cases hap : a = p
    · subst hap
      exact Set.disjoint_left.mp hAB (closure_mono (singleton_subset_iff.mpr haA) hb_cl) hbB
    · by_cases hbp : b = p
      · subst hbp
        exact Set.disjoint_left.mp hBA haA (closure_mono (singleton_subset_iff.mpr hbB) ha_cl)
      · exact hab (hsub ⟨ha_cl, hap⟩ ⟨hb_cl, hbp⟩)
  rcases hnot_both with hA | hB
  · exact Filter.disjoint_iff.mpr
      ⟨A, (isOpen_of_disjoint_closure hp hA).mem_nhdsSet.mpr Subset.rfl,
       (closure A)ᶜ, isClosed_closure.isOpen_compl.mem_nhdsSet.mpr
         (fun b hbB hb_cl ↦ Set.disjoint_left.mp hAB hb_cl hbB),
       disjoint_compl_right.mono_left subset_closure⟩
  · exact Filter.disjoint_iff.mpr
      ⟨(closure B)ᶜ, isClosed_closure.isOpen_compl.mem_nhdsSet.mpr
         (fun a haA ha_cl ↦ Set.disjoint_left.mp hBA haA ha_cl),
       B, (isOpen_of_disjoint_closure hp hB).mem_nhdsSet.mpr Subset.rfl,
       disjoint_compl_left.mono_right subset_closure⟩

/-- Every `T0`, normal, locally connected space with a dispersion point is scattered. -/
theorem scatteredSpace_of_t0_normal_hasDispersionPoint_locallyConnected
    [T0Space X] [NormalSpace X] [HasDispersionPoint X] [LocallyConnectedSpace X] :
    ScatteredSpace X := by
  obtain ⟨p, hp⟩ := HasDispersionPoint.exists_point (X := X)
  have hsub := subsingleton_closure_diff_singleton hp
  refine ⟨fun S hS ↦ ?_⟩
  by_contra hne
  have hSne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  have hnot_acc : ∃ x ∈ S, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ S ∩ U, y = x := by
    by_cases hhit : (S ∩ (closure ({p} : Set X))ᶜ).Nonempty
    · obtain ⟨x, hxS, hx_not⟩ := hhit
      exact ⟨x, hxS, {x}, isOpen_singleton_of_notMem_closure hp hx_not, mem_singleton x,
        fun _ hy ↦ mem_singleton_iff.mp hy.2⟩
    · have hS_sub : S ⊆ closure ({p} : Set X) := fun x hxS ↦ by
        by_contra hx_not
        exact hhit ⟨x, hxS, hx_not⟩
      by_cases hpS : p ∈ S
      · by_cases hdiff : (closure ({p} : Set X) \ {p}).Nonempty
        · obtain ⟨q, hq_cl, hqp⟩ := hdiff
          have hqp' : q ≠ p := hqp
          have hp_not_q : p ∉ closure ({q} : Set X) := by
            intro hpq
            have hind : Inseparable p q := by
              rw [inseparable_iff_closure_eq]
              exact Set.Subset.antisymm
                (closure_minimal (singleton_subset_iff.mpr hpq) isClosed_closure)
                (closure_minimal (singleton_subset_iff.mpr hq_cl) isClosed_closure)
            exact hqp' hind.eq.symm
          refine ⟨p, hpS, (closure ({q} : Set X))ᶜ, isClosed_closure.isOpen_compl, hp_not_q, ?_⟩
          rintro y ⟨hyS, hy_not⟩
          by_contra hyp
          have hyq : y = q := hsub ⟨hS_sub hyS, hyp⟩ ⟨hq_cl, hqp⟩
          exact hy_not (by rw [hyq]; exact subset_closure (mem_singleton q))
        · refine ⟨p, hpS, univ, isOpen_univ, mem_univ p, ?_⟩
          rintro y ⟨hyS, -⟩
          by_contra hyp
          exact hdiff ⟨y, hS_sub hyS, hyp⟩
      · obtain ⟨q, hqS⟩ := hSne
        refine ⟨q, hqS, univ, isOpen_univ, mem_univ q, ?_⟩
        rintro y ⟨hyS, -⟩
        have hyp : y ≠ p := fun h ↦ hpS (h ▸ hyS)
        have hqp : q ≠ p := fun h ↦ hpS (h ▸ hqS)
        exact hsub ⟨hS_sub hyS, hyp⟩ ⟨hS_sub hqS, hqp⟩
  obtain ⟨x, hxS, U, hU_open, hxU, hU_iso⟩ := hnot_acc
  have hacc : AccPt x (𝓟 S) := hS x hxS
  rw [accPt_iff_nhds] at hacc
  obtain ⟨y, ⟨hyU, hyS⟩, hyx⟩ := hacc U (hU_open.mem_nhds hxU)
  exact hyx (hU_iso y ⟨hyS, hyU⟩)

/-- Every `T0`, normal, locally connected space with a dispersion point is countably
metacompact (in fact metacompact). -/
theorem countablyMetacompactSpace_of_t0_normal_hasDispersionPoint_locallyConnected
    [T0Space X] [NormalSpace X] [HasDispersionPoint X] [LocallyConnectedSpace X] :
    CountablyMetacompactSpace X := by
  obtain ⟨p, hp⟩ := HasDispersionPoint.exists_point (X := X)
  have hsub := subsingleton_closure_diff_singleton hp
  have hS_fin : (closure ({p} : Set X)).Finite := by
    have hEq : closure ({p} : Set X) = insert p (closure ({p} : Set X) \ {p}) := by
      ext y
      simp only [mem_insert_iff, Set.mem_sdiff]
      by_cases hyp : y = p
      · subst hyp
        simp [subset_closure (mem_singleton y)]
      · simp [hyp]
    rw [hEq]
    exact hsub.finite.insert p
  refine ⟨fun U _ hUo hU ↦ ?_⟩
  have hcov : ∀ z ∈ closure ({p} : Set X), ∃ u ∈ U, z ∈ u := fun z _ ↦ by
    have hz : z ∈ ⋃₀ U := hU.symm ▸ mem_univ z
    exact mem_sUnion.mp hz
  choose f hfU hzf using hcov
  let F : Set (Set X) := (fun z : closure ({p} : Set X) ↦ f z.val z.property) '' univ
  have hF_fin : F.Finite := by
    have : Finite (closure ({p} : Set X)) := hS_fin.to_subtype
    exact finite_univ.image _
  let G : Set (Set X) := (fun x : X ↦ ({x} : Set X)) '' (closure ({p} : Set X))ᶜ
  refine ⟨F ∪ G, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases hv with ⟨z, -, rfl⟩ | ⟨x, hx, rfl⟩
    · exact hUo _ (hfU z.val z.property)
    · exact isOpen_singleton_of_notMem_closure hp hx
  · apply Set.Subset.antisymm (subset_univ _)
    intro x _
    by_cases hx : x ∈ closure ({p} : Set X)
    · exact mem_sUnion.mpr ⟨f x hx, Or.inl ⟨⟨x, hx⟩, mem_univ _, rfl⟩, hzf x hx⟩
    · exact mem_sUnion.mpr ⟨{x}, Or.inr ⟨x, hx, rfl⟩, mem_singleton x⟩
  · intro x
    have hsub_fin : {v : (F ∪ G : Set (Set X)) | x ∈ (v : Set X)} ⊆
        (Subtype.val ⁻¹' F) ∪ (Subtype.val ⁻¹' ({ {x} } : Set (Set X))) := by
      intro v hv
      rcases v.property with hvF | ⟨y, -, hyEq⟩
      · exact Or.inl hvF
      · right
        dsimp only at hyEq
        have hxy : x = y := by
          have : x ∈ ({y} : Set X) := hyEq.symm ▸ hv
          exact mem_singleton_iff.mp this
        change v.val = {x}
        exact hyEq.symm.trans (by rw [hxy])
    refine Set.Finite.subset (Set.Finite.union ?_ ?_) hsub_fin
    · exact hF_fin.preimage Subtype.val_injective.injOn
    · exact (finite_singleton ({x} : Set X)).preimage Subtype.val_injective.injOn
  · intro v hv
    rcases hv with ⟨z, -, rfl⟩ | ⟨x, -, rfl⟩
    · exact ⟨f z.val z.property, hfU z.val z.property, Subset.rfl⟩
    · obtain ⟨u, huU, hxu⟩ := mem_sUnion.mp (hU.symm ▸ mem_univ x)
      exact ⟨u, huU, singleton_subset_iff.mpr hxu⟩

end TopologyByExample
