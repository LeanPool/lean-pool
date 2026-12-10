/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Connected.PathConnected
public import LeanPool.TopologyByExample.Theorems.BiconnectedObstructions
public import LeanPool.TopologyByExample.Theorems.Connectedness
public import LeanPool.TopologyByExample.Theorems.ConnectednessExtremes
public import LeanPool.TopologyByExample.Theorems.DispersionPoint
public import LeanPool.TopologyByExample.Theorems.GridProperties
public import LeanPool.TopologyByExample.Theorems.ScatteredObstructions

/-!
# Study obstructions for scattered spaces

This file proves three ZFC obstructions for scattered spaces:

* `locallyPathConnectedSpace_of_completelyNormal_locallyConnected_scattered`:
  every completely normal, locally connected, scattered space is locally path connected.
* `stronglyConnectedSpace_of_biconnectedSpace_of_scatteredSpace`:
  every biconnected, scattered space is strongly connected.
* `finite_of_biconnectedSpace_of_not_hasDispersionPoint_of_scatteredSpace` and
  `locallyConnectedSpace_of_biconnectedSpace_of_not_hasDispersionPoint_of_scatteredSpace`:
  every biconnected, scattered space without a dispersion point has at most three points and is
  therefore finite and locally connected.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology TopologicalSpace

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X]

/-- Every completely normal, locally connected, scattered space is locally path connected. -/
theorem locallyPathConnectedSpace_of_completelyNormal_locallyConnected_scattered
    [CompletelyNormalSpace X] [LocallyConnectedSpace X] [ScatteredSpace X] :
    LocallyPathConnectedSpace X := by
  refine ⟨fun x ↦ ⟨fun s ↦ ?_⟩⟩
  constructor
  · intro hs
    obtain ⟨V, hVsub, hVo, hxV⟩ := mem_nhds_iff.mp hs
    let U : Set X := connectedComponentIn V x
    have hUo : IsOpen U := hVo.connectedComponentIn
    have hxU : x ∈ U := mem_connectedComponentIn hxV
    have hUsub : U ⊆ V := connectedComponentIn_subset V x
    have hUconn : IsPreconnected U := isPreconnected_connectedComponentIn
    have : PreconnectedSpace U := Subtype.preconnectedSpace hUconn
    have : LocallyConnectedSpace U := hUo.locallyConnectedSpace
    have : ScatteredSpace U := scatteredSpace_iff_exists_isolated.mpr fun s hs ↦ by
      obtain ⟨p, ⟨⟨q, hqU⟩, hqs, rfl⟩, W, hW, hWs⟩ :=
        scatteredSpace_iff_exists_isolated.mp ‹_› (Subtype.val '' s) (hs.image Subtype.val)
      refine ⟨⟨q, hqU⟩, hqs, Subtype.val ⁻¹' W,
        continuous_subtype_val.continuousAt.preimage_mem_nhds hW, fun z ⟨hzW, hzs⟩ ↦ ?_⟩
      exact Subtype.ext (mem_singleton_iff.mp (hWs ⟨hzW, ⟨z, hzs, rfl⟩⟩))
    have : NormalSpace U := Topology.IsInducing.subtypeVal.completelyNormalSpace.toNormalSpace
    have : StronglyConnectedSpace U :=
      stronglyConnectedSpace_of_preconnectedSpace_locallyConnectedSpace_scatteredSpace
    have : UltraconnectedSpace U := ultraconnectedSpace_of_normalSpace_of_stronglyConnectedSpace
    have : PathPreconnectedSpace U := inferInstance
    refine ⟨U, ⟨hUo.mem_nhds hxU, x, hxU, fun y hy ↦ ?_⟩, hUsub.trans hVsub⟩
    obtain ⟨γ⟩ := PathPreconnectedSpace.joined (X := U) ⟨x, hxU⟩ ⟨y, hy⟩
    exact ⟨γ.map continuous_subtype_val, fun t ↦ (γ t).property⟩
  · rintro ⟨U, ⟨hU, -⟩, hUs⟩
    exact Filter.mem_of_superset hU hUs

/-- If `y ∈ closure {x}`, then the pair `{x, y}` is preconnected. -/
private theorem isPreconnected_pair_of_mem_closure {x y : X} (hy : y ∈ closure ({x} : Set X)) :
    IsPreconnected ({x, y} : Set X) := by
  refine (isPreconnected_singleton (x := x)).subset_closure (by simp) ?_
  exact insert_subset (subset_closure (mem_singleton x)) (singleton_subset_iff.mpr hy)

/-- If `{x}` is open and `X` is nontrivial and preconnected, then `{x}` is not closed, so there is
a point `y ≠ x` in `closure {x}`. -/
private theorem exists_ne_mem_closure_of_isOpen_singleton [PreconnectedSpace X] [Nontrivial X]
    {x : X} (hx : IsOpen ({x} : Set X)) : ∃ y : X, y ≠ x ∧ y ∈ closure ({x} : Set X) := by
  by_contra h
  push Not at h
  have hcl : IsClosed ({x} : Set X) := by
    rw [← closure_eq_iff_isClosed]
    exact subset_antisymm (fun y hy ↦ by_contra fun hyx ↦ h y hyx hy) subset_closure
  have hclop : IsClopen ({x} : Set X) := ⟨hcl, hx⟩
  rcases isClopen_iff.mp hclop with hemp | huniv
  · exact (singleton_nonempty x).ne_empty hemp
  · obtain ⟨y, hy⟩ := exists_ne x
    exact hy (mem_singleton_iff.mp (huniv.symm ▸ mem_univ y))

/-- Every biconnected, scattered space is strongly connected. -/
theorem stronglyConnectedSpace_of_biconnectedSpace_of_scatteredSpace
    [BiconnectedSpace X] [ScatteredSpace X] : StronglyConnectedSpace X := by
  have : PreconnectedSpace X := BiconnectedSpace.toPreconnectedSpace
  refine ⟨fun f ↦ ?_⟩
  by_contra hnc
  obtain ⟨a, b, hab⟩ : ∃ a b : X, f a ≠ f b := by
    by_contra hall
    push Not at hall
    exact hnc fun x y ↦ hall x y
  wlog hlt : f a < f b generalizing a b
  · exact this b a (Ne.symm hab) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab))
  have : Nontrivial X := ⟨⟨a, b, fun h ↦ hab (congrArg f h)⟩⟩
  let c₁ : ℝ := (2 * f a + f b) / 3
  let c₂ : ℝ := (f a + 2 * f b) / 3
  have hc₁a : f a < c₁ := by dsimp [c₁]; linarith
  have hc₁₂ : c₁ < c₂ := by dsimp [c₁, c₂]; linarith
  have hc₂b : c₂ < f b := by dsimp [c₂]; linarith
  let U₁ : Set X := f ⁻¹' Iio c₁
  let U₂ : Set X := f ⁻¹' Ioi c₂
  have hU₁_open : IsOpen U₁ := isOpen_Iio.preimage f.continuous
  have hU₂_open : IsOpen U₂ := isOpen_Ioi.preimage f.continuous
  have hU₁_ne : U₁.Nonempty := ⟨a, hc₁a⟩
  have hU₂_ne : U₂.Nonempty := ⟨b, hc₂b⟩
  obtain ⟨x₁, hx₁U₁, V₁, hV₁, hV₁U₁⟩ := scatteredSpace_iff_exists_isolated.mp ‹_› U₁ hU₁_ne
  obtain ⟨W₁, hW₁sub, hW₁o, hx₁W₁⟩ := mem_nhds_iff.mp hV₁
  have hx₁_open : IsOpen ({x₁} : Set X) := by
    have heq : W₁ ∩ U₁ = {x₁} :=
      subset_antisymm (fun z ⟨hzW, hzU⟩ ↦ hV₁U₁ ⟨hW₁sub hzW, hzU⟩)
        (singleton_subset_iff.mpr ⟨hx₁W₁, hx₁U₁⟩)
    exact heq ▸ hW₁o.inter hU₁_open
  obtain ⟨x₂, hx₂U₂, V₂, hV₂, hV₂U₂⟩ := scatteredSpace_iff_exists_isolated.mp ‹_› U₂ hU₂_ne
  obtain ⟨W₂, hW₂sub, hW₂o, hx₂W₂⟩ := mem_nhds_iff.mp hV₂
  have hx₂_open : IsOpen ({x₂} : Set X) := by
    have heq : W₂ ∩ U₂ = {x₂} :=
      subset_antisymm (fun z ⟨hzW, hzU⟩ ↦ hV₂U₂ ⟨hW₂sub hzW, hzU⟩)
        (singleton_subset_iff.mpr ⟨hx₂W₂, hx₂U₂⟩)
    exact heq ▸ hW₂o.inter hU₂_open
  obtain ⟨y₁, hy₁ne, hy₁cl⟩ := exists_ne_mem_closure_of_isOpen_singleton hx₁_open
  obtain ⟨y₂, hy₂ne, hy₂cl⟩ := exists_ne_mem_closure_of_isOpen_singleton hx₂_open
  have hcl₁_sub : closure ({x₁} : Set X) ⊆ f ⁻¹' Iic c₁ :=
    closure_minimal (singleton_subset_iff.mpr (le_of_lt hx₁U₁)) (isClosed_Iic.preimage f.continuous)
  have hcl₂_sub : closure ({x₂} : Set X) ⊆ f ⁻¹' Ici c₂ :=
    closure_minimal (singleton_subset_iff.mpr (le_of_lt hx₂U₂)) (isClosed_Ici.preimage f.continuous)
  have hdisj : Disjoint ({x₁, y₁} : Set X) ({x₂, y₂} : Set X) := by
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have hle : f z ≤ c₁ := by
      rcases hz₁ with rfl | rfl
      · exact le_of_lt hx₁U₁
      · exact hcl₁_sub hy₁cl
    have hge : c₂ ≤ f z := by
      rcases hz₂ with rfl | rfl
      · exact le_of_lt hx₂U₂
      · exact hcl₂_sub hy₂cl
    linarith
  have hns₁ : ¬({x₁, y₁} : Set X).Subsingleton := fun hs ↦
    hy₁ne (hs (Or.inr (mem_singleton y₁)) (mem_insert x₁ {y₁}))
  have hns₂ : ¬({x₂, y₂} : Set X).Subsingleton := fun hs ↦
    hy₂ne (hs (Or.inr (mem_singleton y₂)) (mem_insert x₂ {y₂}))
  rcases BiconnectedSpace.subsingleton_or_subsingleton
      (isPreconnected_pair_of_mem_closure hy₁cl)
      (isPreconnected_pair_of_mem_closure hy₂cl) hdisj with hs₁ | hs₂
  · exact hns₁ hs₁
  · exact hns₂ hs₂

/-- If `X` is biconnected and `{x}` is open with `closure {x} = {x, p}` (`p ≠ x`), then `p` is a
dispersion point of `X`. -/
private theorem hasDispersionPoint_of_closure_eq_pair [BiconnectedSpace X]
    {x p : X} (hx : IsOpen ({x} : Set X)) (hpx : p ≠ x)
    (hcl : closure ({x} : Set X) = {x, p}) : HasDispersionPoint X := by
  have : PreconnectedSpace X := BiconnectedSpace.toPreconnectedSpace
  have hpx_cl : p ∈ closure ({x} : Set X) := hcl.symm ▸ Or.inr (mem_singleton p)
  have hpair_conn : IsPreconnected ({x, p} : Set X) := isPreconnected_pair_of_mem_closure hpx_cl
  have hpair_ns : ¬({x, p} : Set X).Subsingleton := fun hs ↦
    hpx (hs (Or.inr (mem_singleton p)) (mem_insert x {p}))
  refine ⟨p, fun s hs_sub hs_conn ↦ ?_⟩
  by_contra hns
  have hp_not_s : p ∉ s := fun hps ↦ hs_sub hps rfl
  by_cases hxs : x ∈ s
  · have hcov : s ⊆ {x} ∪ (closure ({x} : Set X))ᶜ := by
      intro z hz
      by_cases hzx : z = x
      · exact Or.inl hzx
      · right
        rw [hcl]
        rintro (rfl | rfl)
        · exact hzx rfl
        · exact hp_not_s hz
    have hne₂ : (s ∩ (closure ({x} : Set X))ᶜ).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      apply hns
      intro u hu v hv
      have hu_eq : u = x := by
        rcases hcov hu with rfl | hu'
        · rfl
        · exact False.elim ((Set.eq_empty_iff_forall_notMem.mp hemp) u ⟨hu, hu'⟩)
      have hv_eq : v = x := by
        rcases hcov hv with rfl | hv'
        · rfl
        · exact False.elim ((Set.eq_empty_iff_forall_notMem.mp hemp) v ⟨hv, hv'⟩)
      exact hu_eq.trans hv_eq.symm
    obtain ⟨w, -, hwx, hwncl⟩ := hs_conn {x} (closure ({x} : Set X))ᶜ hx
      isClosed_closure.isOpen_compl hcov ⟨x, hxs, rfl⟩ hne₂
    exact hwncl (subset_closure hwx)
  · have hdisj : Disjoint s ({x, p} : Set X) := by
      rw [Set.disjoint_left]
      rintro z hz (rfl | rfl)
      · exact hxs hz
      · exact hp_not_s hz
    rcases BiconnectedSpace.subsingleton_or_subsingleton hs_conn hpair_conn hdisj with hs | hp
    · exact hns hs
    · exact hpair_ns hp

/-- Every biconnected, scattered space without a dispersion point has at most three points and is
therefore finite. -/
theorem finite_of_biconnectedSpace_of_not_hasDispersionPoint_of_scatteredSpace
    [BiconnectedSpace X] (hnd : ¬HasDispersionPoint X) [ScatteredSpace X] : Finite X := by
  have : PreconnectedSpace X := BiconnectedSpace.toPreconnectedSpace
  by_cases hsub : Subsingleton X
  · exact Finite.of_subsingleton
  have : Nontrivial X := not_subsingleton_iff_nontrivial.mp hsub
  obtain ⟨x₀, -, V₀, hV₀, hV₀u⟩ :=
    scatteredSpace_iff_exists_isolated.mp ‹_› (univ : Set X) univ_nonempty
  obtain ⟨W₀, hW₀sub, hW₀o, hx₀W₀⟩ := mem_nhds_iff.mp hV₀
  have hx₀_open : IsOpen ({x₀} : Set X) := by
    have heq : W₀ = {x₀} :=
      subset_antisymm (fun z hz ↦ hV₀u ⟨hW₀sub hz, mem_univ z⟩) (singleton_subset_iff.mpr hx₀W₀)
    exact heq ▸ hW₀o
  obtain ⟨p₁, hp₁ne, hp₁cl⟩ := exists_ne_mem_closure_of_isOpen_singleton hx₀_open
  have hp₂_ex : ∃ p₂ : X, p₂ ≠ x₀ ∧ p₂ ≠ p₁ ∧ p₂ ∈ closure ({x₀} : Set X) := by
    by_contra hall
    push Not at hall
    have hcl_eq : closure ({x₀} : Set X) = {x₀, p₁} := by
      refine subset_antisymm (fun z hz ↦ ?_)
        (insert_subset (subset_closure (mem_singleton x₀)) (singleton_subset_iff.mpr hp₁cl))
      by_cases hzx : z = x₀
      · exact Or.inl hzx
      · by_cases hzp : z = p₁
        · exact Or.inr hzp
        · exact False.elim (hall z hzx hzp hz)
    exact hnd (hasDispersionPoint_of_closure_eq_pair hx₀_open hp₁ne hcl_eq)
  obtain ⟨p₂, hp₂ne, hp₂p₁, hp₂cl⟩ := hp₂_ex
  have hx₀_unique : ∀ y : X, IsOpen ({y} : Set X) → y = x₀ := by
    intro y hy_open
    by_contra hyx
    obtain ⟨q, hqne, hqcl⟩ := exists_ne_mem_closure_of_isOpen_singleton hy_open
    have hqx₀ : q ≠ x₀ := by
      intro h
      rw [h] at hqcl
      obtain ⟨z, hzx, hzy⟩ := mem_closure_iff.mp hqcl ({x₀} : Set X) hx₀_open (mem_singleton x₀)
      exact hyx ((mem_singleton_iff.mp hzy).symm.trans (mem_singleton_iff.mp hzx))
    have hp₁y : p₁ ≠ y := by
      intro h
      rw [h] at hp₁cl
      obtain ⟨z, hzy, hzx⟩ := mem_closure_iff.mp hp₁cl ({y} : Set X) hy_open (mem_singleton y)
      exact hyx ((mem_singleton_iff.mp hzy).symm.trans (mem_singleton_iff.mp hzx))
    have hp₂y : p₂ ≠ y := by
      intro h
      rw [h] at hp₂cl
      obtain ⟨z, hzy, hzx⟩ := mem_closure_iff.mp hp₂cl ({y} : Set X) hy_open (mem_singleton y)
      exact hyx ((mem_singleton_iff.mp hzy).symm.trans (mem_singleton_iff.mp hzx))
    have hpick : ∃ p : X, p ∈ closure ({x₀} : Set X) ∧ p ≠ x₀ ∧ p ≠ y ∧ p ≠ q := by
      by_cases hp₁q : p₁ = q
      · exact ⟨p₂, hp₂cl, hp₂ne, hp₂y, fun h ↦ hp₂p₁ (h.trans hp₁q.symm)⟩
      · exact ⟨p₁, hp₁cl, hp₁ne, hp₁y, hp₁q⟩
    obtain ⟨p, hpcl, hpx, hpy, hpq⟩ := hpick
    have hdisj : Disjoint ({x₀, p} : Set X) ({y, q} : Set X) := by
      rw [Set.disjoint_left]
      rintro z (rfl | rfl) (rfl | rfl)
      · exact hyx rfl
      · exact hqx₀ rfl
      · exact hpy rfl
      · exact hpq rfl
    have hns₁ : ¬({x₀, p} : Set X).Subsingleton := fun hs ↦
      hpx (hs (Or.inr (mem_singleton p)) (mem_insert x₀ {p}))
    have hns₂ : ¬({y, q} : Set X).Subsingleton := fun hs ↦
      hqne (hs (Or.inr (mem_singleton q)) (mem_insert y {q}))
    rcases BiconnectedSpace.subsingleton_or_subsingleton
        (isPreconnected_pair_of_mem_closure hpcl)
        (isPreconnected_pair_of_mem_closure hqcl) hdisj with hs₁ | hs₂
    · exact hns₁ hs₁
    · exact hns₂ hs₂
  have hnot_td : ¬IsTotallyDisconnected ({x₀}ᶜ : Set X) := fun htd ↦ hnd ⟨x₀, htd⟩
  obtain ⟨A, hA_sub, hA_conn, hA_ns⟩ :
      ∃ A : Set X, A ⊆ {x₀}ᶜ ∧ IsPreconnected A ∧ ¬A.Subsingleton := by
    by_contra hall
    push Not at hall
    exact hnot_td fun A hAs hAc ↦ hall A hAs hAc
  have hx₀_not_A : x₀ ∉ A := fun hxA ↦ hA_sub hxA rfl
  have hA_ne : A.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hA_ns (hemp ▸ subsingleton_empty)
  obtain ⟨a₀, ha₀A, Va, hVa, hVaA⟩ := scatteredSpace_iff_exists_isolated.mp ‹_› A hA_ne
  obtain ⟨Wa, hWasub, hWao, ha₀Wa⟩ := mem_nhds_iff.mp hVa
  have ha₁_ex : ∃ a₁ ∈ A, a₁ ≠ a₀ ∧ a₁ ∈ closure ({a₀} : Set X) := by
    by_contra hall
    push Not at hall
    have hcov : A ⊆ Wa ∪ (closure ({a₀} : Set X))ᶜ := by
      intro z hzA
      by_cases hza : z = a₀
      · exact Or.inl (hza ▸ ha₀Wa)
      · exact Or.inr (hall z hzA hza)
    have hne₂ : (A ∩ (closure ({a₀} : Set X))ᶜ).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      apply hA_ns
      intro u hu v hv
      have hu_eq : u = a₀ := by
        rcases hcov hu with huW | hu'
        · exact mem_singleton_iff.mp (hVaA ⟨hWasub huW, hu⟩)
        · exact False.elim ((Set.eq_empty_iff_forall_notMem.mp hemp) u ⟨hu, hu'⟩)
      have hv_eq : v = a₀ := by
        rcases hcov hv with hvW | hv'
        · exact mem_singleton_iff.mp (hVaA ⟨hWasub hvW, hv⟩)
        · exact False.elim ((Set.eq_empty_iff_forall_notMem.mp hemp) v ⟨hv, hv'⟩)
      exact hu_eq.trans hv_eq.symm
    obtain ⟨w, hwA, hwWa, hwncl⟩ := hA_conn Wa (closure ({a₀} : Set X))ᶜ hWao
      isClosed_closure.isOpen_compl hcov ⟨a₀, ha₀A, ha₀Wa⟩ hne₂
    have hwa₀ : w = a₀ := mem_singleton_iff.mp (hVaA ⟨hWasub hwWa, hwA⟩)
    rw [hwa₀] at hwncl
    exact hwncl (subset_closure (mem_singleton a₀))
  obtain ⟨a₁, ha₁A, ha₁ne, ha₁cl⟩ := ha₁_ex
  have hA_pair_conn : IsPreconnected ({a₀, a₁} : Set X) :=
    isPreconnected_pair_of_mem_closure ha₁cl
  have hA_pair_ns : ¬({a₀, a₁} : Set X).Subsingleton := fun hs ↦
    ha₁ne (hs (Or.inr (mem_singleton a₁)) (mem_insert a₀ {a₁}))
  have hcl_sub : closure ({x₀} : Set X) ⊆ ({x₀, a₀, a₁} : Set X) := by
    intro p hpcl
    by_cases hpx : p = x₀
    · exact Or.inl hpx
    · right
      by_contra hp_not
      have hdisj : Disjoint ({x₀, p} : Set X) ({a₀, a₁} : Set X) := by
        rw [Set.disjoint_left]
        rintro z (rfl | rfl) (rfl | rfl)
        · exact hx₀_not_A ha₀A
        · exact hx₀_not_A ha₁A
        · exact hp_not (Or.inl rfl)
        · exact hp_not (Or.inr rfl)
      have hns : ¬({x₀, p} : Set X).Subsingleton := fun hs ↦
        hpx (hs (Or.inr (mem_singleton p)) (mem_insert x₀ {p}))
      rcases BiconnectedSpace.subsingleton_or_subsingleton
          (isPreconnected_pair_of_mem_closure hpcl) hA_pair_conn hdisj with hs₁ | hs₂
      · exact hns hs₁
      · exact hA_pair_ns hs₂
  have hcl_univ : closure ({x₀} : Set X) = univ := by
    by_contra hne
    have hcomp_ne : (closure ({x₀} : Set X))ᶜ.Nonempty := nonempty_compl.mpr hne
    obtain ⟨z, hzcomp, Vz, hVz, hVzcomp⟩ :=
      scatteredSpace_iff_exists_isolated.mp ‹_› (closure ({x₀} : Set X))ᶜ hcomp_ne
    obtain ⟨Wz, hWzsub, hWzo, hzWz⟩ := mem_nhds_iff.mp hVz
    have hz_open : IsOpen ({z} : Set X) := by
      have heq : Wz ∩ (closure ({x₀} : Set X))ᶜ = {z} :=
        subset_antisymm (fun w ⟨hwW, hwC⟩ ↦ hVzcomp ⟨hWzsub hwW, hwC⟩)
          (singleton_subset_iff.mpr ⟨hzWz, hzcomp⟩)
      exact heq ▸ hWzo.inter isClosed_closure.isOpen_compl
    have hzx₀ : z = x₀ := hx₀_unique z hz_open
    rw [hzx₀] at hzcomp
    exact hzcomp (subset_closure (mem_singleton x₀))
  have huniv_fin : (univ : Set X).Finite := by
    rw [← hcl_univ]
    exact (({x₀, a₀, a₁} : Set X).toFinite).subset hcl_sub
  exact Set.finite_univ_iff.mp huniv_fin

/-- Every biconnected, scattered space without a dispersion point is locally connected (since it
is finite). -/
theorem locallyConnectedSpace_of_biconnectedSpace_of_not_hasDispersionPoint_of_scatteredSpace
    [BiconnectedSpace X] (hnd : ¬HasDispersionPoint X) [ScatteredSpace X] :
    LocallyConnectedSpace X := by
  have : Finite X :=
    finite_of_biconnectedSpace_of_not_hasDispersionPoint_of_scatteredSpace hnd
  refine ⟨fun x ↦ ⟨fun s ↦ ?_⟩⟩
  constructor
  · intro hs
    obtain ⟨W, hWs, hWo, hxW⟩ := mem_nhds_iff.mp hs
    let U : Set X := ⋂₀ {V : Set X | IsOpen V ∧ x ∈ V}
    have hUo : IsOpen U := (Set.toFinite _).isOpen_sInter fun _ hV ↦ hV.1
    have hxU : x ∈ U := mem_sInter.mpr fun _ hV ↦ hV.2
    have hUsub : U ⊆ W := sInter_subset_of_mem ⟨hWo, hxW⟩
    have hUc : IsPreconnected U := by
      intro A B hAo hBo hcov ⟨a, haU, haA⟩ ⟨b, hbU, hbB⟩
      rcases hcov hxU with hxA | hxB
      · have hUA : U ⊆ A := sInter_subset_of_mem ⟨hAo, hxA⟩
        exact ⟨b, hbU, hUA hbU, hbB⟩
      · have hUB : U ⊆ B := sInter_subset_of_mem ⟨hBo, hxB⟩
        exact ⟨a, haU, haA, hUB haU⟩
    exact ⟨U, ⟨hUo, hxU, ⟨x, hxU⟩, hUc⟩, hUsub.trans hWs⟩
  · rintro ⟨U, ⟨hUo, hxU, -⟩, hUs⟩
    exact mem_nhds_iff.mpr ⟨U, hUs, hUo, hxU⟩

end TopologyByExample
