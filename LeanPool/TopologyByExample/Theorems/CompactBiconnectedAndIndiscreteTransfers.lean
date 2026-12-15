/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Order.Zorn
public import Mathlib.Topology.InductiveDimension.Classes
public import LeanPool.TopologyByExample.Operators.ProductTransfers
public import LeanPool.TopologyByExample.Theorems.ArcIndiscreteProduct
public import LeanPool.TopologyByExample.Theorems.BiconnectedObstructions
public import LeanPool.TopologyByExample.Theorems.PointAttachment
public import LeanPool.TopologyByExample.Theorems.UltraconnectedMetacompact
import LeanPool.TopologyByExample.Theorems.HomeomorphInvariance

/-!
# Pure-ZFC theorems for Parcel 3A (compactness, paracompactness, indiscrete products)

This file establishes:

* `TopologyByExample.stronglyConnectedSpace_of_compactSpace_of_normalSpace_of_biconnectedSpace`:
  every compact normal biconnected space is strongly connected (no `T₀`/`T₁`/`T₂` needed).
* `TopologyByExample.countablyCompactSpace_of_ultraconnectedSpace_of_countablyMetacompactSpace`:
  every ultraconnected countably metacompact space is countably compact.
* `TopologyByExample.paracompactSpace_of_locallyConnectedSpace_of_zeroDimensionalSpace`:
  every locally connected zero-dimensional space is paracompact.
* Left-factor indiscrete product transfers for normality, complete normality, and perfect normality.
* Large indiscrete product transfers from local path connectedness to local arc connectedness.
* Countable metacompactness preservation for `PointAttachment`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function

namespace TopologyByExample

/-! ### Compact normal biconnected spaces are strongly connected -/

section CompactNormalBiconnected

variable {X : Type*} [TopologicalSpace X]

/-- In a compact normal space, if a closed subset `Y` admits no partition into disjoint closed
subsets separating `Y ∩ A` from `Y ∩ B` (where `A, B` are disjoint closed subsets of `X`), then
`Y` contains a preconnected closed subset meeting both `A` and `B`. -/
private theorem exists_preconnected_inter_both_of_no_closed_separation
    [CompactSpace X] [NormalSpace X] {Y A B : Set X}
    (hY : IsClosed Y) (hA : IsClosed A) (hB : IsClosed B)
    (hno : ∀ F₁ F₂ : Set X, IsClosed F₁ → IsClosed F₂ →
      Y ⊆ F₁ ∪ F₂ → Disjoint (Y ∩ F₁) (Y ∩ F₂) → Y ∩ A ⊆ F₁ → Y ∩ B ⊆ F₂ → False) :
    ∃ K : Set X, IsClosed K ∧ K ⊆ Y ∧ IsPreconnected K ∧
      (K ∩ A).Nonempty ∧ (K ∩ B).Nonempty := by
  classical
  let S : Set (Set X) :=
    { C | IsClosed C ∧ C ⊆ Y ∧
      ∀ F₁ F₂ : Set X, IsClosed F₁ → IsClosed F₂ →
        C ⊆ F₁ ∪ F₂ → Disjoint (C ∩ F₁) (C ∩ F₂) → C ∩ A ⊆ F₁ → C ∩ B ⊆ F₂ → False }
  have hYS : Y ∈ S := ⟨hY, Subset.rfl, hno⟩
  have hchain : ∀ c ⊆ S, IsChain (· ⊇ ·) c → c.Nonempty → ∃ lb ∈ S, ∀ a ∈ c, lb ⊆ a := by
    intro c hcS hc_chain hc_ne
    let K : Set X := ⋂₀ c
    have hKc : IsClosed K := isClosed_sInter fun C hC ↦ (hcS hC).1
    have hKY : K ⊆ Y := by
      obtain ⟨C₀, hC₀⟩ := hc_ne
      exact (sInter_subset_of_mem hC₀).trans (hcS hC₀).2.1
    refine ⟨K, ⟨hKc, hKY, fun F₁ F₂ hF₁ hF₂ hKsub hKdisj hKA hKB ↦ ?_⟩,
      fun C hC ↦ sInter_subset_of_mem hC⟩
    let K₁ : Set X := K ∩ F₁
    let K₂ : Set X := K ∩ F₂
    obtain ⟨U₁, U₂, hU₁, hU₂, hK₁U₁, hK₂U₂, hU₁₂⟩ :=
      normal_separation (hKc.inter hF₁) (hKc.inter hF₂) hKdisj
    have hKsubU : K ⊆ U₁ ∪ U₂ := fun x hxK ↦
      (hKsub hxK).elim (fun h1 ↦ Or.inl (hK₁U₁ ⟨hxK, h1⟩)) (fun h2 ↦ Or.inr (hK₂U₂ ⟨hxK, h2⟩))
    have hfin_cov : ∀ {U : Set X} {E : Set X}, IsOpen U → IsClosed E → K ∩ E ⊆ U →
        ∃ C ∈ c, C ∩ E ⊆ U := by
      intro U E hU hE hKEU
      by_contra hnone
      push Not at hnone
      have hne_inter : ∀ t : Finset c, (⋂ C ∈ t, ((C : Set X) ∩ E) \ U).Nonempty := by
        intro t
        rcases t.eq_empty_or_nonempty with rfl | htne
        · obtain ⟨C₀, hC₀⟩ := hc_ne
          obtain ⟨x, hx⟩ := Set.not_subset.1 (hnone C₀ hC₀)
          exact ⟨x, by simp⟩
        · have hmin : ∃ C₀ ∈ t, ∀ C ∈ t, (C₀ : Set X) ⊆ (C : Set X) := by
            induction htne using Finset.Nonempty.cons_induction with
            | singleton a => exact ⟨a, Finset.mem_singleton_self a, fun _ h ↦ by
                rw [Finset.mem_singleton.1 h]⟩
            | cons a s has hs ih =>
              obtain ⟨b, hbs, hble⟩ := ih
              rcases hc_chain.total a.property b.property with hba | hab
              · refine ⟨b, Finset.mem_cons_of_mem hbs, fun x hx ↦ ?_⟩
                rcases Finset.mem_cons.1 hx with rfl | hxs
                · exact hba
                · exact hble x hxs
              · refine ⟨a, Finset.mem_cons_self a s, fun x hx ↦ ?_⟩
                rcases Finset.mem_cons.1 hx with rfl | hxs
                · exact Subset.rfl
                · exact hab.trans (hble x hxs)
          obtain ⟨C₀, hC₀t, hC₀min⟩ := hmin
          obtain ⟨x, hxCE, hxU⟩ := Set.not_subset.1 (hnone C₀.val C₀.property)
          exact ⟨x, mem_iInter₂.2 fun C hCt ↦ ⟨⟨hC₀min C hCt hxCE.1, hxCE.2⟩, hxU⟩⟩
      have hcompact := isCompact_univ.elim_finite_subfamily_closed
        (fun C : c ↦ ((C : Set X) ∩ E) \ U)
        (fun C ↦ ((hcS C.property).1.inter hE).sdiff hU)
      have hEmpty : Disjoint (univ : Set X) (⋂ C : c, ((C : Set X) ∩ E) \ U) := by
        rw [disjoint_left]
        intro x _ hx
        rw [mem_iInter] at hx
        obtain ⟨C₀, hC₀⟩ := hc_ne
        have hxK : x ∈ K := mem_sInter.2 fun C hC ↦ (hx ⟨C, hC⟩).1.1
        have hxE : x ∈ E := (hx ⟨C₀, hC₀⟩).1.2
        exact (hx ⟨C₀, hC₀⟩).2 (hKEU ⟨hxK, hxE⟩)
      obtain ⟨t, ht⟩ := hcompact hEmpty
      obtain ⟨x, hx⟩ := hne_inter t
      exact disjoint_left.1 ht trivial hx
    obtain ⟨C₁, hC₁c, hC₁sub⟩ := hfin_cov (hU₁.union hU₂) isClosed_univ
      (by simpa [inter_univ] using hKsubU)
    obtain ⟨C₂, hC₂c, hC₂sub⟩ := hfin_cov hU₁ hA
      (fun x hx ↦ hK₁U₁ ⟨hx.1, hKA hx⟩)
    obtain ⟨C₃, hC₃c, hC₃sub⟩ := hfin_cov hU₂ hB
      (fun x hx ↦ hK₂U₂ ⟨hx.1, hKB hx⟩)
    have hmin3 : ∃ C ∈ c, C ⊆ C₁ ∧ C ⊆ C₂ ∧ C ⊆ C₃ := by
      rcases hc_chain.total hC₁c hC₂c with h21 | h12
      · rcases hc_chain.total hC₂c hC₃c with h32 | h23
        · exact ⟨C₃, hC₃c, h32.trans h21, h32, Subset.rfl⟩
        · exact ⟨C₂, hC₂c, h21, Subset.rfl, h23⟩
      · rcases hc_chain.total hC₁c hC₃c with h31 | h13
        · exact ⟨C₃, hC₃c, h31, h31.trans h12, Subset.rfl⟩
        · exact ⟨C₁, hC₁c, Subset.rfl, h12, h13⟩
    obtain ⟨C, hCc, hCC₁, hCC₂, hCC₃⟩ := hmin3
    have hCsubU : C ⊆ U₁ ∪ U₂ := fun x hxC ↦ hC₁sub ⟨hCC₁ hxC, trivial⟩
    have hCAsub : C ∩ A ⊆ U₁ := fun x hx ↦ hC₂sub ⟨hCC₂ hx.1, hx.2⟩
    have hCBsub : C ∩ B ⊆ U₂ := fun x hx ↦ hC₃sub ⟨hCC₃ hx.1, hx.2⟩
    refine (hcS hCc).2.2 (C \ U₂) (C \ U₁)
      ((hcS hCc).1.sdiff hU₂) ((hcS hCc).1.sdiff hU₁) ?_ ?_ ?_ ?_
    · intro x hxC
      rcases hCsubU hxC with h1 | h2
      · exact Or.inl ⟨hxC, fun h2 ↦ disjoint_left.1 hU₁₂ h1 h2⟩
      · exact Or.inr ⟨hxC, fun h1 ↦ disjoint_left.1 hU₁₂ h1 h2⟩
    · refine disjoint_left.2 fun x hx1 hx2 ↦ ?_
      rcases hCsubU hx1.1 with h1 | h2
      · exact hx2.2.2 h1
      · exact hx1.2.2 h2
    · intro x hx
      have h1 : x ∈ U₁ := hCAsub hx
      exact ⟨hx.1, fun h2 ↦ disjoint_left.1 hU₁₂ h1 h2⟩
    · intro x hx
      have h2 : x ∈ U₂ := hCBsub hx
      exact ⟨hx.1, fun h1 ↦ disjoint_left.1 hU₁₂ h1 h2⟩
  obtain ⟨K, -, hKS, hKmin⟩ := zorn_superset_nonempty S (fun c hcS hc_chain hc_ne ↦
    hchain c hcS hc_chain.symm hc_ne) Y hYS
  have hKA_ne : (K ∩ A).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    exact hKS.2.2 ∅ univ isClosed_empty isClosed_univ (fun _ _ ↦ Or.inr trivial)
      (by simp) (by simp [hemp]) (subset_univ _)
  have hKB_ne : (K ∩ B).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    exact hKS.2.2 univ ∅ isClosed_univ isClosed_empty (fun _ _ ↦ Or.inl trivial)
      (by simp) (subset_univ _) (by simp [hemp])
  have hKconn : IsPreconnected K := by
    rw [isPreconnected_iff_subset_of_disjoint_closed]
    intro E₁ E₂ hE₁ hE₂ hKE hdisj
    by_contra hnot
    push Not at hnot
    obtain ⟨h1, h2⟩ := hnot
    let K₁ : Set X := K ∩ E₁
    let K₂ : Set X := K ∩ E₂
    have hK₁_sub : K₁ ⊆ K := inter_subset_left
    have hK₂_sub : K₂ ⊆ K := inter_subset_left
    have hK₁_ne : K₁ ≠ K := fun heq ↦ h1 fun x hxK ↦ (heq.symm ▸ hxK).2
    have hK₂_ne : K₂ ≠ K := fun heq ↦ h2 fun x hxK ↦ (heq.symm ▸ hxK).2
    have hK₁_notS : K₁ ∉ S := fun hmem ↦ hK₁_ne (hK₁_sub.antisymm (hKmin hmem hK₁_sub))
    have hK₂_notS : K₂ ∉ S := fun hmem ↦ hK₂_ne (hK₂_sub.antisymm (hKmin hmem hK₂_sub))
    have hK₁_sep : ∃ F₁ F₂ : Set X, IsClosed F₁ ∧ IsClosed F₂ ∧
        K₁ ⊆ F₁ ∪ F₂ ∧ Disjoint (K₁ ∩ F₁) (K₁ ∩ F₂) ∧ K₁ ∩ A ⊆ F₁ ∧ K₁ ∩ B ⊆ F₂ := by
      by_contra h
      push Not at h
      exact hK₁_notS ⟨hKS.1.inter hE₁, hK₁_sub.trans hKS.2.1, h⟩
    have hK₂_sep : ∃ G₁ G₂ : Set X, IsClosed G₁ ∧ IsClosed G₂ ∧
        K₂ ⊆ G₁ ∪ G₂ ∧ Disjoint (K₂ ∩ G₁) (K₂ ∩ G₂) ∧ K₂ ∩ A ⊆ G₁ ∧ K₂ ∩ B ⊆ G₂ := by
      by_contra h
      push Not at h
      exact hK₂_notS ⟨hKS.1.inter hE₂, hK₂_sub.trans hKS.2.1, h⟩
    obtain ⟨F₁, F₂, hF₁, hF₂, hK₁F, hK₁disj, hK₁A, hK₁B⟩ := hK₁_sep
    obtain ⟨G₁, G₂, hG₁, hG₂, hK₂G, hK₂disj, hK₂A, hK₂B⟩ := hK₂_sep
    have hK₁₂disj : Disjoint K₁ K₂ := disjoint_left.2 fun x hx1 hx2 ↦ by
      have : x ∈ K ∩ (E₁ ∩ E₂) := ⟨hx1.1, hx1.2, hx2.2⟩
      rw [hdisj] at this
      exact this
    let H₁ : Set X := (K₁ ∩ F₁) ∪ (K₂ ∩ G₁)
    let H₂ : Set X := (K₁ ∩ F₂) ∪ (K₂ ∩ G₂)
    refine hKS.2.2 H₁ H₂
      (((hKS.1.inter hE₁).inter hF₁).union ((hKS.1.inter hE₂).inter hG₁))
      (((hKS.1.inter hE₁).inter hF₂).union ((hKS.1.inter hE₂).inter hG₂)) ?_ ?_ ?_ ?_
    · intro x hxK
      rcases hKE hxK with hE1 | hE2
      · rcases hK₁F ⟨hxK, hE1⟩ with hf1 | hf2
        · exact Or.inl (Or.inl ⟨⟨hxK, hE1⟩, hf1⟩)
        · exact Or.inr (Or.inl ⟨⟨hxK, hE1⟩, hf2⟩)
      · rcases hK₂G ⟨hxK, hE2⟩ with hg1 | hg2
        · exact Or.inl (Or.inr ⟨⟨hxK, hE2⟩, hg1⟩)
        · exact Or.inr (Or.inr ⟨⟨hxK, hE2⟩, hg2⟩)
    · refine disjoint_left.2 fun x ⟨_, hxH₁⟩ ⟨_, hxH₂⟩ ↦ ?_
      rcases hxH₁ with h1 | h2 <;> rcases hxH₂ with h3 | h4
      · exact disjoint_left.1 hK₁disj h1 h3
      · exact disjoint_left.1 hK₁₂disj h1.1 h4.1
      · exact disjoint_left.1 hK₁₂disj h3.1 h2.1
      · exact disjoint_left.1 hK₂disj h2 h4
    · intro x ⟨hxK, hxA⟩
      rcases hKE hxK with hE1 | hE2
      · exact Or.inl ⟨⟨hxK, hE1⟩, hK₁A ⟨⟨hxK, hE1⟩, hxA⟩⟩
      · exact Or.inr ⟨⟨hxK, hE2⟩, hK₂A ⟨⟨hxK, hE2⟩, hxA⟩⟩
    · intro x ⟨hxK, hxB⟩
      rcases hKE hxK with hE1 | hE2
      · exact Or.inl ⟨⟨hxK, hE1⟩, hK₁B ⟨⟨hxK, hE1⟩, hxB⟩⟩
      · exact Or.inr ⟨⟨hxK, hE2⟩, hK₂B ⟨⟨hxK, hE2⟩, hxB⟩⟩
  exact ⟨K, hKS.1, hKS.2.1, hKconn, hKA_ne, hKB_ne⟩

/-- In a compact normal preconnected space, for any continuous `g : X → ℝ` with `g x₀ = 0` and
`g x₁ = 1` and any `0 < c < 1`, the closed sublevel set `g ⁻¹' Iic c` contains a nondegenerate
preconnected subset. -/
private theorem exists_nontrivial_preconnected_sublevel
    [CompactSpace X] [NormalSpace X] [PreconnectedSpace X]
    {g : X → ℝ} (hg : Continuous g) {x₀ x₁ : X} (hx₀ : g x₀ = 0) (hx₁ : g x₁ = 1)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ K : Set X, K ⊆ g ⁻¹' Iic c ∧ IsPreconnected K ∧ ¬K.Subsingleton := by
  let Y : Set X := g ⁻¹' Iic c
  let A : Set X := g ⁻¹' Iic 0
  let B : Set X := g ⁻¹' {c}
  have hY : IsClosed Y := isClosed_Iic.preimage hg
  have hA : IsClosed A := isClosed_Iic.preimage hg
  have hB : IsClosed B := isClosed_singleton.preimage hg
  have hno : ∀ F₁ F₂ : Set X, IsClosed F₁ → IsClosed F₂ →
      Y ⊆ F₁ ∪ F₂ → Disjoint (Y ∩ F₁) (Y ∩ F₂) → Y ∩ A ⊆ F₁ → Y ∩ B ⊆ F₂ → False := by
    intro F₁ F₂ hF₁ hF₂ hYsub hYdisj hYA hYB
    let U : Set X := Y ∩ F₁
    have hUc : IsClosed U := hY.inter hF₁
    have hUo : IsOpen U := by
      have heq : U = (Y ∩ F₂)ᶜ ∩ g ⁻¹' Iio c := by
        ext x
        constructor
        · rintro ⟨hxY, hxF₁⟩
          refine ⟨fun hx2 ↦ disjoint_left.1 hYdisj ⟨hxY, hxF₁⟩ hx2, ?_⟩
          refine lt_of_le_of_ne hxY fun hgc ↦ ?_
          have hxB : x ∈ Y ∩ B := ⟨hxY, hgc⟩
          exact disjoint_left.1 hYdisj ⟨hxY, hxF₁⟩ ⟨hxY, hYB hxB⟩
        · rintro ⟨hxnot2, hlt⟩
          have hxY : x ∈ Y := le_of_lt hlt
          exact ⟨hxY, (hYsub hxY).resolve_right fun hxF₂ ↦ hxnot2 ⟨hxY, hxF₂⟩⟩
      rw [heq]
      exact (hY.inter hF₂).isOpen_compl.inter (isOpen_Iio.preimage hg)
    have hx₀U : x₀ ∈ U := by
      have hx₀Y : x₀ ∈ Y := by change g x₀ ≤ c; linarith
      have hx₀A : x₀ ∈ A := by change g x₀ ≤ 0; linarith
      exact ⟨hx₀Y, hYA ⟨hx₀Y, hx₀A⟩⟩
    have hUuniv : U = univ := IsClopen.eq_univ ⟨hUc, hUo⟩ ⟨x₀, hx₀U⟩
    have hx₁U : x₁ ∈ U := hUuniv ▸ mem_univ x₁
    have hx₁Y : g x₁ ≤ c := hx₁U.1
    linarith
  obtain ⟨K, -, hKY, hKconn, ⟨a, haK, haA⟩, ⟨b, hbK, hbB⟩⟩ :=
    exists_preconnected_inter_both_of_no_closed_separation hY hA hB hno
  refine ⟨K, hKY, hKconn, fun hsub ↦ ?_⟩
  have hab : a = b := hsub haK hbK
  have hga : g a ≤ 0 := haA
  have hgb : g b = c := hbB
  rw [hab] at hga
  linarith

/-- Every compact normal biconnected space is strongly connected. -/
theorem stronglyConnectedSpace_of_compactSpace_of_normalSpace_of_biconnectedSpace
    [CompactSpace X] [NormalSpace X] [BiconnectedSpace X] : StronglyConnectedSpace X := by
  have : PreconnectedSpace X := BiconnectedSpace.toPreconnectedSpace
  refine ⟨fun f x y ↦ ?_⟩
  by_contra hxy
  wlog hlt : f x < f y generalizing x y
  · exact this y x (Ne.symm hxy) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hxy))
  have hpos : 0 < f y - f x := sub_pos.2 hlt
  let g : X → ℝ := fun z ↦ (f z - f x) / (f y - f x)
  have hg : Continuous g := (f.continuous.sub continuous_const).div_const _
  have hgx : g x = 0 := by simp [g]
  have hgy : g y = 1 := by simp [g, div_self hpos.ne']
  obtain ⟨K₁, hK₁sub, hK₁conn, hK₁nt⟩ :=
    exists_nontrivial_preconnected_sublevel hg hgx hgy (c := 1 / 3) (by norm_num) (by norm_num)
  let g' : X → ℝ := fun z ↦ 1 - g z
  have hg' : Continuous g' := continuous_const.sub hg
  have hg'y : g' y = 0 := by simp [g', hgy]
  have hg'x : g' x = 1 := by simp [g', hgx]
  obtain ⟨K₂, hK₂sub, hK₂conn, hK₂nt⟩ :=
    exists_nontrivial_preconnected_sublevel hg' hg'y hg'x (c := 1 / 3) (by norm_num) (by norm_num)
  have hdisj : Disjoint K₁ K₂ := disjoint_left.2 fun z hz1 hz2 ↦ by
    have h1 : g z ≤ 1 / 3 := hK₁sub hz1
    have h2 : 1 - g z ≤ 1 / 3 := hK₂sub hz2
    linarith
  exact (BiconnectedSpace.subsingleton_or_subsingleton hK₁conn hK₂conn hdisj).elim hK₁nt hK₂nt

end CompactNormalBiconnected

/-! ### Ultraconnected countably metacompact spaces are countably compact -/

section UltraconnectedCountablyMetacompact

variable {X : Type*} [TopologicalSpace X]

/-- In a nonempty ultraconnected countably metacompact space, every countable open cover contains
the whole space. -/
theorem exists_eq_univ_of_countable_cover_of_ultraconnectedSpace_of_countablyMetacompactSpace
    [UltraconnectedSpace X] [CountablyMetacompactSpace X] [Nonempty X]
    {U : Set (Set X)} (hUc : U.Countable) (hUo : ∀ u ∈ U, IsOpen u) (hU : ⋃₀ U = univ) :
    univ ∈ U := by
  classical
  by_contra huniv
  obtain ⟨V, hVo, hVcov, hVf, hVU⟩ :=
    CountablyMetacompactSpace.pointFinite_refinement U hUc hUo hU
  obtain ⟨F, hFc, hFV, hFcov⟩ := exists_closed_shrinking_of_pointFinite
    (fun v : V ↦ (v : Set X)) (fun v ↦ hVo v v.property) (by rwa [← sUnion_eq_iUnion]) hVf
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨v, hx₀v⟩ := mem_iUnion.mp (hFcov.symm ▸ mem_univ x₀ : x₀ ∈ ⋃ v : V, F v)
  have hvne : (v : Set X) ≠ univ := by
    obtain ⟨u, huU, hvu⟩ := hVU v v.property
    intro hveq
    exact huniv (eq_univ_of_subset hvu hveq ▸ huU)
  obtain ⟨y, hyv⟩ : ∃ y, y ∉ (v : Set X) := by
    by_contra! hall
    exact hvne (eq_univ_of_forall hall)
  obtain ⟨z, hzx₀, hzy⟩ := UltraconnectedSpace.closure_inter_closure_nonempty x₀ y
  have hzF : z ∈ F v := closure_minimal (singleton_subset_iff.mpr hx₀v) (hFc v) hzx₀
  have hzv : z ∉ (v : Set X) :=
    closure_minimal (singleton_subset_iff.mpr hyv) (hVo v v.property).isClosed_compl hzy
  exact hzv (hFV v hzF)

/-- Every ultraconnected countably metacompact space is countably compact. -/
theorem countablyCompactSpace_of_ultraconnectedSpace_of_countablyMetacompactSpace
    [UltraconnectedSpace X] [CountablyMetacompactSpace X] : CountablyCompactSpace X := by
  rcases isEmpty_or_nonempty X with _ | _
  · infer_instance
  · refine ⟨isCountablyCompact_iff_countable_open_cover'.2 fun U hUo hU ↦ ?_⟩
    have huniv : univ ∈ range U :=
      exists_eq_univ_of_countable_cover_of_ultraconnectedSpace_of_countablyMetacompactSpace
        (countable_range U) (forall_mem_range.2 hUo)
        (by rw [sUnion_range]; exact eq_univ_of_forall fun x ↦ hU (mem_univ x))
    obtain ⟨n, hn⟩ := huniv
    exact ⟨{n}, Set.finite_singleton n, fun x _ ↦
      mem_iUnion₂.2 ⟨n, mem_singleton n, hn.symm ▸ mem_univ x⟩⟩

end UltraconnectedCountablyMetacompact

/-! ### Locally connected zero-dimensional spaces are paracompact -/

section LocallyConnectedZeroDimensional

variable {X : Type*} [TopologicalSpace X]

/-- Every locally connected zero-dimensional space is paracompact: its connected components form
a partition into pairwise disjoint open sets that refines every open cover. -/
theorem paracompactSpace_of_locallyConnectedSpace_of_zeroDimensionalSpace
    [LocallyConnectedSpace X] [ZeroDimensionalSpace X] : ParacompactSpace X := by
  refine paracompactSpace_iff_sets.2 fun U hUo hU ↦ ?_
  let V : Set (Set X) := range (connectedComponent : X → Set X)
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact isOpen_connectedComponent
  · refine eq_univ_of_forall fun x ↦ mem_sUnion.2 ⟨connectedComponent x, ⟨x, rfl⟩,
      mem_connectedComponent⟩
  · refine locallyFinite_subtype_iff.2 fun x ↦ ?_
    refine ⟨connectedComponent x, isOpen_connectedComponent.mem_nhds mem_connectedComponent,
      (finite_singleton (connectedComponent x)).subset ?_⟩
    rintro _ ⟨⟨y, rfl⟩, z, hzy, hzx⟩
    have h1 : connectedComponent y = connectedComponent z := connectedComponent_eq hzy
    have h2 : connectedComponent x = connectedComponent z := connectedComponent_eq hzx
    exact mem_singleton_iff.2 (h1.trans h2.symm)
  · rintro _ ⟨x, rfl⟩
    obtain ⟨u, huU, hxu⟩ := mem_sUnion.1 (hU.symm ▸ mem_univ x : x ∈ ⋃₀ U)
    obtain ⟨W, ⟨hWclopen, hxW⟩, hWu⟩ :=
      (zeroDimensionalSpace_iff_nhds_hasBasis_isClopen.1 ‹_› x).mem_iff.1 ((hUo u huU).mem_nhds hxu)
    refine ⟨u, huU, Subset.trans ?_ hWu⟩
    intro y hy
    have hconn : IsPreconnected (connectedComponent x) := isPreconnected_connectedComponent
    have hsub : connectedComponent x ⊆ W ∪ Wᶜ := fun _ _ ↦ em _
    exact hconn.subset_left_of_subset_union hWclopen.isOpen hWclopen.isClosed.isOpen_compl
      disjoint_compl_right hsub ⟨x, mem_connectedComponent, hxW⟩ hy

end LocallyConnectedZeroDimensional

/-! ### Left-factor indiscrete product transfers -/

section ProductIndiscreteLeft

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If `X` is indiscrete and nonempty, `X × Y` is normal if and only if `Y` is. -/
theorem normalSpace_prod_iff_of_indiscreteTopology_left [IndiscreteTopology X] [Nonempty X] :
    NormalSpace (X × Y) ↔ NormalSpace Y :=
  (Homeomorph.normalSpace_iff (Homeomorph.prodComm X Y)).trans
    normalSpace_prod_iff_of_indiscreteTopology

/-- If `X` is indiscrete and nonempty, `X × Y` is completely normal if and only if `Y` is. -/
theorem completelyNormalSpace_prod_iff_of_indiscreteTopology_left
    [IndiscreteTopology X] [Nonempty X] :
    CompletelyNormalSpace (X × Y) ↔ CompletelyNormalSpace Y :=
  (Homeomorph.completelyNormalSpace_iff (Homeomorph.prodComm X Y)).trans
    completelyNormalSpace_prod_iff_of_indiscreteTopology

/-- If `X` is indiscrete and nonempty, `X × Y` is perfectly normal if and only if `Y` is. -/
theorem perfectlyNormalSpace_prod_iff_of_indiscreteTopology_left
    [IndiscreteTopology X] [Nonempty X] :
    PerfectlyNormalSpace (X × Y) ↔ PerfectlyNormalSpace Y :=
  (Homeomorph.perfectlyNormalSpace_iff (Homeomorph.prodComm X Y)).trans
    perfectlyNormalSpace_prod_iff_of_indiscreteTopology

/-- If `X` is locally path connected and `Y` is indiscrete of cardinality at least continuum, then
`X × Y` is locally arc connected. -/
theorem locallyArcConnectedSpace_prod_indiscrete_of_not_small
    [LocallyPathConnectedSpace X] [IndiscreteTopology Y]
    (hY : ¬CardinalityLessThanContinuum Y) :
    LocallyArcConnectedSpace (X × Y) := by
  refine ⟨fun ⟨x, y⟩ W hWo hxyW ↦ ?_⟩
  obtain ⟨U, hUo, rfl⟩ := isOpen_prod_iff_of_indiscreteTopology.1 hWo
  let C : Set X := pathComponentIn U x
  have hCo : IsOpen C := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hzU : z ∈ U := pathComponentIn_subset hz
    obtain ⟨V, hVnhds, hVpc, hVU⟩ :=
      (hasBasis_self.1 (LocallyPathConnectedSpace.path_connected_basis z)) U (hUo.mem_nhds hzU)
    refine Filter.mem_of_superset hVnhds fun w hw ↦ ?_
    exact hz.trans ((hVpc.joinedIn z (mem_of_mem_nhds hVnhds) w hw).mono hVU)
  have hxC : x ∈ C := mem_pathComponentIn_self hxyW.1
  have hCU : C ⊆ U := pathComponentIn_subset
  have hPCsub : PathPreconnectedSpace C := by
    refine ⟨fun a b ↦ ?_⟩
    have hab : JoinedIn U a.val b.val := a.property.symm.trans b.property
    obtain ⟨γ, hγU⟩ := hab
    have hγC : ∀ t, γ t ∈ C := fun t ↦ by
      have hja : JoinedIn U a.val (γ t) := by
        refine ⟨{ toFun := fun s ↦ γ ⟨s.val * t.val,
                    mul_nonneg s.property.1 t.property.1,
                    (mul_le_mul_of_nonneg_right s.property.2 t.property.1).trans
                      (by simpa using t.property.2)⟩
                  continuous_toFun := γ.continuous.comp
                    ((continuous_subtype_val.mul continuous_const).subtype_mk _)
                  source' := by
                    convert γ.source using 2
                    apply Subtype.ext
                    simp
                  target' := by
                    congr 1
                    apply Subtype.ext
                    simp }, fun s ↦ hγU _⟩
      exact a.property.trans hja
    exact ⟨{ toFun := fun t ↦ ⟨γ t, hγC t⟩
             continuous_toFun := γ.continuous.subtype_mk _
             source' := Subtype.ext γ.source
             target' := Subtype.ext γ.target }⟩
  refine ⟨C ×ˢ univ, hCo.prod isOpen_univ, ⟨hxC, trivial⟩, prod_mono hCU Subset.rfl, ?_⟩
  have hAC : ArcConnectedSpace (C × Y) := arcConnectedSpace_prod_indiscrete_of_not_small hY
  let e : C × Y ≃ₜ (C ×ˢ (univ : Set Y)) :=
    { toFun := fun p ↦ ⟨(p.1.val, p.2), p.1.property, trivial⟩
      invFun := fun q ↦ (⟨q.val.1, q.property.1⟩, q.val.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact (Homeomorph.arcConnectedSpace_iff e).1 hAC

/-- If `X` is indiscrete of cardinality at least continuum and `Y` is locally path connected, then
`X × Y` is locally arc connected. -/
theorem locallyArcConnectedSpace_indiscrete_prod_of_not_small
    [IndiscreteTopology X] (hX : ¬CardinalityLessThanContinuum X)
    [LocallyPathConnectedSpace Y] :
    LocallyArcConnectedSpace (X × Y) :=
  (Homeomorph.locallyArcConnectedSpace_iff (Homeomorph.prodComm X Y)).2
    (locallyArcConnectedSpace_prod_indiscrete_of_not_small hX)

end ProductIndiscreteLeft

/-! ### Countable metacompactness of `PointAttachment` -/

namespace PointAttachment

variable {X : Type*} [TopologicalSpace X]

/-- Countable metacompactness lifts through the retraction of a `PointAttachment`. -/
instance countablyMetacompactSpace [CountablyMetacompactSpace X] {p : X} :
    CountablyMetacompactSpace (PointAttachment p) where
  pointFinite_refinement U hUc hUo hUcov := by
    have hbc : ⋃₀ (preimage (base p) '' U) = univ := by
      rw [sUnion_image, ← preimage_iUnion₂, ← sUnion_eq_biUnion, hUcov, preimage_univ]
    obtain ⟨V, hVo, hVcov, hVf, hVU⟩ := CountablyMetacompactSpace.pointFinite_refinement
      (preimage (base p) '' U) (hUc.image _)
      (forall_mem_image.2 fun u hu ↦ (hUo u hu).preimage (continuous_base p)) hbc
    refine ⟨preimage (retract p) '' V,
      forall_mem_image.2 fun v hv ↦ (hVo v hv).preimage (continuous_retract p), ?_, ?_, ?_⟩
    · rw [sUnion_image, ← preimage_iUnion₂, ← sUnion_eq_biUnion, hVcov, preimage_univ]
    · intro z
      have hfin : {v : V | retract p z ∈ (v : Set X)}.Finite := hVf (retract p z)
      refine (hfin.image fun v : V ↦ (⟨retract p ⁻¹' (v : Set X),
        mem_image_of_mem _ v.property⟩ : (preimage (retract p) '' V))).subset ?_
      rintro ⟨w, hw⟩ hzw
      obtain ⟨v, hv, rfl⟩ := hw
      exact ⟨⟨v, hv⟩, hzw, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨_, ⟨u, hu, rfl⟩, hvu⟩ := hVU v hv
      refine ⟨u, hu, fun z hz ↦ ?_⟩
      exact (specializes_base_retract p z).mem_open (hUo u hu) (hvu hz)

end PointAttachment

end TopologyByExample
