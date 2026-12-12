/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.UnitInterval
public import LeanPool.TopologyByExample.Spaces.ScatteredOmegaOneInterval
public import LeanPool.TopologyByExample.Theorems.BiconnectedObstructions
public import LeanPool.TopologyByExample.Theorems.GridProperties
public import LeanPool.TopologyByExample.Theorems.Metacompactness

/-!
# Scattered product of `[0, 1]` and `ω₁` with a left-order natural tail

This file constructs a ZFC normal, connected, scattered space that is neither completely normal,
nor strongly connected, nor biconnected, nor countably metacompact:

* `TopologyByExample.ScatteredOmegaOneNatTail`: the disjoint union
  `ScatteredOmegaOneInterval ⊔ ℕ` where a set `U` is open iff its trace on
  `ScatteredOmegaOneInterval` is open, its trace on `ℕ` is downward closed, and whenever `U` meets
  `ℕ`, there is a Euclidean open neighbourhood `V ⊆ [0, 1]` of `0` with `V × ω₁ ⊆ U`.

## Main statements

* `TopologyByExample.ScatteredOmegaOneNatTail.scatteredSpace`
* `TopologyByExample.ScatteredOmegaOneNatTail.preconnectedSpace`
* `TopologyByExample.ScatteredOmegaOneNatTail.normalSpace`
* `TopologyByExample.ScatteredOmegaOneNatTail.not_completelyNormalSpace`
* `TopologyByExample.ScatteredOmegaOneNatTail.not_stronglyConnectedSpace`
* `TopologyByExample.ScatteredOmegaOneNatTail.not_biconnectedSpace`
* `TopologyByExample.ScatteredOmegaOneNatTail.not_countablyMetacompactSpace`

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Order unitInterval

namespace TopologyByExample

/-- `ScatteredOmegaOneInterval` extended by a left-order tail `ℕ` attached over `0 ∈ [0, 1]`. -/
inductive ScatteredOmegaOneNatTail : Type
  /-- A point of the scattered product `[0, 1] × ω₁`. -/
  | base (p : ScatteredOmegaOneInterval)
  /-- A point of the adjoined left-order natural tail `ℕ`. -/
  | tail (n : ℕ)

namespace ScatteredOmegaOneNatTail

/-- Open sets in `ScatteredOmegaOneNatTail`: their trace on `ScatteredOmegaOneInterval` is open,
their trace on `ℕ` is downward closed, and any open set meeting `ℕ` contains `V × ω₁` for some
Euclidean open neighbourhood `V ⊆ [0, 1]` of `0`. -/
instance instTopologicalSpace : TopologicalSpace ScatteredOmegaOneNatTail where
  IsOpen U :=
    IsOpen (base ⁻¹' U) ∧
    (∀ m n : ℕ, m ≤ n → tail n ∈ U → tail m ∈ U) ∧
    (∀ n : ℕ, tail n ∈ U →
      ∃ V : Set unitInterval, IsOpen V ∧ (0 : unitInterval) ∈ V ∧
        ∀ t ∈ V, ∀ α : OmegaOne, base ⟨t, α⟩ ∈ U)
  isOpen_univ :=
    ⟨isOpen_univ, fun _ _ _ _ ↦ mem_univ _,
     fun _ _ ↦ ⟨univ, isOpen_univ, mem_univ _, fun _ _ _ ↦ mem_univ _⟩⟩
  isOpen_inter U₁ U₂ h₁ h₂ :=
    ⟨h₁.1.inter h₂.1,
     fun m n hmn hn ↦ ⟨h₁.2.1 m n hmn hn.1, h₂.2.1 m n hmn hn.2⟩,
     fun n hn ↦ by
       obtain ⟨V₁, hV₁, h0₁, hsub₁⟩ := h₁.2.2 n hn.1
       obtain ⟨V₂, hV₂, h0₂, hsub₂⟩ := h₂.2.2 n hn.2
       exact ⟨V₁ ∩ V₂, hV₁.inter hV₂, ⟨h0₁, h0₂⟩,
         fun t ht α ↦ ⟨hsub₁ t ht.1 α, hsub₂ t ht.2 α⟩⟩⟩
  isOpen_sUnion S hS :=
    ⟨by
        rw [preimage_sUnion]
        exact isOpen_biUnion fun U hU ↦ (hS U hU).1,
     fun m n hmn ⟨U, hUS, hnU⟩ ↦ ⟨U, hUS, (hS U hUS).2.1 m n hmn hnU⟩,
     fun n ⟨U, hUS, hnU⟩ ↦ by
       obtain ⟨V, hV, h0V, hsub⟩ := (hS U hUS).2.2 n hnU
       exact ⟨V, hV, h0V, fun t ht α ↦ ⟨U, hUS, hsub t ht α⟩⟩⟩

theorem isOpen_iff {U : Set ScatteredOmegaOneNatTail} :
    IsOpen U ↔
      IsOpen (base ⁻¹' U) ∧
      (∀ m n : ℕ, m ≤ n → tail n ∈ U → tail m ∈ U) ∧
      (∀ n : ℕ, tail n ∈ U →
        ∃ V : Set unitInterval, IsOpen V ∧ (0 : unitInterval) ∈ V ∧
          ∀ t ∈ V, ∀ α : OmegaOne, base ⟨t, α⟩ ∈ U) :=
  Iff.rfl

instance instNonempty : Nonempty ScatteredOmegaOneNatTail := ⟨tail 0⟩

instance instNontrivial : Nontrivial ScatteredOmegaOneNatTail :=
  ⟨⟨tail 0, base ⟨1, ⊥⟩, fun h ↦ by cases h⟩⟩

theorem base_injective : Function.Injective base := fun _ _ h ↦ by cases h; rfl

theorem tail_injective : Function.Injective tail := fun _ _ h ↦ by cases h; rfl

theorem continuous_base : Continuous base :=
  continuous_def.mpr fun _ hU ↦ hU.1

/-- `base` is an open embedding of `ScatteredOmegaOneInterval` into `ScatteredOmegaOneNatTail`. -/
theorem isOpenEmbedding_base : IsOpenEmbedding base := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_base base_injective ?_
  intro U hU
  refine ⟨?_, (fun _ _ _ ⟨_, _, h⟩ ↦ by cases h), (fun _ ⟨_, _, h⟩ ↦ by cases h)⟩
  rwa [preimage_image_eq U base_injective]

/-- Projection onto `[0, 1]`, collapsing the natural tail to `0`. -/
def proj : ScatteredOmegaOneNatTail → unitInterval
  | base p => p.coord
  | tail _ => 0

theorem continuous_proj : Continuous proj := by
  rw [continuous_def]
  intro W hW
  refine ⟨ScatteredOmegaOneInterval.continuous_coord.isOpen_preimage W hW,
    fun _ _ _ hn ↦ hn, fun _ hn ↦ ?_⟩
  exact ⟨W, hW, hn, fun t ht α ↦ ht⟩

/-- Initial segment `range base ∪ {tail k | k ≤ n}` is open in `ScatteredOmegaOneNatTail`. -/
theorem isOpen_base_union_tail_le (n : ℕ) :
    IsOpen (range base ∪ {x | ∃ k ≤ n, x = tail k}) := by
  refine ⟨?_, fun m k hmk hk ↦ ?_, fun _ _ ↦
    ⟨univ, isOpen_univ, mem_univ _, fun t _ α ↦ Or.inl ⟨⟨t, α⟩, rfl⟩⟩⟩
  · have hpre : base ⁻¹' (range base ∪ {x | ∃ k ≤ n, x = tail k}) = univ :=
      eq_univ_of_forall fun p ↦ Or.inl ⟨p, rfl⟩
    rw [hpre]
    exact isOpen_univ
  · rcases hk with ⟨_, h⟩ | ⟨j, hjn, hkj⟩
    · cases h
    · have hjeq : k = j := tail_injective hkj
      exact Or.inr ⟨m, hmk.trans (hjeq ▸ hjn), rfl⟩

/-- `ScatteredOmegaOneNatTail` is scattered: a nonempty subset meeting the open base inherits an
isolated point from `ScatteredOmegaOneInterval`, while a subset of the tail has a least natural
element, which is isolated in it. -/
theorem scatteredSpace : ScatteredSpace ScatteredOmegaOneNatTail := by
  classical
  rw [scatteredSpace_iff_exists_isolated]
  intro S hS
  by_cases hbase : (base ⁻¹' S).Nonempty
  · obtain ⟨p, hpS, U, hU, hUp⟩ :=
      scatteredSpace_iff_exists_isolated.mp ScatteredOmegaOneInterval.scatteredSpace
        (base ⁻¹' S) hbase
    obtain ⟨U₀, hU₀sub, hU₀open, hpU₀⟩ := mem_nhds_iff.mp hU
    have himg_open : IsOpen (base '' U₀) := isOpenEmbedding_base.isOpenMap U₀ hU₀open
    refine ⟨base p, hpS, base '' U₀, himg_open.mem_nhds ⟨p, hpU₀, rfl⟩, ?_⟩
    rintro _ ⟨⟨q, hqU₀, rfl⟩, hqS⟩
    have hqp : q = p := mem_singleton_iff.mp (hUp ⟨hU₀sub hqU₀, hqS⟩)
    exact mem_singleton_iff.mpr (congrArg base hqp)
  · rw [not_nonempty_iff_eq_empty] at hbase
    have htail : ∃ n : ℕ, tail n ∈ S := by
      obtain ⟨x, hxS⟩ := hS
      cases x with
      | base p => exact (hbase.subset (show p ∈ base ⁻¹' S from hxS)).elim
      | tail n => exact ⟨n, hxS⟩
    let n₀ : ℕ := Nat.find htail
    have hn₀ : tail n₀ ∈ S := Nat.find_spec htail
    let U : Set ScatteredOmegaOneNatTail := range base ∪ {x | ∃ k ≤ n₀, x = tail k}
    refine ⟨tail n₀, hn₀, U, (isOpen_base_union_tail_le n₀).mem_nhds (Or.inr ⟨n₀, le_rfl, rfl⟩),
      ?_⟩
    rintro y ⟨hyU, hyS⟩
    rcases hyU with ⟨p, rfl⟩ | ⟨k, hkn, rfl⟩
    · exact (hbase.subset (show p ∈ base ⁻¹' S from hyS)).elim
    · have hle : n₀ ≤ k := Nat.find_min' htail hyS
      exact mem_singleton_iff.mpr (congrArg tail (le_antisymm hkn hle))

/-- `ScatteredOmegaOneNatTail` is connected because the connected image of
`ScatteredOmegaOneInterval` is dense in it. -/
theorem preconnectedSpace : PreconnectedSpace ScatteredOmegaOneNatTail := by
  rw [preconnectedSpace_iff_univ]
  have := ScatteredOmegaOneInterval.preconnectedSpace
  have hpre : IsPreconnected (range base) :=
    isPreconnected_univ.image base continuous_base.continuousOn |> fun h ↦ by
      rwa [image_univ] at h
  have hcl : closure (range base) = univ := by
    apply eq_univ_of_forall
    intro x
    cases x with
    | base p => exact subset_closure ⟨p, rfl⟩
    | tail n =>
      rw [mem_closure_iff]
      intro U hU hnU
      obtain ⟨V, -, h0V, hsub⟩ := hU.2.2 n hnU
      exact ⟨base ⟨0, ⊥⟩, hsub 0 h0V ⊥, ⟨⟨0, ⊥⟩, rfl⟩⟩
  exact hcl ▸ hpre.closure

/-- Any closed subset `F` of `ScatteredOmegaOneInterval` projects onto a closed subset of
`[0, 1]`, because the increasing `ω₁`-chain of closures of its horizontal slices stabilizes. -/
private theorem isClosed_iUnion_slice_base {F : Set ScatteredOmegaOneInterval} (hF : IsClosed F) :
    IsClosed (⋃ α : OmegaOne, {t : unitInterval | ⟨t, α⟩ ∈ F}) := by
  classical
  let S : OmegaOne → Set unitInterval := fun α ↦ {t | ⟨t, α⟩ ∈ F}
  have hS_mono : Monotone S := by
    intro α β hαβ t ht
    by_contra hnot
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · exact hnot ht
    · exact hF.isOpen_compl.1 t β α hnot hlt ht
  have hcl_sub : ∀ α, closure (S α) ⊆ S (Order.succ α) := by
    intro α t ht
    by_contra hnot
    obtain ⟨V, hV, htV, hsub⟩ :=
      hF.isOpen_compl.2 t (Order.succ α) hnot (bot_le.trans_lt (Order.lt_succ α))
    obtain ⟨s, hsV, hsS⟩ := mem_closure_iff.mp ht V hV htV
    exact hsub s hsV α (Order.lt_succ α) hsS
  let C : OmegaOne → Set unitInterval := fun α ↦ closure (S α)
  have hC_mono : Monotone C := fun _ _ h ↦ closure_mono (hS_mono h)
  let O : OmegaOne → Set unitInterval := fun α ↦ (C α)ᶜ
  have hO_anti : Antitone O := fun _ _ h ↦ compl_subset_compl.mpr (hC_mono h)
  have hO_open : ∀ α, IsOpen (O α) := fun _ ↦ isClosed_closure.isOpen_compl
  obtain ⟨B, hB_count, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis unitInterval
  have := hB_count.to_subtype
  let f : B → OmegaOne := fun b ↦
    if h : ∃ γ : OmegaOne, ¬(b.val ⊆ O γ) then h.choose else ⊥
  obtain ⟨α₀, hα₀⟩ := OmegaOne.bddAbove_of_countable (countable_range f)
  have hO_stab : ∀ α, α₀ ≤ α → O α = O α₀ := by
    intro α hα
    apply Subset.antisymm (hO_anti hα)
    intro x hx
    obtain ⟨b, hbB, hxb, hbsub⟩ := hB_basis.isOpen_iff.mp (hO_open α₀) x hx
    have hball : b ⊆ O α := by
      by_contra hnot
      have hex : ∃ γ : OmegaOne, ¬(b ⊆ O γ) := ⟨α, hnot⟩
      have hspec : ¬(b ⊆ O (f ⟨b, hbB⟩)) := by
        simpa only [f, dite_eq_left_of_eq_true (eq_true hex)] using hex.choose_spec
      have hle : f ⟨b, hbB⟩ ≤ α₀ := hα₀ (mem_range_self (⟨b, hbB⟩ : B))
      exact hspec (hbsub.trans (hO_anti hle))
    exact hball hxb
  have hC_stab : ∀ α, α₀ ≤ α → C α = C α₀ := by
    intro α hα
    have h := congrArg compl (hO_stab α hα)
    simpa only [O, compl_compl] using h
  have hunion : (⋃ α : OmegaOne, S α) = C α₀ := by
    apply Subset.antisymm
    · refine iUnion_subset fun α ↦ ?_
      calc S α ⊆ C α := subset_closure
        _ ⊆ C (max α α₀) := hC_mono (le_max_left α α₀)
        _ = C α₀ := hC_stab (max α α₀) (le_max_right α α₀)
    · exact (hcl_sub α₀).trans (subset_iUnion S (Order.succ α₀))
  rw [hunion]
  exact isClosed_closure

/-- Every closed subset of `ScatteredOmegaOneNatTail` has closed image under `proj`. -/
private theorem isClosed_proj_image {F : Set ScatteredOmegaOneNatTail} (hF : IsClosed F) :
    IsClosed (proj '' F) := by
  have hbase_cl : IsClosed (base ⁻¹' F) := hF.preimage continuous_base
  have hslice_cl : IsClosed (⋃ α : OmegaOne, {t : unitInterval | ⟨t, α⟩ ∈ base ⁻¹' F}) :=
    isClosed_iUnion_slice_base hbase_cl
  by_cases htail : ∃ n : ℕ, tail n ∈ F
  · have heq : proj '' F = (⋃ α : OmegaOne, {t : unitInterval | ⟨t, α⟩ ∈ base ⁻¹' F}) ∪ {0} := by
      ext t
      constructor
      · rintro ⟨x, hxF, rfl⟩
        cases x with
        | base p => exact Or.inl (mem_iUnion.mpr ⟨p.level, hxF⟩)
        | tail n => exact Or.inr rfl
      · rintro (ht | rfl)
        · obtain ⟨α, hα⟩ := mem_iUnion.mp ht
          exact ⟨base ⟨t, α⟩, hα, rfl⟩
        · obtain ⟨n, hn⟩ := htail
          exact ⟨tail n, hn, rfl⟩
    rw [heq]
    exact hslice_cl.union isClosed_singleton
  · have heq : proj '' F = ⋃ α : OmegaOne, {t : unitInterval | ⟨t, α⟩ ∈ base ⁻¹' F} := by
      ext t
      constructor
      · rintro ⟨x, hxF, rfl⟩
        cases x with
        | base p => exact mem_iUnion.mpr ⟨p.level, hxF⟩
        | tail n => exact (htail ⟨n, hxF⟩).elim
      · intro ht
        obtain ⟨α, hα⟩ := mem_iUnion.mp ht
        exact ⟨base ⟨t, α⟩, hα, rfl⟩
    rw [heq]
    exact hslice_cl

/-- `ScatteredOmegaOneNatTail` is normal: disjoint closed sets project to disjoint closed subsets
of `[0, 1]`, whose separating open preimages separate the original closed sets. -/
theorem normalSpace : NormalSpace ScatteredOmegaOneNatTail := by
  refine ⟨fun F₁ F₂ hF₁ hF₂ hdisj ↦ ?_⟩
  have hA₁ : IsClosed (proj '' F₁) := isClosed_proj_image hF₁
  have hA₂ : IsClosed (proj '' F₂) := isClosed_proj_image hF₂
  have hA_disj : Disjoint (proj '' F₁) (proj '' F₂) := by
    rw [Set.disjoint_left]
    rintro t ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, ht⟩
    cases x₁ with
    | base p₁ =>
      cases x₂ with
      | base p₂ =>
        have hcoord : p₂.coord = p₁.coord := ht
        set γ : OmegaOne := max p₁.level p₂.level
        have h1 : base ⟨p₁.coord, γ⟩ ∈ F₁ := by
          by_contra hnot
          rcases eq_or_lt_of_le (le_max_left p₁.level p₂.level) with h | h
          · exact hnot (by simpa [γ, ← h] using hx₁)
          · exact hF₁.isOpen_compl.1.1 p₁.coord γ p₁.level hnot h hx₁
        have h2 : base ⟨p₁.coord, γ⟩ ∈ F₂ := by
          by_contra hnot
          rcases eq_or_lt_of_le (le_max_right p₁.level p₂.level) with h | h
          · exact hnot (by simpa [γ, ← h, ← hcoord] using hx₂)
          · exact hF₂.isOpen_compl.1.1 p₁.coord γ p₂.level hnot h (by simpa [← hcoord] using hx₂)
        exact hdisj.le_bot ⟨h1, h2⟩
      | tail n₂ =>
        have hp₁0 : p₁ = ⟨0, p₁.level⟩ := ScatteredOmegaOneInterval.ext ht.symm rfl
        have hnot1 : tail n₂ ∉ F₁ := fun h ↦ hdisj.le_bot ⟨h, hx₂⟩
        obtain ⟨V, -, h0V, hsub⟩ := hF₁.isOpen_compl.2.2 n₂ hnot1
        exact hsub 0 h0V p₁.level (hp₁0 ▸ hx₁)
    | tail n₁ =>
      cases x₂ with
      | base p₂ =>
        have hp₂0 : p₂ = ⟨0, p₂.level⟩ := ScatteredOmegaOneInterval.ext ht rfl
        have hnot2 : tail n₁ ∉ F₂ := fun h ↦ hdisj.le_bot ⟨hx₁, h⟩
        obtain ⟨V, -, h0V, hsub⟩ := hF₂.isOpen_compl.2.2 n₁ hnot2
        exact hsub 0 h0V p₂.level (hp₂0 ▸ hx₂)
      | tail n₂ =>
        set m : ℕ := max n₁ n₂
        have h1 : tail m ∈ F₁ := by
          by_contra hnot
          exact hF₁.isOpen_compl.2.1 n₁ m (le_max_left n₁ n₂) hnot hx₁
        have h2 : tail m ∈ F₂ := by
          by_contra hnot
          exact hF₂.isOpen_compl.2.1 n₂ m (le_max_right n₁ n₂) hnot hx₂
        exact hdisj.le_bot ⟨h1, h2⟩
  obtain ⟨W₁, W₂, hW₁, hW₂, hsub₁, hsub₂, hWdisj⟩ := normal_separation hA₁ hA₂ hA_disj
  exact ⟨proj ⁻¹' W₁, proj ⁻¹' W₂, hW₁.preimage continuous_proj, hW₂.preimage continuous_proj,
    fun x hx ↦ hsub₁ ⟨x, hx, rfl⟩, fun x hx ↦ hsub₂ ⟨x, hx, rfl⟩, hWdisj.preimage proj⟩

/-- `ScatteredOmegaOneNatTail` is not completely normal, because it contains
`ScatteredOmegaOneInterval` as an embedded subspace. -/
theorem not_completelyNormalSpace : ¬ CompletelyNormalSpace ScatteredOmegaOneNatTail := fun _ ↦
  ScatteredOmegaOneInterval.not_completelyNormalSpace
    isOpenEmbedding_base.isInducing.completelyNormalSpace

/-- The projection to `[0, 1]` yields a non-constant continuous real-valued function. -/
theorem not_stronglyConnectedSpace : ¬ StronglyConnectedSpace ScatteredOmegaOneNatTail := by
  intro h
  let f : C(ScatteredOmegaOneNatTail, ℝ) :=
    ⟨fun x ↦ (proj x : ℝ), continuous_subtype_val.comp continuous_proj⟩
  have heq := h.apply_eq_apply f (tail 0) (base ⟨1, ⊥⟩)
  change ((0 : unitInterval) : ℝ) = ((1 : unitInterval) : ℝ) at heq
  norm_num at heq

/-- Disjoint specialization pairs in the base obstruct biconnectedness. -/
theorem not_biconnectedSpace : ¬ BiconnectedSpace ScatteredOmegaOneNatTail := by
  have h01 : (0 : unitInterval) ≠ 1 := zero_ne_one
  have hbs : (⊥ : OmegaOne) ≠ Order.succ ⊥ := (Order.lt_succ ⊥).ne
  apply not_biconnected_of_specialization_pairs
    ((ScatteredOmegaOneInterval.specializes_bot_succ 0).map continuous_base)
    ((ScatteredOmegaOneInterval.specializes_bot_succ 1).map continuous_base)
  simp [base_injective.eq_iff, ScatteredOmegaOneInterval.ext_iff, h01, hbs, hbs.symm]

/-- `ScatteredOmegaOneNatTail` is not countably metacompact: the increasing open cover
`G n = range base ∪ {tail k | k ≤ n}` admits no point-finite open refinement, since every open
set containing `tail n` also contains `tail 0`. -/
theorem not_countablyMetacompactSpace : ¬ CountablyMetacompactSpace ScatteredOmegaOneNatTail := by
  classical
  intro h
  let G : ℕ → Set ScatteredOmegaOneNatTail := fun n ↦ range base ∪ {x | ∃ k ≤ n, x = tail k}
  have hG_open : ∀ u ∈ range G, IsOpen u := by
    rintro _ ⟨n, rfl⟩
    exact isOpen_base_union_tail_le n
  have hG_cov : ⋃₀ range G = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    cases x with
    | base p => exact mem_sUnion.mpr ⟨G 0, ⟨0, rfl⟩, Or.inl ⟨p, rfl⟩⟩
    | tail n => exact mem_sUnion.mpr ⟨G n, ⟨n, rfl⟩, Or.inr ⟨n, le_rfl, rfl⟩⟩
  obtain ⟨V, hVo, hVcov, hVfin, hVref⟩ :=
    h.pointFinite_refinement (range G) (countable_range G) hG_open hG_cov
  have hv_ex : ∀ n : ℕ, ∃ v : V, tail n ∈ (v : Set ScatteredOmegaOneNatTail) := by
    intro n
    obtain ⟨v, hvV, hnv⟩ := mem_sUnion.mp (hVcov.symm ▸ mem_univ (tail n))
    exact ⟨⟨v, hvV⟩, hnv⟩
  choose v hv using hv_ex
  have hv0 : ∀ n : ℕ, tail 0 ∈ (v n : Set ScatteredOmegaOneNatTail) := fun n ↦
    (hVo (v n) (v n).property).2.1 0 n (Nat.zero_le n) (hv n)
  let S : Set V := {w : V | tail 0 ∈ (w : Set ScatteredOmegaOneNatTail)}
  have hSfin : S.Finite := hVfin (tail 0)
  have hk_ex : ∀ w : V, ∃ k : ℕ, (w : Set ScatteredOmegaOneNatTail) ⊆ G k := by
    intro w
    obtain ⟨_, ⟨k, rfl⟩, hsub⟩ := hVref w w.property
    exact ⟨k, hsub⟩
  choose k hk using hk_ex
  let N : ℕ := hSfin.toFinset.sup k + 1
  have hvN_mem : v N ∈ hSfin.toFinset := hSfin.mem_toFinset.mpr (hv0 N)
  have hkN_le : k (v N) ≤ hSfin.toFinset.sup k := Finset.le_sup hvN_mem
  have hmemG : tail N ∈ G (k (v N)) := hk (v N) (hv N)
  rcases hmemG with ⟨_, h⟩ | ⟨j, hjk, hNj⟩
  · cases h
  · have hEq : N = j := tail_injective hNj
    omega

end ScatteredOmegaOneNatTail

end TopologyByExample
