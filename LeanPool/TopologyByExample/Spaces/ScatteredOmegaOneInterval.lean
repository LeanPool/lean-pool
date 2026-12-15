/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Compactness.CountablyCompact
public import Mathlib.Topology.UnitInterval
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Theorems.BiconnectedObstructions
public import LeanPool.TopologyByExample.Theorems.GridProperties
public import LeanPool.TopologyByExample.Theorems.SpecializationPairs

/-!
# Connected scattered spaces over `[0, 1] × ω₁`

This file constructs two ZFC connected, scattered, countably compact (hence countably
metacompact) spaces that are neither strongly connected nor biconnected:

* `TopologyByExample.ScatteredOmegaOneInterval`: the set `I × ω₁` where a set `U` is open iff
  it is downward closed in the ordinal coordinate and every point `(t, α) ∈ U` with `0 < α`
  admits an open neighbourhood `V ⊆ I` of `t` with `V × [0, α) ⊆ U`. It is normal (because
  horizontal slices of any closed set stabilize before `ω₁`) but not completely normal
  (level-1 rationals and irrationals are separated but have no disjoint open neighbourhoods).
* `TopologyByExample.ScatteredOmegaOneDoubleTop`: `ScatteredOmegaOneInterval` extended by two
  points `top false` and `top true` whose neighbourhoods contain `[0, ε) × ω₁` for some `ε > 0`.
  Adding these two closed points breaks normality while preserving connectedness, scatteredness,
  countable compactness, and the failure of strong connectedness and biconnectedness.

## Main statements

* `TopologyByExample.ScatteredOmegaOneInterval.scatteredSpace`
* `TopologyByExample.ScatteredOmegaOneInterval.preconnectedSpace`
* `TopologyByExample.ScatteredOmegaOneInterval.normalSpace`
* `TopologyByExample.ScatteredOmegaOneInterval.not_completelyNormalSpace`
* `TopologyByExample.ScatteredOmegaOneInterval.not_stronglyConnectedSpace`
* `TopologyByExample.ScatteredOmegaOneInterval.not_biconnectedSpace`
* `TopologyByExample.ScatteredOmegaOneInterval.countablyCompactSpace`
* `TopologyByExample.ScatteredOmegaOneDoubleTop.scatteredSpace`
* `TopologyByExample.ScatteredOmegaOneDoubleTop.preconnectedSpace`
* `TopologyByExample.ScatteredOmegaOneDoubleTop.not_normalSpace`
* `TopologyByExample.ScatteredOmegaOneDoubleTop.not_stronglyConnectedSpace`
* `TopologyByExample.ScatteredOmegaOneDoubleTop.not_biconnectedSpace`
* `TopologyByExample.ScatteredOmegaOneDoubleTop.countablyCompactSpace`

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Order unitInterval

namespace TopologyByExample

/-! ### `ScatteredOmegaOneInterval` -/

/-- The carrier `[0, 1] × ω₁` for the normal connected scattered space. -/
@[ext]
structure ScatteredOmegaOneInterval : Type where
  /-- The horizontal coordinate in `[0, 1]`. -/
  coord : unitInterval
  /-- The ordinal level in `ω₁`. -/
  level : OmegaOne

namespace ScatteredOmegaOneInterval

/-- Open sets in `ScatteredOmegaOneInterval`: downward closed in `level`, and at every nonzero
ordinal level containing a full horizontal open neighbourhood on all strictly smaller levels. -/
instance instTopologicalSpace : TopologicalSpace ScatteredOmegaOneInterval where
  IsOpen U :=
    (∀ t α β, ⟨t, α⟩ ∈ U → β < α → ⟨t, β⟩ ∈ U) ∧
    (∀ t α, ⟨t, α⟩ ∈ U → ⊥ < α →
      ∃ V : Set unitInterval, IsOpen V ∧ t ∈ V ∧ ∀ s ∈ V, ∀ β < α, ⟨s, β⟩ ∈ U)
  isOpen_univ :=
    ⟨fun _ _ _ _ _ ↦ mem_univ _,
     fun _ _ _ _ ↦ ⟨univ, isOpen_univ, mem_univ _, fun _ _ _ _ ↦ mem_univ _⟩⟩
  isOpen_inter U₁ U₂ h₁ h₂ :=
    ⟨fun t α β hp hβα ↦ ⟨h₁.1 t α β hp.1 hβα, h₂.1 t α β hp.2 hβα⟩,
     fun t α hp hα ↦ by
       obtain ⟨V₁, hV₁, ht₁, hsub₁⟩ := h₁.2 t α hp.1 hα
       obtain ⟨V₂, hV₂, ht₂, hsub₂⟩ := h₂.2 t α hp.2 hα
       exact ⟨V₁ ∩ V₂, hV₁.inter hV₂, ⟨ht₁, ht₂⟩,
         fun s hs β hβα ↦ ⟨hsub₁ s hs.1 β hβα, hsub₂ s hs.2 β hβα⟩⟩⟩
  isOpen_sUnion S hS :=
    ⟨fun t α β ⟨U, hUS, hpU⟩ hβα ↦ ⟨U, hUS, (hS U hUS).1 t α β hpU hβα⟩,
     fun t α ⟨U, hUS, hpU⟩ hα ↦ by
       obtain ⟨V, hV, ht, hsub⟩ := (hS U hUS).2 t α hpU hα
       exact ⟨V, hV, ht, fun s hs β hβα ↦ ⟨U, hUS, hsub s hs β hβα⟩⟩⟩

theorem isOpen_iff {U : Set ScatteredOmegaOneInterval} :
    IsOpen U ↔
      (∀ t α β, ⟨t, α⟩ ∈ U → β < α → ⟨t, β⟩ ∈ U) ∧
      (∀ t α, ⟨t, α⟩ ∈ U → ⊥ < α →
        ∃ V : Set unitInterval, IsOpen V ∧ t ∈ V ∧ ∀ s ∈ V, ∀ β < α, ⟨s, β⟩ ∈ U) :=
  Iff.rfl

instance instNonempty : Nonempty ScatteredOmegaOneInterval := ⟨⟨0, ⊥⟩⟩

instance instNontrivial : Nontrivial ScatteredOmegaOneInterval :=
  ⟨⟨⟨0, ⊥⟩, ⟨1, ⊥⟩, fun h ↦ zero_ne_one (congrArg (fun p : ScatteredOmegaOneInterval ↦ p.coord) h)⟩⟩

/-- For any point `(t₀, α₀)`, the set `{(t₀, α₀)} ∪ {p | p.level < α₀}` is open. -/
theorem isOpen_singleton_union_lt (t₀ : unitInterval) (α₀ : OmegaOne) :
    IsOpen ({⟨t₀, α₀⟩} ∪ {p : ScatteredOmegaOneInterval | p.level < α₀}) := by
  refine ⟨fun t α β hp hβα ↦ ?_, fun t α hp _ ↦ ?_⟩
  · rcases hp with h | h
    · rw [mem_singleton_iff] at h
      have hα : α = α₀ := congrArg ScatteredOmegaOneInterval.level h
      exact Or.inr (hα ▸ hβα)
    · exact Or.inr (hβα.trans h)
  · refine ⟨univ, isOpen_univ, mem_univ t, fun s _ β hβα ↦ Or.inr ?_⟩
    rcases hp with h | h
    · rw [mem_singleton_iff] at h
      have hα : α = α₀ := congrArg ScatteredOmegaOneInterval.level h
      exact hα ▸ hβα
    · exact hβα.trans h

/-- Projection onto the horizontal coordinate `[0, 1]`. -/
theorem continuous_coord : Continuous ScatteredOmegaOneInterval.coord := by
  rw [continuous_def]
  intro W hW
  exact ⟨fun _ _ _ hp _ ↦ hp, fun _ _ hp _ ↦ ⟨W, hW, hp, fun _ hs _ _ ↦ hs⟩⟩

/-- Every nonempty subset has a point of minimal ordinal level, which is isolated in it. -/
theorem scatteredSpace : ScatteredSpace ScatteredOmegaOneInterval := by
  rw [scatteredSpace_iff_exists_isolated]
  intro S hS
  let A : Set OmegaOne := {α | ∃ t : unitInterval, ⟨t, α⟩ ∈ S}
  have hA : A.Nonempty := let ⟨p, hp⟩ := hS; ⟨p.level, p.coord, hp⟩
  let α₀ : OmegaOne := wellFounded_lt.min A hA
  have hα₀_mem : α₀ ∈ A := wellFounded_lt.min_mem A hA
  obtain ⟨t₀, ht₀⟩ := hα₀_mem
  let U : Set ScatteredOmegaOneInterval := {⟨t₀, α₀⟩} ∪ {p | p.level < α₀}
  refine ⟨⟨t₀, α₀⟩, ht₀, U, (isOpen_singleton_union_lt t₀ α₀).mem_nhds (Or.inl rfl), ?_⟩
  rintro p ⟨hpU, hpS⟩
  rcases hpU with hp | hlt
  · exact hp
  · exact (wellFounded_lt.not_lt_min A ⟨p.coord, hpS⟩ hlt).elim

/-- `ScatteredOmegaOneInterval` is connected: two disjoint open sets covering it induce subsets
of level `⊥` whose closures cover `[0, 1]`, and any common point of their closures forces a clash
at level `Order.succ ⊥`. -/
theorem preconnectedSpace : PreconnectedSpace ScatteredOmegaOneInterval := by
  rw [preconnectedSpace_iff_univ]
  rintro U V hU hV hcov ⟨⟨pt, pα⟩, -, hpU⟩ ⟨⟨qt, qα⟩, -, hqV⟩
  let U₀ : Set unitInterval := {t | ⟨t, ⊥⟩ ∈ U}
  let V₀ : Set unitInterval := {t | ⟨t, ⊥⟩ ∈ V}
  have hU₀ : U₀.Nonempty := by
    rcases eq_or_lt_of_le (bot_le (a := pα)) with h | h
    · exact ⟨pt, by simpa [U₀, ← h] using hpU⟩
    · exact ⟨pt, hU.1 pt pα ⊥ hpU h⟩
  have hV₀ : V₀.Nonempty := by
    rcases eq_or_lt_of_le (bot_le (a := qα)) with h | h
    · exact ⟨qt, by simpa [V₀, ← h] using hqV⟩
    · exact ⟨qt, hV.1 qt qα ⊥ hqV h⟩
  have hcl_cov : (univ : Set unitInterval) ⊆ closure U₀ ∪ closure V₀ := by
    intro t _
    rcases hcov (mem_univ ⟨t, ⊥⟩) with htU | htV
    · exact Or.inl (subset_closure htU)
    · exact Or.inr (subset_closure htV)
  have hcl_meet : (closure U₀ ∩ closure V₀).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint (closure U₀) (closure V₀) := disjoint_iff_inter_eq_empty.mpr hempty
    have hcompl : (closure U₀)ᶜ = closure V₀ := by
      ext t
      constructor
      · intro ht
        exact (hcl_cov (mem_univ t)).resolve_left ht
      · intro ht htU
        exact hdisj.le_bot ⟨htU, ht⟩
    have hclopen : IsClopen (closure U₀) :=
      ⟨isClosed_closure, isClosed_compl_iff.mp (hcompl ▸ isClosed_closure)⟩
    rcases isClopen_iff.mp hclopen with h0 | h1
    · obtain ⟨t, ht⟩ := hU₀
      exact (h0 ▸ subset_closure ht : t ∈ (∅ : Set unitInterval))
    · obtain ⟨t, ht⟩ := hV₀
      exact hdisj.le_bot ⟨h1.symm ▸ mem_univ t, subset_closure ht⟩
  obtain ⟨t, htU₀, htV₀⟩ := hcl_meet
  have hbot_lt : (⊥ : OmegaOne) < Order.succ ⊥ := Order.lt_succ ⊥
  rcases hcov (mem_univ ⟨t, Order.succ ⊥⟩) with hU1 | hV1
  · obtain ⟨W, hW, htW, hsub⟩ := hU.2 t (Order.succ ⊥) hU1 hbot_lt
    obtain ⟨s, hsW, hsV⟩ := mem_closure_iff.mp htV₀ W hW htW
    exact ⟨⟨s, ⊥⟩, mem_univ _, hsub s hsW ⊥ hbot_lt, hsV⟩
  · obtain ⟨W, hW, htW, hsub⟩ := hV.2 t (Order.succ ⊥) hV1 hbot_lt
    obtain ⟨s, hsW, hsU⟩ := mem_closure_iff.mp htU₀ W hW htW
    exact ⟨⟨s, ⊥⟩, mem_univ _, hsU, hsub s hsW ⊥ hbot_lt⟩

/-- The horizontal coordinate gives a non-constant continuous real-valued function. -/
theorem not_stronglyConnectedSpace : ¬ StronglyConnectedSpace ScatteredOmegaOneInterval := by
  intro h
  let f : C(ScatteredOmegaOneInterval, ℝ) :=
    ⟨fun p ↦ (p.coord : ℝ), continuous_subtype_val.comp continuous_coord⟩
  have heq := h.apply_eq_apply f ⟨0, ⊥⟩ ⟨1, ⊥⟩
  change ((0 : unitInterval) : ℝ) = ((1 : unitInterval) : ℝ) at heq
  norm_num at heq

/-- Within each vertical fibre, `(t, ⊥)` specializes to `(t, Order.succ ⊥)`. -/
theorem specializes_bot_succ (t : unitInterval) :
    (⟨t, ⊥⟩ : ScatteredOmegaOneInterval) ⤳ ⟨t, Order.succ ⊥⟩ := by
  rw [specializes_iff_forall_open]
  intro U hU hmem
  exact hU.1 t (Order.succ ⊥) ⊥ hmem (Order.lt_succ ⊥)

/-- Disjoint specialization pairs on the fibres over `0` and `1` obstruct biconnectedness. -/
theorem not_biconnectedSpace : ¬ BiconnectedSpace ScatteredOmegaOneInterval := by
  have h01 : (0 : unitInterval) ≠ 1 := zero_ne_one
  have hbs : (⊥ : OmegaOne) ≠ Order.succ ⊥ := (Order.lt_succ ⊥).ne
  apply not_biconnected_of_specialization_pairs
    (specializes_bot_succ 0) (specializes_bot_succ 1)
  simp [ScatteredOmegaOneInterval.ext_iff, h01, hbs, hbs.symm]

/-- Any closed subset `F` projects onto a closed subset of `[0, 1]`, because the increasing
`ω₁`-chain of closures of its horizontal slices stabilizes in the second-countable space
`[0, 1]`. -/
private theorem isClosed_iUnion_slice {F : Set ScatteredOmegaOneInterval} (hF : IsClosed F) :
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

/-- `ScatteredOmegaOneInterval` is normal: disjoint closed sets project to disjoint closed subsets
of `[0, 1]`, which are separated by open sets in `[0, 1]` whose preimages separate the original
closed sets. -/
theorem normalSpace : NormalSpace ScatteredOmegaOneInterval := by
  refine ⟨fun F₁ F₂ hF₁ hF₂ hdisj ↦ ?_⟩
  let A₁ : Set unitInterval := ⋃ α : OmegaOne, {t | ⟨t, α⟩ ∈ F₁}
  let A₂ : Set unitInterval := ⋃ α : OmegaOne, {t | ⟨t, α⟩ ∈ F₂}
  have hA₁ : IsClosed A₁ := isClosed_iUnion_slice hF₁
  have hA₂ : IsClosed A₂ := isClosed_iUnion_slice hF₂
  have hA_disj : Disjoint A₁ A₂ := by
    rw [Set.disjoint_left]
    intro t ht₁ ht₂
    obtain ⟨α₁, hα₁⟩ := mem_iUnion.mp ht₁
    obtain ⟨α₂, hα₂⟩ := mem_iUnion.mp ht₂
    set γ : OmegaOne := max α₁ α₂
    have h1 : ⟨t, γ⟩ ∈ F₁ := by
      by_contra hnot
      rcases eq_or_lt_of_le (le_max_left α₁ α₂) with h | h
      · exact hnot (by simpa [γ, ← h] using hα₁)
      · exact hF₁.isOpen_compl.1 t γ α₁ hnot h hα₁
    have h2 : ⟨t, γ⟩ ∈ F₂ := by
      by_contra hnot
      rcases eq_or_lt_of_le (le_max_right α₁ α₂) with h | h
      · exact hnot (by simpa [γ, ← h] using hα₂)
      · exact hF₂.isOpen_compl.1 t γ α₂ hnot h hα₂
    exact hdisj.le_bot ⟨h1, h2⟩
  obtain ⟨W₁, W₂, hW₁, hW₂, hsub₁, hsub₂, hWdisj⟩ := normal_separation hA₁ hA₂ hA_disj
  refine ⟨coord ⁻¹' W₁, coord ⁻¹' W₂, hW₁.preimage continuous_coord, hW₂.preimage continuous_coord,
    ?_, ?_, hWdisj.preimage coord⟩
  · intro p hp
    exact hsub₁ (mem_iUnion.mpr ⟨p.level, hp⟩)
  · intro p hp
    exact hsub₂ (mem_iUnion.mpr ⟨p.level, hp⟩)

/-- `ScatteredOmegaOneInterval` is not completely normal: the rational and irrational points at
level `Order.succ ⊥` are separated sets with no disjoint open neighbourhoods. -/
theorem not_completelyNormalSpace : ¬ CompletelyNormalSpace ScatteredOmegaOneInterval := by
  intro h
  let one : OmegaOne := Order.succ ⊥
  let Q : Set unitInterval := {t | ∃ q : ℚ, (q : ℝ) = t.val}
  let A : Set ScatteredOmegaOneInterval := {p | p.level = one ∧ p.coord ∈ Q}
  let B : Set ScatteredOmegaOneInterval := {p | p.level = one ∧ p.coord ∉ Q}
  have hdisjAB : Disjoint (closure A) B := by
    rw [Set.disjoint_left]
    intro p hpcl hpB
    let W : Set ScatteredOmegaOneInterval := {p} ∪ {r | r.level < p.level}
    obtain ⟨r, hrW, hrA⟩ := mem_closure_iff.mp hpcl W
      (isOpen_singleton_union_lt p.coord p.level) (Or.inl rfl)
    rcases hrW with rfl | hlt
    · exact hpB.2 hrA.2
    · exact hlt.ne (hrA.1.trans hpB.1.symm)
  have hdisjBA : Disjoint A (closure B) := by
    rw [Set.disjoint_right]
    intro p hpcl hpA
    let W : Set ScatteredOmegaOneInterval := {p} ∪ {r | r.level < p.level}
    obtain ⟨r, hrW, hrB⟩ := mem_closure_iff.mp hpcl W
      (isOpen_singleton_union_lt p.coord p.level) (Or.inl rfl)
    rcases hrW with rfl | hlt
    · exact hrB.2 hpA.2
    · exact hlt.ne (hrB.1.trans hpA.1.symm)
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ :=
    separatedNhds_iff_disjoint.mpr (h.completely_normal hdisjAB hdisjBA)
  let OU : Set unitInterval := interior {t | ⟨t, ⊥⟩ ∈ U}
  let OV : Set unitInterval := interior {t | ⟨t, ⊥⟩ ∈ V}
  have hbot_lt : (⊥ : OmegaOne) < one := Order.lt_succ ⊥
  have hcov : (univ : Set unitInterval) ⊆ OU ∪ OV := by
    intro t _
    by_cases ht : t ∈ Q
    · obtain ⟨W, hW, htW, hsub⟩ := hU.2 t one (hAU ⟨rfl, ht⟩) hbot_lt
      exact Or.inl (mem_interior.mpr ⟨W, fun s hs ↦ hsub s hs ⊥ hbot_lt, hW, htW⟩)
    · obtain ⟨W, hW, htW, hsub⟩ := hV.2 t one (hBV ⟨rfl, ht⟩) hbot_lt
      exact Or.inr (mem_interior.mpr ⟨W, fun s hs ↦ hsub s hs ⊥ hbot_lt, hW, htW⟩)
  have hOU_ne : OU.Nonempty := by
    have h0Q : (0 : unitInterval) ∈ Q := ⟨0, by simp⟩
    obtain ⟨W, hW, h0W, hsub⟩ := hU.2 0 one (hAU ⟨rfl, h0Q⟩) hbot_lt
    exact ⟨0, mem_interior.mpr ⟨W, fun s hs ↦ hsub s hs ⊥ hbot_lt, hW, h0W⟩⟩
  have hOV_ne : OV.Nonempty := by
    have hmem : Real.sqrt 2 / 2 ∈ Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · have hsq : Real.sqrt 2 ≤ 2 := by
          rw [Real.sqrt_le_left (by positivity)]
          norm_num
        linarith
    let t₁ : unitInterval := ⟨Real.sqrt 2 / 2, hmem⟩
    have ht₁Q : t₁ ∉ Q := by
      rintro ⟨q, hq⟩
      apply irrational_sqrt_two
      refine ⟨2 * q, ?_⟩
      have hq' : (q : ℝ) = Real.sqrt 2 / 2 := hq
      push_cast
      linarith
    obtain ⟨W, hW, htW, hsub⟩ := hV.2 t₁ one (hBV ⟨rfl, ht₁Q⟩) hbot_lt
    exact ⟨t₁, mem_interior.mpr ⟨W, fun s hs ↦ hsub s hs ⊥ hbot_lt, hW, htW⟩⟩
  obtain ⟨s, -, hsU, hsV⟩ :=
    isPreconnected_univ OU OV isOpen_interior isOpen_interior hcov
      (by simpa using hOU_ne) (by simpa using hOV_ne)
  exact hUV.le_bot ⟨interior_subset (s := {t | ⟨t, ⊥⟩ ∈ U}) hsU,
    interior_subset (s := {t | ⟨t, ⊥⟩ ∈ V}) hsV⟩

/-- `ScatteredOmegaOneInterval` is countably compact: every sequence has a cluster point whose
horizontal coordinate is a cluster point in `[0, 1]` and whose ordinal level lies above all
levels occurring in the sequence. -/
theorem countablyCompactSpace : CountablyCompactSpace ScatteredOmegaOneInterval := by
  rw [← isCountablyCompact_univ_iff, isCountablyCompact_iff_seq_clusterPt]
  intro x _
  obtain ⟨t₀, -, ht₀⟩ :=
    isCompact_univ.exists_clusterPt (f := map (fun n ↦ (x n).coord) atTop)
      (Filter.le_principal_iff.mpr (by simp))
  obtain ⟨α₀, hα₀⟩ := OmegaOne.bddAbove_of_countable (countable_range fun n ↦ (x n).level)
  refine ⟨⟨t₀, Order.succ α₀⟩, mem_univ _, ?_⟩
  rw [mapClusterPt_iff_frequently]
  intro U hU
  obtain ⟨U', hU'sub, hU'open, hpU'⟩ := mem_nhds_iff.mp hU
  obtain ⟨V, hV, ht₀V, hsub⟩ :=
    hU'open.2 t₀ (Order.succ α₀) hpU' (bot_le.trans_lt (Order.lt_succ α₀))
  have hfreq : ∃ᶠ n in atTop, (x n).coord ∈ V :=
    (mapClusterPt_iff_frequently.mp ht₀) V (hV.mem_nhds ht₀V)
  refine hfreq.mono fun n hn ↦ hU'sub ?_
  have hlt : (x n).level < Order.succ α₀ :=
    (hα₀ (mem_range_self n)).trans_lt (Order.lt_succ α₀)
  exact hsub (x n).coord hn (x n).level hlt

end ScatteredOmegaOneInterval

/-! ### `ScatteredOmegaOneDoubleTop` -/

/-- `ScatteredOmegaOneInterval` extended by two top points over `0 ∈ [0, 1]`. -/
inductive ScatteredOmegaOneDoubleTop : Type
  | base (p : ScatteredOmegaOneInterval)
  | top (b : Bool)

namespace ScatteredOmegaOneDoubleTop

/-- Open sets in `ScatteredOmegaOneDoubleTop`: their trace on `ScatteredOmegaOneInterval` is open,
and every top point in the set has an open neighbourhood `V ⊆ [0, 1]` of `0` with `V × ω₁`
contained in the set. -/
instance instTopologicalSpace : TopologicalSpace ScatteredOmegaOneDoubleTop where
  IsOpen U :=
    IsOpen (base ⁻¹' U) ∧
    (∀ b : Bool, top b ∈ U →
      ∃ V : Set unitInterval, IsOpen V ∧ (0 : unitInterval) ∈ V ∧
        ∀ t ∈ V, ∀ α : OmegaOne, base ⟨t, α⟩ ∈ U)
  isOpen_univ :=
    ⟨isOpen_univ, fun _ _ ↦ ⟨univ, isOpen_univ, mem_univ _, fun _ _ _ ↦ mem_univ _⟩⟩
  isOpen_inter U₁ U₂ h₁ h₂ :=
    ⟨h₁.1.inter h₂.1, fun b hb ↦ by
      obtain ⟨V₁, hV₁, h0₁, hsub₁⟩ := h₁.2 b hb.1
      obtain ⟨V₂, hV₂, h0₂, hsub₂⟩ := h₂.2 b hb.2
      exact ⟨V₁ ∩ V₂, hV₁.inter hV₂, ⟨h0₁, h0₂⟩,
        fun t ht α ↦ ⟨hsub₁ t ht.1 α, hsub₂ t ht.2 α⟩⟩⟩
  isOpen_sUnion S hS :=
    ⟨by
        rw [preimage_sUnion]
        exact isOpen_biUnion fun U hU ↦ (hS U hU).1,
     fun b ⟨U, hUS, hbU⟩ ↦ by
       obtain ⟨V, hV, h0V, hsub⟩ := (hS U hUS).2 b hbU
       exact ⟨V, hV, h0V, fun t ht α ↦ ⟨U, hUS, hsub t ht α⟩⟩⟩

instance instNonempty : Nonempty ScatteredOmegaOneDoubleTop := ⟨top false⟩

instance instNontrivial : Nontrivial ScatteredOmegaOneDoubleTop :=
  ⟨⟨top false, top true, fun h ↦ by cases h⟩⟩

theorem base_injective : Function.Injective base := fun _ _ h ↦ by cases h; rfl

theorem continuous_base : Continuous base :=
  continuous_def.mpr fun _ hU ↦ hU.1

/-- Projection onto `[0, 1]`, sending both top points to `0`. -/
def proj : ScatteredOmegaOneDoubleTop → unitInterval
  | base p => p.coord
  | top _ => 0

theorem continuous_proj : Continuous proj := by
  rw [continuous_def]
  intro W hW
  refine ⟨ScatteredOmegaOneInterval.continuous_coord.isOpen_preimage W hW, fun b hb ↦ ?_⟩
  exact ⟨W, hW, hb, fun t ht α ↦ ht⟩

/-- `ScatteredOmegaOneDoubleTop` is scattered: a nonempty subset meeting the base inherits an
isolated point from `ScatteredOmegaOneInterval`, while a subset of `{top false, top true}` is
discrete in the subspace topology. -/
theorem scatteredSpace : ScatteredSpace ScatteredOmegaOneDoubleTop := by
  rw [scatteredSpace_iff_exists_isolated]
  intro S hS
  by_cases hbase : (base ⁻¹' S).Nonempty
  · obtain ⟨p, hpS, U, hU, hUp⟩ :=
      scatteredSpace_iff_exists_isolated.mp ScatteredOmegaOneInterval.scatteredSpace
        (base ⁻¹' S) hbase
    obtain ⟨U₀, hU₀sub, hU₀open, hpU₀⟩ := mem_nhds_iff.mp hU
    have himg_open : IsOpen (base '' U₀) := by
      refine ⟨?_, fun b ⟨_, _, h⟩ ↦ by cases h⟩
      rw [preimage_image_eq U₀ base_injective]
      exact hU₀open
    refine ⟨base p, hpS, base '' U₀, himg_open.mem_nhds ⟨p, hpU₀, rfl⟩, ?_⟩
    rintro _ ⟨⟨q, hqU₀, rfl⟩, hqS⟩
    have hqp : q = p := mem_singleton_iff.mp (hUp ⟨hU₀sub hqU₀, hqS⟩)
    exact mem_singleton_iff.mpr (congrArg base hqp)
  · rw [not_nonempty_iff_eq_empty] at hbase
    obtain ⟨x, hxS⟩ := hS
    cases x with
    | base p => exact (hbase.subset (show p ∈ base ⁻¹' S from hxS)).elim
    | top b =>
      let U : Set ScatteredOmegaOneDoubleTop := {top b} ∪ range base
      have hU_open : IsOpen U := by
        refine ⟨?_, fun c _ ↦ ⟨univ, isOpen_univ, mem_univ _, fun t _ α ↦ Or.inr ⟨⟨t, α⟩, rfl⟩⟩⟩
        have hpre : base ⁻¹' U = univ := eq_univ_of_forall fun p ↦ Or.inr ⟨p, rfl⟩
        rw [hpre]
        exact isOpen_univ
      refine ⟨top b, hxS, U, hU_open.mem_nhds (Or.inl rfl), ?_⟩
      rintro y ⟨hyU, hyS⟩
      rcases hyU with hy | ⟨p, rfl⟩
      · exact hy
      · exact (hbase.subset (show p ∈ base ⁻¹' S from hyS)).elim

/-- `ScatteredOmegaOneDoubleTop` is connected because the connected image of
`ScatteredOmegaOneInterval` is dense in it. -/
theorem preconnectedSpace : PreconnectedSpace ScatteredOmegaOneDoubleTop := by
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
    | top b =>
      rw [mem_closure_iff]
      intro U hU hbU
      obtain ⟨V, -, h0V, hsub⟩ := hU.2 b hbU
      exact ⟨base ⟨0, ⊥⟩, hsub 0 h0V ⊥, ⟨⟨0, ⊥⟩, rfl⟩⟩
  exact hcl ▸ hpre.closure

/-- Each top singleton `{top b}` is closed, and any open neighbourhoods of `top false` and
`top true` meet at `base ⟨0, ⊥⟩`; hence the space is not normal. -/
theorem not_normalSpace : ¬ NormalSpace ScatteredOmegaOneDoubleTop := by
  intro h
  have hclosed (b : Bool) : IsClosed ({top b} : Set ScatteredOmegaOneDoubleTop) := by
    rw [← isOpen_compl_iff]
    refine ⟨?_, fun c _ ↦ ⟨univ, isOpen_univ, mem_univ _, fun t _ α hEq ↦ by cases hEq⟩⟩
    have hpre : base ⁻¹' ({top b}ᶜ) = univ := eq_univ_of_forall fun _ hEq ↦ by cases hEq
    rw [hpre]
    exact isOpen_univ
  have hdisj : Disjoint ({top false} : Set ScatteredOmegaOneDoubleTop) {top true} := by
    rw [disjoint_singleton]
    intro h
    cases h
  obtain ⟨U, V, hU, hV, hsubU, hsubV, hUV⟩ :=
    normal_separation (hclosed false) (hclosed true) hdisj
  obtain ⟨W₁, -, h0₁, hsub₁⟩ := hU.2 false (hsubU rfl)
  obtain ⟨W₂, -, h0₂, hsub₂⟩ := hV.2 true (hsubV rfl)
  exact hUV.le_bot ⟨hsub₁ 0 h0₁ ⊥, hsub₂ 0 h0₂ ⊥⟩

/-- The projection to `[0, 1]` yields a non-constant continuous real-valued function. -/
theorem not_stronglyConnectedSpace : ¬ StronglyConnectedSpace ScatteredOmegaOneDoubleTop := by
  intro h
  let f : C(ScatteredOmegaOneDoubleTop, ℝ) :=
    ⟨fun x ↦ (proj x : ℝ), continuous_subtype_val.comp continuous_proj⟩
  have heq := h.apply_eq_apply f (top false) (base ⟨1, ⊥⟩)
  change ((0 : unitInterval) : ℝ) = ((1 : unitInterval) : ℝ) at heq
  norm_num at heq

/-- Disjoint specialization pairs in the base obstruct biconnectedness. -/
theorem not_biconnectedSpace : ¬ BiconnectedSpace ScatteredOmegaOneDoubleTop := by
  have h01 : (0 : unitInterval) ≠ 1 := zero_ne_one
  have hbs : (⊥ : OmegaOne) ≠ Order.succ ⊥ := (Order.lt_succ ⊥).ne
  apply not_biconnected_of_specialization_pairs
    ((ScatteredOmegaOneInterval.specializes_bot_succ 0).map continuous_base)
    ((ScatteredOmegaOneInterval.specializes_bot_succ 1).map continuous_base)
  simp [base_injective.eq_iff, ScatteredOmegaOneInterval.ext_iff, h01, hbs, hbs.symm]

/-- `ScatteredOmegaOneDoubleTop` is countably compact, being the union of a continuous image of
the countably compact space `ScatteredOmegaOneInterval` and two singletons. -/
theorem countablyCompactSpace : CountablyCompactSpace ScatteredOmegaOneDoubleTop := by
  rw [← isCountablyCompact_univ_iff]
  have hbase : IsCountablyCompact (range base) := by
    rw [← image_univ]
    exact (isCountablyCompact_univ_iff.mpr ScatteredOmegaOneInterval.countablyCompactSpace).image
      continuous_base
  have htop : IsCountablyCompact ({top false, top true} : Set ScatteredOmegaOneDoubleTop) :=
    (isCompact_singleton.union isCompact_singleton).isCountablyCompact
  have huniv : (univ : Set ScatteredOmegaOneDoubleTop) = range base ∪ {top false, top true} := by
    ext x
    cases x with
    | base p => simp
    | top b => cases b <;> simp
  rw [huniv]
  exact hbase.union htop

end ScatteredOmegaOneDoubleTop

end TopologyByExample
