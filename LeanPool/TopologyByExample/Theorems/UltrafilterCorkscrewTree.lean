/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.BiconnectedObstructions
public import LeanPool.TopologyByExample.Theorems.ConnectednessExtremes
public import LeanPool.TopologyByExample.Theorems.CountableClosedMetacompactCover
public import LeanPool.TopologyByExample.Theorems.CorkscrewDispersionTreeSeparation
public import LeanPool.TopologyByExample.Theorems.Metacompactness
public import LeanPool.TopologyByExample.Theorems.UltrafilterHalfCorkscrew

/-!
# The ultrafilter corkscrew tree

Given a topological space `B` and the fixed free ultrafilter `freeU` on `ℕ` from
`TopologyByExample.Theorems.UltrafilterHalfCorkscrew`, we construct an `ω`-tree of copies
of the ultrafilter half-corkscrew `HalfCorkscrew` rooted at `B` and a countable set of apexes
`{.apex n | n : ℕ}`.

For every node `w` of the tree, `copy w : HalfCorkscrew → UltrafilterCorkscrewTree B` identifies
`.neg` with `w`, maps the free upper boundary `topPt n` to `.apex n` for all `n : ℕ`, and sends
ordinary points `p : HalfCorkscrew.Ord` to fresh children `.child w p`. The space carries the final
topology induced by `base : B → UltrafilterCorkscrewTree B` and all `copy w`.

## Main properties

* **Closed embedding of `B`:** `base` is a closed embedding, so failure of Urysohn, regularity, or
  countable metacompactness passes from `B` to `UltrafilterCorkscrewTree B`.
* **Separation transfers:** `T1Space`, `T2Space`, `T25Space`, and `RegularSpace` pass from `B` to
  `UltrafilterCorkscrewTree B`.
* **Strong connectedness:** unconditionally, every continuous real-valued function satisfies
  `f w = lim_{freeU} (f ∘ apex)`, hence is constant.
* **No dispersion point:** unconditionally, removing any point `p` leaves the complement of its
  finite ancestor chain strongly connected and infinite, hence nondegenerate and connected.
* **Biconnectedness:** whenever `B` is totally disconnected, removing `apex '' B₀` for any
  `B₀ ∈ freeU` leaves a totally disconnected subspace; hence every nondegenerate connected subset
  meets `apex` in a set belonging to `freeU`, so no two disjoint nondegenerate connected subsets
  exist.
* **Countable metacompactness:** whenever `B` is `T₁` and countably metacompact,
  `UltrafilterCorkscrewTree B` is covered by countably many closed countably metacompact subspaces
  (`range base`, one-point compact wedges at `.apex n`, and disjoint sums of compact/countably
  compact slices), hence is countably metacompact.

This file was written by Gemini (Google's AI model) working under the direction of David R. MacIver,
who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace OnePoint
open TopologyByExample.UltrafilterCorkscrew
open TopologyByExample.UltrafilterCorkscrew.HalfCorkscrew

namespace TopologyByExample

/-- The ultrafilter corkscrew tree over a base space `B`: a countable set of apexes `.apex n`,
a stage-`0` copy of `B`, and recursively fresh ordinary half-corkscrew children `.child w p`
attached to every existing node `w`. -/
inductive UltrafilterCorkscrewTree (B : Type) : Type where
  /-- The `n`-th global apex point shared by the upper boundaries of all half-corkscrew copies. -/
  | apex (n : ℕ)
  /-- A stage-`0` base point. -/
  | base (b : B)
  /-- An ordinary point of the half-corkscrew copy attached at `parent`. -/
  | child (parent : UltrafilterCorkscrewTree B) (p : HalfCorkscrew.Ord)

namespace UltrafilterCorkscrewTree

section Basic

variable {B : Type}

/-- Tree depth of a node: `0` on apexes and base points, `w.depth + 1` on children of `w`. -/
def depth : UltrafilterCorkscrewTree B → ℕ
  | .apex _ => 0
  | .base _ => 0
  | .child w _ => w.depth + 1

/-- `apex` is injective. -/
theorem apex_injective : Function.Injective (apex (B := B)) := fun _ _ h ↦ by cases h; rfl

/-- `base` is injective. -/
theorem base_injective : Function.Injective (base (B := B)) := fun _ _ h ↦ by cases h; rfl

/-- The half-corkscrew map attached at `w`, sending `.neg` to `w`, `topPt n` to `.apex n`, and
each ordinary point `p` to `.child w p`. -/
def copy (w : UltrafilterCorkscrewTree B) (x : HalfCorkscrew) : UltrafilterCorkscrewTree B := by
  classical
  exact if hneg : x = .neg then w
    else if htop : ∃ n, x = topPt n then .apex htop.choose
    else .child w ⟨x, hneg, fun n hn ↦ htop ⟨n, hn⟩⟩

@[simp]
theorem copy_neg (w : UltrafilterCorkscrewTree B) : copy w .neg = w := by
  unfold copy
  exact dite_eq_left rfl

@[simp]
theorem copy_topPt (w : UltrafilterCorkscrewTree B) (n : ℕ) :
    copy w (topPt n) = .apex n := by
  classical
  unfold copy
  rw [dite_eq_right (topPt_ne_neg n)]
  have hex : ∃ m, topPt n = topPt m := ⟨n, rfl⟩
  rw [dite_eq_left hex]
  exact congrArg apex (topPt_injective hex.choose_spec).symm

@[simp]
theorem copy_ord (w : UltrafilterCorkscrewTree B) (p : HalfCorkscrew.Ord) :
    copy w p.val = .child w p := by
  classical
  unfold copy
  rw [dite_eq_right p.property.1]
  have hnot : ¬∃ n, p.val = topPt n := fun ⟨n, hn⟩ ↦ p.property.2 n hn
  rw [dite_eq_right hnot]

/-- Case analysis on a point of `HalfCorkscrew`: `.neg`, `topPt n`, or an ordinary point `p.val`. -/
theorem halfCorkscrew_cases (x : HalfCorkscrew) :
    x = .neg ∨ (∃ n, x = topPt n) ∨ ∃ p : HalfCorkscrew.Ord, x = p.val := by
  by_cases hneg : x = .neg
  · exact Or.inl hneg
  · by_cases htop : ∃ n, x = topPt n
    · exact Or.inr (Or.inl htop)
    · exact Or.inr (Or.inr ⟨⟨x, hneg, fun n hn ↦ htop ⟨n, hn⟩⟩, rfl⟩)

/-- Characterization of `x ∈ copy w ⁻¹' s`. -/
theorem mem_copy_preimage {w : UltrafilterCorkscrewTree B} {s : Set (UltrafilterCorkscrewTree B)}
    {x : HalfCorkscrew} :
    x ∈ copy w ⁻¹' s ↔
      (x = .neg ∧ w ∈ s) ∨
      (∃ n, x = topPt n ∧ .apex n ∈ s) ∨
      (∃ p : HalfCorkscrew.Ord, x = p.val ∧ .child w p ∈ s) := by
  rcases halfCorkscrew_cases x with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
  · constructor
    · intro h
      rw [mem_preimage, copy_neg] at h
      exact Or.inl ⟨rfl, h⟩
    · rintro (⟨_, hmem⟩ | ⟨n, hn, _⟩ | ⟨p, hp, _⟩)
      · rwa [mem_preimage, copy_neg]
      · exact (topPt_ne_neg n hn.symm).elim
      · exact (p.property.1 hp.symm).elim
  · constructor
    · intro h
      rw [mem_preimage, copy_topPt] at h
      exact Or.inr (Or.inl ⟨n, rfl, h⟩)
    · rintro (⟨h, _⟩ | ⟨m, hm, hmem⟩ | ⟨p, hp, _⟩)
      · exact (topPt_ne_neg n h).elim
      · rw [mem_preimage, copy_topPt, topPt_injective hm]; exact hmem
      · exact (p.property.2 n hp.symm).elim
  · constructor
    · intro h
      rw [mem_preimage, copy_ord] at h
      exact Or.inr (Or.inr ⟨p, rfl, h⟩)
    · rintro (⟨h, _⟩ | ⟨n, hn, _⟩ | ⟨q, hq, hmem⟩)
      · exact (p.property.1 h).elim
      · exact (p.property.2 n hn).elim
      · have : p = q := Subtype.ext hq
        subst this
        rwa [mem_preimage, copy_ord]

instance : Nonempty (UltrafilterCorkscrewTree B) := ⟨.apex 0⟩

instance : Nontrivial (UltrafilterCorkscrewTree B) :=
  ⟨⟨.apex 0, .apex 1, fun h ↦ by cases h⟩⟩

/-- `UltrafilterCorkscrewTree B` is unconditionally nontrivial (not a subsingleton). -/
theorem not_subsingleton : ¬Subsingleton (UltrafilterCorkscrewTree B) :=
  not_subsingleton_iff_nontrivial.mpr inferInstance

/-! ### Final topology -/

variable [TopologicalSpace B]

/-- The final topology induced by `base` and all half-corkscrew attachments `copy w`. -/
instance : TopologicalSpace (UltrafilterCorkscrewTree B) where
  IsOpen s := IsOpen (base ⁻¹' s) ∧ ∀ w : UltrafilterCorkscrewTree B, IsOpen (copy w ⁻¹' s)
  isOpen_univ := ⟨isOpen_univ, fun _ ↦ isOpen_univ⟩
  isOpen_inter _ _ h₁ h₂ := ⟨h₁.1.inter h₂.1, fun w ↦ (h₁.2 w).inter (h₂.2 w)⟩
  isOpen_sUnion S hS := by
    refine ⟨?_, fun w ↦ ?_⟩
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun s hs ↦ (hS s hs).1
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun s hs ↦ (hS s hs).2 w

/-- Openness criterion in `UltrafilterCorkscrewTree B`. -/
theorem isOpen_iff {s : Set (UltrafilterCorkscrewTree B)} :
    IsOpen s ↔ IsOpen (base ⁻¹' s) ∧ ∀ w, IsOpen (copy w ⁻¹' s) := Iff.rfl

/-- Closedness criterion in `UltrafilterCorkscrewTree B`. -/
theorem isClosed_iff {s : Set (UltrafilterCorkscrewTree B)} :
    IsClosed s ↔ IsClosed (base ⁻¹' s) ∧ ∀ w, IsClosed (copy w ⁻¹' s) := by
  rw [← isOpen_compl_iff, isOpen_iff]
  simp only [preimage_compl, isOpen_compl_iff]

/-- `base` is continuous. -/
theorem continuous_base : Continuous (base (B := B)) :=
  continuous_def.mpr fun _ h ↦ h.1

/-- Every `copy w` is continuous. -/
theorem continuous_copy (w : UltrafilterCorkscrewTree B) : Continuous (copy w) :=
  continuous_def.mpr fun _ h ↦ h.2 w

/-- `base : B → UltrafilterCorkscrewTree B` is a closed embedding. -/
theorem isClosedEmbedding_base : IsClosedEmbedding (base (B := B)) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_base base_injective ?_
  intro F hF
  rw [isClosed_iff]
  refine ⟨?_, fun w ↦ ?_⟩
  · rwa [preimage_image_eq _ base_injective]
  · by_cases hw : w ∈ base '' F
    · have heq : copy w ⁻¹' (base '' F) = {HalfCorkscrew.neg} := by
        ext x
        rw [mem_copy_preimage, mem_singleton_iff]
        constructor
        · rintro (⟨rfl, _⟩ | ⟨n, _, ⟨b, _, hb⟩⟩ | ⟨p, _, ⟨b, _, hb⟩⟩)
          · rfl
          · cases hb
          · cases hb
        · rintro rfl
          exact Or.inl ⟨rfl, hw⟩
      rw [heq]
      exact isClosed_singleton
    · have heq : copy w ⁻¹' (base '' F) = ∅ := by
        ext x
        rw [mem_copy_preimage, mem_empty_iff_false, iff_false]
        rintro (⟨_, hmem⟩ | ⟨n, _, ⟨b, _, hb⟩⟩ | ⟨p, _, ⟨b, _, hb⟩⟩)
        · exact hw hmem
        · cases hb
        · cases hb
      rw [heq]
      exact isClosed_empty

omit [TopologicalSpace B] in
/-- Preimage of `{x}` under `copy w` is always closed in `HalfCorkscrew` (finite). -/
theorem isClosed_copy_preimage_singleton (w x : UltrafilterCorkscrewTree B) :
    IsClosed (copy w ⁻¹' {x}) := by
  cases x with
  | apex n =>
    have hfin : (copy w ⁻¹' {apex n}).Finite := by
      refine ((Set.finite_singleton HalfCorkscrew.neg).union
        (Set.finite_singleton (topPt n))).subset ?_
      intro y hy
      rw [mem_copy_preimage] at hy
      rcases hy with ⟨rfl, _⟩ | ⟨m, rfl, hm⟩ | ⟨_, _, hp⟩
      · exact Or.inl rfl
      · exact Or.inr (congrArg topPt (apex_injective hm))
      · cases hp
    exact hfin.isClosed
  | base b =>
    have hfin : (copy w ⁻¹' {base b}).Finite := by
      refine (Set.finite_singleton HalfCorkscrew.neg).subset ?_
      intro y hy
      rw [mem_copy_preimage] at hy
      rcases hy with ⟨rfl, _⟩ | ⟨_, _, hm⟩ | ⟨_, _, hp⟩
      · rfl
      · cases hm
      · cases hp
    exact hfin.isClosed
  | child w₀ p₀ =>
    have hfin : (copy w ⁻¹' {child w₀ p₀}).Finite := by
      refine ((Set.finite_singleton HalfCorkscrew.neg).union
        (Set.finite_singleton p₀.val)).subset ?_
      intro y hy
      rw [mem_copy_preimage] at hy
      rcases hy with ⟨rfl, _⟩ | ⟨_, _, hm⟩ | ⟨p, rfl, hp⟩
      · exact Or.inl rfl
      · cases hm
      · cases hp; exact Or.inr rfl
    exact hfin.isClosed

omit [TopologicalSpace B] in
/-- Preimage of `apex '' B₀` under `copy w` is closed in `HalfCorkscrew`. -/
theorem isClosed_copy_preimage_apex_image (w : UltrafilterCorkscrewTree B) (B₀ : Set ℕ) :
    IsClosed (copy w ⁻¹' (apex '' B₀)) := by
  by_cases hw : w ∈ apex '' B₀
  · have heq : copy w ⁻¹' (apex '' B₀) = {HalfCorkscrew.neg} ∪ topPts B₀ := by
      ext y
      rw [mem_copy_preimage, mem_union, mem_singleton_iff]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨n, rfl, ⟨m, hmB, hmn⟩⟩ | ⟨p, _, ⟨m, _, hm⟩⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨m, hmB, congrArg topPt (apex_injective hmn)⟩
        · cases hm
      · rintro (rfl | ⟨n, hnB, rfl⟩)
        · exact Or.inl ⟨rfl, hw⟩
        · exact Or.inr (Or.inl ⟨n, rfl, ⟨n, hnB, rfl⟩⟩)
    rw [heq]
    exact isClosed_singleton.union (isClosed_topPts B₀)
  · have heq : copy w ⁻¹' (apex '' B₀) = topPts B₀ := by
      ext y
      rw [mem_copy_preimage]
      constructor
      · rintro (⟨_, hmem⟩ | ⟨n, rfl, ⟨m, hmB, hmn⟩⟩ | ⟨p, _, ⟨m, _, hm⟩⟩)
        · exact (hw hmem).elim
        · exact ⟨m, hmB, congrArg topPt (apex_injective hmn)⟩
        · cases hm
      · rintro ⟨n, hnB, rfl⟩
        exact Or.inr (Or.inl ⟨n, rfl, ⟨n, hnB, rfl⟩⟩)
    rw [heq]
    exact isClosed_topPts B₀

/-- `UltrafilterCorkscrewTree B` is `T₁` whenever `B` is `T₁`. -/
theorem t1Space [T1Space B] : T1Space (UltrafilterCorkscrewTree B) := by
  refine ⟨fun x ↦ ?_⟩
  rw [isClosed_iff]
  refine ⟨?_, fun w ↦ isClosed_copy_preimage_singleton w x⟩
  cases x with
  | base b =>
    have : base ⁻¹' {base b} = {b} := by ext c; simp [base_injective.eq_iff]
    rw [this]; exact isClosed_singleton
  | apex n =>
    have : (base (B := B)) ⁻¹' {apex n} = ∅ := by ext c; simp
    rw [this]; exact isClosed_empty
  | child w₀ p₀ =>
    have : (base (B := B)) ⁻¹' {child w₀ p₀} = ∅ := by ext c; simp
    rw [this]; exact isClosed_empty

/-- Failure of `T25Space` transfers from `B`. -/
theorem not_t25Space_of_not (h : ¬T25Space B) : ¬T25Space (UltrafilterCorkscrewTree B) :=
  fun _ ↦ h (S1ClusterCTree.t25Space_of_injective_continuous base_injective continuous_base)

/-- Failure of `RegularSpace` transfers from `B`. -/
theorem not_regularSpace_of_not (h : ¬RegularSpace B) :
    ¬RegularSpace (UltrafilterCorkscrewTree B) :=
  fun _ ↦ h isClosedEmbedding_base.isInducing.regularSpace

/-- Failure of `CountablyMetacompactSpace` transfers from `B`. -/
theorem not_countablyMetacompactSpace_of_not (h : ¬CountablyMetacompactSpace B) :
    ¬CountablyMetacompactSpace (UltrafilterCorkscrewTree B) :=
  fun _ ↦ h isClosedEmbedding_base.countablyMetacompactSpace

/-! ### Strong connectedness and absence of dispersion points -/

/-- `UltrafilterCorkscrewTree B` is unconditionally strongly connected. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace (UltrafilterCorkscrewTree B) := by
  refine ⟨fun f x y ↦ ?_⟩
  have hlim (w : UltrafilterCorkscrewTree B) :
      Tendsto (fun n : ℕ ↦ f (.apex n)) (freeU : Filter ℕ) (𝓝 (f w)) := by
    let g : {z : HalfCorkscrew // ∀ n, z = topPt n → n ∈ (univ : Set ℕ)} → ℝ :=
      fun z ↦ f (copy w z.val)
    have hg : Continuous g := f.continuous.comp ((continuous_copy w).comp continuous_subtype_val)
    have ht := tendsto_topPt_of_continuous Filter.univ_mem hg
    simpa [g] using ht
  exact tendsto_nhds_unique (hlim x) (hlim y)

/-- The finite ancestor chain of a node `p` in `UltrafilterCorkscrewTree B`. -/
def ancestors : UltrafilterCorkscrewTree B → Set (UltrafilterCorkscrewTree B)
  | .apex n => {.apex n}
  | .base b => {.base b}
  | .child w q => insert (.child w q) (ancestors w)

omit [TopologicalSpace B] in
/-- Every node belongs to its own ancestor chain. -/
theorem self_mem_ancestors (p : UltrafilterCorkscrewTree B) : p ∈ ancestors p := by
  cases p <;> simp [ancestors]

omit [TopologicalSpace B] in
/-- The ancestor chain of any node is finite. -/
theorem finite_ancestors (p : UltrafilterCorkscrewTree B) : (ancestors p).Finite := by
  induction p with
  | apex n => exact Set.finite_singleton _
  | base b => exact Set.finite_singleton _
  | child w q ih => exact ih.insert _

omit [TopologicalSpace B] in
/-- The ancestor chain is upward-closed: if `.child w q ∈ ancestors p`, then `w ∈ ancestors p`. -/
theorem parent_mem_ancestors_of_child {p w : UltrafilterCorkscrewTree B}
    {q : HalfCorkscrew.Ord} (h : .child w q ∈ ancestors p) : w ∈ ancestors p := by
  induction p with
  | apex n => cases h
  | base b => cases h
  | child u r ih =>
    rcases h with heq | hmem
    · cases heq
      exact Or.inr (self_mem_ancestors w)
    · exact Or.inr (ih hmem)

/-- `UltrafilterCorkscrewTree B` unconditionally has no dispersion point: for every `p`, the
complement of `ancestors p` is a nondegenerate strongly connected (hence connected) subset of
`{p}ᶜ`. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint (UltrafilterCorkscrewTree B) := by
  intro hdp
  obtain ⟨p, hp⟩ := hdp.exists_point
  set S : Set (UltrafilterCorkscrewTree B) := (ancestors p)ᶜ
  have hSsub : S ⊆ ({p}ᶜ : Set (UltrafilterCorkscrewTree B)) :=
    fun x hx hx' ↦ hx (hx' ▸ self_mem_ancestors p)
  set D : Set ℕ := {n : ℕ | .apex n ∈ S}
  have hDfin : Dᶜ.Finite := by
    have : Dᶜ = apex ⁻¹' ancestors p := by ext n; simp [D, S]
    rw [this]
    exact (finite_ancestors p).preimage apex_injective.injOn
  have hD : D ∈ freeU := mem_freeU_of_cofinite hDfin
  have hSC : StronglyConnectedSpace S := by
    classical
    refine ⟨fun f x y ↦ ?_⟩
    have hlim (w : S) :
        Tendsto (fun n : ℕ ↦ if hn : n ∈ D then f ⟨.apex n, hn⟩ else 0)
          (freeU : Filter ℕ) (𝓝 (f w)) := by
      let φ : {z : HalfCorkscrew // ∀ n, z = topPt n → n ∈ D} → S :=
        fun z ↦ ⟨copy w.val z.val, by
          rcases halfCorkscrew_cases z.val with hz | ⟨n, hz⟩ | ⟨q, hz⟩
          · rw [hz, copy_neg]; exact w.property
          · rw [hz, copy_topPt]; exact z.property n hz
          · rw [hz, copy_ord]
            intro hmem
            exact w.property (parent_mem_ancestors_of_child hmem)⟩
      have hφ : Continuous φ :=
        ((continuous_copy w.val).comp continuous_subtype_val).subtype_mk _
      have ht := tendsto_topPt_of_continuous hD (f.continuous.comp hφ)
      refine (ht.congr fun n ↦ ?_).trans (by
        have : φ ⟨.neg, fun n h ↦ (topPt_ne_neg n h.symm).elim⟩ = w :=
          Subtype.ext (copy_neg w.val)
        rw [Function.comp_apply, this])
      by_cases hn : n ∈ D
      · simp only [Function.comp_apply, dite_eq_left hn]
        exact congrArg f (Subtype.ext (copy_topPt w.val n))
      · simp only [dite_eq_right hn]
    exact tendsto_nhds_unique (hlim x) (hlim y)
  have hSconn : IsPreconnected S := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have hDinf : D.Infinite := Set.infinite_of_finite_compl hDfin
  obtain ⟨n₁, hn₁⟩ := hDinf.nonempty
  obtain ⟨n₂, hn₂, hne⟩ := (hDinf.sdiff (Set.finite_singleton n₁)).nonempty
  have hsub : S.Subsingleton := hp S hSsub hSconn
  exact hne (apex_injective (hsub hn₂ hn₁))

/-! ### Inductive descendant hull helper -/

/-- The `k`-step descendant hull starting from `S₀`, expanding at each node `w` along
`step w ⊆ HalfCorkscrew`. -/
def hullStep (S₀ : Set (UltrafilterCorkscrewTree B))
    (step : UltrafilterCorkscrewTree B → Set HalfCorkscrew) :
    ℕ → Set (UltrafilterCorkscrewTree B)
  | 0 => S₀
  | k + 1 => hullStep S₀ step k ∪
      {x | ∃ w ∈ hullStep S₀ step k, ∃ p : HalfCorkscrew.Ord,
        p.val ∈ step w ∧ x = .child w p}

/-- The full `ω`-step descendant hull starting from `S₀`. -/
def descHull (S₀ : Set (UltrafilterCorkscrewTree B))
    (step : UltrafilterCorkscrewTree B → Set HalfCorkscrew) :
    Set (UltrafilterCorkscrewTree B) :=
  ⋃ k, hullStep S₀ step k

omit [TopologicalSpace B] in
/-- `S₀` is contained in `descHull S₀ step`. -/
theorem subset_descHull (S₀ : Set (UltrafilterCorkscrewTree B))
    (step : UltrafilterCorkscrewTree B → Set HalfCorkscrew) :
    S₀ ⊆ descHull S₀ step :=
  subset_iUnion (hullStep S₀ step) 0

omit [TopologicalSpace B] in
/-- Children of a node in `descHull S₀ step` along `step w` remain in `descHull S₀ step`. -/
theorem child_mem_descHull {S₀ : Set (UltrafilterCorkscrewTree B)}
    {step : UltrafilterCorkscrewTree B → Set HalfCorkscrew}
    {w : UltrafilterCorkscrewTree B} {p : HalfCorkscrew.Ord}
    (hw : w ∈ descHull S₀ step) (hp : p.val ∈ step w) :
    .child w p ∈ descHull S₀ step := by
  obtain ⟨k, hk⟩ := mem_iUnion.mp hw
  exact mem_iUnion.mpr ⟨k + 1, Or.inr ⟨w, hk, p, hp, rfl⟩⟩

omit [TopologicalSpace B] in
/-- Case decomposition for membership in `descHull S₀ step`. -/
theorem mem_descHull_cases {S₀ : Set (UltrafilterCorkscrewTree B)}
    {step : UltrafilterCorkscrewTree B → Set HalfCorkscrew}
    {x : UltrafilterCorkscrewTree B} (hx : x ∈ descHull S₀ step) :
    x ∈ S₀ ∨ ∃ w ∈ descHull S₀ step, ∃ p : HalfCorkscrew.Ord,
      p.val ∈ step w ∧ x = .child w p := by
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx
  induction k with
  | zero => exact Or.inl hk
  | succ k ih =>
    rcases hk with hk | ⟨w, hw, p, hp, rfl⟩
    · exact ih hk
    · exact Or.inr ⟨w, mem_iUnion.mpr ⟨k, hw⟩, p, hp, rfl⟩

omit [TopologicalSpace B] in
/-- `descHull S₀ step` never adds apexes outside `S₀`. -/
theorem apex_mem_descHull_iff {S₀ : Set (UltrafilterCorkscrewTree B)}
    {step : UltrafilterCorkscrewTree B → Set HalfCorkscrew} {n : ℕ} :
    .apex n ∈ descHull S₀ step ↔ .apex n ∈ S₀ := by
  constructor
  · intro h
    rcases mem_descHull_cases h with h0 | ⟨_, _, _, _, hEq⟩
    · exact h0
    · cases hEq
  · exact fun h ↦ subset_descHull S₀ step h

omit [TopologicalSpace B] in
/-- `descHull S₀ step` never adds base points outside `S₀`. -/
theorem base_mem_descHull_iff {S₀ : Set (UltrafilterCorkscrewTree B)}
    {step : UltrafilterCorkscrewTree B → Set HalfCorkscrew} {b : B} :
    .base b ∈ descHull S₀ step ↔ .base b ∈ S₀ := by
  constructor
  · intro h
    rcases mem_descHull_cases h with h0 | ⟨_, _, _, _, hEq⟩
    · exact h0
    · cases hEq
  · exact fun h ↦ subset_descHull S₀ step h

omit [TopologicalSpace B] in
/-- For a child node `.child w p`, membership in `descHull S₀ step` holds iff it is already in `S₀`
or `w ∈ descHull S₀ step ∧ p.val ∈ step w`. -/
theorem child_mem_descHull_iff {S₀ : Set (UltrafilterCorkscrewTree B)}
    {step : UltrafilterCorkscrewTree B → Set HalfCorkscrew}
    {w : UltrafilterCorkscrewTree B} {p : HalfCorkscrew.Ord} :
    .child w p ∈ descHull S₀ step ↔
      .child w p ∈ S₀ ∨ (w ∈ descHull S₀ step ∧ p.val ∈ step w) := by
  constructor
  · intro h
    rcases mem_descHull_cases h with h0 | ⟨w', hw', p', hp', hEq⟩
    · exact Or.inl h0
    · cases hEq
      exact Or.inr ⟨hw', hp'⟩
  · rintro (h0 | ⟨hw, hp⟩)
    · exact subset_descHull S₀ step h0
    · exact child_mem_descHull hw hp

omit [TopologicalSpace B] in
/-- If every element of `S₀` has depth `≥ d`, then every element of `descHull S₀ step` has
depth `≥ d`. -/
theorem depth_ge_of_mem_descHull {S₀ : Set (UltrafilterCorkscrewTree B)}
    {step : UltrafilterCorkscrewTree B → Set HalfCorkscrew} {d : ℕ}
    (hS₀ : ∀ x ∈ S₀, d ≤ x.depth) {x : UltrafilterCorkscrewTree B}
    (hx : x ∈ descHull S₀ step) : d ≤ x.depth := by
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx
  clear hx
  induction k generalizing x with
  | zero => exact hS₀ x hk
  | succ k ih =>
    rcases hk with hk | ⟨w, hw, p, _, rfl⟩
    · exact ih hk
    · exact (ih hw).trans (Nat.le_succ _)

/-! ### Biconnectedness (when `B` is totally disconnected) -/

/-- Separating a child node from any node of no greater depth inside `(apex '' B₀)ᶜ`. -/
private theorem exists_open_sep_child_compl_apex {B₀ : Set ℕ} (hB₀ : B₀ ∈ freeU)
    (w₀ : UltrafilterCorkscrewTree B) (p₀ : HalfCorkscrew.Ord)
    {v : UltrafilterCorkscrewTree B} (huv : .child w₀ p₀ ≠ v)
    (hdepth : v.depth ≤ w₀.depth + 1)
    (hvB₀ : v ∈ (apex '' B₀ : Set (UltrafilterCorkscrewTree B))ᶜ) :
    ∃ U V : Set (UltrafilterCorkscrewTree B),
      IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ (apex '' B₀)ᶜ ⊆ U ∪ V ∧
      .child w₀ p₀ ∈ U ∧ v ∈ V := by
  have hopen_target : IsOpen (({HalfCorkscrew.neg} ∪ topPts univ)ᶜ ∩
      (copy w₀ ⁻¹' {v})ᶜ) :=
    (isClosed_singleton.union (isClosed_topPts univ)).isOpen_compl.inter
      (isClosed_copy_preimage_singleton w₀ v).isOpen_compl
  have hp₀_mem : p₀.val ∈ ({HalfCorkscrew.neg} ∪ topPts univ)ᶜ ∩ (copy w₀ ⁻¹' {v})ᶜ := by
    refine ⟨?_, ?_⟩
    · rintro (h | ⟨n, _, hn⟩)
      · exact p₀.property.1 h
      · exact p₀.property.2 n hn.symm
    · intro hv
      rw [mem_preimage, copy_ord, mem_singleton_iff] at hv
      exact huv hv
  obtain ⟨O₀, hO₀, hp₀O₀, hO₀sub, _⟩ :=
    exists_isClopen_subset_of_ne_neg p₀.property.1 hopen_target hp₀_mem
  let S₀ : Set (UltrafilterCorkscrewTree B) :=
    {z | ∃ p : HalfCorkscrew.Ord, p.val ∈ O₀ ∧ z = .child w₀ p}
  let U : Set (UltrafilterCorkscrewTree B) := descHull S₀ (fun _ ↦ openLower B₀)
  let V : Set (UltrafilterCorkscrewTree B) := (apex '' B₀)ᶜ \ U
  have hUdepth : ∀ z ∈ U, w₀.depth + 1 ≤ z.depth :=
    fun z hz ↦ depth_ge_of_mem_descHull (by rintro _ ⟨_, _, rfl⟩; exact le_rfl) hz
  have hw₀U : w₀ ∉ U := fun h ↦ by have := hUdepth w₀ h; omega
  have hU_no_apex (n : ℕ) : .apex n ∉ U := fun h ↦ by
    have := hUdepth (.apex n) h; simp [depth] at this
  have hU_no_base (b : B) : .base b ∉ U := fun h ↦ by
    have := hUdepth (.base b) h; simp [depth] at this
  have hvU : v ∉ U := by
    intro hv
    rcases mem_descHull_cases hv with ⟨p, hpO₀, rfl⟩ | ⟨w, hw, p, _, rfl⟩
    · exact (hO₀sub hpO₀).2 (by rw [mem_preimage, copy_ord]; rfl)
    · have := hUdepth w hw
      simp only [depth] at hdepth
      omega
  have huU : .child w₀ p₀ ∈ U := subset_descHull S₀ _ ⟨p₀, hp₀O₀, rfl⟩
  have hvV : v ∈ V := ⟨hvB₀, hvU⟩
  have hUo : IsOpen U := by
    rw [isOpen_iff]
    refine ⟨?_, fun w ↦ ?_⟩
    · have : base ⁻¹' U = ∅ := by ext b; simp [hU_no_base]
      rw [this]; exact isOpen_empty
    · by_cases hw : w = w₀
      · subst hw
        have heq : copy w ⁻¹' U = O₀ := by
          ext z; rw [mem_copy_preimage]
          constructor
          · rintro (⟨_, hmem⟩ | ⟨n, _, hmem⟩ | ⟨p, rfl, hmem⟩)
            · exact (hw₀U hmem).elim
            · exact (hU_no_apex n hmem).elim
            · rw [child_mem_descHull_iff] at hmem
              rcases hmem with ⟨q, hqO₀, hq⟩ | ⟨hmem', _⟩
              · cases hq; exact hqO₀
              · exact (hw₀U hmem').elim
          · intro hz
            have hz_not_neg : z ≠ .neg := fun h ↦ (hO₀sub hz).1 (Or.inl h)
            have hz_not_top (n : ℕ) : z ≠ topPt n :=
              fun h ↦ (hO₀sub hz).1 (Or.inr ⟨n, trivial, h.symm⟩)
            exact Or.inr (Or.inr ⟨⟨z, hz_not_neg, hz_not_top⟩, rfl,
              subset_descHull S₀ _ ⟨⟨z, hz_not_neg, hz_not_top⟩, hz, rfl⟩⟩)
        rw [heq]; exact hO₀.2
      · by_cases hwU : w ∈ U
        · have heq : copy w ⁻¹' U = openLower B₀ := by
            ext z; rw [mem_copy_preimage]
            constructor
            · rintro (⟨rfl, _⟩ | ⟨n, _, hmem⟩ | ⟨p, rfl, hmem⟩)
              · exact neg_mem_openLower B₀
              · exact (hU_no_apex n hmem).elim
              · rw [child_mem_descHull_iff] at hmem
                rcases hmem with ⟨_, _, hEq⟩ | ⟨_, hpL⟩
                · cases hEq; exact (hw rfl).elim
                · exact hpL
            · intro hz
              rcases halfCorkscrew_cases z with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
              · exact Or.inl ⟨rfl, hwU⟩
              · exact (topPt_notMem_openLower B₀ n hz).elim
              · exact Or.inr (Or.inr ⟨p, rfl, child_mem_descHull hwU hz⟩)
          rw [heq]; exact isOpen_openLower hB₀
        · have heq : copy w ⁻¹' U = ∅ := by
            ext z; rw [mem_copy_preimage, mem_empty_iff_false, iff_false]
            rintro (⟨_, hmem⟩ | ⟨n, _, hmem⟩ | ⟨p, _, hmem⟩)
            · exact hwU hmem
            · exact hU_no_apex n hmem
            · rw [child_mem_descHull_iff] at hmem
              rcases hmem with ⟨_, _, hEq⟩ | ⟨hmem', _⟩
              · cases hEq; exact hw rfl
              · exact hwU hmem'
          rw [heq]; exact isOpen_empty
  have hVo : IsOpen V := by
    rw [isOpen_iff]
    refine ⟨?_, fun w ↦ ?_⟩
    · have : base ⁻¹' V = univ := by
        ext b
        simp only [mem_preimage, V, Set.mem_sdiff, mem_compl_iff, mem_image, mem_univ, iff_true]
        refine ⟨?_, hU_no_base b⟩
        rintro ⟨_, _, hEq⟩; cases hEq
      rw [this]; exact isOpen_univ
    · by_cases hw : w = w₀
      · subst hw
        have heq : copy w ⁻¹' V = (copy w ⁻¹' (apex '' B₀))ᶜ ∩ O₀ᶜ := by
          ext z
          simp only [V, preimage_sdiff, preimage_compl, Set.mem_sdiff, mem_compl_iff, mem_inter_iff]
          have hpreU : z ∈ copy w ⁻¹' U ↔ z ∈ O₀ := by
            rw [mem_copy_preimage]
            constructor
            · rintro (⟨_, hmem⟩ | ⟨n, _, hmem⟩ | ⟨p, rfl, hmem⟩)
              · exact (hw₀U hmem).elim
              · exact (hU_no_apex n hmem).elim
              · rw [child_mem_descHull_iff] at hmem
                rcases hmem with ⟨q, hqO₀, hq⟩ | ⟨hmem', _⟩
                · cases hq; exact hqO₀
                · exact (hw₀U hmem').elim
            · intro hz
              have hz_not_neg : z ≠ .neg := fun h ↦ (hO₀sub hz).1 (Or.inl h)
              have hz_not_top (n : ℕ) : z ≠ topPt n :=
                fun h ↦ (hO₀sub hz).1 (Or.inr ⟨n, trivial, h.symm⟩)
              exact Or.inr (Or.inr ⟨⟨z, hz_not_neg, hz_not_top⟩, rfl,
                subset_descHull S₀ _ ⟨⟨z, hz_not_neg, hz_not_top⟩, hz, rfl⟩⟩)
          rw [hpreU]
        rw [heq]
        exact (isClosed_copy_preimage_apex_image w B₀).isOpen_compl.inter hO₀.1.isOpen_compl
      · by_cases hwU : w ∈ U
        · have heq : copy w ⁻¹' V = openUpper B₀ := by
            ext z; rw [mem_copy_preimage]
            constructor
            · rintro (⟨_, hmem⟩ | ⟨n, rfl, hmem⟩ | ⟨p, rfl, hmem⟩)
              · exact (hmem.2 hwU).elim
              · have hnB₀ : n ∉ B₀ := fun h ↦ hmem.1 ⟨n, h, rfl⟩
                exact ⟨UltrafilterPlank.mkNat ∞ n, hnB₀, rfl⟩
              · have hpnotL : p.val ∉ openLower B₀ := fun h ↦ hmem.2 (child_mem_descHull hwU h)
                have hmem_union : p.val ∈ openLower B₀ ∪ openUpper B₀ := by
                  rw [openLower_union_openUpper]
                  rintro ⟨n, _, hn⟩; exact p.property.2 n hn.symm
                exact hmem_union.resolve_left hpnotL
            · intro hz
              rcases halfCorkscrew_cases z with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
              · exact (disjoint_left.mp (disjoint_openLower_openUpper B₀)
                  (neg_mem_openLower B₀) hz).elim
              · refine Or.inr (Or.inl ⟨n, rfl, ?_, hU_no_apex n⟩)
                rintro ⟨m, hmB₀, hmn⟩
                have hmem_compl : topPt n ∈ (topPts B₀)ᶜ :=
                  openLower_union_openUpper B₀ ▸ Or.inr hz
                exact hmem_compl ⟨m, hmB₀, congrArg topPt (apex_injective hmn)⟩
              · refine Or.inr (Or.inr ⟨p, rfl, (fun ⟨_, _, hEq⟩ ↦ by cases hEq), ?_⟩)
                intro hmem
                rw [child_mem_descHull_iff] at hmem
                rcases hmem with ⟨_, _, hEq⟩ | ⟨_, hpL⟩
                · cases hEq; exact hw rfl
                · exact disjoint_left.mp (disjoint_openLower_openUpper B₀) hpL hz
          rw [heq]; exact isOpen_openUpper hB₀
        · have heq : copy w ⁻¹' V = (copy w ⁻¹' (apex '' B₀))ᶜ := by
            ext z
            simp only [V, preimage_sdiff, preimage_compl, Set.mem_sdiff, mem_compl_iff,
              and_iff_left_iff_imp]
            intro _ hmem
            rw [mem_copy_preimage] at hmem
            rcases hmem with ⟨_, h⟩ | ⟨n, _, h⟩ | ⟨p, _, h⟩
            · exact hwU h
            · exact hU_no_apex n h
            · rw [child_mem_descHull_iff] at h
              rcases h with ⟨_, _, hEq⟩ | ⟨h', _⟩
              · cases hEq; exact hw rfl
              · exact hwU h'
          rw [heq]; exact (isClosed_copy_preimage_apex_image w B₀).isOpen_compl
  refine ⟨U, V, hUo, hVo, disjoint_sdiff_self_right, fun z hz ↦ ?_, huU, hvV⟩
  by_cases h : z ∈ U
  · exact Or.inl h
  · exact Or.inr ⟨hz, h⟩

/-- Separating an apex `.apex m` (`m ∉ B₀`) from any depth-`0` node inside `(apex '' B₀)ᶜ`. -/
private theorem exists_open_sep_apex_compl_apex {B₀ : Set ℕ} (hB₀ : B₀ ∈ freeU)
    {m : ℕ} (hmB₀ : m ∉ B₀) {v : UltrafilterCorkscrewTree B} (huv : .apex m ≠ v)
    (hdepth : v.depth ≤ 0) (hvB₀ : v ∈ (apex '' B₀ : Set (UltrafilterCorkscrewTree B))ᶜ) :
    ∃ U V : Set (UltrafilterCorkscrewTree B),
      IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ (apex '' B₀)ᶜ ⊆ U ∪ V ∧
      .apex m ∈ U ∧ v ∈ V := by
  let S₀ : Set (UltrafilterCorkscrewTree B) :=
    {.apex m} ∪ {z | ∃ w : UltrafilterCorkscrewTree B, ∃ p : HalfCorkscrew.Ord,
      p.val ∈ slice m Option.none ∧ z = .child w p}
  let U : Set (UltrafilterCorkscrewTree B) := descHull S₀ (fun _ ↦ openLower B₀)
  let V : Set (UltrafilterCorkscrewTree B) := (apex '' B₀)ᶜ \ U
  have hU_apex (n : ℕ) : .apex n ∈ U ↔ n = m := by
    rw [apex_mem_descHull_iff]
    simp only [S₀, mem_union, mem_singleton_iff, mem_ofPred_eq]
    constructor
    · rintro (h | ⟨_, _, _, h⟩)
      · exact apex_injective h
      · cases h
    · rintro rfl; exact Or.inl rfl
  have hU_no_base (b : B) : .base b ∉ U := by
    rw [base_mem_descHull_iff]
    rintro (h | ⟨_, _, _, h⟩) <;> cases h
  have hvU : v ∉ U := by
    cases v with
    | apex n => intro h; exact huv (congrArg apex ((hU_apex n).mp h).symm)
    | base b => exact hU_no_base b
    | child w p => simp only [depth] at hdepth; omega
  have huU : .apex m ∈ U := (hU_apex m).mpr rfl
  have hvV : v ∈ V := ⟨hvB₀, hvU⟩
  have hUo : IsOpen U := by
    rw [isOpen_iff]
    refine ⟨?_, fun w ↦ ?_⟩
    · have : base ⁻¹' U = ∅ := by ext b; simp [hU_no_base]
      rw [this]; exact isOpen_empty
    · by_cases hwU : w ∈ U
      · have heq : copy w ⁻¹' U = slice m Option.none ∪ openLower B₀ := by
          ext z; rw [mem_copy_preimage, mem_union]
          constructor
          · rintro (⟨rfl, _⟩ | ⟨n, rfl, hnU⟩ | ⟨p, rfl, hpU⟩)
            · exact Or.inr (neg_mem_openLower B₀)
            · rw [(hU_apex n).mp hnU]; exact Or.inl (topPt_mem_slice m Option.none)
            · rw [child_mem_descHull_iff] at hpU
              rcases hpU with (h | ⟨_, _, hp'S, hEq⟩) | ⟨_, hpL⟩
              · cases h
              · cases hEq; exact Or.inl hp'S
              · exact Or.inr hpL
          · rintro (hz | hz)
            · rcases halfCorkscrew_cases z with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
              · exact (neg_notMem_slice m Option.none hz).elim
              · rw [(topPt_mem_slice_iff m n Option.none).mp hz]
                exact Or.inr (Or.inl ⟨m, rfl, huU⟩)
              · exact Or.inr (Or.inr ⟨p, rfl, subset_descHull S₀ _ (Or.inr ⟨w, p, hz, rfl⟩)⟩)
            · rcases halfCorkscrew_cases z with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
              · exact Or.inl ⟨rfl, hwU⟩
              · exact (topPt_notMem_openLower B₀ n hz).elim
              · exact Or.inr (Or.inr ⟨p, rfl, child_mem_descHull hwU hz⟩)
        rw [heq]; exact (isClopen_slice m Option.none).2.union (isOpen_openLower hB₀)
      · have heq : copy w ⁻¹' U = slice m Option.none := by
          ext z; rw [mem_copy_preimage]
          constructor
          · rintro (⟨_, h⟩ | ⟨n, rfl, hnU⟩ | ⟨p, rfl, hpU⟩)
            · exact (hwU h).elim
            · rw [(hU_apex n).mp hnU]; exact topPt_mem_slice m Option.none
            · rw [child_mem_descHull_iff] at hpU
              rcases hpU with (h | ⟨_, _, hp'S, hEq⟩) | ⟨h', _⟩
              · cases h
              · cases hEq; exact hp'S
              · exact (hwU h').elim
          · intro hz
            rcases halfCorkscrew_cases z with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
            · exact (neg_notMem_slice m Option.none hz).elim
            · rw [(topPt_mem_slice_iff m n Option.none).mp hz]
              exact Or.inr (Or.inl ⟨m, rfl, huU⟩)
            · exact Or.inr (Or.inr ⟨p, rfl, subset_descHull S₀ _ (Or.inr ⟨w, p, hz, rfl⟩)⟩)
        rw [heq]; exact (isClopen_slice m Option.none).2
  have hVo : IsOpen V := by
    rw [isOpen_iff]
    refine ⟨?_, fun w ↦ ?_⟩
    · have : base ⁻¹' V = univ := by
        ext b
        simp only [mem_preimage, V, Set.mem_sdiff, mem_compl_iff, mem_image, mem_univ, iff_true]
        refine ⟨?_, hU_no_base b⟩
        rintro ⟨_, _, hEq⟩; cases hEq
      rw [this]; exact isOpen_univ
    · by_cases hwU : w ∈ U
      · have heq : copy w ⁻¹' V = openUpper B₀ \ slice m Option.none := by
          ext z; rw [mem_copy_preimage, Set.mem_sdiff]
          constructor
          · rintro (⟨_, hmem⟩ | ⟨n, rfl, hmem⟩ | ⟨p, rfl, hmem⟩)
            · exact (hmem.2 hwU).elim
            · have hnB₀ : n ∉ B₀ := fun h ↦ hmem.1 ⟨n, h, rfl⟩
              have hnm : n ≠ m := fun h ↦ hmem.2 ((hU_apex n).mpr h)
              exact ⟨⟨UltrafilterPlank.mkNat ∞ n, hnB₀, rfl⟩,
                fun hs ↦ hnm ((topPt_mem_slice_iff m n Option.none).mp hs)⟩
            · have hpnotL : p.val ∉ openLower B₀ := fun h ↦ hmem.2 (child_mem_descHull hwU h)
              have hpnotS : p.val ∉ slice m Option.none :=
                fun h ↦ hmem.2 (subset_descHull S₀ _ (Or.inr ⟨w, p, h, rfl⟩))
              have hmem_union : p.val ∈ openLower B₀ ∪ openUpper B₀ := by
                rw [openLower_union_openUpper]
                rintro ⟨n, _, hn⟩; exact p.property.2 n hn.symm
              exact ⟨hmem_union.resolve_left hpnotL, hpnotS⟩
          · rintro ⟨hzU, hzS⟩
            rcases halfCorkscrew_cases z with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
            · exact (disjoint_left.mp (disjoint_openLower_openUpper B₀)
                (neg_mem_openLower B₀) hzU).elim
            · refine Or.inr (Or.inl ⟨n, rfl, ?_, fun h ↦ hzS ((hU_apex n).mp h ▸
                topPt_mem_slice m Option.none)⟩)
              rintro ⟨k, hkB₀, hkn⟩
              have hmem_compl : topPt n ∈ (topPts B₀)ᶜ :=
                openLower_union_openUpper B₀ ▸ Or.inr hzU
              exact hmem_compl ⟨k, hkB₀, congrArg topPt (apex_injective hkn)⟩
            · refine Or.inr (Or.inr ⟨p, rfl, (fun ⟨_, _, hEq⟩ ↦ by cases hEq), ?_⟩)
              intro hmem
              rw [child_mem_descHull_iff] at hmem
              rcases hmem with (h | ⟨_, _, hpS, hEq⟩) | ⟨_, hpL⟩
              · cases h
              · cases hEq; exact hzS hpS
              · exact disjoint_left.mp (disjoint_openLower_openUpper B₀) hpL hzU
        rw [heq]; exact (isOpen_openUpper hB₀).sdiff (isClopen_slice m Option.none).1
      · have heq : copy w ⁻¹' V = (copy w ⁻¹' (apex '' B₀))ᶜ \ slice m Option.none := by
          ext z
          simp only [V, preimage_sdiff, preimage_compl, Set.mem_sdiff, mem_compl_iff]
          have hpreU : z ∈ copy w ⁻¹' U ↔ z ∈ slice m Option.none := by
            rw [mem_copy_preimage]
            constructor
            · rintro (⟨_, h⟩ | ⟨n, rfl, hnU⟩ | ⟨p, rfl, hpU⟩)
              · exact (hwU h).elim
              · rw [(hU_apex n).mp hnU]; exact topPt_mem_slice m Option.none
              · rw [child_mem_descHull_iff] at hpU
                rcases hpU with (h | ⟨_, _, hpS, hEq⟩) | ⟨h', _⟩
                · cases h
                · cases hEq; exact hpS
                · exact (hwU h').elim
            · intro hz
              rcases halfCorkscrew_cases z with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
              · exact (neg_notMem_slice m Option.none hz).elim
              · rw [(topPt_mem_slice_iff m n Option.none).mp hz]
                exact Or.inr (Or.inl ⟨m, rfl, huU⟩)
              · exact Or.inr (Or.inr ⟨p, rfl, subset_descHull S₀ _ (Or.inr ⟨w, p, hz, rfl⟩)⟩)
          rw [hpreU]
        rw [heq]
        exact (isClosed_copy_preimage_apex_image w B₀).isOpen_compl.sdiff
          (isClopen_slice m Option.none).1
  refine ⟨U, V, hUo, hVo, disjoint_sdiff_self_right, fun z hz ↦ ?_, huU, hvV⟩
  by_cases h : z ∈ U
  · exact Or.inl h
  · exact Or.inr ⟨hz, h⟩

/-- Deleting `apex '' B₀` (for any `B₀ ∈ freeU`) leaves a totally disconnected subspace whenever
`B` is totally disconnected. -/
theorem isTotallyDisconnected_compl_apex [TotallyDisconnectedSpace B]
    {B₀ : Set ℕ} (hB₀ : B₀ ∈ freeU) :
    IsTotallyDisconnected (apex '' B₀ : Set (UltrafilterCorkscrewTree B))ᶜ := by
  intro C hCsub hCconn x hx y hy
  by_contra hne
  have hsep_of_nonbase {u v : UltrafilterCorkscrewTree B} (huv : u ≠ v)
      (huC : u ∈ C) (hvC : v ∈ C)
      (hdepth : v.depth ≤ u.depth) (hnonbase : ∀ b : B, u ≠ .base b) : False := by
    have hcontra_open {U V : Set (UltrafilterCorkscrewTree B)} (hUo : IsOpen U) (hVo : IsOpen V)
        (hdisj : Disjoint U V) (hcov : (apex '' B₀)ᶜ ⊆ U ∪ V) (huU : u ∈ U) (hvV : v ∈ V) :
        False := by
      obtain ⟨z, _, hzU, hzV⟩ := hCconn U V hUo hVo (hCsub.trans hcov) ⟨u, huC, huU⟩ ⟨v, hvC, hvV⟩
      exact disjoint_left.mp hdisj hzU hzV
    cases u with
    | base b => exact (hnonbase b rfl).elim
    | child w₀ p₀ =>
      obtain ⟨U, V, hUo, hVo, hdisj, hcov, huU, hvV⟩ :=
        exists_open_sep_child_compl_apex hB₀ w₀ p₀ huv hdepth (hCsub hvC)
      exact hcontra_open hUo hVo hdisj hcov huU hvV
    | apex m =>
      have hmB₀ : m ∉ B₀ := fun hm ↦ hCsub huC ⟨m, hm, rfl⟩
      obtain ⟨U, V, hUo, hVo, hdisj, hcov, huU, hvV⟩ :=
        exists_open_sep_apex_compl_apex hB₀ hmB₀ huv hdepth (hCsub hvC)
      exact hcontra_open hUo hVo hdisj hcov huU hvV
  have hC_base : C ⊆ range (base (B := B)) := by
    intro z hzC
    by_contra hznot
    have hnonb : ∀ b : B, z ≠ .base b := fun b hb ↦ hznot ⟨b, hb.symm⟩
    have ⟨w, hwC, hzw⟩ : ∃ w ∈ C, z ≠ w := by
      by_cases hzx : z = x
      · exact ⟨y, hy, hzx ▸ hne⟩
      · exact ⟨x, hx, hzx⟩
    by_cases hle : w.depth ≤ z.depth
    · exact hsep_of_nonbase hzw hzC hwC hle hnonb
    · have hwnonb : ∀ b : B, w ≠ .base b := by
        rintro b rfl; simp [depth] at hle
      exact hsep_of_nonbase hzw.symm hwC hzC (Nat.le_of_not_ge hle) hwnonb
  obtain ⟨bx, rfl⟩ := hC_base hx
  obtain ⟨by_, rfl⟩ := hC_base hy
  have hpre : IsPreconnected (base ⁻¹' C) := by
    rw [← isClosedEmbedding_base.isInducing.isPreconnected_image,
      image_preimage_eq_of_subset hC_base]
    exact hCconn
  have hbxby : bx = by_ :=
    TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _) hpre hx hy
  exact hne (congrArg base hbxby)

/-- `UltrafilterCorkscrewTree B` is biconnected whenever `B` is totally disconnected. -/
theorem biconnectedSpace [TotallyDisconnectedSpace B] :
    BiconnectedSpace (UltrafilterCorkscrewTree B) := by
  let : PreconnectedSpace (UltrafilterCorkscrewTree B) :=
    stronglyConnectedSpace.preconnectedSpace
  refine ⟨fun S T hS hT hdisj _ ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hSn, hTn⟩
  have hmemU {P : Set (UltrafilterCorkscrewTree B)} (hP : IsPreconnected P)
      (hPn : ¬P.Subsingleton) : {n : ℕ | .apex n ∈ P} ∈ freeU := by
    by_contra hnotmem
    have hcompl : {n : ℕ | .apex n ∉ P} ∈ freeU := by
      have := (Ultrafilter.mem_or_compl_mem freeU {n : ℕ | .apex n ∈ P}).resolve_left hnotmem
      exact this
    have hPsub : P ⊆ (apex '' {n : ℕ | .apex n ∉ P} : Set (UltrafilterCorkscrewTree B))ᶜ := by
      rintro z hz ⟨n, hn, rfl⟩
      exact hn hz
    exact hPn (isTotallyDisconnected_compl_apex hcompl P hPsub hP)
  have hSU : {n : ℕ | .apex n ∈ S} ∈ freeU := hmemU hS hSn.not_subsingleton
  have hTU : {n : ℕ | .apex n ∈ T} ∈ freeU := hmemU hT hTn.not_subsingleton
  obtain ⟨n, hnS, hnT⟩ := freeU.nonempty_of_mem (freeU.inter_mem hSU hTU)
  exact disjoint_left.mp hdisj hnS hnT

/-! ### Separation transfers (`T2Space`, `T25Space`, `RegularSpace`) -/

/-- Choosing a safe tail level `N w ≥ 2` for every node `w ∉ F` avoiding a closed set `F`. -/
private theorem exists_safe_tail_fn {F : Set (UltrafilterCorkscrewTree B)} (hFc : IsClosed F) :
    ∃ N : UltrafilterCorkscrewTree B → ℕ,
      (∀ w, 2 ≤ N w) ∧ (∀ w, w ∉ F → tail (N w) ⊆ copy w ⁻¹' Fᶜ) := by
  have hN_ex (w : UltrafilterCorkscrewTree B) (hw : w ∉ F) :
      ∃ N : ℕ, 2 ≤ N ∧ tail N ⊆ copy w ⁻¹' Fᶜ := by
    have hopen : IsOpen (copy w ⁻¹' Fᶜ) := (hFc.isOpen_compl).preimage (continuous_copy w)
    have hneg : HalfCorkscrew.neg ∈ copy w ⁻¹' Fᶜ := by
      rw [mem_preimage, copy_neg]; exact hw
    exact exists_tail_subset_of_isOpen hopen hneg
  classical
  refine ⟨fun w ↦ if hw : w ∉ F then (hN_ex w hw).choose else 2, fun w ↦ ?_, fun w hw ↦ ?_⟩
  · by_cases hw : w ∉ F
    · dsimp only; rw [dite_eq_left hw]; exact (hN_ex w hw).choose_spec.1
    · dsimp only; rw [dite_eq_right hw]
  · dsimp only; rw [dite_eq_left hw]; exact (hN_ex w hw).choose_spec.2

/-- Separating a child node `.child w₀ p₀ ∉ F` from a closed set `F`. -/
private theorem exists_open_closed_sep_child {F : Set (UltrafilterCorkscrewTree B)}
    (hFc : IsClosed F)
    (w₀ : UltrafilterCorkscrewTree B) (p₀ : HalfCorkscrew.Ord) (hxF : .child w₀ p₀ ∉ F) :
    ∃ U K : Set (UltrafilterCorkscrewTree B),
      IsOpen U ∧ IsClosed K ∧ .child w₀ p₀ ∈ U ∧ U ⊆ K ∧ Disjoint K F ∧
      Disjoint K (range base) := by
  obtain ⟨N, hN_ge, hN_sub⟩ := exists_safe_tail_fn hFc
  have hopen_target : IsOpen (copy w₀ ⁻¹' Fᶜ ∩ ({HalfCorkscrew.neg} ∪ topPts univ)ᶜ) :=
    ((hFc.isOpen_compl).preimage (continuous_copy w₀)).inter
      (isClosed_singleton.union (isClosed_topPts univ)).isOpen_compl
  have hp₀_mem : p₀.val ∈ copy w₀ ⁻¹' Fᶜ ∩ ({HalfCorkscrew.neg} ∪ topPts univ)ᶜ := by
    refine ⟨by rw [mem_preimage, copy_ord]; exact hxF, ?_⟩
    rintro (h | ⟨n, _, hn⟩)
    · exact p₀.property.1 h
    · exact p₀.property.2 n hn.symm
  obtain ⟨O₀, hO₀, hp₀O₀, hO₀sub, _⟩ :=
    exists_isClopen_subset_of_ne_neg p₀.property.1 hopen_target hp₀_mem
  let S₀ : Set (UltrafilterCorkscrewTree B) :=
    {z | ∃ p : HalfCorkscrew.Ord, p.val ∈ O₀ ∧ z = .child w₀ p}
  let U : Set (UltrafilterCorkscrewTree B) := descHull S₀ (fun w ↦ openTail (N w + 2))
  let K : Set (UltrafilterCorkscrewTree B) :=
    U ∪ {z | ∃ w ∈ U, ∃ p : HalfCorkscrew.Ord, p.val ∈ tail (N w + 2) ∧ z = .child w p}
  have hUdepth : ∀ z ∈ U, w₀.depth + 1 ≤ z.depth :=
    fun z hz ↦ depth_ge_of_mem_descHull (by rintro _ ⟨_, _, rfl⟩; exact le_rfl) hz
  have hKdepth : ∀ z ∈ K, w₀.depth + 1 ≤ z.depth := by
    rintro z (hz | ⟨w, hw, p, _, rfl⟩)
    · exact hUdepth z hz
    · exact (hUdepth w hw).trans (Nat.le_succ _)
  have hw₀U : w₀ ∉ U := fun h ↦ by have := hUdepth w₀ h; omega
  have hw₀K : w₀ ∉ K := fun h ↦ by have := hKdepth w₀ h; omega
  have hK_no_apex (n : ℕ) : .apex n ∉ K := fun h ↦ by
    have := hKdepth (.apex n) h; simp [depth] at this
  have hK_no_base (b : B) : .base b ∉ K := fun h ↦ by
    have := hKdepth (.base b) h; simp [depth] at this
  have hU_sub_Fc : U ⊆ Fᶜ := by
    intro z hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    clear hz
    induction k generalizing z with
    | zero =>
      rcases hk with ⟨p, hpO₀, rfl⟩
      have := (hO₀sub hpO₀).1
      rwa [mem_preimage, copy_ord] at this
    | succ k ih =>
      rcases hk with hk | ⟨w, hw, p, hp, rfl⟩
      · exact ih hk
      · have hwF : w ∉ F := ih hw
        have hsub : openTail (N w + 2) ⊆ tail (N w) :=
          (openTail_subset_tail _).trans
            ((tail_add_two_subset_openTail (N w)).trans (openTail_subset_tail (N w)))
        have := hN_sub w hwF (hsub hp)
        rwa [mem_preimage, copy_ord] at this
  have hK_sub_Fc : K ⊆ Fᶜ := by
    rintro z (hz | ⟨w, hw, p, hp, rfl⟩)
    · exact hU_sub_Fc hz
    · have hwF : w ∉ F := hU_sub_Fc hw
      have hsub : tail (N w + 2) ⊆ tail (N w) :=
        (tail_add_two_subset_openTail (N w)).trans (openTail_subset_tail (N w))
      have := hN_sub w hwF (hsub hp)
      rwa [mem_preimage, copy_ord] at this
  have hUo : IsOpen U := by
    rw [isOpen_iff]
    refine ⟨?_, fun w ↦ ?_⟩
    · have : base ⁻¹' U = ∅ := by
        ext b; simp only [mem_preimage, mem_empty_iff_false, iff_false]
        exact fun h ↦ hK_no_base b (Or.inl h)
      rw [this]; exact isOpen_empty
    · by_cases hw : w = w₀
      · subst hw
        have heq : copy w ⁻¹' U = O₀ := by
          ext z; rw [mem_copy_preimage]
          constructor
          · rintro (⟨_, h⟩ | ⟨n, _, h⟩ | ⟨p, rfl, h⟩)
            · exact (hw₀U h).elim
            · exact (hK_no_apex n (Or.inl h)).elim
            · rw [child_mem_descHull_iff] at h
              rcases h with ⟨q, hqO₀, hq⟩ | ⟨h', _⟩
              · cases hq; exact hqO₀
              · exact (hw₀U h').elim
          · intro hz
            have h1 : z ≠ .neg := fun h ↦ (hO₀sub hz).2 (Or.inl h)
            have h2 (n : ℕ) : z ≠ topPt n := fun h ↦ (hO₀sub hz).2 (Or.inr ⟨n, trivial, h.symm⟩)
            exact Or.inr (Or.inr ⟨⟨z, h1, h2⟩, rfl,
              subset_descHull S₀ _ ⟨⟨z, h1, h2⟩, hz, rfl⟩⟩)
        rw [heq]; exact hO₀.2
      · by_cases hwU : w ∈ U
        · have heq : copy w ⁻¹' U = openTail (N w + 2) := by
            ext z; rw [mem_copy_preimage]
            constructor
            · rintro (⟨rfl, _⟩ | ⟨n, _, h⟩ | ⟨p, rfl, h⟩)
              · exact neg_mem_openTail _
              · exact (hK_no_apex n (Or.inl h)).elim
              · rw [child_mem_descHull_iff] at h
                rcases h with ⟨_, _, hEq⟩ | ⟨_, hp⟩
                · cases hEq; exact (hw rfl).elim
                · exact hp
            · intro hz
              rcases halfCorkscrew_cases z with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
              · exact Or.inl ⟨rfl, hwU⟩
              · exact (topPt_notMem_tail (by have := hN_ge w; omega) n
                  (openTail_subset_tail _ hz)).elim
              · exact Or.inr (Or.inr ⟨p, rfl, child_mem_descHull hwU hz⟩)
          rw [heq]; exact isOpen_openTail _
        · have heq : copy w ⁻¹' U = ∅ := by
            ext z; rw [mem_copy_preimage, mem_empty_iff_false, iff_false]
            rintro (⟨_, h⟩ | ⟨n, _, h⟩ | ⟨p, _, h⟩)
            · exact hwU h
            · exact hK_no_apex n (Or.inl h)
            · rw [child_mem_descHull_iff] at h
              rcases h with ⟨_, _, hEq⟩ | ⟨h', _⟩
              · cases hEq; exact hw rfl
              · exact hwU h'
          rw [heq]; exact isOpen_empty
  have hKc : IsClosed K := by
    rw [isClosed_iff]
    refine ⟨?_, fun w ↦ ?_⟩
    · have : base ⁻¹' K = ∅ := by ext b; simp [hK_no_base]
      rw [this]; exact isClosed_empty
    · by_cases hw : w = w₀
      · subst hw
        have heq : copy w ⁻¹' K = O₀ := by
          ext z; rw [mem_copy_preimage]
          constructor
          · rintro (⟨_, h⟩ | ⟨n, _, h⟩ | ⟨p, rfl, h⟩)
            · exact (hw₀K h).elim
            · exact (hK_no_apex n h).elim
            · rcases h with hU | ⟨w', hw', p', _, hEq⟩
              · rw [child_mem_descHull_iff] at hU
                rcases hU with ⟨q, hqO₀, hq⟩ | ⟨h', _⟩
                · cases hq; exact hqO₀
                · exact (hw₀U h').elim
              · cases hEq; exact (hw₀U hw').elim
          · intro hz
            have h1 : z ≠ .neg := fun h ↦ (hO₀sub hz).2 (Or.inl h)
            have h2 (n : ℕ) : z ≠ topPt n := fun h ↦ (hO₀sub hz).2 (Or.inr ⟨n, trivial, h.symm⟩)
            exact Or.inr (Or.inr ⟨⟨z, h1, h2⟩, rfl,
              Or.inl (subset_descHull S₀ _ ⟨⟨z, h1, h2⟩, hz, rfl⟩)⟩)
        rw [heq]; exact hO₀.1
      · by_cases hwU : w ∈ U
        · have heq : copy w ⁻¹' K = tail (N w + 2) := by
            ext z; rw [mem_copy_preimage]
            constructor
            · rintro (⟨rfl, _⟩ | ⟨n, _, h⟩ | ⟨p, rfl, h⟩)
              · exact Or.inl rfl
              · exact (hK_no_apex n h).elim
              · rcases h with hU | ⟨w', _, p', hp', hEq⟩
                · rw [child_mem_descHull_iff] at hU
                  rcases hU with ⟨_, _, hEq⟩ | ⟨_, hp⟩
                  · cases hEq; exact (hw rfl).elim
                  · exact openTail_subset_tail _ hp
                · cases hEq; exact hp'
            · intro hz
              rcases halfCorkscrew_cases z with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
              · exact Or.inl ⟨rfl, Or.inl hwU⟩
              · exact (topPt_notMem_tail (by have := hN_ge w; omega) n hz).elim
              · exact Or.inr (Or.inr ⟨p, rfl, Or.inr ⟨w, hwU, p, hz, rfl⟩⟩)
          rw [heq]; exact isClosed_tail _
        · by_cases hwK : w ∈ K
          · have heq : copy w ⁻¹' K = {HalfCorkscrew.neg} := by
              ext z; rw [mem_copy_preimage, mem_singleton_iff]
              constructor
              · rintro (⟨rfl, _⟩ | ⟨n, _, h⟩ | ⟨p, _, h⟩)
                · rfl
                · exact (hK_no_apex n h).elim
                · rcases h with hU | ⟨w', hw', _, _, hEq⟩
                  · rw [child_mem_descHull_iff] at hU
                    rcases hU with ⟨_, _, hEq⟩ | ⟨h', _⟩
                    · cases hEq; exact (hw rfl).elim
                    · exact (hwU h').elim
                  · cases hEq; exact (hwU hw').elim
              · rintro rfl; exact Or.inl ⟨rfl, hwK⟩
            rw [heq]; exact isClosed_singleton
          · have heq : copy w ⁻¹' K = ∅ := by
              ext z; rw [mem_copy_preimage, mem_empty_iff_false, iff_false]
              rintro (⟨_, h⟩ | ⟨n, _, h⟩ | ⟨p, _, h⟩)
              · exact hwK h
              · exact hK_no_apex n h
              · rcases h with hU | ⟨w', hw', _, _, hEq⟩
                · rw [child_mem_descHull_iff] at hU
                  rcases hU with ⟨_, _, hEq⟩ | ⟨h', _⟩
                  · cases hEq; exact hw rfl
                  · exact hwU h'
                · cases hEq; exact hwU hw'
            rw [heq]; exact isClosed_empty
  refine ⟨U, K, hUo, hKc, subset_descHull S₀ _ ⟨p₀, hp₀O₀, rfl⟩, subset_union_left,
    disjoint_right.mpr (fun z hzF hzK ↦ hK_sub_Fc hzK hzF), ?_⟩
  refine disjoint_right.mpr ?_
  rintro _ ⟨b, rfl⟩ h
  exact hK_no_base b h

/-- Separating an apex `.apex m ∉ F` from a closed set `F`. -/
private theorem exists_open_closed_sep_apex {F : Set (UltrafilterCorkscrewTree B)}
    (hFc : IsClosed F)
    (m : ℕ) (hxF : .apex m ∉ F) :
    ∃ U K : Set (UltrafilterCorkscrewTree B),
      IsOpen U ∧ IsClosed K ∧ .apex m ∈ U ∧ U ⊆ K ∧ Disjoint K F ∧
      Disjoint K (range base) := by
  obtain ⟨N, hN_ge, hN_sub⟩ := exists_safe_tail_fn hFc
  have hb_ex (w : UltrafilterCorkscrewTree B) :
      ∃ b : OmegaOne, slice m (Option.some b) ⊆ copy w ⁻¹' Fᶜ := by
    have hopen : IsOpen (copy w ⁻¹' Fᶜ) := (hFc.isOpen_compl).preimage (continuous_copy w)
    have htop : topPt m ∈ copy w ⁻¹' Fᶜ := by
      rw [mem_preimage, copy_topPt]; exact hxF
    exact exists_slice_subset_of_isOpen hopen htop
  let b (w : UltrafilterCorkscrewTree B) : OmegaOne := (hb_ex w).choose
  have hb_sub (w : UltrafilterCorkscrewTree B) :
      slice m (Option.some (b w)) ⊆ copy w ⁻¹' Fᶜ := (hb_ex w).choose_spec
  let S₀ : Set (UltrafilterCorkscrewTree B) :=
    {.apex m} ∪ {z | ∃ w : UltrafilterCorkscrewTree B, ∃ p : HalfCorkscrew.Ord,
      p.val ∈ slice m (Option.some (b w)) ∧ z = .child w p}
  let U : Set (UltrafilterCorkscrewTree B) := descHull S₀ (fun w ↦ openTail (N w + 2))
  let K : Set (UltrafilterCorkscrewTree B) :=
    U ∪ {z | ∃ w ∈ U, ∃ p : HalfCorkscrew.Ord, p.val ∈ tail (N w + 2) ∧ z = .child w p}
  have hU_apex (n : ℕ) : .apex n ∈ U ↔ n = m := by
    rw [apex_mem_descHull_iff]
    simp only [S₀, mem_union, mem_singleton_iff, mem_ofPred_eq]
    constructor
    · rintro (h | ⟨_, _, _, h⟩)
      · exact apex_injective h
      · cases h
    · rintro rfl; exact Or.inl rfl
  have hK_apex (n : ℕ) : .apex n ∈ K ↔ n = m := by
    constructor
    · rintro (h | ⟨_, _, _, _, h⟩)
      · exact (hU_apex n).mp h
      · cases h
    · rintro rfl; exact Or.inl ((hU_apex n).mpr rfl)
  have hK_no_base (c : B) : .base c ∉ K := by
    rintro (h | ⟨_, _, _, _, h⟩)
    · rw [base_mem_descHull_iff] at h
      rcases h with h | ⟨_, _, _, h⟩ <;> cases h
    · cases h
  have hU_sub_Fc : U ⊆ Fᶜ := by
    intro z hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    clear hz
    induction k generalizing z with
    | zero =>
      rcases hk with rfl | ⟨w, p, hpS, rfl⟩
      · exact hxF
      · have := hb_sub w hpS
        rwa [mem_preimage, copy_ord] at this
    | succ k ih =>
      rcases hk with hk | ⟨w, hw, p, hp, rfl⟩
      · exact ih hk
      · have hwF : w ∉ F := ih hw
        have hsub : openTail (N w + 2) ⊆ tail (N w) :=
          (openTail_subset_tail _).trans
            ((tail_add_two_subset_openTail (N w)).trans (openTail_subset_tail (N w)))
        have := hN_sub w hwF (hsub hp)
        rwa [mem_preimage, copy_ord] at this
  have hK_sub_Fc : K ⊆ Fᶜ := by
    rintro z (hz | ⟨w, hw, p, hp, rfl⟩)
    · exact hU_sub_Fc hz
    · have hwF : w ∉ F := hU_sub_Fc hw
      have hsub : tail (N w + 2) ⊆ tail (N w) :=
        (tail_add_two_subset_openTail (N w)).trans (openTail_subset_tail (N w))
      have := hN_sub w hwF (hsub hp)
      rwa [mem_preimage, copy_ord] at this
  have hUo : IsOpen U := by
    rw [isOpen_iff]
    refine ⟨?_, fun w ↦ ?_⟩
    · have : base ⁻¹' U = ∅ := by
        ext c; simp only [mem_preimage, mem_empty_iff_false, iff_false]
        exact fun h ↦ hK_no_base c (Or.inl h)
      rw [this]; exact isOpen_empty
    · by_cases hwU : w ∈ U
      · have heq : copy w ⁻¹' U = slice m (Option.some (b w)) ∪ openTail (N w + 2) := by
          ext z; rw [mem_copy_preimage, mem_union]
          constructor
          · rintro (⟨rfl, _⟩ | ⟨n, rfl, hnU⟩ | ⟨p, rfl, hpU⟩)
            · exact Or.inr (neg_mem_openTail _)
            · rw [(hU_apex n).mp hnU]; exact Or.inl (topPt_mem_slice m _)
            · rw [child_mem_descHull_iff] at hpU
              rcases hpU with (h | ⟨_, _, hpS, hEq⟩) | ⟨_, hpT⟩
              · cases h
              · cases hEq; exact Or.inl hpS
              · exact Or.inr hpT
          · rintro (hz | hz)
            · rcases halfCorkscrew_cases z with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
              · exact (neg_notMem_slice m _ hz).elim
              · rw [(topPt_mem_slice_iff m n _).mp hz]
                exact Or.inr (Or.inl ⟨m, rfl, (hU_apex m).mpr rfl⟩)
              · exact Or.inr (Or.inr ⟨p, rfl, subset_descHull S₀ _ (Or.inr ⟨w, p, hz, rfl⟩)⟩)
            · rcases halfCorkscrew_cases z with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
              · exact Or.inl ⟨rfl, hwU⟩
              · exact (topPt_notMem_tail (by have := hN_ge w; omega) n
                  (openTail_subset_tail _ hz)).elim
              · exact Or.inr (Or.inr ⟨p, rfl, child_mem_descHull hwU hz⟩)
        rw [heq]; exact (isClopen_slice m _).2.union (isOpen_openTail _)
      · have heq : copy w ⁻¹' U = slice m (Option.some (b w)) := by
          ext z; rw [mem_copy_preimage]
          constructor
          · rintro (⟨_, h⟩ | ⟨n, rfl, hnU⟩ | ⟨p, rfl, hpU⟩)
            · exact (hwU h).elim
            · rw [(hU_apex n).mp hnU]; exact topPt_mem_slice m _
            · rw [child_mem_descHull_iff] at hpU
              rcases hpU with (h | ⟨_, _, hpS, hEq⟩) | ⟨h', _⟩
              · cases h
              · cases hEq; exact hpS
              · exact (hwU h').elim
          · intro hz
            rcases halfCorkscrew_cases z with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
            · exact (neg_notMem_slice m _ hz).elim
            · rw [(topPt_mem_slice_iff m n _).mp hz]
              exact Or.inr (Or.inl ⟨m, rfl, (hU_apex m).mpr rfl⟩)
            · exact Or.inr (Or.inr ⟨p, rfl, subset_descHull S₀ _ (Or.inr ⟨w, p, hz, rfl⟩)⟩)
        rw [heq]; exact (isClopen_slice m _).2
  have hKc : IsClosed K := by
    rw [isClosed_iff]
    refine ⟨?_, fun w ↦ ?_⟩
    · have : base ⁻¹' K = ∅ := by ext c; simp [hK_no_base]
      rw [this]; exact isClosed_empty
    · by_cases hwU : w ∈ U
      · have heq : copy w ⁻¹' K = slice m (Option.some (b w)) ∪ tail (N w + 2) := by
          ext z; rw [mem_copy_preimage, mem_union]
          constructor
          · rintro (⟨rfl, _⟩ | ⟨n, rfl, hnK⟩ | ⟨p, rfl, hpK⟩)
            · exact Or.inr (Or.inl rfl)
            · rw [(hK_apex n).mp hnK]; exact Or.inl (topPt_mem_slice m _)
            · rcases hpK with hU | ⟨_, _, _, hpT, hEq⟩
              · rw [child_mem_descHull_iff] at hU
                rcases hU with (h | ⟨_, _, hpS, hEq⟩) | ⟨_, hpT⟩
                · cases h
                · cases hEq; exact Or.inl hpS
                · exact Or.inr (openTail_subset_tail _ hpT)
              · cases hEq; exact Or.inr hpT
          · rintro (hz | hz)
            · rcases halfCorkscrew_cases z with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
              · exact (neg_notMem_slice m _ hz).elim
              · rw [(topPt_mem_slice_iff m n _).mp hz]
                exact Or.inr (Or.inl ⟨m, rfl, (hK_apex m).mpr rfl⟩)
              · exact Or.inr (Or.inr ⟨p, rfl,
                  Or.inl (subset_descHull S₀ _ (Or.inr ⟨w, p, hz, rfl⟩))⟩)
            · rcases halfCorkscrew_cases z with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
              · exact Or.inl ⟨rfl, Or.inl hwU⟩
              · exact (topPt_notMem_tail (by have := hN_ge w; omega) n hz).elim
              · exact Or.inr (Or.inr ⟨p, rfl, Or.inr ⟨w, hwU, p, hz, rfl⟩⟩)
        rw [heq]; exact (isClopen_slice m _).1.union (isClosed_tail _)
      · by_cases hwK : w ∈ K
        · have heq : copy w ⁻¹' K = slice m (Option.some (b w)) ∪ {HalfCorkscrew.neg} := by
            ext z; rw [mem_copy_preimage]; simp only [mem_union, mem_singleton_iff]
            constructor
            · rintro (⟨rfl, _⟩ | ⟨n, rfl, hnK⟩ | ⟨p, rfl, hpK⟩)
              · exact Or.inr rfl
              · rw [(hK_apex n).mp hnK]; exact Or.inl (topPt_mem_slice m _)
              · rcases hpK with hU | ⟨w', hw', _, _, hEq⟩
                · rw [child_mem_descHull_iff] at hU
                  rcases hU with (h | ⟨_, _, hpS, hEq⟩) | ⟨h', _⟩
                  · cases h
                  · cases hEq; exact Or.inl hpS
                  · exact (hwU h').elim
                · cases hEq; exact (hwU hw').elim
            · rintro (hz | rfl)
              · rcases halfCorkscrew_cases z with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
                · exact (neg_notMem_slice m _ hz).elim
                · rw [(topPt_mem_slice_iff m n _).mp hz]
                  exact Or.inr (Or.inl ⟨m, rfl, (hK_apex m).mpr rfl⟩)
                · exact Or.inr (Or.inr ⟨p, rfl,
                    Or.inl (subset_descHull S₀ _ (Or.inr ⟨w, p, hz, rfl⟩))⟩)
              · exact Or.inl ⟨rfl, hwK⟩
          rw [heq]; exact (isClopen_slice m _).1.union isClosed_singleton
        · have heq : copy w ⁻¹' K = slice m (Option.some (b w)) := by
            ext z; rw [mem_copy_preimage]
            constructor
            · rintro (⟨_, h⟩ | ⟨n, rfl, hnK⟩ | ⟨p, rfl, hpK⟩)
              · exact (hwK h).elim
              · rw [(hK_apex n).mp hnK]; exact topPt_mem_slice m _
              · rcases hpK with hU | ⟨w', hw', _, _, hEq⟩
                · rw [child_mem_descHull_iff] at hU
                  rcases hU with (h | ⟨_, _, hpS, hEq⟩) | ⟨h', _⟩
                  · cases h
                  · cases hEq; exact hpS
                  · exact (hwU h').elim
                · cases hEq; exact (hwU hw').elim
            · intro hz
              rcases halfCorkscrew_cases z with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
              · exact (neg_notMem_slice m _ hz).elim
              · rw [(topPt_mem_slice_iff m n _).mp hz]
                exact Or.inr (Or.inl ⟨m, rfl, (hK_apex m).mpr rfl⟩)
              · exact Or.inr (Or.inr ⟨p, rfl,
                  Or.inl (subset_descHull S₀ _ (Or.inr ⟨w, p, hz, rfl⟩))⟩)
          rw [heq]; exact (isClopen_slice m _).1
  refine ⟨U, K, hUo, hKc, (hU_apex m).mpr rfl, subset_union_left,
    disjoint_right.mpr (fun z hzF hzK ↦ hK_sub_Fc hzK hzF), ?_⟩
  refine disjoint_right.mpr ?_
  rintro _ ⟨c, rfl⟩ h
  exact hK_no_base c h

/-- For any closed set `F` and any non-base point `x ∉ F`, there exist an open `U` and a closed `K`
with `x ∈ U ⊆ K`, `Disjoint K F`, and `Disjoint K (range base)` (with no separation hypothesis on
`B`). -/
theorem exists_open_closed_sep_of_not_base {F : Set (UltrafilterCorkscrewTree B)} (hFc : IsClosed F)
    {x : UltrafilterCorkscrewTree B} (hxF : x ∉ F) (hx_not_base : ∀ b : B, x ≠ .base b) :
    ∃ U K : Set (UltrafilterCorkscrewTree B),
      IsOpen U ∧ IsClosed K ∧ x ∈ U ∧ U ⊆ K ∧ Disjoint K F ∧ Disjoint K (range base) := by
  cases x with
  | base b => exact (hx_not_base b rfl).elim
  | child w₀ p₀ => exact exists_open_closed_sep_child hFc w₀ p₀ hxF
  | apex m => exact exists_open_closed_sep_apex hFc m hxF

/-- Growing an open set `U_B` and closed set `K_B` (`U_B ⊆ K_B`) from `B` into an open `U` and
closed `K` in `UltrafilterCorkscrewTree B` avoiding a closed set `F` (when `K_B ⊆ base ⁻¹' Fᶜ`). -/
theorem exists_open_closed_from_base {F : Set (UltrafilterCorkscrewTree B)} (hFc : IsClosed F)
    {U_B K_B : Set B} (hUBo : IsOpen U_B) (hKBc : IsClosed K_B) (hsub : U_B ⊆ K_B)
    (hdisj : Disjoint K_B (base ⁻¹' F)) :
    ∃ U K : Set (UltrafilterCorkscrewTree B),
      IsOpen U ∧ IsClosed K ∧ base '' U_B ⊆ U ∧ U ⊆ K ∧ Disjoint K F ∧
      base ⁻¹' U = U_B ∧ base ⁻¹' K = K_B := by
  have hN_ex (w : UltrafilterCorkscrewTree B) (hw : w ∉ F) :
      ∃ N : ℕ, 2 ≤ N ∧ tail N ⊆ copy w ⁻¹' Fᶜ := by
    have hopen : IsOpen (copy w ⁻¹' Fᶜ) := (hFc.isOpen_compl).preimage (continuous_copy w)
    have hneg : HalfCorkscrew.neg ∈ copy w ⁻¹' Fᶜ := by
      rw [mem_preimage, copy_neg]; exact hw
    exact exists_tail_subset_of_isOpen hopen hneg
  classical
  let N (w : UltrafilterCorkscrewTree B) : ℕ :=
    if hw : w ∉ F then (hN_ex w hw).choose else 2
  have hN_ge (w : UltrafilterCorkscrewTree B) : 2 ≤ N w := by
    by_cases hw : w ∉ F
    · simp only [N, dite_eq_left hw]; exact (hN_ex w hw).choose_spec.1
    · simp only [N, dite_eq_right hw]; exact le_rfl
  have hN_sub {w : UltrafilterCorkscrewTree B} (hw : w ∉ F) : tail (N w) ⊆ copy w ⁻¹' Fᶜ := by
    simp only [N, dite_eq_left hw]; exact (hN_ex w hw).choose_spec.2
  let U : Set (UltrafilterCorkscrewTree B) := descHull (base '' U_B) (fun w ↦ openTail (N w + 2))
  let K : Set (UltrafilterCorkscrewTree B) :=
    base '' K_B ∪ U ∪
      {z | ∃ w ∈ U, ∃ p : HalfCorkscrew.Ord, p.val ∈ tail (N w + 2) ∧ z = .child w p}
  have hU_no_apex (n : ℕ) : .apex n ∉ U := by
    rw [apex_mem_descHull_iff]; rintro ⟨_, _, h⟩; cases h
  have hK_no_apex (n : ℕ) : .apex n ∉ K := by
    rintro ((⟨_, _, h⟩ | h) | ⟨_, _, _, _, h⟩)
    · cases h
    · exact hU_no_apex n h
    · cases h
  have hpreU_base : base ⁻¹' U = U_B := by
    ext b; rw [mem_preimage, base_mem_descHull_iff, mem_image]
    exact ⟨fun ⟨c, hc, hcb⟩ ↦ base_injective hcb ▸ hc, fun hb ↦ ⟨b, hb, rfl⟩⟩
  have hpreK_base : base ⁻¹' K = K_B := by
    ext b
    simp only [mem_preimage, K, mem_union, mem_image, mem_ofPred_eq]
    constructor
    · rintro ((⟨c, hc, hcb⟩ | hU) | ⟨_, _, _, _, h⟩)
      · exact base_injective hcb ▸ hc
      · rw [base_mem_descHull_iff] at hU
        rcases hU with ⟨c, hc, hcb⟩
        exact hsub (base_injective hcb ▸ hc)
      · cases h
    · intro hb; exact Or.inl (Or.inl ⟨b, hb, rfl⟩)
  have hU_sub_Fc : U ⊆ Fᶜ := by
    intro z hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    clear hz
    induction k generalizing z with
    | zero =>
      rcases hk with ⟨b, hb, rfl⟩
      exact disjoint_left.mp hdisj (hsub hb)
    | succ k ih =>
      rcases hk with hk | ⟨w, hw, p, hp, rfl⟩
      · exact ih hk
      · have hwF : w ∉ F := ih hw
        have hsub' : openTail (N w + 2) ⊆ tail (N w) :=
          (openTail_subset_tail _).trans
            ((tail_add_two_subset_openTail (N w)).trans (openTail_subset_tail (N w)))
        have := hN_sub hwF (hsub' hp)
        rwa [mem_preimage, copy_ord] at this
  have hK_sub_Fc : K ⊆ Fᶜ := by
    rintro z ((⟨b, hb, rfl⟩ | hz) | ⟨w, hw, p, hp, rfl⟩)
    · exact disjoint_left.mp hdisj hb
    · exact hU_sub_Fc hz
    · have hwF : w ∉ F := hU_sub_Fc hw
      have hsub' : tail (N w + 2) ⊆ tail (N w) :=
        (tail_add_two_subset_openTail (N w)).trans (openTail_subset_tail (N w))
      have := hN_sub hwF (hsub' hp)
      rwa [mem_preimage, copy_ord] at this
  have hUo : IsOpen U := by
    rw [isOpen_iff]
    refine ⟨hpreU_base ▸ hUBo, fun w ↦ ?_⟩
    by_cases hwU : w ∈ U
    · have heq : copy w ⁻¹' U = openTail (N w + 2) := by
        ext z; rw [mem_copy_preimage]
        constructor
        · rintro (⟨rfl, _⟩ | ⟨n, _, h⟩ | ⟨p, rfl, h⟩)
          · exact neg_mem_openTail _
          · exact (hU_no_apex n h).elim
          · rw [child_mem_descHull_iff] at h
            rcases h with ⟨_, _, hEq⟩ | ⟨_, hp⟩
            · cases hEq
            · exact hp
        · intro hz
          rcases halfCorkscrew_cases z with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
          · exact Or.inl ⟨rfl, hwU⟩
          · exact (topPt_notMem_tail (by have := hN_ge w; omega) n
              (openTail_subset_tail _ hz)).elim
          · exact Or.inr (Or.inr ⟨p, rfl, child_mem_descHull hwU hz⟩)
      rw [heq]; exact isOpen_openTail _
    · have heq : copy w ⁻¹' U = ∅ := by
        ext z; rw [mem_copy_preimage, mem_empty_iff_false, iff_false]
        rintro (⟨_, h⟩ | ⟨n, _, h⟩ | ⟨p, _, h⟩)
        · exact hwU h
        · exact hU_no_apex n h
        · rw [child_mem_descHull_iff] at h
          rcases h with ⟨_, _, hEq⟩ | ⟨h', _⟩
          · cases hEq
          · exact hwU h'
      rw [heq]; exact isOpen_empty
  have hKc : IsClosed K := by
    rw [isClosed_iff]
    refine ⟨hpreK_base ▸ hKBc, fun w ↦ ?_⟩
    by_cases hwU : w ∈ U
    · have heq : copy w ⁻¹' K = tail (N w + 2) := by
        ext z; rw [mem_copy_preimage]
        constructor
        · rintro (⟨rfl, _⟩ | ⟨n, _, h⟩ | ⟨p, rfl, h⟩)
          · exact Or.inl rfl
          · exact (hK_no_apex n h).elim
          · rcases h with (⟨_, _, hEq⟩ | hU) | ⟨_, _, _, hpT, hEq⟩
            · cases hEq
            · rw [child_mem_descHull_iff] at hU
              rcases hU with ⟨_, _, hEq⟩ | ⟨_, hp⟩
              · cases hEq
              · exact openTail_subset_tail _ hp
            · cases hEq; exact hpT
        · intro hz
          rcases halfCorkscrew_cases z with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
          · exact Or.inl ⟨rfl, Or.inl (Or.inr hwU)⟩
          · exact (topPt_notMem_tail (by have := hN_ge w; omega) n hz).elim
          · exact Or.inr (Or.inr ⟨p, rfl, Or.inr ⟨w, hwU, p, hz, rfl⟩⟩)
      rw [heq]; exact isClosed_tail _
    · by_cases hwK : w ∈ K
      · have heq : copy w ⁻¹' K = {HalfCorkscrew.neg} := by
          ext z; rw [mem_copy_preimage, mem_singleton_iff]
          constructor
          · rintro (⟨rfl, _⟩ | ⟨n, _, h⟩ | ⟨p, _, h⟩)
            · rfl
            · exact (hK_no_apex n h).elim
            · rcases h with (⟨_, _, hEq⟩ | hU) | ⟨w', hw', _, _, hEq⟩
              · cases hEq
              · rw [child_mem_descHull_iff] at hU
                rcases hU with ⟨_, _, hEq⟩ | ⟨h', _⟩
                · cases hEq
                · exact (hwU h').elim
              · cases hEq; exact (hwU hw').elim
          · rintro rfl; exact Or.inl ⟨rfl, hwK⟩
        rw [heq]; exact isClosed_singleton
      · have heq : copy w ⁻¹' K = ∅ := by
          ext z; rw [mem_copy_preimage, mem_empty_iff_false, iff_false]
          rintro (⟨_, h⟩ | ⟨n, _, h⟩ | ⟨p, _, h⟩)
          · exact hwK h
          · exact hK_no_apex n h
          · rcases h with (⟨_, _, hEq⟩ | hU) | ⟨w', hw', _, _, hEq⟩
            · cases hEq
            · rw [child_mem_descHull_iff] at hU
              rcases hU with ⟨_, _, hEq⟩ | ⟨h', _⟩
              · cases hEq
              · exact hwU h'
            · cases hEq; exact hwU hw'
        rw [heq]; exact isClosed_empty
  exact ⟨U, K, hUo, hKc, subset_descHull _ _, subset_union_right.trans subset_union_left,
    disjoint_right.mpr (fun z hzF hzK ↦ hK_sub_Fc hzK hzF), hpreU_base, hpreK_base⟩

/-- `UltrafilterCorkscrewTree B` is regular whenever `B` is regular. -/
theorem regularSpace [RegularSpace B] : RegularSpace (UltrafilterCorkscrewTree B) := by
  apply RegularSpace.of_exists_mem_nhds_isClosed_subset
  intro x W hW
  obtain ⟨O, hOW, hOo, hxO⟩ := mem_nhds_iff.mp hW
  by_cases hbase : ∃ b : B, x = .base b
  · obtain ⟨b, rfl⟩ := hbase
    have hbO : base ⁻¹' O ∈ 𝓝 b := (hOo.preimage continuous_base).mem_nhds hxO
    obtain ⟨K_B, hKB_nhds, hKBc, hKBO⟩ := exists_mem_nhds_isClosed_subset hbO
    obtain ⟨U_B, hUB_sub, hUBo, hbUB⟩ := mem_nhds_iff.mp hKB_nhds
    have hdisj : Disjoint K_B (base ⁻¹' Oᶜ) :=
      disjoint_left.mpr fun c hc hnot ↦ hnot (hKBO hc)
    obtain ⟨U, K, hUo, hKc, hbaseU, hUK, hKdisj, _, _⟩ :=
      exists_open_closed_from_base hOo.isClosed_compl hUBo hKBc hUB_sub hdisj
    refine ⟨K, Filter.mem_of_superset (hUo.mem_nhds (hbaseU ⟨b, hbUB, rfl⟩)) hUK, hKc, ?_⟩
    exact fun z hzK ↦ hOW (by_contra fun hzO ↦ disjoint_left.mp hKdisj hzK hzO)
  · have hx_not_base : ∀ b : B, x ≠ .base b := fun b hb ↦ hbase ⟨b, hb⟩
    obtain ⟨U, K, hUo, hKc, hxU, hUK, hKdisj, _⟩ :=
      exists_open_closed_sep_of_not_base hOo.isClosed_compl (not_not.mpr hxO) hx_not_base
    refine ⟨K, Filter.mem_of_superset (hUo.mem_nhds hxU) hUK, hKc, ?_⟩
    exact fun z hzK ↦ hOW (by_contra fun hzO ↦ disjoint_left.mp hKdisj hzK hzO)

/-- `UltrafilterCorkscrewTree B` is Hausdorff whenever `B` is Hausdorff. -/
theorem t2Space [T2Space B] : T2Space (UltrafilterCorkscrewTree B) := by
  let : T1Space (UltrafilterCorkscrewTree B) := t1Space
  refine ⟨fun x y hxy ↦ ?_⟩
  by_cases hx : ∃ b₁ : B, x = .base b₁
  · by_cases hy : ∃ b₂ : B, y = .base b₂
    · obtain ⟨b₁, rfl⟩ := hx
      obtain ⟨b₂, rfl⟩ := hy
      have hne : b₁ ≠ b₂ := fun h ↦ hxy (congrArg base h)
      obtain ⟨U_B, V_B, hUBo, hVBo, hb₁, hb₂, hdisjB⟩ := t2_separation hne
      let U := descHull (base '' U_B) (fun _ ↦ openTail 2)
      let V := descHull (base '' V_B) (fun _ ↦ openTail 2)
      have hopen_hull {W_B : Set B} (hWo : IsOpen W_B) :
          IsOpen (descHull (base '' W_B) (fun _ ↦ openTail 2)) := by
        rw [isOpen_iff]
        refine ⟨?_, fun w ↦ ?_⟩
        · have : base ⁻¹' descHull (base '' W_B) (fun _ ↦ openTail 2) = W_B := by
            ext c; rw [mem_preimage, base_mem_descHull_iff, mem_image]
            exact ⟨fun ⟨a, ha, hac⟩ ↦ base_injective hac ▸ ha, fun hc ↦ ⟨c, hc, rfl⟩⟩
          rwa [this]
        · by_cases hw : w ∈ descHull (base '' W_B) (fun _ ↦ openTail 2)
          · have heq : copy w ⁻¹' descHull (base '' W_B) (fun _ ↦ openTail 2) = openTail 2 := by
              ext z; rw [mem_copy_preimage]
              constructor
              · rintro (⟨rfl, _⟩ | ⟨n, _, h⟩ | ⟨p, rfl, h⟩)
                · exact neg_mem_openTail 2
                · rw [apex_mem_descHull_iff] at h; rcases h with ⟨_, _, h⟩; cases h
                · rw [child_mem_descHull_iff] at h
                  rcases h with ⟨_, _, hEq⟩ | ⟨_, hp⟩
                  · cases hEq
                  · exact hp
              · intro hz
                rcases halfCorkscrew_cases z with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
                · exact Or.inl ⟨rfl, hw⟩
                · exact (topPt_notMem_tail le_rfl n (openTail_subset_tail 2 hz)).elim
                · exact Or.inr (Or.inr ⟨p, rfl, child_mem_descHull hw hz⟩)
            rw [heq]; exact isOpen_openTail 2
          · have heq : copy w ⁻¹' descHull (base '' W_B) (fun _ ↦ openTail 2) = ∅ := by
              ext z; rw [mem_copy_preimage, mem_empty_iff_false, iff_false]
              rintro (⟨_, h⟩ | ⟨n, _, h⟩ | ⟨p, _, h⟩)
              · exact hw h
              · rw [apex_mem_descHull_iff] at h; rcases h with ⟨_, _, h⟩; cases h
              · rw [child_mem_descHull_iff] at h
                rcases h with ⟨_, _, hEq⟩ | ⟨h', _⟩
                · cases hEq
                · exact hw h'
            rw [heq]; exact isOpen_empty
      have hdisj : Disjoint U V := by
        refine disjoint_left.mpr fun z hzU hzV ↦ ?_
        induction z with
        | apex n =>
          rw [apex_mem_descHull_iff] at hzU; rcases hzU with ⟨_, _, h⟩; cases h
        | base c =>
          rw [base_mem_descHull_iff] at hzU hzV
          rcases hzU with ⟨a, ha, hac⟩
          rcases hzV with ⟨b, hb, hbc⟩
          exact disjoint_left.mp hdisjB (base_injective hac ▸ ha) (base_injective hbc ▸ hb)
        | child w p ih =>
          rw [child_mem_descHull_iff] at hzU hzV
          rcases hzU with ⟨_, _, hEq⟩ | ⟨hwU, _⟩
          · cases hEq
          · rcases hzV with ⟨_, _, hEq⟩ | ⟨hwV, _⟩
            · cases hEq
            · exact ih hwU hwV
      exact ⟨U, V, hopen_hull hUBo, hopen_hull hVBo,
        subset_descHull _ _ ⟨b₁, hb₁, rfl⟩, subset_descHull _ _ ⟨b₂, hb₂, rfl⟩, hdisj⟩
    · have hy_not_base : ∀ b : B, y ≠ .base b := fun b hb ↦ hy ⟨b, hb⟩
      obtain ⟨V, K, hVo, hKc, hyV, hVK, hKdisj, _⟩ :=
        exists_open_closed_sep_of_not_base isClosed_singleton
          (mem_singleton_iff.not.mpr hxy.symm) hy_not_base
      exact ⟨Kᶜ, V, hKc.isOpen_compl, hVo, fun hxK ↦ disjoint_left.mp hKdisj hxK rfl, hyV,
        disjoint_compl_left.mono_right hVK⟩
  · have hx_not_base : ∀ b : B, x ≠ .base b := fun b hb ↦ hx ⟨b, hb⟩
    obtain ⟨U, K, hUo, hKc, hxU, hUK, hKdisj, _⟩ :=
      exists_open_closed_sep_of_not_base isClosed_singleton
        (mem_singleton_iff.not.mpr hxy) hx_not_base
    exact ⟨U, Kᶜ, hUo, hKc.isOpen_compl, hxU, fun hyK ↦ disjoint_left.mp hKdisj hyK rfl,
      disjoint_compl_right.mono_left hUK⟩

/-- Separating two distinct base points by open sets with disjoint closures in
`UltrafilterCorkscrewTree B` when `B` is Urysohn. -/
private theorem t25_sep_base [T25Space B] {b₁ b₂ : B} (hne : b₁ ≠ b₂) :
    Disjoint ((𝓝 (base b₁)).lift' closure) ((𝓝 (base b₂)).lift' closure) := by
  obtain ⟨U₀, hU₀, V₀, hV₀, hdisjCl⟩ := exists_nhds_disjoint_closure hne
  obtain ⟨U_B, hUBsub, hUBo, hb₁⟩ := mem_nhds_iff.mp hU₀
  obtain ⟨V_B, hVBsub, hVBo, hb₂⟩ := mem_nhds_iff.mp hV₀
  have hdisjK : Disjoint (closure U_B) (closure V_B) :=
    hdisjCl.mono (closure_mono hUBsub) (closure_mono hVBsub)
  let mkU (W_B : Set B) : Set (UltrafilterCorkscrewTree B) :=
    descHull (base '' W_B) (fun _ ↦ openTail 2)
  let mkK (W_B : Set B) : Set (UltrafilterCorkscrewTree B) :=
    base '' closure W_B ∪ mkU W_B ∪
      {z | ∃ w ∈ mkU W_B, ∃ p : HalfCorkscrew.Ord, p.val ∈ tail 2 ∧ z = .child w p}
  have hopen_mkU {W_B : Set B} (hWo : IsOpen W_B) : IsOpen (mkU W_B) := by
    rw [isOpen_iff]
    refine ⟨?_, fun w ↦ ?_⟩
    · have : base ⁻¹' mkU W_B = W_B := by
        ext c; rw [mem_preimage, base_mem_descHull_iff, mem_image]
        exact ⟨fun ⟨a, ha, hac⟩ ↦ base_injective hac ▸ ha, fun hc ↦ ⟨c, hc, rfl⟩⟩
      rwa [this]
    · by_cases hw : w ∈ mkU W_B
      · have heq : copy w ⁻¹' mkU W_B = openTail 2 := by
          ext z; rw [mem_copy_preimage]
          constructor
          · rintro (⟨rfl, _⟩ | ⟨n, _, h⟩ | ⟨p, rfl, h⟩)
            · exact neg_mem_openTail 2
            · rw [apex_mem_descHull_iff] at h; rcases h with ⟨_, _, h⟩; cases h
            · rw [child_mem_descHull_iff] at h
              rcases h with ⟨_, _, hEq⟩ | ⟨_, hp⟩
              · cases hEq
              · exact hp
          · intro hz
            rcases halfCorkscrew_cases z with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
            · exact Or.inl ⟨rfl, hw⟩
            · exact (topPt_notMem_tail le_rfl n (openTail_subset_tail 2 hz)).elim
            · exact Or.inr (Or.inr ⟨p, rfl, child_mem_descHull hw hz⟩)
        rw [heq]; exact isOpen_openTail 2
      · have heq : copy w ⁻¹' mkU W_B = ∅ := by
          ext z; rw [mem_copy_preimage, mem_empty_iff_false, iff_false]
          rintro (⟨_, h⟩ | ⟨n, _, h⟩ | ⟨p, _, h⟩)
          · exact hw h
          · rw [apex_mem_descHull_iff] at h; rcases h with ⟨_, _, h⟩; cases h
          · rw [child_mem_descHull_iff] at h
            rcases h with ⟨_, _, hEq⟩ | ⟨h', _⟩
            · cases hEq
            · exact hw h'
        rw [heq]; exact isOpen_empty
  have hclosed_mkK (W_B : Set B) : IsClosed (mkK W_B) := by
    rw [isClosed_iff]
    refine ⟨?_, fun w ↦ ?_⟩
    · have : base ⁻¹' mkK W_B = closure W_B := by
        ext c
        simp only [mem_preimage, mkK, mem_union, mem_image, mem_ofPred_eq]
        constructor
        · rintro ((⟨a, ha, hac⟩ | hU) | ⟨_, _, _, _, h⟩)
          · exact base_injective hac ▸ ha
          · rw [base_mem_descHull_iff] at hU
            rcases hU with ⟨a, ha, hac⟩
            exact subset_closure (base_injective hac ▸ ha)
          · cases h
        · intro hc; exact Or.inl (Or.inl ⟨c, hc, rfl⟩)
      rw [this]; exact isClosed_closure
    · by_cases hwU : w ∈ mkU W_B
      · have heq : copy w ⁻¹' mkK W_B = tail 2 := by
          ext z; rw [mem_copy_preimage]
          constructor
          · rintro (⟨rfl, _⟩ | ⟨n, _, h⟩ | ⟨p, rfl, h⟩)
            · exact Or.inl rfl
            · rcases h with (⟨_, _, h⟩ | h) | ⟨_, _, _, _, h⟩
              · cases h
              · rw [apex_mem_descHull_iff] at h; rcases h with ⟨_, _, h⟩; cases h
              · cases h
            · rcases h with (⟨_, _, hEq⟩ | hU) | ⟨_, _, _, hpT, hEq⟩
              · cases hEq
              · rw [child_mem_descHull_iff] at hU
                rcases hU with ⟨_, _, hEq⟩ | ⟨_, hp⟩
                · cases hEq
                · exact openTail_subset_tail 2 hp
              · cases hEq; exact hpT
          · intro hz
            rcases halfCorkscrew_cases z with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
            · exact Or.inl ⟨rfl, Or.inl (Or.inr hwU)⟩
            · exact (topPt_notMem_tail le_rfl n hz).elim
            · exact Or.inr (Or.inr ⟨p, rfl, Or.inr ⟨w, hwU, p, hz, rfl⟩⟩)
        rw [heq]; exact isClosed_tail 2
      · by_cases hwK : w ∈ mkK W_B
        · have heq : copy w ⁻¹' mkK W_B = {HalfCorkscrew.neg} := by
            ext z; rw [mem_copy_preimage, mem_singleton_iff]
            constructor
            · rintro (⟨rfl, _⟩ | ⟨n, _, h⟩ | ⟨p, _, h⟩)
              · rfl
              · rcases h with (⟨_, _, h⟩ | h) | ⟨_, _, _, _, h⟩
                · cases h
                · rw [apex_mem_descHull_iff] at h; rcases h with ⟨_, _, h⟩; cases h
                · cases h
              · rcases h with (⟨_, _, hEq⟩ | hU) | ⟨w', hw', _, _, hEq⟩
                · cases hEq
                · rw [child_mem_descHull_iff] at hU
                  rcases hU with ⟨_, _, hEq⟩ | ⟨h', _⟩
                  · cases hEq
                  · exact (hwU h').elim
                · cases hEq; exact (hwU hw').elim
            · rintro rfl; exact Or.inl ⟨rfl, hwK⟩
          rw [heq]; exact isClosed_singleton
        · have heq : copy w ⁻¹' mkK W_B = ∅ := by
            ext z; rw [mem_copy_preimage, mem_empty_iff_false, iff_false]
            rintro (⟨_, h⟩ | ⟨n, _, h⟩ | ⟨p, _, h⟩)
            · exact hwK h
            · rcases h with (⟨_, _, h⟩ | h) | ⟨_, _, _, _, h⟩
              · cases h
              · rw [apex_mem_descHull_iff] at h; rcases h with ⟨_, _, h⟩; cases h
              · cases h
            · rcases h with (⟨_, _, hEq⟩ | hU) | ⟨w', hw', _, _, hEq⟩
              · cases hEq
              · rw [child_mem_descHull_iff] at hU
                rcases hU with ⟨_, _, hEq⟩ | ⟨h', _⟩
                · cases hEq
                · exact hwU h'
              · cases hEq; exact hwU hw'
          rw [heq]; exact isClosed_empty
  have hdisjU : Disjoint (mkU U_B) (mkU V_B) := by
    refine disjoint_left.mpr fun z hzU hzV ↦ ?_
    induction z with
    | apex n =>
      rw [apex_mem_descHull_iff] at hzU; rcases hzU with ⟨_, _, h⟩; cases h
    | base c =>
      rw [base_mem_descHull_iff] at hzU hzV
      rcases hzU with ⟨a, ha, hac⟩
      rcases hzV with ⟨b, hb, hbc⟩
      exact disjoint_left.mp hdisjK
        (subset_closure (base_injective hac ▸ ha))
        (subset_closure (base_injective hbc ▸ hb))
    | child w p ih =>
      rw [child_mem_descHull_iff] at hzU hzV
      rcases hzU with ⟨_, _, hEq⟩ | ⟨hwU, _⟩
      · cases hEq
      · rcases hzV with ⟨_, _, hEq⟩ | ⟨hwV, _⟩
        · cases hEq
        · exact ih hwU hwV
  have hdisjK_tree : Disjoint (mkK U_B) (mkK V_B) := by
    refine disjoint_left.mpr fun z hzK hzL ↦ ?_
    cases z with
    | apex n =>
      rcases hzK with (⟨_, _, h⟩ | h) | ⟨_, _, _, _, h⟩
      · cases h
      · rw [apex_mem_descHull_iff] at h; rcases h with ⟨_, _, h⟩; cases h
      · cases h
    | base c =>
      have h1 : c ∈ closure U_B := by
        rcases hzK with (⟨a, ha, hac⟩ | hU) | ⟨_, _, _, _, h⟩
        · exact base_injective hac ▸ ha
        · rw [base_mem_descHull_iff] at hU
          rcases hU with ⟨a, ha, hac⟩
          exact subset_closure (base_injective hac ▸ ha)
        · cases h
      have h2 : c ∈ closure V_B := by
        rcases hzL with (⟨a, ha, hac⟩ | hV) | ⟨_, _, _, _, h⟩
        · exact base_injective hac ▸ ha
        · rw [base_mem_descHull_iff] at hV
          rcases hV with ⟨a, ha, hac⟩
          exact subset_closure (base_injective hac ▸ ha)
        · cases h
      exact disjoint_left.mp hdisjK h1 h2
    | child w p =>
      have hwU : w ∈ mkU U_B := by
        rcases hzK with (⟨_, _, h⟩ | hU) | ⟨w', hw', _, _, hEq⟩
        · cases h
        · rw [child_mem_descHull_iff] at hU
          rcases hU with ⟨_, _, h⟩ | ⟨hw, _⟩
          · cases h
          · exact hw
        · cases hEq; exact hw'
      have hwV : w ∈ mkU V_B := by
        rcases hzL with (⟨_, _, h⟩ | hV) | ⟨w', hw', _, _, hEq⟩
        · cases h
        · rw [child_mem_descHull_iff] at hV
          rcases hV with ⟨_, _, h⟩ | ⟨hw, _⟩
          · cases h
          · exact hw
        · cases hEq; exact hw'
      exact disjoint_left.mp hdisjU hwU hwV
  refine Filter.disjoint_iff.mpr
    ⟨closure (mkU U_B),
      Filter.mem_lift' ((hopen_mkU hUBo).mem_nhds (subset_descHull _ _ ⟨b₁, hb₁, rfl⟩)),
      closure (mkU V_B),
      Filter.mem_lift' ((hopen_mkU hVBo).mem_nhds (subset_descHull _ _ ⟨b₂, hb₂, rfl⟩)), ?_⟩
  exact hdisjK_tree.mono
    (closure_minimal (subset_union_right.trans subset_union_left) (hclosed_mkK U_B))
    (closure_minimal (subset_union_right.trans subset_union_left) (hclosed_mkK V_B))

/-- `UltrafilterCorkscrewTree B` is Urysohn (`T25Space`) whenever `B` is Urysohn. -/
theorem t25Space [T25Space B] : T25Space (UltrafilterCorkscrewTree B) := by
  let : T1Space (UltrafilterCorkscrewTree B) := t1Space
  refine ⟨fun x y hxy ↦ ?_⟩
  have hsep_not_base {u v : UltrafilterCorkscrewTree B} (huv : u ≠ v)
      (hu_not_base : ∀ b : B, u ≠ .base b) :
      Disjoint ((𝓝 u).lift' closure) ((𝓝 v).lift' closure) := by
    obtain ⟨U₁, K₁, hU₁o, hK₁c, huU₁, hU₁K₁, hK₁disj, _⟩ :=
      exists_open_closed_sep_of_not_base isClosed_singleton
        (mem_singleton_iff.not.mpr huv) hu_not_base
    obtain ⟨U₂, K₂, hU₂o, hK₂c, huU₂, hU₂K₂, hK₂disj, _⟩ :=
      exists_open_closed_sep_of_not_base hU₁o.isClosed_compl (not_not.mpr huU₁) hu_not_base
    refine Filter.disjoint_iff.mpr ⟨closure U₂, Filter.mem_lift' (hU₂o.mem_nhds huU₂),
      closure K₁ᶜ, Filter.mem_lift' (hK₁c.isOpen_compl.mem_nhds
        (fun hvK ↦ disjoint_left.mp hK₁disj hvK rfl)), ?_⟩
    have hclU₂ : closure U₂ ⊆ U₁ :=
      (closure_minimal hU₂K₂ hK₂c).trans fun z hzK₂ ↦ by_contra fun hzU₁ ↦
        disjoint_left.mp hK₂disj hzK₂ hzU₁
    have hclV : closure K₁ᶜ ⊆ U₁ᶜ :=
      closure_minimal (compl_subset_compl.mpr hU₁K₁) hU₁o.isClosed_compl
    exact disjoint_compl_right.mono hclU₂ hclV
  by_cases hx : ∃ b₁ : B, x = .base b₁
  · by_cases hy : ∃ b₂ : B, y = .base b₂
    · obtain ⟨b₁, rfl⟩ := hx
      obtain ⟨b₂, rfl⟩ := hy
      exact t25_sep_base (fun h ↦ hxy (congrArg base h))
    · exact (hsep_not_base hxy.symm fun b hb ↦ hy ⟨b, hb⟩).symm
  · exact hsep_not_base hxy fun b hb ↦ hx ⟨b, hb⟩

/-! ### Countable metacompactness (when `B` is `T₁` and countably metacompact) -/

/-- Open descendant cone strictly below `w₀`, containing all children `.child w₀ p` and growing
downwards via `openTail 2`. -/
def openDesc (w₀ : UltrafilterCorkscrewTree B) : Set (UltrafilterCorkscrewTree B) :=
  descHull {z | ∃ p : HalfCorkscrew.Ord, z = .child w₀ p} (fun _ ↦ openTail 2)

omit [TopologicalSpace B] in
/-- Every element of `openDesc w₀` has depth `≥ w₀.depth + 1`. -/
theorem depth_ge_of_mem_openDesc {w₀ z : UltrafilterCorkscrewTree B} (hz : z ∈ openDesc w₀) :
    w₀.depth + 1 ≤ z.depth :=
  depth_ge_of_mem_descHull (by rintro _ ⟨_, rfl⟩; exact le_rfl) hz

/-- `openDesc w₀` is open in `UltrafilterCorkscrewTree B`. -/
theorem isOpen_openDesc (w₀ : UltrafilterCorkscrewTree B) : IsOpen (openDesc w₀) := by
  have hw₀ : w₀ ∉ openDesc w₀ := fun h ↦ by have := depth_ge_of_mem_openDesc h; omega
  have hno_apex (n : ℕ) : .apex n ∉ openDesc w₀ := fun h ↦ by
    have := depth_ge_of_mem_openDesc h; simp [depth] at this
  have hno_base (b : B) : .base b ∉ openDesc w₀ := fun h ↦ by
    have := depth_ge_of_mem_openDesc h; simp [depth] at this
  rw [isOpen_iff]
  refine ⟨?_, fun w ↦ ?_⟩
  · have : base ⁻¹' openDesc w₀ = ∅ := by ext b; simp [hno_base]
    rw [this]; exact isOpen_empty
  · by_cases hww₀ : w = w₀
    · subst hww₀
      have heq : copy w ⁻¹' openDesc w = ({HalfCorkscrew.neg} ∪ topPts univ)ᶜ := by
        ext z; rw [mem_copy_preimage]
        constructor
        · rintro (⟨_, h⟩ | ⟨n, _, h⟩ | ⟨p, rfl, _⟩)
          · exact (hw₀ h).elim
          · exact (hno_apex n h).elim
          · rintro (h | ⟨n, _, hn⟩)
            · exact p.property.1 h
            · exact p.property.2 n hn.symm
        · intro hz
          rcases halfCorkscrew_cases z with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
          · exact (hz (Or.inl rfl)).elim
          · exact (hz (Or.inr ⟨n, trivial, rfl⟩)).elim
          · exact Or.inr (Or.inr ⟨p, rfl, subset_descHull _ _ ⟨p, rfl⟩⟩)
      rw [heq]; exact (isClosed_singleton.union (isClosed_topPts univ)).isOpen_compl
    · by_cases hw : w ∈ openDesc w₀
      · have heq : copy w ⁻¹' openDesc w₀ = openTail 2 := by
          ext z; rw [mem_copy_preimage]
          constructor
          · rintro (⟨rfl, _⟩ | ⟨n, _, h⟩ | ⟨p, rfl, h⟩)
            · exact neg_mem_openTail 2
            · exact (hno_apex n h).elim
            · rw [openDesc, child_mem_descHull_iff] at h
              rcases h with ⟨_, hEq⟩ | ⟨_, hp⟩
              · cases hEq; exact (hww₀ rfl).elim
              · exact hp
          · intro hz
            rcases halfCorkscrew_cases z with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
            · exact Or.inl ⟨rfl, hw⟩
            · exact (topPt_notMem_tail le_rfl n (openTail_subset_tail 2 hz)).elim
            · exact Or.inr (Or.inr ⟨p, rfl, child_mem_descHull hw hz⟩)
        rw [heq]; exact isOpen_openTail 2
      · have heq : copy w ⁻¹' openDesc w₀ = ∅ := by
          ext z; rw [mem_copy_preimage, mem_empty_iff_false, iff_false]
          rintro (⟨_, h⟩ | ⟨n, _, h⟩ | ⟨p, _, h⟩)
          · exact hw h
          · exact hno_apex n h
          · rw [openDesc, child_mem_descHull_iff] at h
            rcases h with ⟨_, hEq⟩ | ⟨h', _⟩
            · cases hEq; exact hww₀ rfl
            · exact hw h'
        rw [heq]; exact isOpen_empty

omit [TopologicalSpace B] in
/-- At depth `d + 1`, `openDesc w₀` (for `w₀.depth = d`) hits precisely the children of `w₀`. -/
theorem child_mem_openDesc_iff_of_depth {w₀ w : UltrafilterCorkscrewTree B}
    (hdepth : w.depth = w₀.depth) (p : HalfCorkscrew.Ord) :
    .child w p ∈ openDesc w₀ ↔ w = w₀ := by
  constructor
  · intro h
    rw [openDesc, child_mem_descHull_iff] at h
    rcases h with ⟨_, hEq⟩ | ⟨hw, _⟩
    · cases hEq; rfl
    · have := depth_ge_of_mem_openDesc hw; omega
  · rintro rfl
    exact subset_descHull _ _ ⟨p, rfl⟩

/-- A space covered by pairwise disjoint open countably metacompact subspaces is countably
metacompact. -/
private theorem countablyMetacompactSpace_of_open_disjoint_cover
    {Y : Type*} [TopologicalSpace Y] {ι : Type*} (S : ι → Set Y)
    (hSo : ∀ i, IsOpen (S i)) (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hcov : ⋃ i, S i = univ) (hcm : ∀ i, CountablyMetacompactSpace (S i)) :
    CountablyMetacompactSpace Y := by
  classical
  refine ⟨fun U hUc hUo hU ↦ ?_⟩
  have hpiece (i : ι) :
      ∃ V : Set (Set (S i)), (∀ v ∈ V, IsOpen v) ∧ ⋃₀ V = univ ∧
        (∀ x : S i, {v ∈ V | x ∈ v}.Finite) ∧
        (∀ v ∈ V, ∃ u ∈ U, v ⊆ ((↑) : S i → Y) ⁻¹' u) := by
    let _ := hcm i
    let Ui : Set (Set (S i)) := (fun u : Set Y ↦ ((↑) : S i → Y) ⁻¹' u) '' U
    have hUic : Ui.Countable := hUc.image _
    have hUio : ∀ v ∈ Ui, IsOpen v := by
      rintro _ ⟨u, huU, rfl⟩; exact (hUo u huU).preimage continuous_subtype_val
    have hUicov : ⋃₀ Ui = univ := by
      ext x
      simp only [mem_sUnion, Ui, mem_image, mem_univ, iff_true]
      obtain ⟨u, huU, hxu⟩ := mem_sUnion.mp (hU ▸ mem_univ x.val)
      exact ⟨((↑) : S i → Y) ⁻¹' u, ⟨u, huU, rfl⟩, hxu⟩
    obtain ⟨V, hVo, hVcov, hVpf, hVref⟩ :=
      CountablyMetacompactSpace.pointFinite_refinement Ui hUic hUio hUicov
    refine ⟨V, hVo, hVcov, fun x ↦ ?_, fun v hv ↦ ?_⟩
    · exact ((hVpf x).image Subtype.val).subset fun v ⟨hvV, hxv⟩ ↦ ⟨⟨v, hvV⟩, hxv, rfl⟩
    · obtain ⟨_, ⟨u, huU, rfl⟩, hsub⟩ := hVref v hv
      exact ⟨u, huU, hsub⟩
  choose V hVo hVcov hVpf hVref using hpiece
  let W : Set (Set Y) := ⋃ i, (fun v : Set (S i) ↦ ((↑) : S i → Y) '' v) '' V i
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨i, rfl⟩, v, hv, rfl⟩
    exact (hSo i).isOpenEmbedding_subtypeVal.isOpenMap v (hVo i v hv)
  · ext y
    simp only [mem_sUnion, mem_univ, iff_true]
    obtain ⟨i, hyi⟩ := mem_iUnion.mp (hcov ▸ mem_univ y)
    obtain ⟨v, hvV, hyv⟩ := mem_sUnion.mp (hVcov i ▸ mem_univ (⟨y, hyi⟩ : S i))
    exact ⟨((↑) : S i → Y) '' v, mem_iUnion.mpr ⟨i, ⟨v, hvV, rfl⟩⟩, ⟨⟨y, hyi⟩, hyv, rfl⟩⟩
  · intro y
    obtain ⟨i, hyi⟩ := mem_iUnion.mp (hcov ▸ mem_univ y)
    apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    refine ((hVpf i ⟨y, hyi⟩).image (fun v : Set (S i) ↦ ((↑) : S i → Y) '' v)).subset ?_
    rintro _ ⟨⟨w, hwW⟩, hyw, rfl⟩
    obtain ⟨j, v, hvV, rfl⟩ := mem_iUnion.mp hwW
    obtain ⟨⟨y', hy'j⟩, hy'v, rfl⟩ := hyw
    have hij : j = i := by
      by_contra hne
      exact disjoint_left.mp (hdisj hne) hy'j hyi
    subst hij
    exact ⟨v, ⟨hvV, hy'v⟩, rfl⟩
  · rintro _ ⟨_, ⟨i, rfl⟩, v, hv, rfl⟩
    obtain ⟨u, huU, hsub⟩ := hVref i v hv
    exact ⟨u, huU, image_subset_iff.mpr hsub⟩

/-- Closed wedge at `.apex n` of depth-`d` copies of `slice n none`. -/
def closedWedge (d n : ℕ) : Set (UltrafilterCorkscrewTree B) :=
  {.apex n} ∪ {z | ∃ w : UltrafilterCorkscrewTree B, w.depth = d ∧
    ∃ p : HalfCorkscrew.Ord, p.val ∈ slice n Option.none ∧ z = .child w p}

/-- `closedWedge d n` is closed in `UltrafilterCorkscrewTree B`. -/
theorem isClosed_closedWedge (d n : ℕ) : IsClosed (closedWedge (B := B) d n) := by
  rw [isClosed_iff]
  refine ⟨?_, fun w ↦ ?_⟩
  · have : (base (B := B)) ⁻¹' closedWedge d n = ∅ := by
      ext b
      simp only [mem_preimage, closedWedge, mem_union, mem_singleton_iff, mem_ofPred_eq,
        mem_empty_iff_false, iff_false, not_or]
      exact ⟨(fun h ↦ by cases h), fun ⟨_, _, _, _, h⟩ ↦ by cases h⟩
    rw [this]; exact isClosed_empty
  · by_cases hwd : w.depth = d
    · by_cases hw : w ∈ closedWedge d n
      · have heq : copy w ⁻¹' closedWedge d n = {HalfCorkscrew.neg} ∪ slice n Option.none := by
          ext z; rw [mem_copy_preimage, mem_union, mem_singleton_iff]
          constructor
          · rintro (⟨rfl, _⟩ | ⟨m, rfl, hm⟩ | ⟨p, rfl, hp⟩)
            · exact Or.inl rfl
            · rcases hm with hm | ⟨_, _, _, _, h⟩
              · rw [apex_injective hm]; exact Or.inr (topPt_mem_slice n Option.none)
              · cases h
            · rcases hp with h | ⟨_, _, p', hp', hEq⟩
              · cases h
              · cases hEq; exact Or.inr hp'
          · rintro (rfl | hz)
            · exact Or.inl ⟨rfl, hw⟩
            · rcases halfCorkscrew_cases z with rfl | ⟨m, rfl⟩ | ⟨p, rfl⟩
              · exact (neg_notMem_slice n Option.none hz).elim
              · rw [(topPt_mem_slice_iff n m Option.none).mp hz]
                exact Or.inr (Or.inl ⟨n, rfl, Or.inl rfl⟩)
              · exact Or.inr (Or.inr ⟨p, rfl, Or.inr ⟨w, hwd, p, hz, rfl⟩⟩)
        rw [heq]; exact isClosed_singleton.union (isClopen_slice n Option.none).1
      · have heq : copy w ⁻¹' closedWedge d n = slice n Option.none := by
          ext z; rw [mem_copy_preimage]
          constructor
          · rintro (⟨_, h⟩ | ⟨m, rfl, hm⟩ | ⟨p, rfl, hp⟩)
            · exact (hw h).elim
            · rcases hm with hm | ⟨_, _, _, _, h⟩
              · rw [apex_injective hm]; exact topPt_mem_slice n Option.none
              · cases h
            · rcases hp with h | ⟨_, _, p', hp', hEq⟩
              · cases h
              · cases hEq; exact hp'
          · intro hz
            rcases halfCorkscrew_cases z with rfl | ⟨m, rfl⟩ | ⟨p, rfl⟩
            · exact (neg_notMem_slice n Option.none hz).elim
            · rw [(topPt_mem_slice_iff n m Option.none).mp hz]
              exact Or.inr (Or.inl ⟨n, rfl, Or.inl rfl⟩)
            · exact Or.inr (Or.inr ⟨p, rfl, Or.inr ⟨w, hwd, p, hz, rfl⟩⟩)
        rw [heq]; exact (isClopen_slice n Option.none).1
    · by_cases hw : w ∈ closedWedge d n
      · have heq : copy w ⁻¹' closedWedge d n = {HalfCorkscrew.neg, topPt n} := by
          ext z; rw [mem_copy_preimage]; simp only [mem_insert_iff, mem_singleton_iff]
          constructor
          · rintro (⟨rfl, _⟩ | ⟨m, rfl, hm⟩ | ⟨p, rfl, hp⟩)
            · exact Or.inl rfl
            · rcases hm with hm | ⟨_, _, _, _, h⟩
              · exact Or.inr (congrArg topPt (apex_injective hm))
              · cases h
            · rcases hp with h | ⟨w', hw', _, _, hEq⟩
              · cases h
              · cases hEq; exact (hwd hw').elim
          · rintro (rfl | rfl)
            · exact Or.inl ⟨rfl, hw⟩
            · exact Or.inr (Or.inl ⟨n, rfl, Or.inl rfl⟩)
        rw [heq]; exact isClosed_singleton.union isClosed_singleton
      · have heq : copy w ⁻¹' closedWedge d n = {topPt n} := by
          ext z; rw [mem_copy_preimage, mem_singleton_iff]
          constructor
          · rintro (⟨_, h⟩ | ⟨m, rfl, hm⟩ | ⟨p, rfl, hp⟩)
            · exact (hw h).elim
            · rcases hm with hm | ⟨_, _, _, _, h⟩
              · exact congrArg topPt (apex_injective hm)
              · cases h
            · rcases hp with h | ⟨w', hw', _, _, hEq⟩
              · cases h
              · cases hEq; exact (hwd hw').elim
          · rintro rfl; exact Or.inr (Or.inl ⟨n, rfl, Or.inl rfl⟩)
        rw [heq]; exact isClosed_singleton

/-- `closedWedge d n` is countably metacompact (a one-point wedge of compact copies of
`OnePoint OmegaOne`). -/
theorem countablyMetacompactSpace_closedWedge (d n : ℕ) :
    CountablyMetacompactSpace (closedWedge (B := B) d n) := by
  classical
  refine ⟨fun U hUc hUo hU ↦ ?_⟩
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · exact ⟨∅, by simp, hU, fun _ ↦ Set.toFinite _, by simp⟩
  obtain ⟨u, rfl⟩ := hUc.exists_eq_range hUne
  have hu (i : ℕ) : IsOpen (u i) := hUo (u i) (mem_range_self i)
  let pt : closedWedge (B := B) d n := ⟨.apex n, Or.inl rfl⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i, pt ∈ u i := by
    simpa only [sUnion_range, mem_iUnion] using (hU ▸ mem_univ pt : pt ∈ ⋃₀ range u)
  -- For each `w` with `w.depth = d`, the branch without `.apex n` is open in `closedWedge d n`.
  let branch (w : {w : UltrafilterCorkscrewTree B // w.depth = d}) :
      Set (closedWedge (B := B) d n) :=
    ((↑) : closedWedge (B := B) d n → UltrafilterCorkscrewTree B) ⁻¹' openDesc w.val
  have hbranch_open (w : {w : UltrafilterCorkscrewTree B // w.depth = d}) :
      IsOpen (branch w) := (isOpen_openDesc w.val).preimage continuous_subtype_val
  have hbranch_mem (w : {w : UltrafilterCorkscrewTree B // w.depth = d})
      (z : closedWedge (B := B) d n) :
      z ∈ branch w ↔ ∃ p : HalfCorkscrew.Ord, p.val ∈ slice n Option.none ∧
        z.val = .child w.val p := by
    constructor
    · intro hz
      rcases z.property with h | ⟨w', hw', p, hp, hEq⟩
      · have hmem : (UltrafilterCorkscrewTree.apex n : UltrafilterCorkscrewTree B) ∈
            openDesc w.val := by
          change z.val ∈ openDesc w.val at hz
          rw [h] at hz
          exact hz
        have hdep := depth_ge_of_mem_openDesc hmem
        simp [depth] at hdep
      · have hww' : w' = w.val := (child_mem_openDesc_iff_of_depth (hw'.trans w.property.symm) p).mp
          (by simpa [branch, hEq] using hz)
        subst hww'
        exact ⟨p, hp, hEq⟩
    · rintro ⟨p, _, hEq⟩
      change z.val ∈ openDesc w.val
      rw [hEq]
      exact subset_descHull _ _ ⟨p, rfl⟩
  -- For each `w`, `branch w \ u i₀` is compact (closed subset of the compact image of
  -- `OnePoint OmegaOne`), hence covered by finitely many `u i` (`i ≤ N w`).
  have hfin_branch (w : {w : UltrafilterCorkscrewTree B // w.depth = d}) :
      ∃ N : ℕ, branch w \ u i₀ ⊆ ⋃ i ≤ N, u i := by
    let φ : OnePoint OmegaOne → closedWedge (B := B) d n := fun x ↦
      ⟨copy w.val (chart 0 (UltrafilterPlank.mkNat x n)), by
        cases hx : x using OnePoint.rec with
        | infty =>
          left; exact copy_topPt w.val n
        | coe a =>
          right
          have h1 : chart 0 (UltrafilterPlank.mkNat (a : OnePoint OmegaOne) n) ≠ .neg :=
            fun h ↦ by cases h
          have h2 (m : ℕ) :
              chart 0 (UltrafilterPlank.mkNat (a : OnePoint OmegaOne) n) ≠ topPt m := by
            intro h
            have := chart_injective 0 h
            exact OnePoint.coe_ne_infty a (congrArg (fun p : UltrafilterPlank ↦ p.val.1) this)
          let p : HalfCorkscrew.Ord := ⟨chart 0 (UltrafilterPlank.mkNat (a : OnePoint OmegaOne) n),
            h1, h2⟩
          refine ⟨w.val, w.property, p, ⟨UltrafilterPlank.mkNat (a : OnePoint OmegaOne) n,
            ⟨rfl, trivial⟩, rfl⟩, copy_ord w.val p⟩⟩
    have hφ : Continuous φ :=
      ((continuous_copy w.val).comp
        ((continuous_chart 0).comp (UltrafilterPlank.continuous_mkNat n))).subtype_mk _
    have hcomp : IsCompact (range φ \ u i₀) :=
      (isCompact_range hφ).diff (hu i₀)
    have hsub_range : branch w ⊆ range φ := by
      intro z hz
      obtain ⟨p, ⟨q, ⟨hq2, _⟩, hq⟩, hEq⟩ := (hbranch_mem w z).mp hz
      refine ⟨q.val.1, Subtype.ext ?_⟩
      change copy w.val (chart 0 (UltrafilterPlank.mkNat q.val.1 n)) = z.val
      have hqeq : UltrafilterPlank.mkNat q.val.1 n = q := Subtype.ext (Prod.ext rfl hq2.symm)
      rw [hqeq, hq, copy_ord, hEq]
    have hcov : range φ \ u i₀ ⊆ ⋃ i, u i := fun z _ ↦ by
      simpa only [sUnion_range] using (hU ▸ mem_univ z : z ∈ ⋃₀ range u)
    obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover u hu hcov
    refine ⟨t.sup id, fun z hz ↦ ?_⟩
    obtain ⟨i, hit, hzi⟩ := mem_iUnion₂.mp (ht ⟨hsub_range hz.1, hz.2⟩)
    exact mem_iUnion₂.mpr ⟨i, Finset.le_sup (f := id) hit, hzi⟩
  choose N hN using hfin_branch
  let v (i : ℕ) : Set (closedWedge (B := B) d n) :=
    if i = i₀ then u i₀ else u i ∩ ⋃ (w : {w : UltrafilterCorkscrewTree B // w.depth = d})
      (_ : i ≤ N w), branch w
  refine ⟨range v, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    by_cases hi : i = i₀
    · simp only [v, ite_eq_left hi]; exact hu i₀
    · simp only [v, ite_eq_right hi]
      exact (hu i).inter (isOpen_iUnion fun w ↦ isOpen_iUnion fun _ ↦ hbranch_open w)
  · ext z
    simp only [sUnion_range, mem_iUnion, mem_univ, iff_true]
    by_cases hz₀ : z ∈ u i₀
    · exact ⟨i₀, by simp [v, hz₀]⟩
    · rcases z.property with h | ⟨w, hwd, p, hp, hEq⟩
      · have : z = pt := Subtype.ext h
        exact (hz₀ (this ▸ hi₀)).elim
      · let w' : {w : UltrafilterCorkscrewTree B // w.depth = d} := ⟨w, hwd⟩
        have hzbr : z ∈ branch w' := (hbranch_mem w' z).mpr ⟨p, hp, hEq⟩
        obtain ⟨i, hiN, hzi⟩ := mem_iUnion₂.mp (hN w' ⟨hzbr, hz₀⟩)
        refine ⟨i, ?_⟩
        by_cases hi : i = i₀
        · subst hi; exact (hz₀ hzi).elim
        · simp only [v, ite_eq_right hi]
          exact ⟨hzi, mem_iUnion₂.mpr ⟨w', hiN, hzbr⟩⟩
  · intro z
    rcases z.property with h | ⟨w, hwd, p, hp, hEq⟩
    · apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
      apply (Set.finite_singleton (v i₀)).subset
      rintro _ ⟨⟨_, ⟨i, rfl⟩⟩, hzi, rfl⟩
      by_cases hi : i = i₀
      · subst hi; rfl
      · simp only [v, ite_eq_right hi] at hzi
        obtain ⟨w', _, hbr⟩ := mem_iUnion₂.mp hzi.2
        have hmem : (UltrafilterCorkscrewTree.apex n : UltrafilterCorkscrewTree B) ∈
            openDesc w'.val := by
          change z.val ∈ openDesc w'.val at hbr
          rw [h] at hbr
          exact hbr
        have hdep := depth_ge_of_mem_openDesc hmem
        simp [depth] at hdep
    · let w' : {w : UltrafilterCorkscrewTree B // w.depth = d} := ⟨w, hwd⟩
      apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
      apply (((Set.finite_Iic (N w')).union (Set.finite_singleton i₀)).image v).subset
      rintro _ ⟨⟨_, ⟨i, rfl⟩⟩, hzi, rfl⟩
      by_cases hi : i = i₀
      · exact ⟨i, Or.inr hi, rfl⟩
      · simp only [v, ite_eq_right hi] at hzi
        obtain ⟨w'', hiN, hbr⟩ := mem_iUnion₂.mp hzi.2
        have hweq : w'' = w' := by
          obtain ⟨q, _, hEq'⟩ := (hbranch_mem w'' z).mp hbr
          have h1 : UltrafilterCorkscrewTree.child w p = UltrafilterCorkscrewTree.child w''.val q :=
            hEq.symm.trans hEq'
          cases h1
          exact Subtype.ext rfl
        subst hweq
        exact ⟨i, Or.inl hiN, rfl⟩
  · rintro _ ⟨i, rfl⟩
    by_cases hi : i = i₀
    · exact ⟨u i₀, mem_range_self i₀, by simp [v, hi]⟩
    · exact ⟨u i, mem_range_self i, by simp [v, hi]⟩

/-- Closed column band at depth `d`, level `k + 1`, column `n`. -/
def closedColBand (d k n : ℕ) : Set (UltrafilterCorkscrewTree B) :=
  {z | ∃ w : UltrafilterCorkscrewTree B, w.depth = d ∧
    ∃ p : HalfCorkscrew.Ord, p.val ∈ colImage (k + 1) n ∧ z = .child w p}

/-- `closedColBand d k n` is closed in `UltrafilterCorkscrewTree B`. -/
theorem isClosed_closedColBand (d k n : ℕ) : IsClosed (closedColBand (B := B) d k n) := by
  rw [isClosed_iff]
  refine ⟨?_, fun w ↦ ?_⟩
  · have : (base (B := B)) ⁻¹' closedColBand d k n = ∅ := by
      ext b; simp only [mem_preimage, closedColBand, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨_, _, _, _, h⟩; cases h
    rw [this]; exact isClosed_empty
  · by_cases hwd : w.depth = d
    · have hw_not : w ∉ closedColBand d k n := by
        rintro ⟨w', hw', _, _, rfl⟩; simp [depth] at hwd; omega
      have heq : copy w ⁻¹' closedColBand d k n = colImage (k + 1) n := by
        ext z; rw [mem_copy_preimage]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, _, ⟨_, _, _, _, h⟩⟩ | ⟨p, rfl, ⟨_, _, p', hp', hEq⟩⟩)
          · exact (hw_not h).elim
          · cases h
          · cases hEq; exact hp'
        · intro hz
          have hav := colImage_avoids (Nat.succ_pos k) n hz
          exact Or.inr (Or.inr ⟨⟨z, hav⟩, rfl, ⟨w, hwd, ⟨z, hav⟩, hz, rfl⟩⟩)
      rw [heq]; exact isClosed_colImage (Nat.succ_pos k) n
    · by_cases hw : w ∈ closedColBand d k n
      · have heq : copy w ⁻¹' closedColBand d k n = {HalfCorkscrew.neg} := by
          ext z; rw [mem_copy_preimage, mem_singleton_iff]
          constructor
          · rintro (⟨rfl, _⟩ | ⟨_, _, ⟨_, _, _, _, h⟩⟩ | ⟨_, _, ⟨w', hw', _, _, hEq⟩⟩)
            · rfl
            · cases h
            · cases hEq; exact (hwd hw').elim
          · rintro rfl; exact Or.inl ⟨rfl, hw⟩
        rw [heq]; exact isClosed_singleton
      · have heq : copy w ⁻¹' closedColBand d k n = ∅ := by
          ext z; rw [mem_copy_preimage, mem_empty_iff_false, iff_false]
          rintro (⟨_, h⟩ | ⟨_, _, ⟨_, _, _, _, h⟩⟩ | ⟨_, _, ⟨w', hw', _, _, hEq⟩⟩)
          · exact hw h
          · cases h
          · cases hEq; exact hwd hw'
        rw [heq]; exact isClosed_empty

/-- `closedColBand d k n` is countably metacompact (disjoint open union of compact copies of
`OnePoint OmegaOne`). -/
theorem countablyMetacompactSpace_closedColBand (d k n : ℕ) :
    CountablyMetacompactSpace (closedColBand (B := B) d k n) := by
  let S (w : {w : UltrafilterCorkscrewTree B // w.depth = d}) :
      Set (closedColBand (B := B) d k n) :=
    ((↑) : closedColBand (B := B) d k n → UltrafilterCorkscrewTree B) ⁻¹' openDesc w.val
  refine countablyMetacompactSpace_of_open_disjoint_cover S
    (fun w ↦ (isOpen_openDesc w.val).preimage continuous_subtype_val) ?_ ?_ ?_
  · intro w₁ w₂ hne
    refine disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rcases z.property with ⟨w, hwd, p, _, hEq⟩
    have h1 := (child_mem_openDesc_iff_of_depth (hwd.trans w₁.property.symm) p).mp
      (by simpa [S, hEq] using hz₁)
    have h2 := (child_mem_openDesc_iff_of_depth (hwd.trans w₂.property.symm) p).mp
      (by simpa [S, hEq] using hz₂)
    exact hne (Subtype.ext (h1.symm.trans h2))
  · ext z
    simp only [mem_iUnion, mem_univ, iff_true]
    rcases z.property with ⟨w, hwd, p, _, hEq⟩
    exact ⟨⟨w, hwd⟩, by change z.val ∈ openDesc w; rw [hEq]; exact subset_descHull _ _ ⟨p, rfl⟩⟩
  · intro w
    -- `S w` is the continuous image of the compact space `OnePoint OmegaOne`.
    let φ : OnePoint OmegaOne → S w := fun x ↦
      ⟨⟨copy w.val (chart (k + 1) (UltrafilterPlank.mkNat x n)), by
        have hav := colImage_avoids (Nat.succ_pos k) n (mem_range_self x)
        let p : HalfCorkscrew.Ord := ⟨chart (k + 1) (UltrafilterPlank.mkNat x n), hav⟩
        exact ⟨w.val, w.property, p, mem_range_self x, copy_ord w.val p⟩⟩, by
        have hav := colImage_avoids (Nat.succ_pos k) n (mem_range_self x)
        let p : HalfCorkscrew.Ord := ⟨chart (k + 1) (UltrafilterPlank.mkNat x n), hav⟩
        change copy w.val p.val ∈ openDesc w.val
        rw [copy_ord]; exact subset_descHull _ _ ⟨p, rfl⟩⟩
    have hφ : Continuous φ :=
      (((continuous_copy w.val).comp ((continuous_chart (k + 1)).comp
        (UltrafilterPlank.continuous_mkNat n))).subtype_mk _).subtype_mk _
    have hsurj : Function.Surjective φ := by
      rintro ⟨⟨z, ⟨w', hw', p, ⟨x, hx⟩, rfl⟩⟩, hzS⟩
      have hww' : w' = w.val :=
        (child_mem_openDesc_iff_of_depth (hw'.trans w.property.symm) p).mp hzS
      subst hww'
      refine ⟨x, Subtype.ext (Subtype.ext ?_)⟩
      change copy w.val (chart (k + 1) (UltrafilterPlank.mkNat x n)) = .child w.val p
      dsimp only at hx
      rw [hx, copy_ord]
    let : CompactSpace (S w) := by
      rw [← isCompact_univ_iff, ← hsurj.range_eq]
      exact isCompact_range hφ
    exact inferInstance

/-- Closed top-edge band at depth `d`, level `k + 1`. -/
def closedTopBand (d k : ℕ) : Set (UltrafilterCorkscrewTree B) :=
  {z | ∃ w : UltrafilterCorkscrewTree B, w.depth = d ∧
    ∃ p : HalfCorkscrew.Ord, p.val ∈ topEdgeImage (k + 1) ∧ z = .child w p}

/-- `closedTopBand d k` is closed in `UltrafilterCorkscrewTree B`. -/
theorem isClosed_closedTopBand (d k : ℕ) : IsClosed (closedTopBand (B := B) d k) := by
  rw [isClosed_iff]
  refine ⟨?_, fun w ↦ ?_⟩
  · have : (base (B := B)) ⁻¹' closedTopBand d k = ∅ := by
      ext b; simp only [mem_preimage, closedTopBand, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨_, _, _, _, h⟩; cases h
    rw [this]; exact isClosed_empty
  · by_cases hwd : w.depth = d
    · have hw_not : w ∉ closedTopBand d k := by
        rintro ⟨w', hw', _, _, rfl⟩; simp [depth] at hwd; omega
      have heq : copy w ⁻¹' closedTopBand d k = topEdgeImage (k + 1) := by
        ext z; rw [mem_copy_preimage]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, _, ⟨_, _, _, _, h⟩⟩ | ⟨p, rfl, ⟨_, _, p', hp', hEq⟩⟩)
          · exact (hw_not h).elim
          · cases h
          · cases hEq; exact hp'
        · intro hz
          have hav := topEdgeImage_avoids (k + 1) hz
          exact Or.inr (Or.inr ⟨⟨z, hav⟩, rfl, ⟨w, hwd, ⟨z, hav⟩, hz, rfl⟩⟩)
      rw [heq]; exact isClosed_topEdgeImage (k + 1)
    · by_cases hw : w ∈ closedTopBand d k
      · have heq : copy w ⁻¹' closedTopBand d k = {HalfCorkscrew.neg} := by
          ext z; rw [mem_copy_preimage, mem_singleton_iff]
          constructor
          · rintro (⟨rfl, _⟩ | ⟨_, _, ⟨_, _, _, _, h⟩⟩ | ⟨_, _, ⟨w', hw', _, _, hEq⟩⟩)
            · rfl
            · cases h
            · cases hEq; exact (hwd hw').elim
          · rintro rfl; exact Or.inl ⟨rfl, hw⟩
        rw [heq]; exact isClosed_singleton
      · have heq : copy w ⁻¹' closedTopBand d k = ∅ := by
          ext z; rw [mem_copy_preimage, mem_empty_iff_false, iff_false]
          rintro (⟨_, h⟩ | ⟨_, _, ⟨_, _, _, _, h⟩⟩ | ⟨_, _, ⟨w', hw', _, _, hEq⟩⟩)
          · exact hw h
          · cases h
          · cases hEq; exact hwd hw'
        rw [heq]; exact isClosed_empty

/-- `closedTopBand d k` is countably metacompact (disjoint open union of countably compact copies
of `OmegaOne`). -/
theorem countablyMetacompactSpace_closedTopBand (d k : ℕ) :
    CountablyMetacompactSpace (closedTopBand (B := B) d k) := by
  let S (w : {w : UltrafilterCorkscrewTree B // w.depth = d}) :
      Set (closedTopBand (B := B) d k) :=
    ((↑) : closedTopBand (B := B) d k → UltrafilterCorkscrewTree B) ⁻¹' openDesc w.val
  refine countablyMetacompactSpace_of_open_disjoint_cover S
    (fun w ↦ (isOpen_openDesc w.val).preimage continuous_subtype_val) ?_ ?_ ?_
  · intro w₁ w₂ hne
    refine disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rcases z.property with ⟨w, hwd, p, _, hEq⟩
    have h1 := (child_mem_openDesc_iff_of_depth (hwd.trans w₁.property.symm) p).mp
      (by simpa [S, hEq] using hz₁)
    have h2 := (child_mem_openDesc_iff_of_depth (hwd.trans w₂.property.symm) p).mp
      (by simpa [S, hEq] using hz₂)
    exact hne (Subtype.ext (h1.symm.trans h2))
  · ext z
    simp only [mem_iUnion, mem_univ, iff_true]
    rcases z.property with ⟨w, hwd, p, _, hEq⟩
    exact ⟨⟨w, hwd⟩, by change z.val ∈ openDesc w; rw [hEq]; exact subset_descHull _ _ ⟨p, rfl⟩⟩
  · intro w
    let φ : OmegaOne → S w := fun a ↦
      ⟨⟨copy w.val (chart (k + 1) (UltrafilterPlank.mkCoe a UltrafilterNat.infty)), by
        have hav := topEdgeImage_avoids (k + 1) (mem_range_self a)
        let p : HalfCorkscrew.Ord :=
          ⟨chart (k + 1) (UltrafilterPlank.mkCoe a UltrafilterNat.infty), hav⟩
        exact ⟨w.val, w.property, p, mem_range_self a, copy_ord w.val p⟩⟩, by
        have hav := topEdgeImage_avoids (k + 1) (mem_range_self a)
        let p : HalfCorkscrew.Ord :=
          ⟨chart (k + 1) (UltrafilterPlank.mkCoe a UltrafilterNat.infty), hav⟩
        change copy w.val p.val ∈ openDesc w.val
        rw [copy_ord]; exact subset_descHull _ _ ⟨p, rfl⟩⟩
    have hφ : Continuous φ :=
      (((continuous_copy w.val).comp
        ((continuous_chart (k + 1)).comp
          (UltrafilterPlank.continuous_mkCoe_left UltrafilterNat.infty))).subtype_mk _).subtype_mk _
    have hsurj : Function.Surjective φ := by
      rintro ⟨⟨z, ⟨w', hw', p, ⟨a, ha⟩, rfl⟩⟩, hzS⟩
      have hww' : w' = w.val :=
        (child_mem_openDesc_iff_of_depth (hw'.trans w.property.symm) p).mp hzS
      subst hww'
      refine ⟨a, Subtype.ext (Subtype.ext ?_)⟩
      change copy w.val (chart (k + 1) (UltrafilterPlank.mkCoe a UltrafilterNat.infty)) =
        .child w.val p
      dsimp only at ha
      rw [ha, copy_ord]
    let : CountablyCompactSpace (S w) := by
      rw [← isCountablyCompact_univ_iff, ← hsurj.range_eq]
      simpa only [image_univ] using CountablyCompactSpace.isCountablyCompact_univ.image hφ
    exact inferInstance

/-- `UltrafilterCorkscrewTree B` is countably metacompact whenever `B` is countably metacompact. -/
theorem countablyMetacompactSpace [CountablyMetacompactSpace B] :
    CountablyMetacompactSpace (UltrafilterCorkscrewTree B) := by
  let pieces : Set (Set (UltrafilterCorkscrewTree B)) :=
    {range base} ∪ range (fun p : ℕ × ℕ ↦ closedWedge p.1 p.2) ∪
      range (fun p : ℕ × ℕ × ℕ ↦ closedColBand p.1 p.2.1 p.2.2) ∪
      range (fun p : ℕ × ℕ ↦ closedTopBand p.1 p.2)
  have hcount : pieces.Countable :=
    (((Set.countable_singleton _).union (countable_range _)).union
      (countable_range _)).union (countable_range _)
  have hne : pieces.Nonempty := ⟨range base, Or.inl (Or.inl (Or.inl rfl))⟩
  obtain ⟨C, hC⟩ := hcount.exists_eq_range hne
  have hCmem (i : ℕ) : C i ∈ pieces := hC ▸ mem_range_self i
  refine countablyMetacompactSpace_of_countable_closed_cover C ?_ ?_ ?_
  · intro i
    rcases hCmem i with ((h | ⟨⟨d, n⟩, h⟩) | ⟨⟨d, k, n⟩, h⟩) | ⟨⟨d, k⟩, h⟩
    · rw [mem_singleton_iff] at h; rw [h]; exact isClosedEmbedding_base.isClosed_range
    · exact h ▸ isClosed_closedWedge d n
    · exact h ▸ isClosed_closedColBand d k n
    · exact h ▸ isClosed_closedTopBand d k
  · ext z
    simp only [mem_iUnion, mem_univ, iff_true]
    have hz : z ∈ ⋃₀ pieces := by
      cases z with
      | base b =>
        exact mem_sUnion_of_mem (t := range base) ⟨b, rfl⟩ (Or.inl (Or.inl (Or.inl rfl)))
      | apex n =>
        exact mem_sUnion_of_mem (t := closedWedge 0 n) (Or.inl rfl)
          (Or.inl (Or.inl (Or.inr ⟨(0, n), rfl⟩)))
      | child w p =>
        rcases ord_mem_cover p with ⟨n, hn⟩ | ⟨k, hk, n, hkn⟩ | ⟨k, hk, hk'⟩
        · exact mem_sUnion_of_mem (t := closedWedge w.depth n) (Or.inr ⟨w, rfl, p, hn, rfl⟩)
            (Or.inl (Or.inl (Or.inr ⟨(w.depth, n), rfl⟩)))
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          exact mem_sUnion_of_mem (t := closedColBand w.depth k' n) ⟨w, rfl, p, hkn, rfl⟩
            (Or.inl (Or.inr ⟨(w.depth, k', n), rfl⟩))
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          exact mem_sUnion_of_mem (t := closedTopBand w.depth k') ⟨w, rfl, p, hk', rfl⟩
            (Or.inr ⟨(w.depth, k'), rfl⟩)
    rw [hC, sUnion_range] at hz
    exact mem_iUnion.mp hz
  · intro i
    rcases hCmem i with ((h | ⟨⟨d, n⟩, h⟩) | ⟨⟨d, k, n⟩, h⟩) | ⟨⟨d, k⟩, h⟩
    · rw [mem_singleton_iff] at h; rw [h]
      exact (Homeomorph.countablyMetacompactSpace_iff
        isClosedEmbedding_base.isEmbedding.toHomeomorph).mp inferInstance
    · exact h ▸ countablyMetacompactSpace_closedWedge d n
    · exact h ▸ countablyMetacompactSpace_closedColBand d k n
    · exact h ▸ countablyMetacompactSpace_closedTopBand d k

end Basic

end UltrafilterCorkscrewTree

end TopologyByExample
