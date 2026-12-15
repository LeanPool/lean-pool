/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Real.Cardinality
public import LeanPool.TopologyByExample.Theorems.ArcConnectedness
public import LeanPool.TopologyByExample.Theorems.BiconnectedObstructions
public import LeanPool.TopologyByExample.Theorems.Connectedness
public import LeanPool.TopologyByExample.Theorems.ConnectednessExtremes
public import LeanPool.TopologyByExample.Theorems.Disconnectedness
public import LeanPool.TopologyByExample.Theorems.GridProperties
public import LeanPool.TopologyByExample.Theorems.Metacompactness

/-!
# Right-order real and reverse-natural extensions

This file defines two ultraconnected, non-countably-metacompact extension functors on an arbitrary
topological space `X`:

1. `TopologyByExample.RayExtension X`: `X ⊕ ℝ`, where open sets not meeting `ℝ` are open subsets
   of `X` and open sets meeting `ℝ` contain all of `X` together with an open upper ray `(a, ∞)` of
   `ℝ`.
2. `TopologyByExample.ReverseNatExtension X`: `X ⊕ ℕ`, where open sets not meeting `ℕ` are open
   subsets of `X` and open sets meeting `ℕ` contain all of `X` together with a downward-closed
   subset of `ℕ` (either `{k | k ≤ n}` or `ℕ`).

Both extensions are always ultraconnected (hence normal, strongly connected, and path connected),
T₀ when `X` is T₀, not T₁, not countably metacompact, and not biconnected, and both preserve and
reflect complete normality, local connectedness, and local path connectedness. `RayExtension X` is
never scattered and preserves arc connectedness and local arc connectedness (for nontrivial `X`);
`ReverseNatExtension X` preserves and reflects scatteredness, and fails arc connectedness whenever
`X` is totally path disconnected.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

/-! ## `RayExtension` -/

/-- Extending a topological space `X` at the top by the right-order real line. -/
def RayExtension (X : Type*) : Type _ := X ⊕ ℝ

namespace RayExtension

variable {X : Type*}

/-- Inclusion of `X` into `RayExtension X`. -/
def inl (x : X) : RayExtension X := Sum.inl x

/-- Inclusion of `ℝ` into `RayExtension X`. -/
def inr (r : ℝ) : RayExtension X := Sum.inr r

theorem inl_injective : Function.Injective (inl : X → RayExtension X) := Sum.inl_injective

theorem inr_injective : Function.Injective (inr : ℝ → RayExtension X) := Sum.inr_injective

theorem inl_ne_inr (x : X) (r : ℝ) : inl x ≠ inr r := Sum.inl_ne_inr

instance nonempty : Nonempty (RayExtension X) := ⟨inr 0⟩

instance nontrivial : Nontrivial (RayExtension X) :=
  ⟨⟨inr 0, inr 1, fun h ↦ by have := inr_injective h; norm_num at this⟩⟩

variable [TopologicalSpace X]

/-- Open-set predicate defining the topology on `RayExtension X`. -/
def IsOpenSet (U : Set (RayExtension X)) : Prop :=
  IsOpen (inl ⁻¹' U) ∧
  (∀ r : ℝ, inr r ∈ U → ∃ a < r, ∀ s : ℝ, a < s → inr s ∈ U) ∧
  ((∃ r : ℝ, inr r ∈ U) → ∀ x : X, inl x ∈ U)

instance instTopologicalSpace : TopologicalSpace (RayExtension X) where
  IsOpen := IsOpenSet
  isOpen_univ := ⟨isOpen_univ, fun r _ ↦ ⟨r - 1, by linarith, fun _ _ ↦ trivial⟩,
    fun _ _ ↦ trivial⟩
  isOpen_inter U V hU hV := by
    refine ⟨hU.1.inter hV.1, fun r ⟨hrU, hrV⟩ ↦ ?_, fun ⟨r, hrU, hrV⟩ x ↦
      ⟨hU.2.2 ⟨r, hrU⟩ x, hV.2.2 ⟨r, hrV⟩ x⟩⟩
    obtain ⟨a₁, ha₁, h₁⟩ := hU.2.1 r hrU
    obtain ⟨a₂, ha₂, h₂⟩ := hV.2.1 r hrV
    exact ⟨max a₁ a₂, max_lt ha₁ ha₂, fun s hs ↦
      ⟨h₁ s ((le_max_left _ _).trans_lt hs), h₂ s ((le_max_right _ _).trans_lt hs)⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨?_, fun r hr ↦ ?_, fun ⟨r, hr⟩ x ↦ ?_⟩
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun U hU ↦ (hS U hU).1
    · obtain ⟨U, hU, hrU⟩ := mem_sUnion.1 hr
      obtain ⟨a, ha, hs⟩ := (hS U hU).2.1 r hrU
      exact ⟨a, ha, fun s h ↦ mem_sUnion.2 ⟨U, hU, hs s h⟩⟩
    · obtain ⟨U, hU, hrU⟩ := mem_sUnion.1 hr
      exact mem_sUnion.2 ⟨U, hU, (hS U hU).2.2 ⟨r, hrU⟩ x⟩

theorem isOpen_iff {U : Set (RayExtension X)} : IsOpen U ↔ IsOpenSet U := Iff.rfl

/-- Canonical basic open upper ray `X ⊔ (a, ∞)` in `RayExtension X`. -/
def ray (a : ℝ) : Set (RayExtension X) :=
  { z | match z with
    | Sum.inl _ => True
    | Sum.inr r => a < r }

theorem isOpen_ray (a : ℝ) : IsOpen (ray (X := X) a) :=
  ⟨isOpen_univ, fun _ hr ↦ ⟨a, hr, fun _ hs ↦ hs⟩, fun _ _ ↦ trivial⟩

theorem continuous_inl : Continuous (inl : X → RayExtension X) :=
  continuous_def.2 fun _ hU ↦ hU.1

/-- `inr : ℝ → RayExtension X` is continuous from the Euclidean real line. -/
theorem continuous_inr : Continuous (inr : ℝ → RayExtension X) := by
  rw [continuous_def]
  intro U hU
  rw [Metric.isOpen_iff]
  intro r hr
  obtain ⟨a, har, ha⟩ := hU.2.1 r hr
  refine ⟨r - a, sub_pos.2 har, fun s hs ↦ ha s ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hs
  linarith [(abs_lt.1 hs).1]

/-- `X` embeds as an open subspace of `RayExtension X`. -/
theorem isOpenEmbedding_inl : IsOpenEmbedding (inl : X → RayExtension X) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_inl inl_injective
    fun U hU ↦ ?_
  refine ⟨?_, fun r hr ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · rwa [preimage_image_eq U inl_injective]
  · rcases hr with ⟨x, _, hx⟩
    exact (inl_ne_inr x r hx).elim
  · rcases hr with ⟨x, _, hx⟩
    exact (inl_ne_inr x r hx).elim

theorem specializes_inl_inr (x : X) (r : ℝ) : inl x ⤳ inr r := by
  rw [specializes_iff_forall_open]
  intro U hU hr
  exact hU.2.2 ⟨r, hr⟩ x

theorem specializes_inr_inr {r s : ℝ} (hrs : r ≤ s) :
    (inr s : RayExtension X) ⤳ inr r := by
  rw [specializes_iff_forall_open]
  intro U hU hr
  obtain ⟨a, har, ha⟩ := hU.2.1 r hr
  exact ha s (lt_of_lt_of_le har hrs)

/-- `RayExtension X` is ultraconnected. -/
instance ultraconnectedSpace : UltraconnectedSpace (RayExtension X) := by
  rw [ultraconnectedSpace_iff_exists_specializes]
  intro z₁ z₂
  rcases z₁ with x₁ | r₁ <;> rcases z₂ with x₂ | r₂
  · exact ⟨inr 0, specializes_inl_inr x₁ 0, specializes_inl_inr x₂ 0⟩
  · exact ⟨inr r₂, specializes_inl_inr x₁ r₂, specializes_rfl⟩
  · exact ⟨inr r₁, specializes_rfl, specializes_inl_inr x₂ r₁⟩
  · exact ⟨inr (min r₁ r₂), specializes_inr_inr (min_le_left _ _),
      specializes_inr_inr (min_le_right _ _)⟩

/-- `RayExtension X` is connected. -/
instance connectedSpace : ConnectedSpace (RayExtension X) where
  isPreconnected_univ := (inferInstance : PreconnectedSpace (RayExtension X)).isPreconnected_univ
  toNonempty := inferInstance

/-- `RayExtension X` is path connected. -/
instance pathConnectedSpace : PathConnectedSpace (RayExtension X) :=
  PathPreconnectedSpace.pathConnectedSpace

/-- `RayExtension X` is T₀ whenever `X` is T₀. -/
instance t0Space [T0Space X] : T0Space (RayExtension X) := by
  refine ⟨fun z₁ z₂ hin ↦ ?_⟩
  rcases z₁ with x₁ | r₁ <;> rcases z₂ with x₂ | r₂
  · have hx : Inseparable x₁ x₂ := by
      rw [inseparable_iff_forall_isOpen]
      intro U hU
      have h := inseparable_iff_forall_isOpen.1 hin (inl '' U) (isOpenEmbedding_inl.isOpenMap U hU)
      change inl x₁ ∈ inl '' U ↔ inl x₂ ∈ inl '' U at h
      simpa [inl_injective.mem_set_image] using h
    exact congrArg inl hx.eq
  · have h2 : inr r₂ ∈ inl '' univ :=
      (inseparable_iff_forall_isOpen.1 hin (inl '' univ)
        (isOpenEmbedding_inl.isOpenMap univ isOpen_univ)).1 ⟨x₁, trivial, rfl⟩
    rcases h2 with ⟨y, _, hy⟩
    exact (inl_ne_inr y r₂ hy).elim
  · have h1 : inr r₁ ∈ inl '' univ :=
      (inseparable_iff_forall_isOpen.1 hin (inl '' univ)
        (isOpenEmbedding_inl.isOpenMap univ isOpen_univ)).2 ⟨x₂, trivial, rfl⟩
    rcases h1 with ⟨y, _, hy⟩
    exact (inl_ne_inr y r₁ hy).elim
  · by_contra hne
    rcases lt_or_gt_of_ne (fun h ↦ hne (congrArg inr h)) with hlt | hgt
    · have h1 : inr r₁ ∈ ray (X := X) r₁ :=
        (inseparable_iff_forall_isOpen.1 hin (ray r₁) (isOpen_ray r₁)).2 hlt
      exact lt_irrefl r₁ h1
    · have h2 : inr r₂ ∈ ray (X := X) r₂ :=
        (inseparable_iff_forall_isOpen.1 hin (ray r₂) (isOpen_ray r₂)).1 hgt
      exact lt_irrefl r₂ h2

/-- `RayExtension X` is never T₁. -/
theorem not_t1Space : ¬T1Space (RayExtension X) := fun _ ↦ by
  have heq : (inr (1 : ℝ) : RayExtension X) = inr 0 :=
    (specializes_inr_inr (X := X) (by norm_num : (0 : ℝ) ≤ 1)).eq
  have := inr_injective heq
  norm_num at this

/-- `RayExtension X` is never countably metacompact. -/
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace (RayExtension X) := by
  classical
  intro hCM
  let U : Set (Set (RayExtension X)) := range fun n : ℕ ↦ ray (-(n : ℝ))
  have hUc : U.Countable := countable_range _
  have hUo : ∀ u ∈ U, IsOpen u := by
    rintro _ ⟨n, rfl⟩
    exact isOpen_ray _
  have hUcov : ⋃₀ U = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    rcases z with x | r
    · exact mem_sUnion.2 ⟨ray 0, ⟨0, by simp⟩, trivial⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt (-r)
      exact mem_sUnion.2 ⟨ray (-(n : ℝ)), ⟨n, rfl⟩, by change -(n : ℝ) < r; linarith⟩
  obtain ⟨V, hVo, hVcov, hVpf, hVref⟩ := hCM.pointFinite_refinement U hUc hUo hUcov
  have hbound : ∀ v : V, ∃ n : ℕ, (v : Set (RayExtension X)) ⊆ ray (-(n : ℝ)) := fun v ↦ by
    obtain ⟨_, ⟨n, rfl⟩, hvn⟩ := hVref v v.property
    exact ⟨n, hvn⟩
  choose nOf hnOf using hbound
  let F : Set V := { v : V | inr 0 ∈ (v : Set (RayExtension X)) }
  have hF_fin : F.Finite := hVpf (inr 0)
  let M : ℕ := hF_fin.toFinset.sup nOf + 1
  obtain ⟨v₀, hv₀, hmemM⟩ := mem_sUnion.1 (hVcov ▸ mem_univ (inr (-(M : ℝ))) :
    inr (-(M : ℝ)) ∈ ⋃₀ V)
  have hmem0 : inr 0 ∈ v₀ :=
    (specializes_inr_inr (X := X) (neg_nonpos.2 (Nat.cast_nonneg M))).mem_open (hVo v₀ hv₀) hmemM
  have hv₀F : (⟨v₀, hv₀⟩ : V) ∈ hF_fin.toFinset := hF_fin.mem_toFinset.2 hmem0
  have hle : nOf ⟨v₀, hv₀⟩ ≤ hF_fin.toFinset.sup nOf := Finset.le_sup hv₀F
  have hlt : -(nOf ⟨v₀, hv₀⟩ : ℝ) < -(M : ℝ) := hnOf ⟨v₀, hv₀⟩ hmemM
  have hM : (nOf ⟨v₀, hv₀⟩ : ℝ) < (M : ℝ) := by
    have : nOf ⟨v₀, hv₀⟩ < M := Nat.lt_succ_of_le hle
    exact_mod_cast this
  linarith

/-- `RayExtension X` is completely normal if and only if `X` is completely normal. -/
theorem completelyNormalSpace_iff :
    CompletelyNormalSpace (RayExtension X) ↔ CompletelyNormalSpace X := by
  refine ⟨fun _ ↦ isOpenEmbedding_inl.isInducing.completelyNormalSpace,
    fun _ ↦ ⟨fun A B hAB hBA ↦ separatedNhds_iff_disjoint.1 ?_⟩⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, haA⟩
  · exact ⟨∅, univ, isOpen_empty, isOpen_univ, Subset.rfl, subset_univ _, empty_disjoint univ⟩
  rcases B.eq_empty_or_nonempty with rfl | ⟨b, hbB⟩
  · exact ⟨univ, ∅, isOpen_univ, isOpen_empty, subset_univ _, Subset.rfl, disjoint_empty univ⟩
  have hno_inr : ∀ {S T : Set (RayExtension X)}, Disjoint (closure S) T → Disjoint S (closure T) →
      S.Nonempty → ∀ r : ℝ, inr r ∉ T := by
    intro S T hST hTS ⟨s, hsS⟩ r hrT
    rcases s with x | t
    · exact disjoint_left.1 hST
        (closure_mono (singleton_subset_iff.2 hsS) (specializes_inl_inr x r).mem_closure) hrT
    · rcases le_total r t with hrt | htr
      · exact disjoint_left.1 hST
          (closure_mono (singleton_subset_iff.2 hsS) (specializes_inr_inr hrt).mem_closure) hrT
      · exact disjoint_left.1 hTS hsS
          (closure_mono (singleton_subset_iff.2 hrT) (specializes_inr_inr htr).mem_closure)
  have hA_sub : A ⊆ range inl := fun z hz ↦ by
    rcases z with x | r
    · exact ⟨x, rfl⟩
    · exact (hno_inr hBA.symm hAB.symm ⟨b, hbB⟩ r hz).elim
  have hB_sub : B ⊆ range inl := fun z hz ↦ by
    rcases z with x | r
    · exact ⟨x, rfl⟩
    · exact (hno_inr hAB hBA ⟨a, haA⟩ r hz).elim
  have h1 : Disjoint (closure (inl ⁻¹' A)) (inl ⁻¹' B) :=
    (hAB.preimage inl).mono_left (continuous_inl.closure_preimage_subset A)
  have h2 : Disjoint (inl ⁻¹' A) (closure (inl ⁻¹' B)) :=
    (hBA.preimage inl).mono_right (continuous_inl.closure_preimage_subset B)
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := separatedNhds_iff_disjoint.2 (completely_normal h1 h2)
  refine ⟨inl '' U, inl '' V,
    isOpenEmbedding_inl.isOpenMap U hU, isOpenEmbedding_inl.isOpenMap V hV,
    fun z hz ↦ ?_, fun z hz ↦ ?_, disjoint_image_of_injective inl_injective hUV⟩
  · obtain ⟨x, rfl⟩ := hA_sub hz
    exact ⟨x, hAU hz, rfl⟩
  · obtain ⟨x, rfl⟩ := hB_sub hz
    exact ⟨x, hBV hz, rfl⟩

/-- `RayExtension X` is completely normal whenever `X` is completely normal. -/
instance completelyNormalSpace [CompletelyNormalSpace X] :
    CompletelyNormalSpace (RayExtension X) :=
  completelyNormalSpace_iff.2 ‹_›

/-- `RayExtension X` is never biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace (RayExtension X) := fun _ ↦ by
  let S₁ : Set (RayExtension X) := inr '' Iio (0 : ℝ)
  let S₂ : Set (RayExtension X) := inr '' Ici (0 : ℝ)
  have hconn₁ : IsPreconnected S₁ :=
    isPreconnected_Iio.image inr continuous_inr.continuousOn
  have hconn₂ : IsPreconnected S₂ :=
    isPreconnected_Ici.image inr continuous_inr.continuousOn
  have hdisj : Disjoint S₁ S₂ :=
    disjoint_image_of_injective inr_injective
      (disjoint_left.2 fun _ h1 h2 ↦ not_lt.2 h2 h1)
  have hnt₁ : S₁.Nontrivial :=
    ⟨inr (-2), ⟨-2, by norm_num, rfl⟩, inr (-1), ⟨-1, by norm_num, rfl⟩,
      fun h ↦ by have := inr_injective h; norm_num at this⟩
  have hnt₂ : S₂.Nontrivial :=
    ⟨inr 0, ⟨0, le_rfl, rfl⟩, inr 1, ⟨1, by norm_num, rfl⟩,
      fun h ↦ by have := inr_injective h; norm_num at this⟩
  rcases BiconnectedSpace.subsingleton_or_subsingleton hconn₁ hconn₂ hdisj with hs | hs
  · exact hnt₁.not_subsingleton hs
  · exact hnt₂.not_subsingleton hs

/-- `RayExtension X` is never scattered. -/
theorem not_scatteredSpace : ¬ScatteredSpace (RayExtension X) := fun hS ↦ by
  let S : Set (RayExtension X) := range inr
  have hpp : Preperfect S := by
    rintro _ ⟨r, rfl⟩
    rw [accPt_iff_nhds]
    intro U hU
    obtain ⟨W, hWU, hW, hrW⟩ := mem_nhds_iff.1 hU
    obtain ⟨a, har, ha⟩ := hW.2.1 r hrW
    refine ⟨inr (r + 1), ⟨hWU (ha (r + 1) (by linarith)), ⟨r + 1, rfl⟩⟩, fun heq ↦ ?_⟩
    have := inr_injective heq
    linarith
  have hempty : S = ∅ := hS.eq_empty_of_preperfect S hpp
  have hmem : (inr 0 : RayExtension X) ∈ S := ⟨0, rfl⟩
  rw [hempty] at hmem
  exact hmem

/-- `RayExtension X` is never totally path disconnected. -/
theorem not_totallyPathDisconnectedSpace : ¬TotallyPathDisconnectedSpace (RayExtension X) :=
  fun h ↦ by
    have hj : Joined (inr (1 : ℝ) : RayExtension X) (inr 0) :=
      ((specializes_inr_inr (X := X) (by norm_num : (0 : ℝ) ≤ 1)).joinedIn
        (mem_univ _) (mem_univ _)).joined
    have heq := h.eq_of_joined _ _ hj
    have := inr_injective heq
    norm_num at this

/-- Every basic open ray `ray a` is path connected. -/
theorem isPathConnected_ray (a : ℝ) : IsPathConnected (ray (X := X) a) := by
  refine ⟨inr (a + 1), by change a < a + 1; linarith, fun z hz ↦ ?_⟩
  rcases z with x | r
  · exact ((specializes_inl_inr x (a + 1)).joinedIn (F := ray a) trivial
      (by change a < a + 1; linarith)).symm
  · let M : ℝ := max r (a + 1)
    have hM : inr M ∈ ray (X := X) a := lt_of_lt_of_le (lt_add_one a) (le_max_right _ _)
    have h1 : JoinedIn (ray (X := X) a) (inr M) (inr (a + 1)) :=
      (specializes_inr_inr (le_max_right r (a + 1))).joinedIn hM (by change a < a + 1; linarith)
    have h2 : JoinedIn (ray (X := X) a) (inr M) (inr r) :=
      (specializes_inr_inr (le_max_left r (a + 1))).joinedIn hM hz
    exact h1.symm.trans h2

/-- `RayExtension X` is locally connected if and only if `X` is locally connected. -/
theorem locallyConnectedSpace_iff :
    LocallyConnectedSpace (RayExtension X) ↔ LocallyConnectedSpace X := by
  refine ⟨fun _ ↦ isOpenEmbedding_inl.locallyConnectedSpace, fun _ ↦ ?_⟩
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro z S hS
  obtain ⟨W, hWS, hW, hzW⟩ := mem_nhds_iff.1 hS
  rcases z with x | r
  · obtain ⟨V, hVnhds, hVconn, hVW⟩ :=
      locallyConnectedSpace_iff_connected_subsets.1 ‹_› x (inl ⁻¹' W) (hW.1.mem_nhds hzW)
    refine ⟨inl '' V, ?_, hVconn.image inl continuous_inl.continuousOn, ?_⟩
    · change inl '' V ∈ 𝓝 (inl x)
      rw [← isOpenEmbedding_inl.map_nhds_eq x]
      exact Filter.image_mem_map hVnhds
    · rintro _ ⟨u, hu, rfl⟩
      exact hWS (hVW hu)
  · obtain ⟨a, har, ha⟩ := hW.2.1 r hzW
    refine ⟨ray a, (isOpen_ray a).mem_nhds har,
      (isPathConnected_ray a).isConnected.isPreconnected, ?_⟩
    intro w hw
    rcases w with x | s
    · exact hWS (hW.2.2 ⟨r, hzW⟩ x)
    · exact hWS (ha s hw)

/-- `RayExtension X` is locally path connected if and only if `X` is locally path connected. -/
theorem locallyPathConnectedSpace_iff :
    LocallyPathConnectedSpace (RayExtension X) ↔ LocallyPathConnectedSpace X := by
  refine ⟨fun _ ↦ isOpenEmbedding_inl.locallyPathConnectedSpace, fun _ ↦ ?_⟩
  constructor
  intro z
  rw [hasBasis_self]
  intro S hS
  obtain ⟨W, hWS, hW, hzW⟩ := mem_nhds_iff.1 hS
  rcases z with x | r
  · obtain ⟨V, hVnhds, hVpc, hVW⟩ :=
      (hasBasis_self.1 (LocallyPathConnectedSpace.path_connected_basis x)) (inl ⁻¹' W)
        (hW.1.mem_nhds hzW)
    refine ⟨inl '' V, ?_, hVpc.image continuous_inl, ?_⟩
    · change inl '' V ∈ 𝓝 (inl x)
      rw [← isOpenEmbedding_inl.map_nhds_eq x]
      exact Filter.image_mem_map hVnhds
    · rintro _ ⟨u, hu, rfl⟩
      exact hWS (hVW hu)
  · obtain ⟨a, har, ha⟩ := hW.2.1 r hzW
    refine ⟨ray a, (isOpen_ray a).mem_nhds har, isPathConnected_ray a, ?_⟩
    intro w hw
    rcases w with x | s
    · exact hWS (hW.2.2 ⟨r, hzW⟩ x)
    · exact hWS (ha s hw)

/-- An injective path from `inl x` to `inr r` staying inside `ray a` whenever `a < r`. -/
private theorem exists_injective_path_inl_inr [ArcConnectedSpace X] [Nontrivial X]
    (x : X) (r : ℝ) :
    ∃ p : Path (inl x) (inr r), Function.Injective p ∧
      ∀ t : unitInterval, (∃ y, p t = inl y) ∨ (∃ s : ℝ, r ≤ s ∧ p t = inr s) := by
  obtain ⟨x', hxx'⟩ := exists_ne x
  obtain ⟨α, hα⟩ := ArcConnectedSpace.exists_injective_path x x' hxx'.symm
  let g : unitInterval → RayExtension X := fun t ↦
    if h : t.val < 1 / 2 then
      inl (α ⟨2 * t.val, by linarith [t.property.1], by linarith⟩)
    else
      inr (r + (1 - t.val))
  have hg_cont : Continuous g := by
    rw [continuous_def]
    intro W hW
    by_cases hmeet : ∃ s : ℝ, inr s ∈ W
    · rw [isOpen_iff_mem_nhds]
      intro t₀ ht₀
      by_cases ht : t₀.val < 1 / 2
      · refine Filter.mem_of_superset
          ((isOpen_lt continuous_subtype_val continuous_const).mem_nhds ht) fun t hlt ↦ ?_
        have hlt' : t.val < 1 / 2 := hlt
        change g t ∈ W
        dsimp only [g]
        rw [dite_eq_left hlt']
        exact hW.2.2 hmeet _
      · have hgt : inr (r + (1 - t₀.val)) ∈ W := by
          change g t₀ ∈ W at ht₀
          dsimp only [g] at ht₀
          rwa [dite_eq_right ht] at ht₀
        obtain ⟨c, hc, hcs⟩ := hW.2.1 (r + (1 - t₀.val)) hgt
        let S : Set unitInterval := { t : unitInterval | c < r + (1 - t.val) }
        have hS_open : IsOpen S :=
          isOpen_lt continuous_const
            (continuous_const.add (continuous_const.sub continuous_subtype_val))
        refine Filter.mem_of_superset (hS_open.mem_nhds hc) fun t hts ↦ ?_
        change g t ∈ W
        dsimp only [g]
        split_ifs
        · exact hW.2.2 hmeet _
        · exact hcs _ hts
    · push Not at hmeet
      let h1 : unitInterval → unitInterval := fun t ↦ projIcc 0 1 zero_le_one (2 * t.val)
      have hh1_cont : Continuous h1 :=
        continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)
      have hpre : g ⁻¹' W =
          { t : unitInterval | t.val < 1 / 2 } ∩ (α ∘ h1) ⁻¹' (inl ⁻¹' W) := by
        ext t
        constructor
        · intro ht
          by_cases hlt : t.val < 1 / 2
          · refine ⟨hlt, ?_⟩
            have hmem : α ⟨2 * t.val, by linarith [t.property.1], by linarith⟩ ∈ inl ⁻¹' W := by
              change g t ∈ W at ht
              dsimp only [g] at ht
              rwa [dite_eq_left hlt] at ht
            have heq : h1 t = ⟨2 * t.val, by linarith [t.property.1], by linarith⟩ :=
              Set.projIcc_of_mem zero_le_one
                (show (2 * t.val : ℝ) ∈ Set.Icc 0 1 from ⟨by linarith [t.property.1], by linarith⟩)
            change α (h1 t) ∈ inl ⁻¹' W
            rwa [heq]
          · exfalso
            have hmem : inr (r + (1 - t.val)) ∈ W := by
              change g t ∈ W at ht
              dsimp only [g] at ht
              rwa [dite_eq_right hlt] at ht
            exact hmeet _ hmem
        · rintro ⟨hlt, hmem⟩
          have hlt' : t.val < 1 / 2 := hlt
          change g t ∈ W
          dsimp only [g]
          rw [dite_eq_left hlt']
          have heq : h1 t = ⟨2 * t.val, by linarith [t.property.1], by linarith⟩ :=
            Set.projIcc_of_mem zero_le_one
              (show (2 * t.val : ℝ) ∈ Set.Icc 0 1 from ⟨by linarith [t.property.1], by linarith⟩)
          change α (h1 t) ∈ inl ⁻¹' W at hmem
          rwa [heq] at hmem
      rw [hpre]
      exact (isOpen_lt continuous_subtype_val continuous_const).inter
        (hW.1.preimage (α.continuous.comp hh1_cont))
  have hg_inj : Function.Injective g := by
    intro t₁ t₂ heq
    by_cases h1 : t₁.val < 1 / 2 <;> by_cases h2 : t₂.val < 1 / 2
    · dsimp only [g] at heq
      rw [dite_eq_left h1, dite_eq_left h2] at heq
      have hαeq := hα (inl_injective heq)
      have hval : 2 * t₁.val = 2 * t₂.val := congrArg Subtype.val hαeq
      exact Subtype.ext (by linarith)
    · dsimp only [g] at heq
      rw [dite_eq_left h1, dite_eq_right h2] at heq
      exact (inl_ne_inr _ _ heq).elim
    · dsimp only [g] at heq
      rw [dite_eq_right h1, dite_eq_left h2] at heq
      exact (inl_ne_inr _ _ heq.symm).elim
    · dsimp only [g] at heq
      rw [dite_eq_right h1, dite_eq_right h2] at heq
      have hval := inr_injective heq
      exact Subtype.ext (by linarith)
  have hsrc : g 0 = inl x := by
    have h0 : (0 : unitInterval).val < 1 / 2 := by norm_num
    dsimp only [g]
    rw [dite_eq_left h0]
    have hzero : (⟨2 * (0 : unitInterval).val, by norm_num, by norm_num⟩ : unitInterval) = 0 := by
      apply Subtype.ext
      norm_num
    rw [hzero, α.source]
  have htgt : g 1 = inr r := by
    have h1 : ¬((1 : unitInterval).val < 1 / 2) := by norm_num
    dsimp only [g]
    rw [dite_eq_right h1]
    have hval : r + (1 - (1 : unitInterval).val) = r := by norm_num
    rw [hval]
  refine ⟨{ toFun := g, continuous_toFun := hg_cont, source' := hsrc, target' := htgt },
    hg_inj, fun t ↦ ?_⟩
  by_cases hlt : t.val < 1 / 2
  · refine Or.inl ⟨α ⟨2 * t.val, by linarith [t.property.1], by linarith⟩, ?_⟩
    change g t = _
    dsimp only [g]
    rw [dite_eq_left hlt]
  · refine Or.inr ⟨r + (1 - t.val), by linarith [t.property.2], ?_⟩
    change g t = _
    dsimp only [g]
    rw [dite_eq_right hlt]

/-- Every open ray `ray a` is arc connected whenever `X` is arc connected and nontrivial. -/
theorem arcConnectedSpace_ray [ArcConnectedSpace X] [Nontrivial X] (a : ℝ) :
    ArcConnectedSpace (ray (X := X) a) := by
  refine ⟨fun z₁ z₂ hne ↦ ?_⟩
  have lift : ∀ {u v : ray (X := X) a} (p : Path u.val v.val), Function.Injective p →
      (∀ t, p t ∈ ray a) → ∃ q : Path u v, Function.Injective q := fun p hp hmem ↦
    ⟨{ toFun := fun t ↦ ⟨p t, hmem t⟩
       continuous_toFun := p.continuous.subtype_mk _
       source' := Subtype.ext p.source
       target' := Subtype.ext p.target },
     fun _ _ h ↦ hp (congrArg Subtype.val h)⟩
  rcases z₁ with ⟨x₁ | r₁, h₁⟩ <;> rcases z₂ with ⟨x₂ | r₂, h₂⟩
  · have hx : x₁ ≠ x₂ := fun h ↦ hne (Subtype.ext (congrArg inl h))
    obtain ⟨α, hα⟩ := ArcConnectedSpace.exists_injective_path x₁ x₂ hx
    exact lift (α.map continuous_inl) (inl_injective.comp hα) fun _ ↦ trivial
  · obtain ⟨p, hp, hmem⟩ := exists_injective_path_inl_inr x₁ r₂
    refine lift (u := ⟨inl x₁, h₁⟩) (v := ⟨inr r₂, h₂⟩) p hp fun t ↦ ?_
    rcases hmem t with ⟨y, hy⟩ | ⟨s, hrs, hs⟩
    · rw [hy]; trivial
    · rw [hs]; exact lt_of_lt_of_le h₂ hrs
  · obtain ⟨p, hp, hmem⟩ := exists_injective_path_inl_inr x₂ r₁
    refine lift (u := ⟨inr r₁, h₁⟩) (v := ⟨inl x₂, h₂⟩) p.symm (fun t₁ t₂ h ↦ ?_) fun t ↦ ?_
    · have h1 := hp h
      exact Subtype.ext (by
        have := congrArg Subtype.val h1
        change 1 - t₁.val = 1 - t₂.val at this
        linarith)
    · rcases hmem (unitInterval.symm t) with ⟨y, hy⟩ | ⟨s, hrs, hs⟩
      · change p (unitInterval.symm t) ∈ ray a
        rw [hy]; trivial
      · change p (unitInterval.symm t) ∈ ray a
        rw [hs]; exact lt_of_lt_of_le h₁ hrs
  · have hr : r₁ ≠ r₂ := fun h ↦ hne (Subtype.ext (congrArg inr h))
    let f : unitInterval → ℝ := fun t ↦ (1 - t.val) * r₁ + t.val * r₂
    have hf_cont : Continuous f :=
      ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)
    have hf_inj : Function.Injective f := fun t₁ t₂ h ↦ by
      have : (t₁.val - t₂.val) * (r₂ - r₁) = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · exact Subtype.ext (by linarith)
      · exact (hr (by linarith)).elim
    let p : Path (inr r₁ : RayExtension X) (inr r₂) :=
      { toFun := fun t ↦ inr (f t)
        continuous_toFun := continuous_inr.comp hf_cont
        source' := by simp [f]
        target' := by simp [f] }
    refine lift (u := ⟨inr r₁, h₁⟩) (v := ⟨inr r₂, h₂⟩) p (inr_injective.comp hf_inj) fun t ↦ ?_
    change a < (1 - t.val) * r₁ + t.val * r₂
    have h1 : a < r₁ := h₁
    have h2 : a < r₂ := h₂
    have h0le : 0 ≤ t.val := t.property.1
    have hle1 : t.val ≤ 1 := t.property.2
    by_cases ht0 : t.val = 0
    · rw [ht0]; linarith
    · have htpos : 0 < t.val := lt_of_le_of_ne h0le (Ne.symm ht0)
      have hprod1 : 0 ≤ (1 - t.val) * (r₁ - a) := mul_nonneg (sub_nonneg.2 hle1) (sub_pos.2 h1).le
      have hprod2 : 0 < t.val * (r₂ - a) := mul_pos htpos (sub_pos.2 h2)
      linarith

/-- `RayExtension X` is arc connected whenever `X` is arc connected and nontrivial. -/
instance arcConnectedSpace [ArcConnectedSpace X] [Nontrivial X] :
    ArcConnectedSpace (RayExtension X) := by
  refine ⟨fun z₁ z₂ hne ↦ ?_⟩
  rcases z₁ with x₁ | r₁ <;> rcases z₂ with x₂ | r₂
  · have hx : x₁ ≠ x₂ := fun h ↦ hne (congrArg inl h)
    obtain ⟨α, hα⟩ := ArcConnectedSpace.exists_injective_path x₁ x₂ hx
    exact ⟨α.map continuous_inl, inl_injective.comp hα⟩
  · obtain ⟨p, hp, _⟩ := exists_injective_path_inl_inr x₁ r₂
    exact ⟨p, hp⟩
  · obtain ⟨p, hp, _⟩ := exists_injective_path_inl_inr x₂ r₁
    refine ⟨p.symm, fun t₁ t₂ h ↦ ?_⟩
    have h1 := hp h
    exact Subtype.ext (by
      have := congrArg Subtype.val h1
      change 1 - t₁.val = 1 - t₂.val at this
      linarith)
  · have hr : r₁ ≠ r₂ := fun h ↦ hne (congrArg inr h)
    let f : unitInterval → ℝ := fun t ↦ (1 - t.val) * r₁ + t.val * r₂
    have hf_cont : Continuous f :=
      ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)
    have hf_inj : Function.Injective f := fun t₁ t₂ h ↦ by
      have : (t₁.val - t₂.val) * (r₂ - r₁) = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · exact Subtype.ext (by linarith)
      · exact (hr (by linarith)).elim
    exact ⟨{ toFun := fun t ↦ inr (f t)
             continuous_toFun := continuous_inr.comp hf_cont
             source' := by change inr ((1 - (0 : ℝ)) * r₁ + 0 * r₂) = inr r₁; simp
             target' := by change inr ((1 - (1 : ℝ)) * r₁ + 1 * r₂) = inr r₂; simp },
      inr_injective.comp hf_inj⟩

/-- `RayExtension X` is locally arc connected whenever `X` is locally arc connected, arc connected,
and nontrivial. -/
instance locallyArcConnectedSpace [LocallyArcConnectedSpace X] [ArcConnectedSpace X]
    [Nontrivial X] : LocallyArcConnectedSpace (RayExtension X) := by
  refine ⟨fun z U hU hz ↦ ?_⟩
  rcases z with x | r
  · obtain ⟨V, hV, hxV, hVU, hVarc⟩ :=
      LocallyArcConnectedSpace.exists_open x (inl ⁻¹' U) hU.1 hz
    refine ⟨inl '' V, isOpenEmbedding_inl.isOpenMap V hV, ⟨x, hxV, rfl⟩,
      image_subset_iff.2 hVU, ?_⟩
    refine ⟨fun a b hab ↦ ?_⟩
    obtain ⟨xa, hxaV, hxa⟩ := a.property
    obtain ⟨xb, hxbV, hxb⟩ := b.property
    have hxne : (⟨xa, hxaV⟩ : V) ≠ ⟨xb, hxbV⟩ := fun h ↦
      hab (Subtype.ext (hxa.symm.trans ((congrArg (fun v : V ↦ inl v.val) h).trans hxb)))
    obtain ⟨α, hα⟩ := hVarc.exists_injective_path ⟨xa, hxaV⟩ ⟨xb, hxbV⟩ hxne
    refine ⟨{ toFun := fun t ↦ ⟨inl (α t).val, ⟨(α t).val, (α t).property, rfl⟩⟩
              continuous_toFun :=
                (continuous_inl.comp (continuous_subtype_val.comp α.continuous)).subtype_mk _
              source' := Subtype.ext (by simpa [α.source] using hxa)
              target' := Subtype.ext (by simpa [α.target] using hxb) },
      fun t₁ t₂ h ↦ hα (Subtype.ext (inl_injective (congrArg Subtype.val h)))⟩
  · obtain ⟨a, har, ha⟩ := hU.2.1 r hz
    refine ⟨ray a, isOpen_ray a, har, fun w hw ↦ ?_, arcConnectedSpace_ray a⟩
    rcases w with x | s
    · exact hU.2.2 ⟨r, hz⟩ x
    · exact ha s hw

end RayExtension

/-! ## `ReverseNatExtension` -/

/-- Extending a topological space `X` at the top by `ℕ` with downward-closed open sets. -/
def ReverseNatExtension (X : Type*) : Type _ := X ⊕ ℕ

namespace ReverseNatExtension

variable {X : Type*}

/-- Inclusion of `X` into `ReverseNatExtension X`. -/
def inl (x : X) : ReverseNatExtension X := Sum.inl x

/-- Inclusion of `ℕ` into `ReverseNatExtension X`. -/
def inr (n : ℕ) : ReverseNatExtension X := Sum.inr n

theorem inl_injective : Function.Injective (inl : X → ReverseNatExtension X) := Sum.inl_injective

theorem inr_injective : Function.Injective (inr : ℕ → ReverseNatExtension X) := Sum.inr_injective

theorem inl_ne_inr (x : X) (n : ℕ) : inl x ≠ inr n := Sum.inl_ne_inr

instance nonempty : Nonempty (ReverseNatExtension X) := ⟨inr 0⟩

instance nontrivial : Nontrivial (ReverseNatExtension X) :=
  ⟨⟨inr 0, inr 1, fun h ↦ by cases inr_injective h⟩⟩

variable [TopologicalSpace X]

/-- Open-set predicate defining the topology on `ReverseNatExtension X`. -/
def IsOpenSet (U : Set (ReverseNatExtension X)) : Prop :=
  IsOpen (inl ⁻¹' U) ∧
  (∀ n m : ℕ, m ≤ n → inr n ∈ U → inr m ∈ U) ∧
  ((∃ n : ℕ, inr n ∈ U) → ∀ x : X, inl x ∈ U)

instance instTopologicalSpace : TopologicalSpace (ReverseNatExtension X) where
  IsOpen := IsOpenSet
  isOpen_univ := ⟨isOpen_univ, fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial⟩
  isOpen_inter U V hU hV :=
    ⟨hU.1.inter hV.1,
      fun n m hmn ⟨hnU, hnV⟩ ↦ ⟨hU.2.1 n m hmn hnU, hV.2.1 n m hmn hnV⟩,
      fun ⟨n, hnU, hnV⟩ x ↦ ⟨hU.2.2 ⟨n, hnU⟩ x, hV.2.2 ⟨n, hnV⟩ x⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨?_, fun n m hmn hn ↦ ?_, fun ⟨n, hn⟩ x ↦ ?_⟩
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun U hU ↦ (hS U hU).1
    · obtain ⟨U, hU, hnU⟩ := mem_sUnion.1 hn
      exact mem_sUnion.2 ⟨U, hU, (hS U hU).2.1 n m hmn hnU⟩
    · obtain ⟨U, hU, hnU⟩ := mem_sUnion.1 hn
      exact mem_sUnion.2 ⟨U, hU, (hS U hU).2.2 ⟨n, hnU⟩ x⟩

theorem isOpen_iff {U : Set (ReverseNatExtension X)} : IsOpen U ↔ IsOpenSet U := Iff.rfl

/-- Canonical basic open set `X ⊔ {k | k ≤ n}` in `ReverseNatExtension X`. -/
def upTo (n : ℕ) : Set (ReverseNatExtension X) :=
  { z | match z with
    | Sum.inl _ => True
    | Sum.inr k => k ≤ n }

theorem isOpen_upTo (n : ℕ) : IsOpen (upTo (X := X) n) :=
  ⟨isOpen_univ, fun _ _ hmk hkn ↦ hmk.trans hkn, fun _ _ ↦ trivial⟩

theorem continuous_inl : Continuous (inl : X → ReverseNatExtension X) :=
  continuous_def.2 fun _ hU ↦ hU.1

/-- `X` embeds as an open subspace of `ReverseNatExtension X`. -/
theorem isOpenEmbedding_inl : IsOpenEmbedding (inl : X → ReverseNatExtension X) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_inl inl_injective
    fun U hU ↦ ?_
  refine ⟨?_, fun n _ _ hn ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · rwa [preimage_image_eq U inl_injective]
  · rcases hn with ⟨x, _, hx⟩
    exact (inl_ne_inr x n hx).elim
  · rcases hn with ⟨x, _, hx⟩
    exact (inl_ne_inr x n hx).elim

theorem specializes_inl_inr (x : X) (n : ℕ) : inl x ⤳ inr n := by
  rw [specializes_iff_forall_open]
  intro U hU hn
  exact hU.2.2 ⟨n, hn⟩ x

theorem specializes_inr_inr {m n : ℕ} (hmn : m ≤ n) :
    (inr m : ReverseNatExtension X) ⤳ inr n := by
  rw [specializes_iff_forall_open]
  intro U hU hn
  exact hU.2.1 n m hmn hn

/-- `ReverseNatExtension X` is ultraconnected. -/
instance ultraconnectedSpace : UltraconnectedSpace (ReverseNatExtension X) := by
  rw [ultraconnectedSpace_iff_exists_specializes]
  intro z₁ z₂
  rcases z₁ with x₁ | n₁ <;> rcases z₂ with x₂ | n₂
  · exact ⟨inr 0, specializes_inl_inr x₁ 0, specializes_inl_inr x₂ 0⟩
  · exact ⟨inr n₂, specializes_inl_inr x₁ n₂, specializes_rfl⟩
  · exact ⟨inr n₁, specializes_rfl, specializes_inl_inr x₂ n₁⟩
  · exact ⟨inr (max n₁ n₂), specializes_inr_inr (le_max_left _ _),
      specializes_inr_inr (le_max_right _ _)⟩

/-- `ReverseNatExtension X` is connected. -/
instance connectedSpace : ConnectedSpace (ReverseNatExtension X) where
  isPreconnected_univ :=
    (inferInstance : PreconnectedSpace (ReverseNatExtension X)).isPreconnected_univ
  toNonempty := inferInstance

/-- `ReverseNatExtension X` is path connected. -/
instance pathConnectedSpace : PathConnectedSpace (ReverseNatExtension X) :=
  PathPreconnectedSpace.pathConnectedSpace

/-- `ReverseNatExtension X` is T₀ whenever `X` is T₀. -/
instance t0Space [T0Space X] : T0Space (ReverseNatExtension X) := by
  refine ⟨fun z₁ z₂ hin ↦ ?_⟩
  rcases z₁ with x₁ | n₁ <;> rcases z₂ with x₂ | n₂
  · have hx : Inseparable x₁ x₂ := by
      rw [inseparable_iff_forall_isOpen]
      intro U hU
      have h := inseparable_iff_forall_isOpen.1 hin (inl '' U) (isOpenEmbedding_inl.isOpenMap U hU)
      change inl x₁ ∈ inl '' U ↔ inl x₂ ∈ inl '' U at h
      simpa [inl_injective.mem_set_image] using h
    exact congrArg inl hx.eq
  · have h2 : inr n₂ ∈ inl '' univ :=
      (inseparable_iff_forall_isOpen.1 hin (inl '' univ)
        (isOpenEmbedding_inl.isOpenMap univ isOpen_univ)).1 ⟨x₁, trivial, rfl⟩
    rcases h2 with ⟨y, _, hy⟩
    exact (inl_ne_inr y n₂ hy).elim
  · have h1 : inr n₁ ∈ inl '' univ :=
      (inseparable_iff_forall_isOpen.1 hin (inl '' univ)
        (isOpenEmbedding_inl.isOpenMap univ isOpen_univ)).2 ⟨x₂, trivial, rfl⟩
    rcases h1 with ⟨y, _, hy⟩
    exact (inl_ne_inr y n₁ hy).elim
  · have h1 : n₂ ≤ n₁ :=
      (inseparable_iff_forall_isOpen.1 hin (upTo n₁) (isOpen_upTo n₁)).1 (le_rfl : n₁ ≤ n₁)
    have h2 : n₁ ≤ n₂ :=
      (inseparable_iff_forall_isOpen.1 hin (upTo n₂) (isOpen_upTo n₂)).2 (le_rfl : n₂ ≤ n₂)
    exact congrArg inr (le_antisymm h2 h1)

/-- `ReverseNatExtension X` is never T₁. -/
theorem not_t1Space : ¬T1Space (ReverseNatExtension X) := fun _ ↦ by
  have heq : (inr 0 : ReverseNatExtension X) = inr 1 :=
    (specializes_inr_inr (X := X) (Nat.zero_le 1)).eq
  cases inr_injective heq

/-- `ReverseNatExtension X` is never countably metacompact. -/
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace (ReverseNatExtension X) := by
  classical
  intro hCM
  let U : Set (Set (ReverseNatExtension X)) := range (upTo : ℕ → Set (ReverseNatExtension X))
  have hUc : U.Countable := countable_range _
  have hUo : ∀ u ∈ U, IsOpen u := by
    rintro _ ⟨n, rfl⟩
    exact isOpen_upTo n
  have hUcov : ⋃₀ U = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    rcases z with x | n
    · exact mem_sUnion.2 ⟨upTo 0, ⟨0, rfl⟩, trivial⟩
    · exact mem_sUnion.2 ⟨upTo n, ⟨n, rfl⟩, (le_rfl : n ≤ n)⟩
  obtain ⟨V, hVo, hVcov, hVpf, hVref⟩ := hCM.pointFinite_refinement U hUc hUo hUcov
  have hbound : ∀ v : V, ∃ n : ℕ, (v : Set (ReverseNatExtension X)) ⊆ upTo n := fun v ↦ by
    obtain ⟨_, ⟨n, rfl⟩, hvn⟩ := hVref v v.property
    exact ⟨n, hvn⟩
  choose nOf hnOf using hbound
  let F : Set V := { v : V | inr 0 ∈ (v : Set (ReverseNatExtension X)) }
  have hF_fin : F.Finite := hVpf (inr 0)
  let M : ℕ := hF_fin.toFinset.sup nOf + 1
  obtain ⟨v₀, hv₀, hmemM⟩ := mem_sUnion.1 (hVcov ▸ mem_univ (inr M) : inr M ∈ ⋃₀ V)
  have hmem0 : inr 0 ∈ v₀ := (hVo v₀ hv₀).2.1 M 0 (Nat.zero_le M) hmemM
  have hv₀F : (⟨v₀, hv₀⟩ : V) ∈ hF_fin.toFinset := hF_fin.mem_toFinset.2 hmem0
  have hle : nOf ⟨v₀, hv₀⟩ ≤ hF_fin.toFinset.sup nOf := Finset.le_sup hv₀F
  have hM : M ≤ nOf ⟨v₀, hv₀⟩ := hnOf ⟨v₀, hv₀⟩ hmemM
  omega

/-- `ReverseNatExtension X` is completely normal if and only if `X` is completely normal. -/
theorem completelyNormalSpace_iff :
    CompletelyNormalSpace (ReverseNatExtension X) ↔ CompletelyNormalSpace X := by
  refine ⟨fun _ ↦ isOpenEmbedding_inl.isInducing.completelyNormalSpace,
    fun _ ↦ ⟨fun A B hAB hBA ↦ separatedNhds_iff_disjoint.1 ?_⟩⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, haA⟩
  · exact ⟨∅, univ, isOpen_empty, isOpen_univ, Subset.rfl, subset_univ _, empty_disjoint univ⟩
  rcases B.eq_empty_or_nonempty with rfl | ⟨b, hbB⟩
  · exact ⟨univ, ∅, isOpen_univ, isOpen_empty, subset_univ _, Subset.rfl, disjoint_empty univ⟩
  have hno_inr : ∀ {S T : Set (ReverseNatExtension X)}, Disjoint (closure S) T →
      Disjoint S (closure T) → S.Nonempty → ∀ n : ℕ, inr n ∉ T := by
    intro S T hST hTS ⟨s, hsS⟩ n hnT
    rcases s with x | m
    · exact disjoint_left.1 hST
        (closure_mono (singleton_subset_iff.2 hsS) (specializes_inl_inr x n).mem_closure) hnT
    · rcases le_total m n with hmn | hnm
      · exact disjoint_left.1 hST
          (closure_mono (singleton_subset_iff.2 hsS) (specializes_inr_inr hmn).mem_closure) hnT
      · exact disjoint_left.1 hTS hsS
          (closure_mono (singleton_subset_iff.2 hnT) (specializes_inr_inr hnm).mem_closure)
  have hA_sub : A ⊆ range inl := fun z hz ↦ by
    rcases z with x | n
    · exact ⟨x, rfl⟩
    · exact (hno_inr hBA.symm hAB.symm ⟨b, hbB⟩ n hz).elim
  have hB_sub : B ⊆ range inl := fun z hz ↦ by
    rcases z with x | n
    · exact ⟨x, rfl⟩
    · exact (hno_inr hAB hBA ⟨a, haA⟩ n hz).elim
  have h1 : Disjoint (closure (inl ⁻¹' A)) (inl ⁻¹' B) :=
    (hAB.preimage inl).mono_left (continuous_inl.closure_preimage_subset A)
  have h2 : Disjoint (inl ⁻¹' A) (closure (inl ⁻¹' B)) :=
    (hBA.preimage inl).mono_right (continuous_inl.closure_preimage_subset B)
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := separatedNhds_iff_disjoint.2 (completely_normal h1 h2)
  refine ⟨inl '' U, inl '' V,
    isOpenEmbedding_inl.isOpenMap U hU, isOpenEmbedding_inl.isOpenMap V hV,
    fun z hz ↦ ?_, fun z hz ↦ ?_, disjoint_image_of_injective inl_injective hUV⟩
  · obtain ⟨x, rfl⟩ := hA_sub hz
    exact ⟨x, hAU hz, rfl⟩
  · obtain ⟨x, rfl⟩ := hB_sub hz
    exact ⟨x, hBV hz, rfl⟩

/-- `ReverseNatExtension X` is completely normal whenever `X` is completely normal. -/
instance completelyNormalSpace [CompletelyNormalSpace X] :
    CompletelyNormalSpace (ReverseNatExtension X) :=
  completelyNormalSpace_iff.2 ‹_›

/-- `ReverseNatExtension X` is never biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace (ReverseNatExtension X) := fun _ ↦ by
  let S₁ : Set (ReverseNatExtension X) := {inr 0, inr 1}
  let S₂ : Set (ReverseNatExtension X) := {inr 2, inr 3}
  have hpc₁ : IsPathConnected S₁ :=
    isPathConnected_iff.2 ⟨⟨inr 0, Or.inl rfl⟩, fun a ha b hb ↦ by
      have h0 : ∀ z ∈ S₁, JoinedIn S₁ (inr 0) z := fun z hz ↦ by
        rcases hz with rfl | rfl
        · exact JoinedIn.refl (Or.inl rfl)
        · exact (specializes_inr_inr (Nat.zero_le 1)).joinedIn (Or.inl rfl) (Or.inr rfl)
      exact (h0 a ha).symm.trans (h0 b hb)⟩
  have hpc₂ : IsPathConnected S₂ :=
    isPathConnected_iff.2 ⟨⟨inr 2, Or.inl rfl⟩, fun a ha b hb ↦ by
      have h2 : ∀ z ∈ S₂, JoinedIn S₂ (inr 2) z := fun z hz ↦ by
        rcases hz with rfl | rfl
        · exact JoinedIn.refl (Or.inl rfl)
        · exact (specializes_inr_inr (by decide : 2 ≤ 3)).joinedIn (Or.inl rfl) (Or.inr rfl)
      exact (h2 a ha).symm.trans (h2 b hb)⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [disjoint_left]
    rintro _ (rfl | rfl) (h | h) <;> cases inr_injective h
  have hnt₁ : S₁.Nontrivial :=
    ⟨inr 0, Or.inl rfl, inr 1, Or.inr rfl, fun h ↦ by cases inr_injective h⟩
  have hnt₂ : S₂.Nontrivial :=
    ⟨inr 2, Or.inl rfl, inr 3, Or.inr rfl, fun h ↦ by cases inr_injective h⟩
  rcases BiconnectedSpace.subsingleton_or_subsingleton
      hpc₁.isConnected.isPreconnected hpc₂.isConnected.isPreconnected hdisj with hs | hs
  · exact hnt₁.not_subsingleton hs
  · exact hnt₂.not_subsingleton hs

/-- `ReverseNatExtension X` is scattered if and only if `X` is scattered. -/
theorem scatteredSpace_iff :
    ScatteredSpace (ReverseNatExtension X) ↔ ScatteredSpace X := by
  classical
  refine ⟨fun _ ↦ ScatteredSpace.of_injective inl_injective continuous_inl,
    fun hS ↦ ⟨fun S hpp ↦ ?_⟩⟩
  by_contra hne
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.2 hne
  by_cases hX : (inl ⁻¹' S).Nonempty
  · obtain ⟨x, hxS, U, hU, hUiso⟩ := ScatteredSpace.exists_isolated hX
    obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
    obtain ⟨w, ⟨hwV, hwS⟩, hwx⟩ := (accPt_iff_nhds.1 (hpp (inl x) hxS)) (inl '' V)
      ((isOpenEmbedding_inl.isOpenMap V hV).mem_nhds ⟨x, hxV, rfl⟩)
    obtain ⟨y, hyV, rfl⟩ := hwV
    exact hwx (congrArg inl (hUiso ⟨hVU hyV, hwS⟩))
  · have hnat : ∃ n : ℕ, inr n ∈ S := by
      rcases z with x | n
      · exact (hX ⟨x, hz⟩).elim
      · exact ⟨n, hz⟩
    let m : ℕ := Nat.find hnat
    have hmS : inr m ∈ S := Nat.find_spec hnat
    obtain ⟨w, ⟨hwU, hwS⟩, hwm⟩ := (accPt_iff_nhds.1 (hpp (inr m) hmS)) (upTo m)
      ((isOpen_upTo m).mem_nhds (le_rfl : m ≤ m))
    rcases w with x | k
    · exact hX ⟨x, hwS⟩
    · have hkm : k ≤ m := hwU
      have hmk : m ≤ k := Nat.find_min' hnat hwS
      exact hwm (congrArg inr (le_antisymm hkm hmk))

/-- `ReverseNatExtension X` is scattered whenever `X` is scattered. -/
instance scatteredSpace [ScatteredSpace X] : ScatteredSpace (ReverseNatExtension X) :=
  scatteredSpace_iff.2 ‹_›

/-- Every basic open set `upTo n` is path connected. -/
theorem isPathConnected_upTo (n : ℕ) : IsPathConnected (upTo (X := X) n) := by
  refine ⟨inr n, (le_rfl : n ≤ n), fun z hz ↦ ?_⟩
  rcases z with x | k
  · exact ((specializes_inl_inr x n).joinedIn (F := upTo n) trivial (le_rfl : n ≤ n)).symm
  · exact ((specializes_inr_inr hz).joinedIn (F := upTo n) hz (le_rfl : n ≤ n)).symm

/-- `ReverseNatExtension X` is locally connected if and only if `X` is locally connected. -/
theorem locallyConnectedSpace_iff :
    LocallyConnectedSpace (ReverseNatExtension X) ↔ LocallyConnectedSpace X := by
  refine ⟨fun _ ↦ isOpenEmbedding_inl.locallyConnectedSpace, fun _ ↦ ?_⟩
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro z S hS
  obtain ⟨W, hWS, hW, hzW⟩ := mem_nhds_iff.1 hS
  rcases z with x | n
  · obtain ⟨V, hVnhds, hVconn, hVW⟩ :=
      locallyConnectedSpace_iff_connected_subsets.1 ‹_› x (inl ⁻¹' W) (hW.1.mem_nhds hzW)
    refine ⟨inl '' V, ?_, hVconn.image inl continuous_inl.continuousOn, ?_⟩
    · change inl '' V ∈ 𝓝 (inl x)
      rw [← isOpenEmbedding_inl.map_nhds_eq x]
      exact Filter.image_mem_map hVnhds
    · rintro _ ⟨u, hu, rfl⟩
      exact hWS (hVW hu)
  · refine ⟨upTo n, (isOpen_upTo n).mem_nhds (le_rfl : n ≤ n),
      (isPathConnected_upTo n).isConnected.isPreconnected, ?_⟩
    intro w hw
    rcases w with x | k
    · exact hWS (hW.2.2 ⟨n, hzW⟩ x)
    · exact hWS (hW.2.1 n k hw hzW)

/-- `ReverseNatExtension X` is locally path connected if and only if `X` is locally path
connected. -/
theorem locallyPathConnectedSpace_iff :
    LocallyPathConnectedSpace (ReverseNatExtension X) ↔ LocallyPathConnectedSpace X := by
  refine ⟨fun _ ↦ isOpenEmbedding_inl.locallyPathConnectedSpace, fun _ ↦ ?_⟩
  constructor
  intro z
  rw [hasBasis_self]
  intro S hS
  obtain ⟨W, hWS, hW, hzW⟩ := mem_nhds_iff.1 hS
  rcases z with x | n
  · obtain ⟨V, hVnhds, hVpc, hVW⟩ :=
      (hasBasis_self.1 (LocallyPathConnectedSpace.path_connected_basis x)) (inl ⁻¹' W)
        (hW.1.mem_nhds hzW)
    refine ⟨inl '' V, ?_, hVpc.image continuous_inl, ?_⟩
    · change inl '' V ∈ 𝓝 (inl x)
      rw [← isOpenEmbedding_inl.map_nhds_eq x]
      exact Filter.image_mem_map hVnhds
    · rintro _ ⟨u, hu, rfl⟩
      exact hWS (hVW hu)
  · refine ⟨upTo n, (isOpen_upTo n).mem_nhds (le_rfl : n ≤ n), isPathConnected_upTo n, ?_⟩
    intro w hw
    rcases w with x | k
    · exact hWS (hW.2.2 ⟨n, hzW⟩ x)
    · exact hWS (hW.2.1 n k hw hzW)

/-- If `X` is totally path disconnected, then `ReverseNatExtension X` is not arc connected. -/
theorem not_arcConnectedSpace [TotallyPathDisconnectedSpace X] :
    ¬ArcConnectedSpace (ReverseNatExtension X) := by
  classical
  intro hAC
  obtain ⟨γ, hγ⟩ := hAC.exists_injective_path (inr 0) (inr 1) (fun h ↦ by cases inr_injective h)
  have hno_inl : ∀ (t : unitInterval) (x : X), γ t ≠ inl x := fun t x htx ↦ by
    have hV_open : IsOpen (γ ⁻¹' range inl) :=
      isOpenEmbedding_inl.isOpen_range.preimage γ.continuous
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.1 hV_open t ⟨x, htx.symm⟩
    have hex_ne : ∃ t' ∈ Metric.ball t δ, t' ≠ t := by
      by_cases ht1 : t.val < 1
      · let r' : ℝ := min (t.val + δ / 2) 1
        refine ⟨⟨r', le_min (by linarith [t.property.1]) zero_le_one, min_le_right _ _⟩, ?_, ?_⟩
        · change |r' - t.val| < δ
          have hge : t.val ≤ r' := le_min (by linarith) t.property.2
          have hle : r' ≤ t.val + δ / 2 := min_le_left _ _
          rw [abs_of_nonneg (sub_nonneg.2 hge)]
          linarith
        · intro heq
          have h1 : r' = t.val := congrArg Subtype.val heq
          have hgt : t.val < r' := lt_min (by linarith) ht1
          linarith
      · have ht1' : t.val = 1 := le_antisymm t.property.2 (not_lt.1 ht1)
        let r' : ℝ := max (1 - δ / 2) 0
        refine ⟨⟨r', le_max_right _ _, max_le (by linarith) zero_le_one⟩, ?_, ?_⟩
        · change |r' - t.val| < δ
          rw [ht1']
          have hle : r' ≤ 1 := max_le (by linarith) zero_le_one
          have hge : 1 - δ / 2 ≤ r' := le_max_left _ _
          rw [abs_of_nonpos (sub_nonpos.2 hle)]
          linarith
        · intro heq
          have h1 : r' = t.val := congrArg Subtype.val heq
          have hlt : r' < 1 := max_lt (by linarith) one_pos
          linarith
    obtain ⟨t', ht'ball, ht'ne⟩ := hex_ne
    have hball_conv : Convex ℝ (Subtype.val '' Metric.ball t δ) := by
      have heq : (Subtype.val '' Metric.ball t δ : Set ℝ) =
          Metric.ball t.val δ ∩ Set.Icc (0 : ℝ) 1 := by
        ext r
        constructor
        · rintro ⟨q, hq, rfl⟩
          exact ⟨hq, q.property⟩
        · rintro ⟨hq, hr⟩
          exact ⟨⟨r, hr⟩, hq, rfl⟩
      rw [heq]
      exact (convex_ball t.val δ).inter (convex_Icc 0 1)
    let seg : unitInterval → unitInterval := fun r ↦
      ⟨(1 - r.val) * t.val + r.val * t'.val, by
        have hmem := hball_conv ⟨t, Metric.mem_ball_self hδ_pos, rfl⟩
          ⟨t', ht'ball, rfl⟩ (sub_nonneg.2 r.property.2) r.property.1 (by ring)
        rcases hmem with ⟨q, _, hq⟩
        simpa [smul_eq_mul] using hq ▸ q.property⟩
    have hseg_cont : Continuous seg :=
      (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)).subtype_mk _
    have hseg_mem : ∀ r : unitInterval, seg r ∈ Metric.ball t δ := fun r ↦ by
      have hmem := hball_conv ⟨t, Metric.mem_ball_self hδ_pos, rfl⟩
        ⟨t', ht'ball, rfl⟩ (sub_nonneg.2 r.property.2) r.property.1 (by ring)
      rcases hmem with ⟨q, hq, hqeq⟩
      have hq' : q = seg r := Subtype.ext (by simpa [seg, smul_eq_mul] using hqeq)
      exact hq' ▸ hq
    have hlift : ∀ r : unitInterval, ∃ y : X, inl y = γ (seg r) :=
      fun r ↦ hδ_sub (hseg_mem r)
    choose f hf using hlift
    have hf_cont : Continuous f := by
      rw [isOpenEmbedding_inl.isInducing.continuous_iff]
      have hcomp : (inl ∘ f) = γ ∘ seg := funext hf
      rw [hcomp]
      exact γ.continuous.comp hseg_cont
    have heq : f 0 = f 1 := TotallyPathDisconnectedSpace.eq_of_joined _ _
      ⟨{ toFun := f, continuous_toFun := hf_cont, source' := rfl, target' := rfl }⟩
    have h0 : seg 0 = t := Subtype.ext (by simp [seg])
    have h1 : seg 1 = t' := Subtype.ext (by simp [seg])
    have hγeq : γ t = γ t' := by
      rw [← h0, ← h1, ← hf 0, ← hf 1, heq]
    exact ht'ne (hγ hγeq).symm
  have hnat : ∀ t : unitInterval, ∃ n : ℕ, inr n = γ t := fun t ↦ by
    rcases hγt : γ t with x | n
    · exact (hno_inl t x hγt).elim
    · exact ⟨n, rfl⟩
  choose f hf using hnat
  have hf_inj : Function.Injective f := fun t₁ t₂ h ↦
    hγ ((hf t₁).symm.trans ((congrArg inr h).trans (hf t₂)))
  have hcard : Cardinal.mk unitInterval ≤ Cardinal.aleph0 := by
    simpa only [Cardinal.mk_nat] using Cardinal.mk_le_of_injective hf_inj
  have hcont : Cardinal.continuum ≤ Cardinal.mk unitInterval := by
    rw [← Cardinal.mk_Icc_real zero_lt_one]
  exact not_lt_of_ge (hcont.trans hcard) Cardinal.aleph0_lt_continuum

end ReverseNatExtension

end TopologyByExample
