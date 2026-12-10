/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan
public import LeanPool.TopologyByExample.Theorems.DispersionPoint
public import LeanPool.TopologyByExample.Theorems.Metacompactness
import LeanPool.TopologyByExample.Theorems.Paracompactness
import LeanPool.TopologyByExample.Theorems.Separation
public import LeanPool.TopologyByExample.Theorems.SeparationVariants

/-!
# The Knaster–Kuratowski bouquet over a topological space

Given a topological space `D`, `KnasterDowkerBouquet D` attaches a copy of the Knaster–Kuratowski
fan `K` to each point `d : D` by identifying the basepoint `kBase ∈ K` of the `d`-th fan with `d`
and collapsing all copies of the apex `kApex ∈ K` to a single global apex `apex`.

A subset `U` of `KnasterDowkerBouquet D` is open if and only if:
1. whenever `apex ∈ U`, there exists `r > 0` such that `petal d z ∈ U` for all `d : D` and all
   `z : KInner` with `dist z.val kApex < r`;
2. whenever `base d ∈ U`, there exist an open neighbourhood `V` of `d` in `D` and `ε > 0` such that
   `base x ∈ U` for all `x ∈ V` and `petal x z ∈ U` for all `x ∈ V` and `z : KInner` with
   `dist z.val kBase < ε`;
3. for every `d : D`, `{z : KInner | petal d z ∈ U}` is open in `KInner`.

## Main definitions

* `TopologyByExample.KnasterDowkerBouquet`: the bouquet over `D`, with constructors `apex`, `base`,
  and `petal`.
* `TopologyByExample.KnasterDowkerBouquet.apexBall`,
  `TopologyByExample.KnasterDowkerBouquet.baseNbhd`,
  `TopologyByExample.KnasterDowkerBouquet.strip`: canonical open sets.

## Main results

* `TopologyByExample.KnasterDowkerBouquet.isClosedEmbedding_base`: `D` embeds as a closed subspace.
* `TopologyByExample.KnasterDowkerBouquet.isOpenEmbedding_petal`: each open petal `KInner` embeds
  openly.
* `TopologyByExample.KnasterDowkerBouquet.hasDispersionPoint`: when `D` is totally disconnected,
  `apex` is a dispersion point.
* `TopologyByExample.KnasterDowkerBouquet.not_stronglyConnectedSpace`,
  `TopologyByExample.KnasterDowkerBouquet.not_locallyConnectedSpace`: when `D` is nonempty, the
  bouquet is neither strongly connected nor locally connected.
* Separation preservation (`T2Space`, `T25Space`, `RegularSpace`, `FunctionallyHausdorffSpace`,
  `CompletelyRegularSpace`, `NormalSpace`, `CompletelyNormalSpace`) and covering preservation
  (`CountablyMetacompactSpace`).
* Closed-subspace reflection of separation and countable-metacompactness failures from `D`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

universe u

namespace KnasterDowkerBouquet

/-- Abbreviation for the Knaster–Kuratowski fan `K`. -/
abbrev K : Type := KnasterKuratowskiFan

/-- The apex point of `K`. -/
def kApex : K := KnasterKuratowski.apexPt

/-- A fixed non-apex basepoint of `K`, at the foot of the segment over `someEndpoint`. -/
def kBase : K := KnasterKuratowski.toFan KnasterKuratowski.baseParam

/-- The basepoint `kBase` is distinct from `kApex`. -/
theorem kBase_ne_kApex : kBase ≠ kApex := by
  have h : kBase ∈ range KnasterKuratowski.toFan := ⟨KnasterKuratowski.baseParam, rfl⟩
  rw [KnasterKuratowski.range_toFan] at h
  exact h

/-- The positive metric distance between `kBase` and `kApex`. -/
def d0 : ℝ := dist kBase kApex

/-- `d0` is strictly positive. -/
theorem d0_pos : 0 < d0 := dist_pos.2 kBase_ne_kApex

/-- The doubly punctured Knaster–Kuratowski fan `K \ {kApex, kBase}`. -/
abbrev KInner : Type := { z : K // z ≠ kApex ∧ z ≠ kBase }

/-- Every point of `KInner` has strictly positive distance from `kApex`. -/
theorem dist_kApex_pos (z : KInner) : 0 < dist z.val kApex := dist_pos.2 z.property.1

/-- Every point of `KInner` has strictly positive distance from `kBase`. -/
theorem dist_kBase_pos (z : KInner) : 0 < dist z.val kBase := dist_pos.2 z.property.2

/-- A witness parameter distinct from `baseParam`, at height `1 / 4` over `someEndpoint`. -/
def witnessParam : KnasterKuratowski.params :=
  ⟨(KnasterKuratowski.someEndpoint, 1 / 4), KnasterKuratowski.someEndpoint_mem.1,
    ⟨by norm_num, by norm_num⟩,
    iff_of_true KnasterKuratowski.someEndpoint_mem ⟨1 / 4, by norm_num⟩⟩

/-- `witnessParam` is distinct from `baseParam`. -/
theorem witnessParam_ne_baseParam : witnessParam ≠ KnasterKuratowski.baseParam := by
  intro h
  have h2 := congrArg (fun q : KnasterKuratowski.params ↦ q.val.2) h
  norm_num [witnessParam, KnasterKuratowski.baseParam] at h2

/-- A concrete point of `KInner`. -/
def witnessInner : KInner :=
  ⟨KnasterKuratowski.toFan witnessParam, by
    refine ⟨?_, ?_⟩
    · have h : KnasterKuratowski.toFan witnessParam ∈ range KnasterKuratowski.toFan :=
        ⟨witnessParam, rfl⟩
      rw [KnasterKuratowski.range_toFan] at h
      exact h
    · intro h
      exact witnessParam_ne_baseParam (KnasterKuratowski.isEmbedding_toFan.injective h)⟩

/-- `KInner` is totally disconnected, being a subspace of `{kApex}ᶜ`. -/
instance instTotallyDisconnectedSpaceKInner : TotallyDisconnectedSpace KInner := by
  have : TotallyDisconnectedSpace ({kApex}ᶜ : Set K) :=
    KnasterKuratowskiFan.totallyDisconnectedSpace_compl_apex
  refine totallyDisconnectedSpace_of_injective
    (f := fun z : KInner ↦ (⟨z.val, z.property.1⟩ : ({kApex}ᶜ : Set K)))
    (continuous_subtype_val.subtype_mk _) ?_
  intro z₁ z₂ h
  exact Subtype.ext (congrArg (fun x : ({kApex}ᶜ : Set K) ↦ x.val) h)

/-- `KInner` is not discrete, since `witnessInner` is not isolated. -/
theorem not_discreteTopology_kInner : ¬DiscreteTopology KInner := by
  intro _
  have hopen_inner : IsOpen ({witnessInner} : Set KInner) := isOpen_discrete _
  have hopen_K : IsOpen ({z : K | z ≠ kApex ∧ z ≠ kBase}) :=
    (isClosed_singleton.isOpen_compl).inter (isClosed_singleton.isOpen_compl)
  have hopen_val : IsOpen ({KnasterKuratowski.toFan witnessParam} : Set K) := by
    have heq : ((↑) : KInner → K) '' ({witnessInner} : Set KInner) =
        {KnasterKuratowski.toFan witnessParam} := by
      ext z
      simp [witnessInner]
    rw [← heq]
    exact hopen_K.isOpenEmbedding_subtypeVal.isOpenMap _ hopen_inner
  have hopen_param : IsOpen ({witnessParam} : Set KnasterKuratowski.params) := by
    have hpre : KnasterKuratowski.toFan ⁻¹' ({KnasterKuratowski.toFan witnessParam} : Set K) =
        {witnessParam} := by
      ext q
      simp [KnasterKuratowski.isEmbedding_toFan.injective.eq_iff]
    rw [← hpre]
    exact hopen_val.preimage KnasterKuratowski.continuous_toFan
  exact KnasterKuratowski.not_isOpen_singleton_params witnessParam hopen_param

end KnasterDowkerBouquet

/-- The Knaster–Kuratowski bouquet over a space `D`: one global apex, a copy of `D` as basepoints,
and an open petal `K \ {kApex, kBase}` attached to each `d : D`. -/
inductive KnasterDowkerBouquet (D : Type u) : Type u
  /-- The global dispersion apex shared by all petals. -/
  | apex : KnasterDowkerBouquet D
  /-- The copy of the base space `D`. -/
  | base : D → KnasterDowkerBouquet D
  /-- The open petal over `d : D`. -/
  | petal : D → KnasterDowkerBouquet.KInner → KnasterDowkerBouquet D

namespace KnasterDowkerBouquet

variable {D : Type u}

/-- `KnasterDowkerBouquet D` is always nonempty, containing `apex`. -/
instance instNonempty : Nonempty (KnasterDowkerBouquet D) := ⟨apex⟩

/-- `KnasterDowkerBouquet D` is nontrivial whenever `D` is nonempty. -/
instance instNontrivial [Nonempty D] : Nontrivial (KnasterDowkerBouquet D) :=
  ⟨⟨apex, base (Classical.arbitrary D), by intro h; cases h⟩⟩

/-- `KnasterDowkerBouquet D` is not a subsingleton whenever `D` is nonempty. -/
theorem not_subsingleton [Nonempty D] : ¬Subsingleton (KnasterDowkerBouquet D) :=
  not_subsingleton_iff_nontrivial.2 inferInstance

/-- `base` is injective. -/
theorem base_injective : Function.Injective (base : D → KnasterDowkerBouquet D) := by
  intro d₁ d₂ h
  injection h

/-- `petal d` is injective. -/
theorem petal_injective (d : D) :
    Function.Injective (petal d : KInner → KnasterDowkerBouquet D) := by
  intro z₁ z₂ h
  injection h

/-! ### Canonical sets (purely set-theoretic) -/

/-- The open ball of radius `r` around `apex`. -/
def apexBall (r : ℝ) : Set (KnasterDowkerBouquet D) :=
  { x | match x with
    | apex => True
    | base _ => False
    | petal _ z => dist z.val kApex < r }

/-- The closed ball of radius `r` around `apex`. -/
def closedApexBall (r : ℝ) : Set (KnasterDowkerBouquet D) :=
  { x | match x with
    | apex => True
    | base _ => False
    | petal _ z => dist z.val kApex ≤ r }

/-- The basic open collar around `base '' V` of radius `ε`. -/
def baseNbhd (V : Set D) (ε : ℝ) : Set (KnasterDowkerBouquet D) :=
  { x | match x with
    | apex => False
    | base d => d ∈ V
    | petal d z => d ∈ V ∧ dist z.val kBase < ε }

/-- The closed collar around `base '' F` of radius `ε`. -/
def closedBaseNbhd (F : Set D) (ε : ℝ) : Set (KnasterDowkerBouquet D) :=
  { x | match x with
    | apex => False
    | base d => d ∈ F
    | petal d z => d ∈ F ∧ dist z.val kBase ≤ ε }

/-- The full strip over a subset `V ⊆ D`, containing `base d` and all `petal d z` for `d ∈ V`. -/
def strip (V : Set D) : Set (KnasterDowkerBouquet D) :=
  { x | match x with
    | apex => False
    | base d => d ∈ V
    | petal d _ => d ∈ V }

@[simp] theorem mem_apexBall_apex (r : ℝ) : (apex : KnasterDowkerBouquet D) ∈ apexBall r := trivial
@[simp] theorem not_mem_apexBall_base (r : ℝ) (d : D) : base d ∉ apexBall r := id
@[simp] theorem mem_apexBall_petal (r : ℝ) (d : D) (z : KInner) :
    petal d z ∈ apexBall r ↔ dist z.val kApex < r := Iff.rfl

@[simp] theorem mem_closedApexBall_apex (r : ℝ) :
    (apex : KnasterDowkerBouquet D) ∈ closedApexBall r := trivial
@[simp] theorem not_mem_closedApexBall_base (r : ℝ) (d : D) : base d ∉ closedApexBall r := id
@[simp] theorem mem_closedApexBall_petal (r : ℝ) (d : D) (z : KInner) :
    petal d z ∈ closedApexBall r ↔ dist z.val kApex ≤ r := Iff.rfl

@[simp] theorem not_mem_baseNbhd_apex (V : Set D) (ε : ℝ) :
    (apex : KnasterDowkerBouquet D) ∉ baseNbhd V ε := id
@[simp] theorem mem_baseNbhd_base (V : Set D) (ε : ℝ) (d : D) :
    base d ∈ baseNbhd V ε ↔ d ∈ V := Iff.rfl
@[simp] theorem mem_baseNbhd_petal (V : Set D) (ε : ℝ) (d : D) (z : KInner) :
    petal d z ∈ baseNbhd V ε ↔ d ∈ V ∧ dist z.val kBase < ε := Iff.rfl

@[simp] theorem not_mem_closedBaseNbhd_apex (F : Set D) (ε : ℝ) :
    (apex : KnasterDowkerBouquet D) ∉ closedBaseNbhd F ε := id
@[simp] theorem mem_closedBaseNbhd_base (F : Set D) (ε : ℝ) (d : D) :
    base d ∈ closedBaseNbhd F ε ↔ d ∈ F := Iff.rfl
@[simp] theorem mem_closedBaseNbhd_petal (F : Set D) (ε : ℝ) (d : D) (z : KInner) :
    petal d z ∈ closedBaseNbhd F ε ↔ d ∈ F ∧ dist z.val kBase ≤ ε := Iff.rfl

@[simp] theorem not_mem_strip_apex (V : Set D) :
    (apex : KnasterDowkerBouquet D) ∉ strip V := id
@[simp] theorem mem_strip_base (V : Set D) (d : D) : base d ∈ strip V ↔ d ∈ V := Iff.rfl
@[simp] theorem mem_strip_petal (V : Set D) (d : D) (z : KInner) :
    petal d z ∈ strip V ↔ d ∈ V := Iff.rfl

/-- The canonical inclusion of the Knaster–Kuratowski fan `K` into the `d`-th petal. -/
def iota (d : D) (z : K) : KnasterDowkerBouquet D :=
  if h1 : z = kApex then apex
  else if h2 : z = kBase then base d
  else petal d ⟨z, h1, h2⟩

/-- `iota d` sends `kApex` to `apex`. -/
theorem iota_kApex (d : D) : iota d kApex = apex := by simp [iota]

/-- `iota d` sends `kBase` to `base d`. -/
theorem iota_kBase (d : D) : iota d kBase = base d := by simp [iota, kBase_ne_kApex]

/-- `iota d` agrees with `petal d` on `KInner`. -/
theorem iota_of_inner (d : D) (z : KInner) : iota d z.val = petal d z := by
  simp [iota, z.property.1, z.property.2]

/-- A continuous `[0, 1]`-valued bump function equal to `0` at `apex` and `1` on `base` and outside
`apexBall r`. -/
def apexBump (r : ℝ) : KnasterDowkerBouquet D → ℝ
  | apex => 0
  | base _ => 1
  | petal _ z => min 1 (dist z.val kApex / r)

/-- `apexBump r` takes values in `[0, 1]` whenever `0 < r`. -/
theorem apexBump_mem_unitInterval {r : ℝ} (hr0 : 0 < r) (x : KnasterDowkerBouquet D) :
    apexBump r x ∈ unitInterval := by
  cases x with
  | apex => exact ⟨le_rfl, zero_le_one⟩
  | base _ => exact ⟨zero_le_one, le_rfl⟩
  | petal _ z =>
    exact ⟨le_min zero_le_one (div_nonneg dist_nonneg hr0.le), min_le_left _ _⟩

/-- A continuous `[0, 1]`-valued bump function equal to `0` at `petal d z` and `1` outside
`petal d '' Metric.ball z δ`. -/
def petalBump (d : D) (z : KInner) (δ : ℝ) : KnasterDowkerBouquet D → ℝ
  | apex => 1
  | base _ => 1
  | petal d' w => by classical exact if d' = d then min 1 (dist w z / δ) else 1

/-- `petalBump d z δ` takes values in `[0, 1]` whenever `0 < δ`. -/
theorem petalBump_mem_unitInterval (d : D) (z : KInner) {δ : ℝ} (hδ0 : 0 < δ)
    (x : KnasterDowkerBouquet D) : petalBump d z δ x ∈ unitInterval := by
  cases x with
  | apex => exact ⟨zero_le_one, le_rfl⟩
  | base _ => exact ⟨zero_le_one, le_rfl⟩
  | petal d' w =>
    classical
    change (if d' = d then min 1 (dist w z / δ) else 1) ∈ unitInterval
    split_ifs
    · exact ⟨le_min zero_le_one (div_nonneg dist_nonneg hδ0.le), min_le_left _ _⟩
    · exact ⟨zero_le_one, le_rfl⟩

/-! ### Topology on `KnasterDowkerBouquet D` -/

variable [TopologicalSpace D]

/-- The open-set predicate defining the topology on `KnasterDowkerBouquet D`. -/
def IsOpenSet (U : Set (KnasterDowkerBouquet D)) : Prop :=
  (apex ∈ U → ∃ r : ℝ, 0 < r ∧ ∀ (d : D) (z : KInner), dist z.val kApex < r → petal d z ∈ U) ∧
  (∀ d : D, base d ∈ U →
    ∃ V : Set D, IsOpen V ∧ d ∈ V ∧
      ∃ ε : ℝ, 0 < ε ∧ (∀ x ∈ V, base x ∈ U) ∧
        (∀ x ∈ V, ∀ z : KInner, dist z.val kBase < ε → petal x z ∈ U)) ∧
  (∀ d : D, IsOpen (petal d ⁻¹' U))

instance instTopologicalSpace : TopologicalSpace (KnasterDowkerBouquet D) where
  IsOpen := IsOpenSet
  isOpen_univ :=
    ⟨fun _ ↦ ⟨1, one_pos, fun _ _ _ ↦ trivial⟩,
     fun _ _ ↦ ⟨univ, isOpen_univ, trivial, 1, one_pos, fun _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩,
     fun _ ↦ isOpen_univ⟩
  isOpen_inter U₁ U₂ h₁ h₂ := by
    refine ⟨fun hapex ↦ ?_, fun d hbase ↦ ?_, fun d ↦ (h₁.2.2 d).inter (h₂.2.2 d)⟩
    · obtain ⟨r₁, hr₁, hU₁⟩ := h₁.1 hapex.1
      obtain ⟨r₂, hr₂, hU₂⟩ := h₂.1 hapex.2
      exact ⟨min r₁ r₂, lt_min hr₁ hr₂, fun d z hz ↦
        ⟨hU₁ d z (lt_of_lt_of_le hz (min_le_left _ _)),
         hU₂ d z (lt_of_lt_of_le hz (min_le_right _ _))⟩⟩
    · obtain ⟨V₁, hV₁, hd₁, ε₁, hε₁, hb₁, hp₁⟩ := h₁.2.1 d hbase.1
      obtain ⟨V₂, hV₂, hd₂, ε₂, hε₂, hb₂, hp₂⟩ := h₂.2.1 d hbase.2
      exact ⟨V₁ ∩ V₂, hV₁.inter hV₂, ⟨hd₁, hd₂⟩, min ε₁ ε₂, lt_min hε₁ hε₂,
        fun x hx ↦ ⟨hb₁ x hx.1, hb₂ x hx.2⟩,
        fun x hx z hz ↦ ⟨hp₁ x hx.1 z (lt_of_lt_of_le hz (min_le_left _ _)),
          hp₂ x hx.2 z (lt_of_lt_of_le hz (min_le_right _ _))⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨fun hapex ↦ ?_, fun d hbase ↦ ?_, fun d ↦ ?_⟩
    · obtain ⟨U, hU, haU⟩ := mem_sUnion.1 hapex
      obtain ⟨r, hr, hUr⟩ := (hS U hU).1 haU
      exact ⟨r, hr, fun d z hz ↦ mem_sUnion.2 ⟨U, hU, hUr d z hz⟩⟩
    · obtain ⟨U, hU, hdU⟩ := mem_sUnion.1 hbase
      obtain ⟨V, hV, hdV, ε, hε, hb, hp⟩ := (hS U hU).2.1 d hdU
      exact ⟨V, hV, hdV, ε, hε,
        fun x hx ↦ mem_sUnion.2 ⟨U, hU, hb x hx⟩,
        fun x hx z hz ↦ mem_sUnion.2 ⟨U, hU, hp x hx z hz⟩⟩
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun U hU ↦ (hS U hU).2.2 d

/-- Characterization of open sets in `KnasterDowkerBouquet D`. -/
theorem isOpen_iff {U : Set (KnasterDowkerBouquet D)} : IsOpen U ↔ IsOpenSet U := Iff.rfl

/-- `base : D → KnasterDowkerBouquet D` is continuous. -/
theorem continuous_base : Continuous (base : D → KnasterDowkerBouquet D) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  intro d hd
  obtain ⟨V, hV, hdV, _, _, hb, _⟩ := hU.2.1 d hd
  exact ⟨V, fun x hx ↦ hb x hx, hV, hdV⟩

/-- `petal d : KInner → KnasterDowkerBouquet D` is continuous. -/
theorem continuous_petal (d : D) : Continuous (petal d : KInner → KnasterDowkerBouquet D) :=
  continuous_def.2 fun _ hU ↦ hU.2.2 d

/-! ### Openness and closedness of canonical sets -/

/-- `apexBall r` is open whenever `0 < r`. -/
theorem isOpen_apexBall {r : ℝ} (hr : 0 < r) :
    IsOpen (apexBall r : Set (KnasterDowkerBouquet D)) := by
  refine ⟨fun _ ↦ ⟨r, hr, fun _ _ hz ↦ hz⟩, fun _ h ↦ h.elim, fun _ ↦ ?_⟩
  exact isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const

/-- `closedApexBall r` is closed whenever `r < d0`. -/
theorem isClosed_closedApexBall {r : ℝ} (hr : r < d0) :
    IsClosed (closedApexBall r : Set (KnasterDowkerBouquet D)) := by
  rw [← isOpen_compl_iff]
  refine ⟨fun h ↦ (h trivial).elim, fun d _ ↦ ?_, fun d ↦ ?_⟩
  · refine ⟨univ, isOpen_univ, trivial, d0 - r, sub_pos.2 hr, fun _ _ h ↦ h,
      fun _ _ z hz hle ↦ ?_⟩
    have hle' : dist z.val kApex ≤ r := hle
    have htri : d0 ≤ dist z.val kBase + dist z.val kApex := by
      simpa [d0, dist_comm] using dist_triangle kBase z.val kApex
    linarith
  · have hpre : petal d ⁻¹' (closedApexBall r)ᶜ = { z : KInner | r < dist z.val kApex } := by
      ext z
      simp [closedApexBall]
    rw [hpre]
    exact isOpen_lt continuous_const (continuous_subtype_val.dist continuous_const)

/-- `closure (apexBall r) ⊆ closedApexBall r` whenever `r < d0`. -/
theorem closure_apexBall_subset {r : ℝ} (hr : r < d0) :
    closure (apexBall r : Set (KnasterDowkerBouquet D)) ⊆ closedApexBall r := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_closedApexBall hr)
  cases x with
  | apex => trivial
  | base _ => exact hx.elim
  | petal _ _ => exact le_of_lt (by simpa using hx)

/-- `baseNbhd V ε` is open whenever `V` is open and `0 < ε`. -/
theorem isOpen_baseNbhd {V : Set D} (hV : IsOpen V) {ε : ℝ} (hε : 0 < ε) :
    IsOpen (baseNbhd V ε) := by
  refine ⟨fun h ↦ h.elim, fun d hd ↦
    ⟨V, hV, hd, ε, hε, fun _ hx ↦ hx, fun _ hx _ hz ↦ ⟨hx, hz⟩⟩, fun d ↦ ?_⟩
  have hpre : petal d ⁻¹' baseNbhd V ε =
      { _z : KInner | d ∈ V } ∩ { z : KInner | dist z.val kBase < ε } := rfl
  rw [hpre]
  exact isOpen_const.inter
    (isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const)

/-- `closedBaseNbhd F ε` is closed whenever `F` is closed and `ε < d0`. -/
theorem isClosed_closedBaseNbhd {F : Set D} (hF : IsClosed F) {ε : ℝ} (hε : ε < d0) :
    IsClosed (closedBaseNbhd F ε) := by
  rw [← isOpen_compl_iff]
  refine ⟨fun _ ↦ ⟨d0 - ε, sub_pos.2 hε, fun _ z hz hmem ↦ ?_⟩, fun d hd ↦ ?_, fun d ↦ ?_⟩
  · have hle : dist z.val kBase ≤ ε := hmem.2
    have htri : d0 ≤ dist z.val kBase + dist z.val kApex := by
      simpa [d0, dist_comm] using dist_triangle kBase z.val kApex
    linarith
  · refine ⟨Fᶜ, hF.isOpen_compl, hd, 1, one_pos, fun _ hx ↦ hx,
      fun _ hx _ _ hmem ↦ hx hmem.1⟩
  · have hpre : petal d ⁻¹' (closedBaseNbhd F ε)ᶜ =
        { _z : KInner | d ∉ F } ∪ { z : KInner | ε < dist z.val kBase } := by
      ext z
      simp only [mem_preimage, mem_compl_iff, mem_closedBaseNbhd_petal, mem_union, mem_ofPred_eq,
        not_and, not_le]
      tauto
    rw [hpre]
    exact isOpen_const.union
      (isOpen_lt continuous_const (continuous_subtype_val.dist continuous_const))

/-- `closure (baseNbhd V ε) ⊆ closedBaseNbhd (closure V) ε` whenever `ε < d0`. -/
theorem closure_baseNbhd_subset {V : Set D} {ε : ℝ} (hε : ε < d0) :
    closure (baseNbhd V ε) ⊆ closedBaseNbhd (closure V) ε := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_closedBaseNbhd isClosed_closure hε)
  cases x with
  | apex => exact hx.elim
  | base d => exact subset_closure hx
  | petal d z => exact ⟨subset_closure hx.1, le_of_lt hx.2⟩

/-- `strip V` is open whenever `V` is open in `D`. -/
theorem isOpen_strip {V : Set D} (hV : IsOpen V) : IsOpen (strip V) := by
  refine ⟨fun h ↦ h.elim, fun d hd ↦ ⟨V, hV, hd, 1, one_pos, fun _ hx ↦ hx, fun _ hx _ _ ↦ hx⟩,
    fun _ ↦ isOpen_const⟩

/-- A closed metric ball inside a single petal `d` is closed in `KnasterDowkerBouquet D` provided
its radius stays strictly below the distances to `kApex` and `kBase`. -/
theorem isClosed_petal_closedBall (d : D) (z : KInner) {δ : ℝ}
    (hδ1 : δ < dist z.val kApex) (hδ2 : δ < dist z.val kBase) :
    IsClosed (petal d '' Metric.closedBall z δ : Set (KnasterDowkerBouquet D)) := by
  rw [← isOpen_compl_iff]
  refine ⟨fun _ ↦ ?_, fun x _ ↦ ?_, fun d' ↦ ?_⟩
  · refine ⟨dist z.val kApex - δ, sub_pos.2 hδ1, fun d' w hw hmem ↦ ?_⟩
    obtain ⟨w', hw', heq⟩ := hmem
    injection heq with _ hweq
    subst hweq
    have hle : dist w'.val z.val ≤ δ := hw'
    have htri : dist z.val kApex ≤ dist w'.val z.val + dist w'.val kApex := by
      simpa [dist_comm] using dist_triangle z.val w'.val kApex
    linarith
  · refine ⟨univ, isOpen_univ, trivial, dist z.val kBase - δ, sub_pos.2 hδ2, ?_, ?_⟩
    · rintro y _ ⟨w', _, heq⟩
      cases heq
    · rintro y _ w hw ⟨w', hw', heq⟩
      injection heq with _ hweq
      subst hweq
      have hle : dist w'.val z.val ≤ δ := hw'
      have htri : dist z.val kBase ≤ dist w'.val z.val + dist w'.val kBase := by
        simpa [dist_comm] using dist_triangle z.val w'.val kBase
      linarith
  · by_cases hd' : d' = d
    · subst hd'
      have hpre : petal d' ⁻¹' (petal d' '' Metric.closedBall z δ)ᶜ = (Metric.closedBall z δ)ᶜ := by
        ext w
        simp [(petal_injective d').mem_set_image]
      rw [hpre]
      exact Metric.isClosed_closedBall.isOpen_compl
    · have hpre : petal d' ⁻¹' (petal d '' Metric.closedBall z δ)ᶜ = univ := by
        ext w
        simp only [mem_preimage, mem_compl_iff, mem_image, mem_univ, iff_true]
        rintro ⟨w', _, heq⟩
        injection heq with hdeq _
        exact hd' hdeq.symm
      rw [hpre]
      exact isOpen_univ

/-! ### Embeddings of the base space and open petals -/

/-- `base : D → KnasterDowkerBouquet D` is a closed embedding. -/
theorem isClosedEmbedding_base : IsClosedEmbedding (base : D → KnasterDowkerBouquet D) := by
  refine ⟨⟨⟨?_⟩, base_injective⟩, ?_⟩
  · ext V
    rw [isOpen_induced_iff]
    refine ⟨fun hV ↦ ⟨baseNbhd V (d0 / 2), isOpen_baseNbhd hV (half_pos d0_pos), rfl⟩, ?_⟩
    rintro ⟨U, hU, rfl⟩
    exact hU.preimage continuous_base
  · rw [← isOpen_compl_iff]
    refine ⟨fun _ ↦ ⟨1, one_pos, fun d z _ hmem ↦ by rcases hmem with ⟨_, h⟩; cases h⟩,
      fun d hd ↦ (hd (mem_range_self d)).elim, fun d ↦ ?_⟩
    have hpre : petal d ⁻¹' (range base)ᶜ = univ := by
      ext z
      simp only [mem_preimage, mem_compl_iff, mem_range, mem_univ, iff_true]
      rintro ⟨_, h⟩
      cases h
    rw [hpre]
    exact isOpen_univ

/-- Each petal inclusion `petal d : KInner → KnasterDowkerBouquet D` is an open embedding. -/
theorem isOpenEmbedding_petal (d : D) :
    IsOpenEmbedding (petal d : KInner → KnasterDowkerBouquet D) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_petal d)
    (petal_injective d) fun P hP ↦ ?_
  refine ⟨?_, ?_, fun d' ↦ ?_⟩
  · rintro ⟨_, _, h⟩; cases h
  · rintro _ ⟨_, _, h⟩; cases h
  · by_cases hd' : d' = d
    · subst hd'
      rwa [preimage_image_eq _ (petal_injective d')]
    · have hpre : petal d' ⁻¹' (petal d '' P) = ∅ := by
        ext z
        simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false]
        rintro ⟨w, _, h⟩
        injection h with hdeq _
        exact hd' hdeq.symm
      rw [hpre]
      exact isOpen_empty

/-! ### Connectedness and dispersion point -/

/-- Each fan inclusion `iota d : K → KnasterDowkerBouquet D` is continuous. -/
theorem continuous_iota (d : D) : Continuous (iota d) := by
  rw [continuous_def]
  intro U hU
  rw [Metric.isOpen_iff]
  intro z hz
  by_cases h1 : z = kApex
  · subst h1
    have hapex : apex ∈ U := by simpa [iota] using hz
    obtain ⟨r, hr, hUr⟩ := hU.1 hapex
    refine ⟨min r d0, lt_min hr d0_pos, fun w hw ↦ ?_⟩
    rw [Metric.mem_ball] at hw
    by_cases hw1 : w = kApex
    · simpa [iota, hw1] using hapex
    · have hw2 : w ≠ kBase := by
        intro heq
        subst heq
        have : d0 < min r d0 := hw
        exact not_lt_of_ge (min_le_right r d0) this
      have hlt : dist w kApex < r := lt_of_lt_of_le hw (min_le_left r d0)
      simpa [iota, hw1, hw2] using hUr d ⟨w, hw1, hw2⟩ hlt
  · by_cases h2 : z = kBase
    · subst h2
      have hbase : base d ∈ U := by simpa [iota, kBase_ne_kApex] using hz
      obtain ⟨V, _, hdV, ε, hε, _, hp⟩ := hU.2.1 d hbase
      refine ⟨min ε d0, lt_min hε d0_pos, fun w hw ↦ ?_⟩
      rw [Metric.mem_ball] at hw
      by_cases hw2 : w = kBase
      · simp [iota, kBase_ne_kApex, hw2, hbase]
      · have hw1 : w ≠ kApex := by
          intro heq
          subst heq
          have : d0 < min ε d0 := by rw [dist_comm] at hw; exact hw
          exact not_lt_of_ge (min_le_right ε d0) this
        have hlt : dist w kBase < ε := lt_of_lt_of_le hw (min_le_left ε d0)
        simpa [iota, hw1, hw2] using hp d hdV ⟨w, hw1, hw2⟩ hlt
    · have hpet : petal d ⟨z, h1, h2⟩ ∈ U := by simpa [iota, h1, h2] using hz
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hU.2.2 d) ⟨z, h1, h2⟩ hpet
      let δ' : ℝ := min δ (min (dist z kApex) (dist z kBase))
      have hδ'_pos : 0 < δ' := lt_min hδ (lt_min (dist_pos.2 h1) (dist_pos.2 h2))
      refine ⟨δ', hδ'_pos, fun w hw ↦ ?_⟩
      rw [Metric.mem_ball] at hw
      have hw1 : w ≠ kApex := by
        intro heq; subst heq
        have : dist kApex z < dist z kApex :=
          lt_of_lt_of_le hw ((min_le_right _ _).trans (min_le_left _ _))
        rw [dist_comm] at this
        exact lt_irrefl _ this
      have hw2 : w ≠ kBase := by
        intro heq; subst heq
        have : dist kBase z < dist z kBase :=
          lt_of_lt_of_le hw ((min_le_right _ _).trans (min_le_right _ _))
        rw [dist_comm] at this
        exact lt_irrefl _ this
      have hmem : (⟨w, hw1, hw2⟩ : KInner) ∈ Metric.ball ⟨z, h1, h2⟩ δ := by
        rw [Metric.mem_ball]
        exact lt_of_lt_of_le hw (min_le_left _ _)
      simpa [iota, hw1, hw2] using hball hmem

/-- `KnasterDowkerBouquet D` is always preconnected (hence connected). -/
instance instPreconnectedSpace : PreconnectedSpace (KnasterDowkerBouquet D) := by
  by_cases hD : Nonempty D
  · refine ⟨?_⟩
    have huniv : (univ : Set (KnasterDowkerBouquet D)) = ⋃₀ (range fun d : D ↦ range (iota d)) := by
      ext x
      simp only [mem_univ, mem_sUnion, mem_range, exists_exists_eq_and, true_iff]
      cases x with
      | apex =>
        obtain ⟨d⟩ := hD
        exact ⟨d, kApex, iota_kApex d⟩
      | base d => exact ⟨d, kBase, iota_kBase d⟩
      | petal d z => exact ⟨d, z.val, iota_of_inner d z⟩
    rw [huniv]
    have : PreconnectedSpace K := KnasterKuratowskiFan.preconnectedSpace
    refine isPreconnected_sUnion (apex : KnasterDowkerBouquet D) _ ?_ ?_
    · rintro _ ⟨d, rfl⟩
      exact ⟨kApex, iota_kApex d⟩
    · rintro _ ⟨d, rfl⟩
      exact isPreconnected_range (continuous_iota d)
  · have : Subsingleton (KnasterDowkerBouquet D) := by
      refine ⟨fun x y ↦ ?_⟩
      cases x with
      | apex =>
        cases y with
        | apex => rfl
        | base d => exact (hD ⟨d⟩).elim
        | petal d _ => exact (hD ⟨d⟩).elim
      | base d => exact (hD ⟨d⟩).elim
      | petal d _ => exact (hD ⟨d⟩).elim
    exact ⟨(Set.subsingleton_of_subsingleton (s := univ)).isPreconnected⟩

/-- `KnasterDowkerBouquet D` is connected. -/
instance instConnectedSpace : ConnectedSpace (KnasterDowkerBouquet D) :=
  ⟨inferInstance⟩

/-- Projection from `{apex}ᶜ` to the base index `D`. -/
def projBase : ({apex}ᶜ : Set (KnasterDowkerBouquet D)) → D
  | ⟨apex, h⟩ => (h rfl).elim
  | ⟨base d, _⟩ => d
  | ⟨petal d _, _⟩ => d

/-- `projBase` is continuous, since preimages of open sets are traces of open strips. -/
theorem continuous_projBase :
    Continuous (projBase : ({apex}ᶜ : Set (KnasterDowkerBouquet D)) → D) := by
  rw [continuous_def]
  intro V hV
  have hpre : projBase ⁻¹' V = Subtype.val ⁻¹' strip V := by
    ext ⟨x, hx⟩
    cases x with
    | apex => exact (hx rfl).elim
    | base d => rfl
    | petal d z => rfl
  rw [hpre]
  exact (isOpen_strip hV).preimage continuous_subtype_val

/-- Projection from `{apex}ᶜ` to the punctured Knaster–Kuratowski fan `{kApex}ᶜ`. -/
def projFan : ({apex}ᶜ : Set (KnasterDowkerBouquet D)) → ({kApex}ᶜ : Set K)
  | ⟨apex, h⟩ => (h rfl).elim
  | ⟨base _, _⟩ => ⟨kBase, kBase_ne_kApex⟩
  | ⟨petal _ z, _⟩ => ⟨z.val, z.property.1⟩

/-- `projFan` is continuous. -/
theorem continuous_projFan :
    Continuous (projFan : ({apex}ᶜ : Set (KnasterDowkerBouquet D)) → ({kApex}ᶜ : Set K)) := by
  rw [continuous_def]
  intro U hU
  let W : Set (KnasterDowkerBouquet D) :=
    { x | match x with
      | apex => False
      | base _ => (⟨kBase, kBase_ne_kApex⟩ : ({kApex}ᶜ : Set K)) ∈ U
      | petal _ z => (⟨z.val, z.property.1⟩ : ({kApex}ᶜ : Set K)) ∈ U }
  have hW_open : IsOpen W := by
    refine ⟨fun h ↦ h.elim, fun d hd ↦ ?_, fun _ ↦ ?_⟩
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU ⟨kBase, kBase_ne_kApex⟩ hd
      refine ⟨univ, isOpen_univ, trivial, ε, hε, fun _ _ ↦ hd, fun _ _ z hz ↦ ?_⟩
      exact hball (by rw [Metric.mem_ball, Subtype.dist_eq]; exact hz)
    · exact hU.preimage (continuous_subtype_val.subtype_mk _)
  have hpre : projFan ⁻¹' U = Subtype.val ⁻¹' W := by
    ext ⟨x, hx⟩
    cases x with
    | apex => exact (hx rfl).elim
    | base d => rfl
    | petal d z => rfl
  rw [hpre]
  exact hW_open.preimage continuous_subtype_val

/-- Removing `apex` leaves a totally disconnected subspace whenever `D` is totally disconnected. -/
theorem isTotallyDisconnected_compl_apex [TotallyDisconnectedSpace D] :
    IsTotallyDisconnected ({apex}ᶜ : Set (KnasterDowkerBouquet D)) := by
  rw [← totallyDisconnectedSpace_subtype_iff]
  have : TotallyDisconnectedSpace ({kApex}ᶜ : Set K) :=
    KnasterKuratowskiFan.totallyDisconnectedSpace_compl_apex
  refine totallyDisconnectedSpace_of_injective
    (f := fun x : ({apex}ᶜ : Set (KnasterDowkerBouquet D)) ↦ (projBase x, projFan x))
    (continuous_projBase.prodMk continuous_projFan) ?_
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  have hb : projBase ⟨x, hx⟩ = projBase ⟨y, hy⟩ := congrArg Prod.fst h
  have hf : projFan ⟨x, hx⟩ = projFan ⟨y, hy⟩ := congrArg Prod.snd h
  cases x with
  | apex => exact (hx rfl).elim
  | base d₁ =>
    cases y with
    | apex => exact (hy rfl).elim
    | base d₂ =>
      change d₁ = d₂ at hb
      subst hb; rfl
    | petal d₂ z₂ =>
      have hk : kBase = z₂.val := congrArg (fun p : ({kApex}ᶜ : Set K) ↦ p.val) hf
      exact (z₂.property.2 hk.symm).elim
  | petal d₁ z₁ =>
    cases y with
    | apex => exact (hy rfl).elim
    | base d₂ =>
      have hk : z₁.val = kBase := congrArg (fun p : ({kApex}ᶜ : Set K) ↦ p.val) hf
      exact (z₁.property.2 hk).elim
    | petal d₂ z₂ =>
      change d₁ = d₂ at hb
      have hz : z₁ = z₂ := Subtype.ext (congrArg (fun p : ({kApex}ᶜ : Set K) ↦ p.val) hf)
      subst hb; subst hz; rfl

/-- `KnasterDowkerBouquet D` has `apex` as a dispersion point whenever `D` is totally
disconnected. -/
instance hasDispersionPoint [TotallyDisconnectedSpace D] :
    HasDispersionPoint (KnasterDowkerBouquet D) where
  isPreconnected_univ := isPreconnected_univ
  exists_point := ⟨apex, isTotallyDisconnected_compl_apex⟩

/-- `KnasterDowkerBouquet D` is not locally connected whenever `D` is nonempty. -/
theorem not_locallyConnectedSpace [Nonempty D] :
    ¬LocallyConnectedSpace (KnasterDowkerBouquet D) := by
  intro _
  obtain ⟨d⟩ := ‹Nonempty D›
  have : LocallyConnectedSpace (range (petal d : KInner → KnasterDowkerBouquet D)) :=
    (isOpenEmbedding_petal d).isOpen_range.locallyConnectedSpace
  have : LocallyConnectedSpace KInner :=
    (Homeomorph.locallyConnectedSpace_iff (isOpenEmbedding_petal d).toHomeomorph).2 inferInstance
  exact not_locallyConnectedSpace_of_not_discreteTopology not_discreteTopology_kInner inferInstance

/-! ### Continuous bump functions -/

/-- `apexBump r` is continuous whenever `0 < r < d0`. -/
theorem continuous_apexBump {r : ℝ} (hr0 : 0 < r) (hr1 : r < d0) :
    Continuous (apexBump r : KnasterDowkerBouquet D → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro x
  cases x with
  | apex =>
    rw [Metric.continuousAt_iff']
    intro η hη
    let ρ : ℝ := min r (η * r)
    have hρ : 0 < ρ := lt_min hr0 (mul_pos hη hr0)
    refine Filter.mem_of_superset ((isOpen_apexBall hρ).mem_nhds trivial) fun y hy ↦ ?_
    cases y with
    | apex => simpa [apexBump] using hη
    | base _ => exact hy.elim
    | petal d z =>
      have hdist : dist z.val kApex < η * r :=
        lt_of_lt_of_le ((mem_apexBall_petal ρ d z).1 hy) (min_le_right _ _)
      have hdiv_nonneg : 0 ≤ dist z.val kApex / r := div_nonneg dist_nonneg hr0.le
      have hdiv_lt : dist z.val kApex / r < η := (div_lt_iff₀ hr0).2 hdist
      have hmin_nonneg : 0 ≤ min 1 (dist z.val kApex / r) := le_min zero_le_one hdiv_nonneg
      have hmin_lt : min 1 (dist z.val kApex / r) < η := lt_of_le_of_lt (min_le_right _ _) hdiv_lt
      change dist (apexBump r (petal d z)) (apexBump r apex) < η
      rw [Real.dist_eq, apexBump, apexBump, sub_zero, abs_of_nonneg hmin_nonneg]
      exact hmin_lt
  | base d =>
    refine (continuousAt_const (y := (1 : ℝ))).congr (Filter.eventuallyEq_of_mem
      ((isOpen_baseNbhd isOpen_univ (sub_pos.2 hr1)).mem_nhds trivial) fun y hy ↦ ?_)
    cases y with
    | apex => exact hy.elim
    | base _ => rfl
    | petal _ z =>
      have hz : dist z.val kBase < d0 - r := hy.2
      have htri : d0 ≤ dist z.val kBase + dist z.val kApex := by
        simpa [d0, dist_comm] using dist_triangle kBase z.val kApex
      have hge : 1 ≤ dist z.val kApex / r := (one_le_div hr0).2 (by linarith)
      change (1 : ℝ) = min 1 (dist z.val kApex / r)
      exact (min_eq_left hge).symm
  | petal d z =>
    have hcomp : Continuous (apexBump r ∘ petal d) :=
      continuous_const.min ((continuous_subtype_val.dist continuous_const).div_const r)
    exact ((isOpenEmbedding_petal d).continuousAt_iff).1 hcomp.continuousAt

/-- `KnasterDowkerBouquet D` is not strongly connected whenever `D` is nonempty. -/
theorem not_stronglyConnectedSpace [Nonempty D] :
    ¬StronglyConnectedSpace (KnasterDowkerBouquet D) := by
  intro hsc
  obtain ⟨d⟩ := ‹Nonempty D›
  have hf : Continuous (apexBump (d0 / 2) : KnasterDowkerBouquet D → ℝ) :=
    continuous_apexBump (half_pos d0_pos) (half_lt_self d0_pos)
  have heq := hsc.apply_eq_apply ⟨apexBump (d0 / 2), hf⟩ apex (base d)
  change (0 : ℝ) = 1 at heq
  norm_num at heq

/-- Lift a continuous function `f : C(D, unitInterval)` to a continuous `[0, 1]`-valued function on
`KnasterDowkerBouquet D` taking value `1` at `apex` and outside the `ε`-collar of `base`. -/
def baseLift (f : C(D, unitInterval)) (ε : ℝ) : KnasterDowkerBouquet D → ℝ
  | apex => 1
  | base d => (f d : ℝ)
  | petal d z => max (f d : ℝ) (min 1 (dist z.val kBase / ε))

/-- `baseLift f ε` is continuous whenever `0 < ε < d0`. -/
theorem continuous_baseLift (f : C(D, unitInterval)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < d0) :
    Continuous (baseLift f ε) := by
  rw [continuous_iff_continuousAt]
  intro x
  cases x with
  | apex =>
    refine (continuousAt_const (y := (1 : ℝ))).congr (Filter.eventuallyEq_of_mem
      ((isOpen_apexBall (sub_pos.2 hε1)).mem_nhds trivial) fun y hy ↦ ?_)
    cases y with
    | apex => rfl
    | base _ => exact hy.elim
    | petal d z =>
      have hz : dist z.val kApex < d0 - ε := by simpa using hy
      have htri : d0 ≤ dist z.val kBase + dist z.val kApex := by
        simpa [d0, dist_comm] using dist_triangle kBase z.val kApex
      have hge : 1 ≤ dist z.val kBase / ε := (one_le_div hε0).2 (by linarith)
      have hfd : (f d : ℝ) ≤ 1 := (f d).property.2
      change (1 : ℝ) = max (f d : ℝ) (min 1 (dist z.val kBase / ε))
      rw [min_eq_left hge, max_eq_right hfd]
  | base d =>
    rw [Metric.continuousAt_iff']
    intro η hη
    have hf_cont : Continuous (fun y : D ↦ (f y : ℝ)) := continuous_subtype_val.comp f.continuous
    let V : Set D := (fun y : D ↦ (f y : ℝ)) ⁻¹' Metric.ball (f d : ℝ) η
    have hV : IsOpen V := Metric.isOpen_ball.preimage hf_cont
    have hdV : d ∈ V := Metric.mem_ball_self hη
    let δ : ℝ := min ε (η * ε)
    have hδ : 0 < δ := lt_min hε0 (mul_pos hη hε0)
    refine Filter.mem_of_superset ((isOpen_baseNbhd hV hδ).mem_nhds hdV) fun y hy ↦ ?_
    cases y with
    | apex => exact hy.elim
    | base x => exact hy
    | petal x z =>
      have hx_ball : |(f x : ℝ) - (f d : ℝ)| < η := by
        simpa [V, Metric.mem_ball, Real.dist_eq] using hy.1
      have hfd_nonneg : 0 ≤ (f d : ℝ) := (f d).property.1
      have hdist_lt : dist z.val kBase < η * ε := lt_of_lt_of_le hy.2 (min_le_right _ _)
      have hdiv_lt : dist z.val kBase / ε < η := (div_lt_iff₀ hε0).2 hdist_lt
      have hm_lt : min 1 (dist z.val kBase / ε) < η := lt_of_le_of_lt (min_le_right _ _) hdiv_lt
      change dist (baseLift f ε (petal x z)) (baseLift f ε (base d)) < η
      rw [Real.dist_eq, baseLift, baseLift, abs_lt]
      have h1 : (f d : ℝ) - η < (f x : ℝ) := by linarith [(abs_lt.1 hx_ball).1]
      have h2 : (f x : ℝ) < (f d : ℝ) + η := by linarith [(abs_lt.1 hx_ball).2]
      constructor
      · linarith [le_max_left (f x : ℝ) (min 1 (dist z.val kBase / ε))]
      · have hmax : max (f x : ℝ) (min 1 (dist z.val kBase / ε)) < (f d : ℝ) + η :=
          max_lt h2 (by linarith)
        linarith
  | petal d z =>
    have hcomp : Continuous (baseLift f ε ∘ petal d) :=
      continuous_const.max (continuous_const.min
        ((continuous_subtype_val.dist continuous_const).div_const ε))
    exact ((isOpenEmbedding_petal d).continuousAt_iff).1 hcomp.continuousAt

/-- `baseLift f ε` takes values in `[0, 1]`. -/
theorem baseLift_mem_unitInterval (f : C(D, unitInterval)) (ε : ℝ)
    (x : KnasterDowkerBouquet D) : baseLift f ε x ∈ unitInterval := by
  cases x with
  | apex => exact ⟨zero_le_one, le_rfl⟩
  | base d => exact (f d).property
  | petal d z =>
    exact ⟨le_trans (f d).property.1 (le_max_left _ _),
      max_le (f d).property.2 (min_le_left _ _)⟩

/-- `petalBump d z δ` is continuous whenever `0 < δ < min (dist z.val kApex) (dist z.val kBase)`. -/
theorem continuous_petalBump (d : D) (z : KInner) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < dist z.val kApex) (hδ2 : δ < dist z.val kBase) :
    Continuous (petalBump d z δ) := by
  rw [continuous_iff_continuousAt]
  intro x
  cases x with
  | apex =>
    refine (continuousAt_const (y := (1 : ℝ))).congr (Filter.eventuallyEq_of_mem
      ((isOpen_apexBall (sub_pos.2 hδ1)).mem_nhds trivial) fun y hy ↦ ?_)
    cases y with
    | apex => rfl
    | base _ => exact hy.elim
    | petal d' w =>
      classical
      have hw : dist w.val kApex < dist z.val kApex - δ := by simpa using hy
      change (1 : ℝ) = if d' = d then min 1 (dist w z / δ) else 1
      split_ifs with hd'
      · have htri : dist z.val kApex ≤ dist w.val z.val + dist w.val kApex := by
          simpa [dist_comm] using dist_triangle z.val w.val kApex
        have hge : 1 ≤ dist w z / δ := (one_le_div hδ0).2 (by change δ ≤ dist w.val z.val; linarith)
        exact (min_eq_left hge).symm
      · rfl
  | base x =>
    refine (continuousAt_const (y := (1 : ℝ))).congr (Filter.eventuallyEq_of_mem
      ((isOpen_baseNbhd isOpen_univ (sub_pos.2 hδ2)).mem_nhds trivial) fun y hy ↦ ?_)
    cases y with
    | apex => exact hy.elim
    | base _ => rfl
    | petal d' w =>
      classical
      have hw : dist w.val kBase < dist z.val kBase - δ := hy.2
      change (1 : ℝ) = if d' = d then min 1 (dist w z / δ) else 1
      split_ifs with hd'
      · have htri : dist z.val kBase ≤ dist w.val z.val + dist w.val kBase := by
          simpa [dist_comm] using dist_triangle z.val w.val kBase
        have hge : 1 ≤ dist w z / δ := (one_le_div hδ0).2 (by change δ ≤ dist w.val z.val; linarith)
        exact (min_eq_left hge).symm
      · rfl
  | petal d' w =>
    classical
    have hcomp : Continuous (petalBump d z δ ∘ petal d') := by
      by_cases hd' : d' = d
      · subst hd'
        have heq : petalBump d' z δ ∘ petal d' = fun u : KInner ↦ min 1 (dist u z / δ) := by
          ext u; simp [petalBump]
        rw [heq]
        exact continuous_const.min ((continuous_id.dist continuous_const).div_const δ)
      · have heq : petalBump d z δ ∘ petal d' = fun _ : KInner ↦ (1 : ℝ) := by
          ext u; simp [petalBump, hd']
        rw [heq]
        exact continuous_const
    exact ((isOpenEmbedding_petal d').continuousAt_iff).1 hcomp.continuousAt

/-! ### Separation axioms -/

/-- `KnasterDowkerBouquet D` is Hausdorff whenever `D` is Hausdorff. -/
instance instT2Space [T2Space D] : T2Space (KnasterDowkerBouquet D) where
  t2 x y hxy := by
    cases x with
    | apex =>
      cases y with
      | apex => exact (hxy rfl).elim
      | base d =>
        refine ⟨apexBall (d0 / 2), baseNbhd univ (d0 / 2),
          isOpen_apexBall (half_pos d0_pos), isOpen_baseNbhd isOpen_univ (half_pos d0_pos),
          trivial, trivial, disjoint_left.2 fun w hw1 hw2 ↦ ?_⟩
        cases w with
        | apex => exact hw2.elim
        | base _ => exact hw1.elim
        | petal _ z =>
          have h1 : dist z.val kApex < d0 / 2 := by simpa using hw1
          have h2 : dist z.val kBase < d0 / 2 := hw2.2
          have htri : d0 ≤ dist z.val kBase + dist z.val kApex := by
            simpa [d0, dist_comm] using dist_triangle kBase z.val kApex
          linarith
      | petal d z =>
        let r : ℝ := dist z.val kApex / 2
        have hr : 0 < r := half_pos (dist_kApex_pos z)
        let P : Set KInner := { w : KInner | r < dist w.val kApex }
        have hP : IsOpen P :=
          isOpen_lt continuous_const (continuous_subtype_val.dist continuous_const)
        refine ⟨apexBall r, petal d '' P, isOpen_apexBall hr,
          (isOpenEmbedding_petal d).isOpenMap P hP, trivial,
          ⟨z, half_lt_self (dist_kApex_pos z), rfl⟩, disjoint_left.2 ?_⟩
        rintro _ hw1 ⟨w, hwP, rfl⟩
        exact not_lt_of_gt hwP (by simpa using hw1)
    | base d₁ =>
      cases y with
      | apex =>
        refine ⟨baseNbhd univ (d0 / 2), apexBall (d0 / 2),
          isOpen_baseNbhd isOpen_univ (half_pos d0_pos), isOpen_apexBall (half_pos d0_pos),
          trivial, trivial, disjoint_left.2 fun w hw1 hw2 ↦ ?_⟩
        cases w with
        | apex => exact hw1.elim
        | base _ => exact hw2.elim
        | petal _ z =>
          have h1 : dist z.val kBase < d0 / 2 := hw1.2
          have h2 : dist z.val kApex < d0 / 2 := by simpa using hw2
          have htri : d0 ≤ dist z.val kBase + dist z.val kApex := by
            simpa [d0, dist_comm] using dist_triangle kBase z.val kApex
          linarith
      | base d₂ =>
        have hne : d₁ ≠ d₂ := fun h ↦ hxy (congrArg base h)
        obtain ⟨U, V, hU, hV, hd₁, hd₂, hUV⟩ := t2_separation hne
        refine ⟨baseNbhd U (d0 / 2), baseNbhd V (d0 / 2),
          isOpen_baseNbhd hU (half_pos d0_pos), isOpen_baseNbhd hV (half_pos d0_pos),
          hd₁, hd₂, disjoint_left.2 fun w hw1 hw2 ↦ ?_⟩
        cases w with
        | apex => exact hw1.elim
        | base d => exact disjoint_left.1 hUV hw1 hw2
        | petal d _ => exact disjoint_left.1 hUV hw1.1 hw2.1
      | petal d₂ z =>
        let ε : ℝ := dist z.val kBase / 2
        have hε : 0 < ε := half_pos (dist_kBase_pos z)
        let P : Set KInner := { w : KInner | ε < dist w.val kBase }
        have hP : IsOpen P :=
          isOpen_lt continuous_const (continuous_subtype_val.dist continuous_const)
        refine ⟨baseNbhd univ ε, petal d₂ '' P, isOpen_baseNbhd isOpen_univ hε,
          (isOpenEmbedding_petal d₂).isOpenMap P hP, trivial,
          ⟨z, half_lt_self (dist_kBase_pos z), rfl⟩, disjoint_left.2 ?_⟩
        rintro _ hw1 ⟨w, hwP, rfl⟩
        exact not_lt_of_gt hwP hw1.2
    | petal d₁ z₁ =>
      cases y with
      | apex =>
        let r : ℝ := dist z₁.val kApex / 2
        have hr : 0 < r := half_pos (dist_kApex_pos z₁)
        let P : Set KInner := { w : KInner | r < dist w.val kApex }
        have hP : IsOpen P :=
          isOpen_lt continuous_const (continuous_subtype_val.dist continuous_const)
        refine ⟨petal d₁ '' P, apexBall r, (isOpenEmbedding_petal d₁).isOpenMap P hP,
          isOpen_apexBall hr, ⟨z₁, half_lt_self (dist_kApex_pos z₁), rfl⟩, trivial,
          disjoint_left.2 ?_⟩
        rintro _ ⟨w, hwP, rfl⟩ hw2
        exact not_lt_of_gt hwP (by simpa using hw2)
      | base d₂ =>
        let ε : ℝ := dist z₁.val kBase / 2
        have hε : 0 < ε := half_pos (dist_kBase_pos z₁)
        let P : Set KInner := { w : KInner | ε < dist w.val kBase }
        have hP : IsOpen P :=
          isOpen_lt continuous_const (continuous_subtype_val.dist continuous_const)
        refine ⟨petal d₁ '' P, baseNbhd univ ε, (isOpenEmbedding_petal d₁).isOpenMap P hP,
          isOpen_baseNbhd isOpen_univ hε, ⟨z₁, half_lt_self (dist_kBase_pos z₁), rfl⟩, trivial,
          disjoint_left.2 ?_⟩
        rintro _ ⟨w, hwP, rfl⟩ hw2
        exact not_lt_of_gt hwP hw2.2
      | petal d₂ z₂ =>
        by_cases hd : d₁ = d₂
        · subst hd
          have hz : z₁ ≠ z₂ := fun h ↦ hxy (congrArg (petal d₁) h)
          obtain ⟨P, Q, hP, hQ, hz₁, hz₂, hPQ⟩ := t2_separation hz
          exact ⟨petal d₁ '' P, petal d₁ '' Q,
            (isOpenEmbedding_petal d₁).isOpenMap P hP,
            (isOpenEmbedding_petal d₁).isOpenMap Q hQ,
            ⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, rfl⟩, disjoint_image_of_injective (petal_injective d₁) hPQ⟩
        · refine ⟨petal d₁ '' univ, petal d₂ '' univ,
            (isOpenEmbedding_petal d₁).isOpenMap univ isOpen_univ,
            (isOpenEmbedding_petal d₂).isOpenMap univ isOpen_univ,
            ⟨z₁, trivial, rfl⟩, ⟨z₂, trivial, rfl⟩, disjoint_left.2 ?_⟩
          rintro _ ⟨_, _, rfl⟩ ⟨_, _, heq⟩
          injection heq with hdeq _
          exact hd hdeq.symm

/-- `KnasterDowkerBouquet D` is Urysohn (`T25Space`) whenever `D` is Urysohn. -/
instance instT25Space [T25Space D] : T25Space (KnasterDowkerBouquet D) := by
  refine t25Space_of_exists_nhds_disjoint_closure fun x y hxy ↦ ?_
  have sep_apex_base : ∀ d : D,
      ∃ s ∈ 𝓝 (apex : KnasterDowkerBouquet D), ∃ t ∈ 𝓝 (base d),
        Disjoint (closure s) (closure t) := fun d ↦ by
    refine ⟨apexBall (d0 / 3), (isOpen_apexBall (by linarith [d0_pos])).mem_nhds trivial,
      baseNbhd univ (d0 / 3), (isOpen_baseNbhd isOpen_univ (by linarith [d0_pos])).mem_nhds trivial,
      ?_⟩
    refine (disjoint_left.2 fun w hw1 hw2 ↦ ?_).mono
      (closure_apexBall_subset (by linarith [d0_pos]))
      (closure_baseNbhd_subset (by linarith [d0_pos]))
    cases w with
    | apex => exact hw2.elim
    | base _ => exact hw1.elim
    | petal _ z =>
      have h1 : dist z.val kApex ≤ d0 / 3 := by simpa using hw1
      have h2 : dist z.val kBase ≤ d0 / 3 := hw2.2
      have htri : d0 ≤ dist z.val kBase + dist z.val kApex := by
        simpa [d0, dist_comm] using dist_triangle kBase z.val kApex
      linarith [d0_pos]
  have sep_apex_petal : ∀ (d : D) (z : KInner),
      ∃ s ∈ 𝓝 (apex : KnasterDowkerBouquet D), ∃ t ∈ 𝓝 (petal d z),
        Disjoint (closure s) (closure t) := fun d z ↦ by
    let r : ℝ := min (d0 / 2) (min (dist z.val kApex) (dist z.val kBase) / 3)
    have hr : 0 < r := lt_min (half_pos d0_pos)
      (by linarith [lt_min (dist_kApex_pos z) (dist_kBase_pos z)])
    have hr_d0 : r < d0 := lt_of_le_of_lt (min_le_left _ _) (half_lt_self d0_pos)
    have hr_apex : r < dist z.val kApex / 2 := by
      have h1 : r ≤ min (dist z.val kApex) (dist z.val kBase) / 3 := min_le_right _ _
      have h2 : min (dist z.val kApex) (dist z.val kBase) ≤ dist z.val kApex := min_le_left _ _
      linarith [dist_kApex_pos z]
    have hr_base : r < dist z.val kBase := by
      have h1 : r ≤ min (dist z.val kApex) (dist z.val kBase) / 3 := min_le_right _ _
      have h2 : min (dist z.val kApex) (dist z.val kBase) ≤ dist z.val kBase := min_le_right _ _
      linarith [dist_kBase_pos z]
    refine ⟨apexBall r, (isOpen_apexBall hr).mem_nhds trivial,
      petal d '' Metric.ball z r,
      ((isOpenEmbedding_petal d).isOpenMap _ Metric.isOpen_ball).mem_nhds
        ⟨z, Metric.mem_ball_self hr, rfl⟩, ?_⟩
    have hcl2 : closure (petal d '' Metric.ball z r) ⊆ petal d '' Metric.closedBall z r :=
      closure_minimal (image_mono Metric.ball_subset_closedBall)
        (isClosed_petal_closedBall d z (by linarith [dist_kApex_pos z]) hr_base)
    refine (disjoint_left.2 ?_).mono (closure_apexBall_subset hr_d0) hcl2
    rintro _ hw1 ⟨w, hw2, rfl⟩
    have h1 : dist w.val kApex ≤ r := by simpa using hw1
    have hle : dist w.val z.val ≤ r := hw2
    have htri : dist z.val kApex ≤ dist w.val z.val + dist w.val kApex := by
      simpa [dist_comm] using dist_triangle z.val w.val kApex
    linarith
  have sep_base_petal : ∀ (d₁ d₂ : D) (z : KInner),
      ∃ s ∈ 𝓝 (base d₁ : KnasterDowkerBouquet D), ∃ t ∈ 𝓝 (petal d₂ z),
        Disjoint (closure s) (closure t) := fun d₁ d₂ z ↦ by
    let r : ℝ := min (d0 / 2) (min (dist z.val kApex) (dist z.val kBase) / 3)
    have hr : 0 < r := lt_min (half_pos d0_pos)
      (by linarith [lt_min (dist_kApex_pos z) (dist_kBase_pos z)])
    have hr_d0 : r < d0 := lt_of_le_of_lt (min_le_left _ _) (half_lt_self d0_pos)
    have hr_apex : r < dist z.val kApex := by
      have h1 : r ≤ min (dist z.val kApex) (dist z.val kBase) / 3 := min_le_right _ _
      have h2 : min (dist z.val kApex) (dist z.val kBase) ≤ dist z.val kApex := min_le_left _ _
      linarith [dist_kApex_pos z]
    have hr_base : r < dist z.val kBase / 2 := by
      have h1 : r ≤ min (dist z.val kApex) (dist z.val kBase) / 3 := min_le_right _ _
      have h2 : min (dist z.val kApex) (dist z.val kBase) ≤ dist z.val kBase := min_le_right _ _
      linarith [dist_kBase_pos z]
    refine ⟨baseNbhd univ r, (isOpen_baseNbhd isOpen_univ hr).mem_nhds trivial,
      petal d₂ '' Metric.ball z r,
      ((isOpenEmbedding_petal d₂).isOpenMap _ Metric.isOpen_ball).mem_nhds
        ⟨z, Metric.mem_ball_self hr, rfl⟩, ?_⟩
    have hcl2 : closure (petal d₂ '' Metric.ball z r) ⊆ petal d₂ '' Metric.closedBall z r :=
      closure_minimal (image_mono Metric.ball_subset_closedBall)
        (isClosed_petal_closedBall d₂ z hr_apex (by linarith [dist_kBase_pos z]))
    refine (disjoint_left.2 ?_).mono (closure_baseNbhd_subset hr_d0) hcl2
    rintro _ hw1 ⟨w, hw2, rfl⟩
    have h1 : dist w.val kBase ≤ r := hw1.2
    have hle : dist w.val z.val ≤ r := hw2
    have htri : dist z.val kBase ≤ dist w.val z.val + dist w.val kBase := by
      simpa [dist_comm] using dist_triangle z.val w.val kBase
    linarith
  cases x with
  | apex =>
    cases y with
    | apex => exact (hxy rfl).elim
    | base d => exact sep_apex_base d
    | petal d z => exact sep_apex_petal d z
  | base d₁ =>
    cases y with
    | apex =>
      obtain ⟨s, hs, t, ht, hst⟩ := sep_apex_base d₁
      exact ⟨t, ht, s, hs, hst.symm⟩
    | base d₂ =>
      have hne : d₁ ≠ d₂ := fun h ↦ hxy (congrArg base h)
      obtain ⟨U, hd₁, hU, V, hd₂, hV, hUV⟩ := exists_open_nhds_disjoint_closure hne
      refine ⟨baseNbhd U (d0 / 2), (isOpen_baseNbhd hU (half_pos d0_pos)).mem_nhds hd₁,
        baseNbhd V (d0 / 2), (isOpen_baseNbhd hV (half_pos d0_pos)).mem_nhds hd₂, ?_⟩
      refine (disjoint_left.2 fun w hw1 hw2 ↦ ?_).mono
        (closure_baseNbhd_subset (half_lt_self d0_pos))
        (closure_baseNbhd_subset (half_lt_self d0_pos))
      cases w with
      | apex => exact hw1.elim
      | base d => exact disjoint_left.1 hUV hw1 hw2
      | petal d _ => exact disjoint_left.1 hUV hw1.1 hw2.1
    | petal d₂ z => exact sep_base_petal d₁ d₂ z
  | petal d₁ z₁ =>
    cases y with
    | apex =>
      obtain ⟨s, hs, t, ht, hst⟩ := sep_apex_petal d₁ z₁
      exact ⟨t, ht, s, hs, hst.symm⟩
    | base d₂ =>
      obtain ⟨s, hs, t, ht, hst⟩ := sep_base_petal d₂ d₁ z₁
      exact ⟨t, ht, s, hs, hst.symm⟩
    | petal d₂ z₂ =>
      let r₁ : ℝ := min (dist z₁.val kApex) (dist z₁.val kBase) / 2
      let r₂ : ℝ := min (dist z₂.val kApex) (dist z₂.val kBase) / 2
      have hr₁ : 0 < r₁ := half_pos (lt_min (dist_kApex_pos z₁) (dist_kBase_pos z₁))
      have hr₂ : 0 < r₂ := half_pos (lt_min (dist_kApex_pos z₂) (dist_kBase_pos z₂))
      have hr₁_a : r₁ < dist z₁.val kApex := by
        have h : min (dist z₁.val kApex) (dist z₁.val kBase) ≤ dist z₁.val kApex := min_le_left _ _
        change min (dist z₁.val kApex) (dist z₁.val kBase) / 2 < dist z₁.val kApex
        linarith [dist_kApex_pos z₁]
      have hr₁_b : r₁ < dist z₁.val kBase := by
        have h : min (dist z₁.val kApex) (dist z₁.val kBase) ≤ dist z₁.val kBase := min_le_right _ _
        change min (dist z₁.val kApex) (dist z₁.val kBase) / 2 < dist z₁.val kBase
        linarith [dist_kBase_pos z₁]
      have hr₂_a : r₂ < dist z₂.val kApex := by
        have h : min (dist z₂.val kApex) (dist z₂.val kBase) ≤ dist z₂.val kApex := min_le_left _ _
        change min (dist z₂.val kApex) (dist z₂.val kBase) / 2 < dist z₂.val kApex
        linarith [dist_kApex_pos z₂]
      have hr₂_b : r₂ < dist z₂.val kBase := by
        have h : min (dist z₂.val kApex) (dist z₂.val kBase) ≤ dist z₂.val kBase := min_le_right _ _
        change min (dist z₂.val kApex) (dist z₂.val kBase) / 2 < dist z₂.val kBase
        linarith [dist_kBase_pos z₂]
      by_cases hd : d₁ = d₂
      · subst hd
        have hz : z₁ ≠ z₂ := fun h ↦ hxy (congrArg (petal d₁) h)
        let r : ℝ := min (dist z₁ z₂ / 3) (min r₁ r₂)
        have hr : 0 < r := lt_min (by linarith [dist_pos.2 hz]) (lt_min hr₁ hr₂)
        have hr_a1 : r < dist z₁.val kApex :=
          lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) hr₁_a
        have hr_b1 : r < dist z₁.val kBase :=
          lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) hr₁_b
        have hr_a2 : r < dist z₂.val kApex :=
          lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) hr₂_a
        have hr_b2 : r < dist z₂.val kBase :=
          lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) hr₂_b
        refine ⟨petal d₁ '' Metric.ball z₁ r,
          ((isOpenEmbedding_petal d₁).isOpenMap _ Metric.isOpen_ball).mem_nhds
            ⟨z₁, Metric.mem_ball_self hr, rfl⟩,
          petal d₁ '' Metric.ball z₂ r,
          ((isOpenEmbedding_petal d₁).isOpenMap _ Metric.isOpen_ball).mem_nhds
            ⟨z₂, Metric.mem_ball_self hr, rfl⟩, ?_⟩
        refine (disjoint_left.2 ?_).mono
          (closure_minimal (image_mono Metric.ball_subset_closedBall)
            (isClosed_petal_closedBall d₁ z₁ hr_a1 hr_b1))
          (closure_minimal (image_mono Metric.ball_subset_closedBall)
            (isClosed_petal_closedBall d₁ z₂ hr_a2 hr_b2))
        rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
        have hweq : w₂ = w₁ := petal_injective d₁ heq
        subst hweq
        have hle1 : dist w₂ z₁ ≤ r := hw₁
        have hle2 : dist w₂ z₂ ≤ r := hw₂
        have htri : dist z₁ z₂ ≤ dist w₂ z₁ + dist w₂ z₂ := by
          simpa [dist_comm] using dist_triangle z₁ w₂ z₂
        have hr3 : r ≤ dist z₁ z₂ / 3 := min_le_left _ _
        linarith [dist_pos.2 hz]
      · refine ⟨petal d₁ '' Metric.ball z₁ r₁,
          ((isOpenEmbedding_petal d₁).isOpenMap _ Metric.isOpen_ball).mem_nhds
            ⟨z₁, Metric.mem_ball_self hr₁, rfl⟩,
          petal d₂ '' Metric.ball z₂ r₂,
          ((isOpenEmbedding_petal d₂).isOpenMap _ Metric.isOpen_ball).mem_nhds
            ⟨z₂, Metric.mem_ball_self hr₂, rfl⟩, ?_⟩
        refine (disjoint_left.2 ?_).mono
          (closure_minimal (image_mono Metric.ball_subset_closedBall)
            (isClosed_petal_closedBall d₁ z₁ hr₁_a hr₁_b))
          (closure_minimal (image_mono Metric.ball_subset_closedBall)
            (isClosed_petal_closedBall d₂ z₂ hr₂_a hr₂_b))
        rintro _ ⟨_, _, rfl⟩ ⟨_, _, heq⟩
        injection heq with hdeq _
        exact hd hdeq.symm

/-- `KnasterDowkerBouquet D` is regular whenever `D` is regular. -/
instance instRegularSpace [RegularSpace D] : RegularSpace (KnasterDowkerBouquet D) := by
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun x U hU ↦ ?_
  obtain ⟨W, hWU, hWopen, hxW⟩ := mem_nhds_iff.1 hU
  cases x with
  | apex =>
    obtain ⟨r, hr, hWr⟩ := hWopen.1 hxW
    let r' : ℝ := min (r / 2) (d0 / 2)
    have hr' : 0 < r' := lt_min (half_pos hr) (half_pos d0_pos)
    have hr'_d0 : r' < d0 := lt_of_le_of_lt (min_le_right _ _) (half_lt_self d0_pos)
    have hr'_r : r' < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    refine ⟨closedApexBall r',
      Filter.mem_of_superset ((isOpen_apexBall hr').mem_nhds trivial) (fun y hy ↦ by
        cases y with
        | apex => trivial
        | base _ => exact hy.elim
        | petal _ _ => exact le_of_lt (by simpa using hy)),
      isClosed_closedApexBall hr'_d0, fun y hy ↦ hWU ?_⟩
    cases y with
    | apex => exact hxW
    | base _ => exact hy.elim
    | petal d z => exact hWr d z (lt_of_le_of_lt (by simpa using hy) hr'_r)
  | base d =>
    obtain ⟨V, hVopen, hdV, ε, hε, hb, hp⟩ := hWopen.2.1 d hxW
    obtain ⟨C, hCnhds, hCclosed, hCV⟩ := exists_mem_nhds_isClosed_subset (hVopen.mem_nhds hdV)
    obtain ⟨V', hV'C, hV'open, hdV'⟩ := mem_nhds_iff.1 hCnhds
    let ε' : ℝ := min (ε / 2) (d0 / 2)
    have hε' : 0 < ε' := lt_min (half_pos hε) (half_pos d0_pos)
    have hε'_d0 : ε' < d0 := lt_of_le_of_lt (min_le_right _ _) (half_lt_self d0_pos)
    have hε'_ε : ε' < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    refine ⟨closedBaseNbhd C ε',
      Filter.mem_of_superset ((isOpen_baseNbhd hV'open hε').mem_nhds hdV') (fun y hy ↦ by
        cases y with
        | apex => exact hy.elim
        | base x => exact hV'C hy
        | petal x z => exact ⟨hV'C hy.1, le_of_lt hy.2⟩),
      isClosed_closedBaseNbhd hCclosed hε'_d0, fun y hy ↦ hWU ?_⟩
    cases y with
    | apex => exact hy.elim
    | base x => exact hb x (hCV hy)
    | petal x z => exact hp x (hCV hy.1) z (lt_of_le_of_lt hy.2 hε'_ε)
  | petal d z =>
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hWopen.2.2 d) z hxW
    let δ' : ℝ := min (δ / 2) (min (dist z.val kApex) (dist z.val kBase) / 2)
    have hδ' : 0 < δ' := lt_min (half_pos hδ)
      (half_pos (lt_min (dist_kApex_pos z) (dist_kBase_pos z)))
    have hδ'_δ : δ' < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hδ'_apex : δ' < dist z.val kApex :=
      lt_of_le_of_lt (min_le_right _ _)
        (by linarith [min_le_left (dist z.val kApex) (dist z.val kBase), dist_kApex_pos z])
    have hδ'_base : δ' < dist z.val kBase :=
      lt_of_le_of_lt (min_le_right _ _)
        (by linarith [min_le_right (dist z.val kApex) (dist z.val kBase), dist_kBase_pos z])
    refine ⟨petal d '' Metric.closedBall z δ',
      Filter.mem_of_superset
        (((isOpenEmbedding_petal d).isOpenMap _ Metric.isOpen_ball).mem_nhds
          ⟨z, Metric.mem_ball_self hδ', rfl⟩)
        (image_mono Metric.ball_subset_closedBall),
      isClosed_petal_closedBall d z hδ'_apex hδ'_base, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hWU (hball (lt_of_le_of_lt hw hδ'_δ))

/-- `KnasterDowkerBouquet D` is functionally Hausdorff whenever `D` is functionally Hausdorff. -/
instance instFunctionallyHausdorffSpace [FunctionallyHausdorffSpace D] :
    FunctionallyHausdorffSpace (KnasterDowkerBouquet D) := by
  classical
  refine functionallyHausdorffSpace_iff_real.2 fun x y hxy ↦ ?_
  have sep_apex : ∀ w : KnasterDowkerBouquet D, apex ≠ w →
      ∃ f : C(KnasterDowkerBouquet D, ℝ), f apex ≠ f w := fun w hw ↦ by
    cases w with
    | apex => exact (hw rfl).elim
    | base d =>
      exact ⟨⟨apexBump (d0 / 2), continuous_apexBump (half_pos d0_pos) (half_lt_self d0_pos)⟩,
        by change (0 : ℝ) ≠ 1; norm_num⟩
    | petal d z =>
      let r : ℝ := min (d0 / 2) (dist z.val kApex / 2)
      have hr0 : 0 < r := lt_min (half_pos d0_pos) (half_pos (dist_kApex_pos z))
      have hr1 : r < d0 := lt_of_le_of_lt (min_le_left _ _) (half_lt_self d0_pos)
      have hge : 1 ≤ dist z.val kApex / r :=
        (one_le_div hr0).2 (le_trans (min_le_right _ _) (by linarith [dist_kApex_pos z]))
      refine ⟨⟨apexBump r, continuous_apexBump hr0 hr1⟩, ?_⟩
      change (0 : ℝ) ≠ min 1 (dist z.val kApex / r)
      rw [min_eq_left hge]
      norm_num
  have sep_base_petal : ∀ (d₁ d₂ : D) (z : KInner),
      ∃ f : C(KnasterDowkerBouquet D, ℝ), f (base d₁) ≠ f (petal d₂ z) := fun d₁ d₂ z ↦ by
    let ε : ℝ := min (d0 / 2) (dist z.val kBase / 2)
    have hε0 : 0 < ε := lt_min (half_pos d0_pos) (half_pos (dist_kBase_pos z))
    have hε1 : ε < d0 := lt_of_le_of_lt (min_le_left _ _) (half_lt_self d0_pos)
    have hge : 1 ≤ dist z.val kBase / ε :=
      (one_le_div hε0).2 (le_trans (min_le_right _ _) (by linarith [dist_kBase_pos z]))
    let f0 : C(D, unitInterval) := ContinuousMap.const D 0
    refine ⟨⟨baseLift f0 ε, continuous_baseLift f0 hε0 hε1⟩, ?_⟩
    change (0 : ℝ) ≠ max 0 (min 1 (dist z.val kBase / ε))
    rw [min_eq_left hge, max_eq_right zero_le_one]
    norm_num
  cases x with
  | apex => exact sep_apex y hxy
  | base d₁ =>
    cases y with
    | apex =>
      obtain ⟨f, hf⟩ := sep_apex (base d₁) hxy.symm
      exact ⟨f, hf.symm⟩
    | base d₂ =>
      have hne : d₁ ≠ d₂ := fun h ↦ hxy (congrArg base h)
      obtain ⟨g, hg1, hg2⟩ := FunctionallyHausdorffSpace.exists_continuousMap d₁ d₂ hne
      refine ⟨⟨baseLift g (d0 / 2),
        continuous_baseLift g (half_pos d0_pos) (half_lt_self d0_pos)⟩, ?_⟩
      change (g d₁ : ℝ) ≠ (g d₂ : ℝ)
      rw [hg1, hg2]
      norm_num
    | petal d₂ z => exact sep_base_petal d₁ d₂ z
  | petal d₁ z₁ =>
    cases y with
    | apex =>
      obtain ⟨f, hf⟩ := sep_apex (petal d₁ z₁) hxy.symm
      exact ⟨f, hf.symm⟩
    | base d₂ =>
      obtain ⟨f, hf⟩ := sep_base_petal d₂ d₁ z₁
      exact ⟨f, hf.symm⟩
    | petal d₂ z₂ =>
      let δ : ℝ :=
        if d₁ = d₂ then min (dist z₁ z₂ / 2) (min (dist z₁.val kApex) (dist z₁.val kBase) / 2)
        else min (dist z₁.val kApex) (dist z₁.val kBase) / 2
      have hδ0 : 0 < δ := by
        dsimp only [δ]
        split_ifs with hd
        · subst hd
          have hz : z₁ ≠ z₂ := fun h ↦ hxy (congrArg (petal d₁) h)
          exact lt_min (half_pos (dist_pos.2 hz))
            (half_pos (lt_min (dist_kApex_pos z₁) (dist_kBase_pos z₁)))
        · exact half_pos (lt_min (dist_kApex_pos z₁) (dist_kBase_pos z₁))
      have hδ1 : δ < dist z₁.val kApex := by
        dsimp only [δ]
        split_ifs
        · exact lt_of_le_of_lt (min_le_right _ _)
            (by linarith [min_le_left (dist z₁.val kApex) (dist z₁.val kBase), dist_kApex_pos z₁])
        · linarith [min_le_left (dist z₁.val kApex) (dist z₁.val kBase), dist_kApex_pos z₁]
      have hδ2 : δ < dist z₁.val kBase := by
        dsimp only [δ]
        split_ifs
        · exact lt_of_le_of_lt (min_le_right _ _)
            (by linarith [min_le_right (dist z₁.val kApex) (dist z₁.val kBase), dist_kBase_pos z₁])
        · linarith [min_le_right (dist z₁.val kApex) (dist z₁.val kBase), dist_kBase_pos z₁]
      refine ⟨⟨petalBump d₁ z₁ δ, continuous_petalBump d₁ z₁ hδ0 hδ1 hδ2⟩, ?_⟩
      change (if d₁ = d₁ then min 1 (dist z₁ z₁ / δ) else 1) ≠
        (if d₂ = d₁ then min 1 (dist z₂ z₁ / δ) else 1)
      simp only [↓reduceIte, dist_self, zero_div, min_eq_right zero_le_one]
      split_ifs with hd
      · subst hd
        have hz : z₁ ≠ z₂ := fun h ↦ hxy (congrArg (petal d₂) h)
        have hle : δ ≤ dist z₁ z₂ / 2 := by
          simp [δ]
        have hge : 1 ≤ dist z₂ z₁ / δ := by
          rw [dist_comm]
          exact (one_le_div hδ0).2 (by linarith [dist_pos.2 hz])
        rw [min_eq_left hge]
        norm_num
      · norm_num

/-- `KnasterDowkerBouquet D` is completely regular whenever `D` is completely regular. -/
instance instCompletelyRegularSpace [CompletelyRegularSpace D] :
    CompletelyRegularSpace (KnasterDowkerBouquet D) where
  completely_regular x F hF hxF := by
    have hopen : IsOpen Fᶜ := hF.isOpen_compl
    cases x with
    | apex =>
      obtain ⟨r, hr, hFr⟩ := hopen.1 hxF
      let r' : ℝ := min r (d0 / 2)
      have hr'0 : 0 < r' := lt_min hr (half_pos d0_pos)
      have hr'1 : r' < d0 := lt_of_le_of_lt (min_le_right _ _) (half_lt_self d0_pos)
      refine ⟨fun y ↦ ⟨apexBump r' y, apexBump_mem_unitInterval hr'0 y⟩,
        (continuous_apexBump hr'0 hr'1).subtype_mk _, Subtype.ext rfl, fun y hyF ↦ Subtype.ext ?_⟩
      cases y with
      | apex => exact (hxF hyF).elim
      | base _ => rfl
      | petal d z =>
        have hnotlt : ¬dist z.val kApex < r' := fun hlt ↦
          hFr d z (lt_of_lt_of_le hlt (min_le_left _ _)) hyF
        have hge : 1 ≤ dist z.val kApex / r' := (one_le_div hr'0).2 (le_of_not_gt hnotlt)
        change min 1 (dist z.val kApex / r') = 1
        exact min_eq_left hge
    | base d =>
      obtain ⟨V, hVopen, hdV, ε, hε, hb, hp⟩ := hopen.2.1 d hxF
      obtain ⟨f, hf_cont, hfd, hfVc⟩ :=
        CompletelyRegularSpace.completely_regular d Vᶜ hVopen.isClosed_compl (not_not.2 hdV)
      let ε' : ℝ := min ε (d0 / 2)
      have hε'0 : 0 < ε' := lt_min hε (half_pos d0_pos)
      have hε'1 : ε' < d0 := lt_of_le_of_lt (min_le_right _ _) (half_lt_self d0_pos)
      let fC : C(D, unitInterval) := ⟨f, hf_cont⟩
      refine ⟨fun y ↦ ⟨baseLift fC ε' y, baseLift_mem_unitInterval fC ε' y⟩,
        (continuous_baseLift fC hε'0 hε'1).subtype_mk _,
        Subtype.ext (by simpa [baseLift, fC] using congrArg Subtype.val hfd),
        fun y hyF ↦ Subtype.ext ?_⟩
      cases y with
      | apex => rfl
      | base x =>
        have hxV : x ∉ V := fun hx ↦ hb x hx hyF
        simpa [baseLift, fC] using congrArg Subtype.val (hfVc hxV)
      | petal x z =>
        change max (f x : ℝ) (min 1 (dist z.val kBase / ε')) = 1
        by_cases hxV : x ∈ V
        · have hnotlt : ¬dist z.val kBase < ε' := fun hlt ↦
            hp x hxV z (lt_of_lt_of_le hlt (min_le_left _ _)) hyF
          have hge : 1 ≤ dist z.val kBase / ε' := (one_le_div hε'0).2 (le_of_not_gt hnotlt)
          rw [min_eq_left hge, max_eq_right (f x).property.2]
        · have hfx : (f x : ℝ) = 1 := congrArg Subtype.val (hfVc hxV)
          rw [hfx, max_eq_left (min_le_left _ _)]
    | petal d z =>
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hopen.2.2 d) z hxF
      let δ' : ℝ := min δ (min (dist z.val kApex) (dist z.val kBase) / 2)
      have hδ'0 : 0 < δ' := lt_min hδ (half_pos (lt_min (dist_kApex_pos z) (dist_kBase_pos z)))
      have hδ'1 : δ' < dist z.val kApex :=
        lt_of_le_of_lt (min_le_right _ _)
          (by linarith [min_le_left (dist z.val kApex) (dist z.val kBase), dist_kApex_pos z])
      have hδ'2 : δ' < dist z.val kBase :=
        lt_of_le_of_lt (min_le_right _ _)
          (by linarith [min_le_right (dist z.val kApex) (dist z.val kBase), dist_kBase_pos z])
      refine ⟨fun y ↦ ⟨petalBump d z δ' y, petalBump_mem_unitInterval d z hδ'0 y⟩,
        (continuous_petalBump d z hδ'0 hδ'1 hδ'2).subtype_mk _, Subtype.ext ?_,
        fun y hyF ↦ Subtype.ext ?_⟩
      · classical
        change (if d = d then min 1 (dist z z / δ') else 1) = 0
        simp
      · cases y with
        | apex => rfl
        | base _ => rfl
        | petal d' w =>
          classical
          change (if d' = d then min 1 (dist w z / δ') else 1) = 1
          split_ifs with hd'
          · subst hd'
            have hnotlt : ¬dist w z < δ' := fun hlt ↦
              hball (lt_of_lt_of_le hlt (min_le_left _ _)) hyF
            have hge : 1 ≤ dist w z / δ' := (one_le_div hδ'0).2 (le_of_not_gt hnotlt)
            exact min_eq_left hge
          · rfl

/-! ### Normality and complete normality -/

/-- One-sided half-collar around `A ∩ ({apex} ∪ range base)` inside an open `U₀ ⊆ D` separating
`base ⁻¹' A` from `closure B`, whose fibrewise closure avoids `B`. -/
private theorem exists_half_collar
    {A B : Set (KnasterDowkerBouquet D)} (hAB : Disjoint A (closure B))
    {U₀ : Set D} (hU₀ : IsOpen U₀) (hAU₀ : base ⁻¹' A ⊆ U₀) :
    ∃ O : Set (KnasterDowkerBouquet D), IsOpen O ∧
      (apex ∈ A → apex ∈ O) ∧ (∀ d, base d ∈ A → base d ∈ O) ∧
      (∀ x ∈ O, (apex ∈ A ∧ x ∈ apexBall (d0 / 4)) ∨ x ∈ baseNbhd U₀ (d0 / 4)) ∧
      ∀ d : D, Disjoint (closure (petal d ⁻¹' O)) (petal d ⁻¹' B) := by
  classical
  have hclB_open : IsOpen (closure B)ᶜ := isClosed_closure.isOpen_compl
  have hApex : ∃ r : ℝ, 0 < r ∧ r < d0 / 2 ∧
      (apex ∈ A → Disjoint (apexBall r) (closure B)) := by
    by_cases ha : apex ∈ A
    · have haB : apex ∈ (closure B)ᶜ := disjoint_left.1 hAB ha
      obtain ⟨r, hr, hball⟩ := hclB_open.1 haB
      let r' : ℝ := min r (d0 / 4)
      refine ⟨r', lt_min hr (by linarith [d0_pos]),
        lt_of_le_of_lt (min_le_right _ _) (by linarith [d0_pos]), fun _ ↦ ?_⟩
      refine disjoint_left.2 fun x hx hxB ↦ ?_
      cases x with
      | apex => exact haB hxB
      | base _ => exact hx.elim
      | petal d z =>
        exact hball d z (lt_of_lt_of_le ((mem_apexBall_petal r' d z).1 hx) (min_le_left _ _)) hxB
    · exact ⟨d0 / 4, by linarith [d0_pos], by linarith [d0_pos], fun h ↦ (ha h).elim⟩
  obtain ⟨rA, hrA0, hrA1, hrA_disj⟩ := hApex
  let OApex : Set (KnasterDowkerBouquet D) := if apex ∈ A then apexBall (rA / 2) else ∅
  have hOApex_open : IsOpen OApex := by
    dsimp only [OApex]; split_ifs
    · exact isOpen_apexBall (half_pos hrA0)
    · exact isOpen_empty
  have hBase : ∀ a : { a : D // base a ∈ A },
      ∃ W : Set D, IsOpen W ∧ a.val ∈ W ∧ W ⊆ U₀ ∧
        ∃ ε : ℝ, 0 < ε ∧ ε < d0 / 2 ∧ Disjoint (baseNbhd W ε) (closure B) := by
    intro a
    have haB : base a.val ∈ (closure B)ᶜ := disjoint_left.1 hAB a.property
    obtain ⟨W, hW, haW, ε, hε, hb, hp⟩ := hclB_open.2.1 a.val haB
    refine ⟨W ∩ U₀, hW.inter hU₀, ⟨haW, hAU₀ a.property⟩, inter_subset_right,
      min ε (d0 / 4), lt_min hε (by linarith [d0_pos]),
      lt_of_le_of_lt (min_le_right _ _) (by linarith [d0_pos]), disjoint_left.2 fun x hx hxB ↦ ?_⟩
    cases x with
    | apex => exact hx.elim
    | base d => exact hb d hx.1 hxB
    | petal d z => exact hp d hx.1.1 z (lt_of_lt_of_le hx.2 (min_le_left _ _)) hxB
  choose W hW_open hW_mem hW_sub ε hε0 hε1 hW_disj using hBase
  let OBase : Set (KnasterDowkerBouquet D) := ⋃ a, baseNbhd (W a) (ε a / 2)
  have hOBase_open : IsOpen OBase :=
    isOpen_iUnion fun a ↦ isOpen_baseNbhd (hW_open a) (half_pos (hε0 a))
  refine ⟨OApex ∪ OBase, hOApex_open.union hOBase_open,
    fun ha ↦ Or.inl (by simp [OApex, ha]),
    fun d hd ↦ Or.inr (mem_iUnion.2 ⟨⟨d, hd⟩, hW_mem ⟨d, hd⟩⟩), ?_, ?_⟩
  · rintro x (hxAp | hxBa)
    · left
      dsimp only [OApex] at hxAp
      split_ifs at hxAp with ha
      · refine ⟨ha, ?_⟩
        cases x with
        | apex => trivial
        | base _ => exact hxAp.elim
        | petal d z =>
          have h1 : dist z.val kApex < rA / 2 := (mem_apexBall_petal (rA / 2) d z).1 hxAp
          exact (mem_apexBall_petal (d0 / 4) d z).2 (by linarith)
      · exact hxAp.elim
    · right
      obtain ⟨a, hxa⟩ := mem_iUnion.1 hxBa
      cases x with
      | apex => exact hxa.elim
      | base d => exact hW_sub a hxa
      | petal d z => exact ⟨hW_sub a hxa.1, by linarith [hxa.2, hε1 a]⟩
  · intro d
    rw [preimage_union, closure_union, disjoint_union_left]
    refine ⟨?_, ?_⟩
    · dsimp only [OApex]
      split_ifs with ha
      · have hcl : closure (petal d ⁻¹' apexBall (rA / 2)) ⊆
            { z : KInner | dist z.val kApex ≤ rA / 2 } :=
          closure_minimal (fun _ hz ↦ le_of_lt (by simpa using hz))
            (isClosed_le (continuous_subtype_val.dist continuous_const) continuous_const)
        refine (disjoint_left.2 fun z hz hzB ↦ ?_).mono_left hcl
        have hlt : dist z.val kApex < rA := lt_of_le_of_lt hz (half_lt_self hrA0)
        exact disjoint_left.1 (hrA_disj ha)
          ((mem_apexBall_petal rA d z).2 hlt) (subset_closure hzB)
      · simp
    · rw [disjoint_right]
      intro z hzB hzcl
      have hsub : petal d ⁻¹' OBase ⊆
          { w : KInner | dist w.val kBase ≤ dist z.val kBase / 2 } := by
        intro w hw
        obtain ⟨a, hwa⟩ := mem_iUnion.1 hw
        have hwa1 : d ∈ W a := hwa.1
        have hwlt : dist w.val kBase < ε a / 2 := hwa.2
        have hnotlt : ¬dist z.val kBase < ε a := fun hlt ↦
          disjoint_left.1 (hW_disj a)
            ((mem_baseNbhd_petal (W a) (ε a) d z).2 ⟨hwa1, hlt⟩) (subset_closure hzB)
        have hle : ε a ≤ dist z.val kBase := le_of_not_gt hnotlt
        change dist w.val kBase ≤ dist z.val kBase / 2
        linarith
      have hcl_sub := closure_minimal hsub
        (isClosed_le (continuous_subtype_val.dist continuous_const) continuous_const)
      have hbad : dist z.val kBase ≤ dist z.val kBase / 2 := hcl_sub hzcl
      linarith [dist_kBase_pos z]

/-- Shared separation step for both `NormalSpace` and `CompletelyNormalSpace`: given separated sets
`A` and `B` whose traces on `base` are already separated by disjoint open sets `U₀, V₀ ⊆ D`, extend
this to disjoint open neighbourhoods of `A` and `B` in `KnasterDowkerBouquet D`. -/
private theorem exists_disjoint_open_of_separated_and_base_sep
    {A B : Set (KnasterDowkerBouquet D)}
    (hAB : Disjoint (closure A) B) (hBA : Disjoint A (closure B))
    {U₀ V₀ : Set D} (hU₀ : IsOpen U₀) (hV₀ : IsOpen V₀) (hUV₀ : Disjoint U₀ V₀)
    (hAU₀ : base ⁻¹' A ⊆ U₀) (hBV₀ : base ⁻¹' B ⊆ V₀) :
    ∃ G_A G_B : Set (KnasterDowkerBouquet D), IsOpen G_A ∧ IsOpen G_B ∧
      A ⊆ G_A ∧ B ⊆ G_B ∧ Disjoint G_A G_B := by
  classical
  obtain ⟨OA, hOA_open, hOA_apex, hOA_base, hOA_sub, hcl_OA_B⟩ :=
    exists_half_collar hBA hU₀ hAU₀
  obtain ⟨OB, hOB_open, hOB_apex, hOB_base, hOB_sub, hcl_OB_A⟩ :=
    exists_half_collar hAB.symm hV₀ hBV₀
  have hO_disj : Disjoint OA OB := by
    rw [disjoint_left]
    intro x hxA hxB
    rcases hOA_sub x hxA with ⟨ha, hxApA⟩ | hxBaA
    · rcases hOB_sub x hxB with ⟨hb, _⟩ | hxBaB
      · exact disjoint_left.1 hBA ha (subset_closure hb)
      · cases x with
        | apex => exact hxBaB.elim
        | base _ => exact hxApA.elim
        | petal d z =>
          have h1 : dist z.val kApex < d0 / 4 := (mem_apexBall_petal (d0 / 4) d z).1 hxApA
          have h2 : dist z.val kBase < d0 / 4 := hxBaB.2
          have htri : d0 ≤ dist z.val kBase + dist z.val kApex := by
            simpa [d0, dist_comm] using dist_triangle kBase z.val kApex
          linarith [d0_pos]
    · rcases hOB_sub x hxB with ⟨_, hxApB⟩ | hxBaB
      · cases x with
        | apex => exact hxBaA.elim
        | base _ => exact hxApB.elim
        | petal d z =>
          have h1 : dist z.val kBase < d0 / 4 := hxBaA.2
          have h2 : dist z.val kApex < d0 / 4 := (mem_apexBall_petal (d0 / 4) d z).1 hxApB
          have htri : d0 ≤ dist z.val kBase + dist z.val kApex := by
            simpa [d0, dist_comm] using dist_triangle kBase z.val kApex
          linarith [d0_pos]
      · cases x with
        | apex => exact hxBaA.elim
        | base d => exact disjoint_left.1 hUV₀ hxBaA hxBaB
        | petal d _ => exact disjoint_left.1 hUV₀ hxBaA.1 hxBaB.1
  have hfibre_sep : ∀ d : D, ∃ P Q : Set KInner, IsOpen P ∧ IsOpen Q ∧
      petal d ⁻¹' A ⊆ P ∧ petal d ⁻¹' B ⊆ Q ∧ Disjoint P Q := fun d ↦ by
    have h1 : Disjoint (closure (petal d ⁻¹' A)) (petal d ⁻¹' B) :=
      (hAB.preimage (petal d)).mono_left ((continuous_petal d).closure_preimage_subset A)
    have h2 : Disjoint (petal d ⁻¹' A) (closure (petal d ⁻¹' B)) :=
      (hBA.preimage (petal d)).mono_right ((continuous_petal d).closure_preimage_subset B)
    exact separatedNhds_iff_disjoint.2 (completely_normal h1 h2)
  choose P₀ Q₀ hP₀ hQ₀ hAP₀ hBQ₀ hPQ₀ using hfibre_sep
  let P : D → Set KInner := fun d ↦ P₀ d \ closure (petal d ⁻¹' OB)
  let Q : D → Set KInner := fun d ↦ Q₀ d \ closure (petal d ⁻¹' OA)
  let GA : Set (KnasterDowkerBouquet D) := OA ∪ ⋃ d : D, petal d '' P d
  let GB : Set (KnasterDowkerBouquet D) := OB ∪ ⋃ d : D, petal d '' Q d
  refine ⟨GA, GB,
    hOA_open.union (isOpen_iUnion fun d ↦
      (isOpenEmbedding_petal d).isOpenMap _ ((hP₀ d).sdiff isClosed_closure)),
    hOB_open.union (isOpen_iUnion fun d ↦
      (isOpenEmbedding_petal d).isOpenMap _ ((hQ₀ d).sdiff isClosed_closure)),
    ?_, ?_, ?_⟩
  · intro x hx
    cases x with
    | apex => exact Or.inl (hOA_apex hx)
    | base d => exact Or.inl (hOA_base d hx)
    | petal d z =>
      exact Or.inr (mem_iUnion.2 ⟨d, z, ⟨hAP₀ d hx, disjoint_right.1 (hcl_OB_A d) hx⟩, rfl⟩)
  · intro x hx
    cases x with
    | apex => exact Or.inl (hOB_apex hx)
    | base d => exact Or.inl (hOB_base d hx)
    | petal d z =>
      exact Or.inr (mem_iUnion.2 ⟨d, z, ⟨hBQ₀ d hx, disjoint_right.1 (hcl_OA_B d) hx⟩, rfl⟩)
  · rw [disjoint_left]
    intro x hxA hxB
    rcases hxA with hxOA | hxPA
    · rcases hxB with hxOB | hxQB
      · exact disjoint_left.1 hO_disj hxOA hxOB
      · obtain ⟨d, z, ⟨_, hznot⟩, rfl⟩ := mem_iUnion.1 hxQB
        exact hznot (subset_closure hxOA)
    · obtain ⟨d₁, z₁, ⟨hzP, hznot⟩, rfl⟩ := mem_iUnion.1 hxPA
      rcases hxB with hxOB | hxQB
      · exact hznot (subset_closure hxOB)
      · obtain ⟨d₂, z₂, ⟨hzQ, _⟩, heq⟩ := mem_iUnion.1 hxQB
        injection heq with hdeq hzeq
        subst hdeq; subst hzeq
        exact disjoint_left.1 (hPQ₀ d₂) hzP hzQ

/-- `KnasterDowkerBouquet D` is normal whenever `D` is normal. -/
instance instNormalSpace [NormalSpace D] : NormalSpace (KnasterDowkerBouquet D) where
  normal A B hA hB hAB := by
    obtain ⟨U₀, V₀, hU₀, hV₀, hAU₀, hBV₀, hUV₀⟩ :=
      normal_separation (hA.preimage continuous_base) (hB.preimage continuous_base)
        (hAB.preimage base)
    exact exists_disjoint_open_of_separated_and_base_sep
      (by rwa [hA.closure_eq]) (by rwa [hB.closure_eq]) hU₀ hV₀ hUV₀ hAU₀ hBV₀

/-- `KnasterDowkerBouquet D` is completely normal whenever `D` is completely normal. -/
instance instCompletelyNormalSpace [CompletelyNormalSpace D] :
    CompletelyNormalSpace (KnasterDowkerBouquet D) where
  completely_normal A B hAB hBA := by
    have h1 : Disjoint (closure (base ⁻¹' A)) (base ⁻¹' B) :=
      (hAB.preimage base).mono_left (continuous_base.closure_preimage_subset A)
    have h2 : Disjoint (base ⁻¹' A) (closure (base ⁻¹' B)) :=
      (hBA.preimage base).mono_right (continuous_base.closure_preimage_subset B)
    obtain ⟨U₀, V₀, hU₀, hV₀, hAU₀, hBV₀, hUV₀⟩ :=
      separatedNhds_iff_disjoint.2 (completely_normal h1 h2)
    exact separatedNhds_iff_disjoint.1
      (exists_disjoint_open_of_separated_and_base_sep hAB hBA hU₀ hV₀ hUV₀ hAU₀ hBV₀)

/-! ### Countable metacompactness -/

/-- `KnasterDowkerBouquet D` is countably metacompact whenever `D` is countably metacompact. -/
instance instCountablyMetacompactSpace [CountablyMetacompactSpace D] :
    CountablyMetacompactSpace (KnasterDowkerBouquet D) := by
  classical
  refine ⟨fun U hUc hUo hU ↦ ?_⟩
  -- 1. Cover `apex` with a single open set from `U`.
  obtain ⟨u₀, hu₀U, hapex⟩ := mem_sUnion.1 (hU ▸ mem_univ (apex : KnasterDowkerBouquet D))
  -- 2. Refine the induced countable cover on `base D`.
  obtain ⟨W, hWo, hWcov, hWfin, hWref⟩ :=
    CountablyMetacompactSpace.pointFinite_refinement ((fun u ↦ base ⁻¹' u) '' U)
      (hUc.image _)
      (by rintro _ ⟨u, hu, rfl⟩; exact (hUo u hu).preimage continuous_base)
      (eq_univ_of_forall fun d ↦ by
        obtain ⟨u, hu, hd⟩ := mem_sUnion.1 (hU ▸ mem_univ (base d))
        exact mem_sUnion.2 ⟨base ⁻¹' u, mem_image_of_mem _ hu, hd⟩)
  have hWpick : ∀ w : W, ∃ u ∈ U, (w : Set D) ⊆ base ⁻¹' u := fun w ↦ by
    obtain ⟨_, ⟨u, hu, rfl⟩, hsub⟩ := hWref w w.property
    exact ⟨u, hu, hsub⟩
  choose uW huWU hWsub using hWpick
  let G : W → Set (KnasterDowkerBouquet D) := fun w ↦ uW w ∩ strip w.val
  have hGopen : ∀ w : W, IsOpen (G w) := fun w ↦
    (hUo (uW w) (huWU w)).inter (isOpen_strip (hWo w w.property))
  -- 3. Refine the induced cover on each metrizable petal `KInner`.
  have hPex : ∀ d : D, ∃ P : Set (Set KInner), (∀ p ∈ P, IsOpen p) ∧ ⋃₀ P = univ ∧
      (∀ z : KInner, { p : P | z ∈ (p : Set KInner) }.Finite) ∧
      ∀ p ∈ P, ∃ u ∈ U, p ⊆ petal d ⁻¹' u := fun d ↦ by
    obtain ⟨P, hPo, hPcov, hPfin, hPref⟩ :=
      CountablyMetacompactSpace.pointFinite_refinement ((fun u ↦ petal d ⁻¹' u) '' U)
        (hUc.image _)
        (by rintro _ ⟨u, hu, rfl⟩; exact (hUo u hu).preimage (continuous_petal d))
        (eq_univ_of_forall fun z ↦ by
          obtain ⟨u, hu, hz⟩ := mem_sUnion.1 (hU ▸ mem_univ (petal d z))
          exact mem_sUnion.2 ⟨petal d ⁻¹' u, mem_image_of_mem _ hu, hz⟩)
    refine ⟨P, hPo, hPcov, hPfin, fun p hp ↦ ?_⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, hsub⟩ := hPref p hp
    exact ⟨u, hu, hsub⟩
  choose P hPo hPcov hPfin hPref using hPex
  let V₁ : Set (Set (KnasterDowkerBouquet D)) := {u₀}
  let V₂ : Set (Set (KnasterDowkerBouquet D)) := range G
  let V₃ : Set (Set (KnasterDowkerBouquet D)) := ⋃ d : D, (fun p ↦ petal d '' p) '' P d
  let V : Set (Set (KnasterDowkerBouquet D)) := V₁ ∪ V₂ ∪ V₃
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · rintro v ((hv | hv) | hv)
    · rw [mem_singleton_iff.1 hv]; exact hUo u₀ hu₀U
    · obtain ⟨w, rfl⟩ := hv; exact hGopen w
    · obtain ⟨d, p, hp, rfl⟩ := mem_iUnion.1 hv
      exact (isOpenEmbedding_petal d).isOpenMap p (hPo d p hp)
  · refine eq_univ_of_forall fun x ↦ mem_sUnion.2 ?_
    cases x with
    | apex => exact ⟨u₀, Or.inl (Or.inl rfl), hapex⟩
    | base d =>
      obtain ⟨w, hwW, hdw⟩ := mem_sUnion.1 (hWcov ▸ mem_univ d)
      exact ⟨G ⟨w, hwW⟩, Or.inl (Or.inr ⟨⟨w, hwW⟩, rfl⟩), hWsub ⟨w, hwW⟩ hdw, hdw⟩
    | petal d z =>
      obtain ⟨p, hpP, hzp⟩ := mem_sUnion.1 (hPcov d ▸ mem_univ z)
      exact ⟨petal d '' p, Or.inr (mem_iUnion.2 ⟨d, p, hpP, rfl⟩), z, hzp, rfl⟩
  · intro x
    refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    have hsub_val : Subtype.val '' { v : V | x ∈ (v : Set (KnasterDowkerBouquet D)) } ⊆
        { v ∈ V₁ | x ∈ v } ∪ { v ∈ V₂ | x ∈ v } ∪ { v ∈ V₃ | x ∈ v } := by
      rintro v ⟨⟨_, (hv | hv) | hv⟩, hx, rfl⟩
      · exact Or.inl (Or.inl ⟨hv, hx⟩)
      · exact Or.inl (Or.inr ⟨hv, hx⟩)
      · exact Or.inr ⟨hv, hx⟩
    refine Set.Finite.subset ?_ hsub_val
    have hfin1 : { v ∈ V₁ | x ∈ v }.Finite :=
      (Set.finite_singleton u₀).subset fun _ hv ↦ hv.1
    refine (hfin1.union ?_).union ?_
    · cases x with
      | apex =>
        have hempty : { v ∈ V₂ | (apex : KnasterDowkerBouquet D) ∈ v } = ∅ := by
          ext v
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          rintro ⟨w, rfl⟩ hmem
          exact hmem.2
        rw [hempty]
        exact finite_empty
      | base d =>
        refine ((hWfin d).image G).subset ?_
        rintro v ⟨⟨w, rfl⟩, hmem⟩
        exact ⟨w, hmem.2, rfl⟩
      | petal d z =>
        refine ((hWfin d).image G).subset ?_
        rintro v ⟨⟨w, rfl⟩, hmem⟩
        exact ⟨w, hmem.2, rfl⟩
    · cases x with
      | apex =>
        have hempty : { v ∈ V₃ | (apex : KnasterDowkerBouquet D) ∈ v } = ∅ := by
          ext v
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          intro hv hmem
          obtain ⟨d, p, _, rfl⟩ := mem_iUnion.1 hv
          obtain ⟨_, _, heq⟩ := hmem
          cases heq
        rw [hempty]
        exact finite_empty
      | base d =>
        have hempty : { v ∈ V₃ | (base d : KnasterDowkerBouquet D) ∈ v } = ∅ := by
          ext v
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          intro hv hmem
          obtain ⟨d', p, _, rfl⟩ := mem_iUnion.1 hv
          obtain ⟨_, _, heq⟩ := hmem
          cases heq
        rw [hempty]
        exact finite_empty
      | petal d z =>
        refine ((hPfin d z).image (fun p : P d ↦ petal d '' p.val)).subset ?_
        rintro v ⟨hv, hmem⟩
        obtain ⟨d', p, hpP, rfl⟩ := mem_iUnion.1 hv
        obtain ⟨z', hz'p, heq⟩ := hmem
        injection heq with hdeq hzeq
        subst hdeq; subst hzeq
        exact ⟨⟨p, hpP⟩, hz'p, rfl⟩
  · rintro v ((hv | hv) | hv)
    · rw [mem_singleton_iff.1 hv]; exact ⟨u₀, hu₀U, subset_rfl⟩
    · obtain ⟨w, rfl⟩ := hv; exact ⟨uW w, huWU w, inter_subset_left⟩
    · obtain ⟨d, p, hp, rfl⟩ := mem_iUnion.1 hv
      obtain ⟨u, huU, hpu⟩ := hPref d p hp
      exact ⟨u, huU, image_subset_iff.2 hpu⟩

/-! ### Closed-subspace reflection of negative properties -/

/-- If `D` is not countably metacompact, neither is `KnasterDowkerBouquet D`. -/
theorem not_countablyMetacompactSpace_of_not (h : ¬CountablyMetacompactSpace D) :
    ¬CountablyMetacompactSpace (KnasterDowkerBouquet D) := fun _ ↦
  h isClosedEmbedding_base.countablyMetacompactSpace

/-- If `D` is not Urysohn (`T25Space`), neither is `KnasterDowkerBouquet D`. -/
theorem not_t25Space_of_not (h : ¬T25Space D) :
    ¬T25Space (KnasterDowkerBouquet D) := fun _ ↦
  h isClosedEmbedding_base.isEmbedding.t25Space

/-- If `D` is not functionally Hausdorff, neither is `KnasterDowkerBouquet D`. -/
theorem not_functionallyHausdorffSpace_of_not (h : ¬FunctionallyHausdorffSpace D) :
    ¬FunctionallyHausdorffSpace (KnasterDowkerBouquet D) := fun _ ↦
  h (FunctionallyHausdorffSpace.of_injective_continuous isClosedEmbedding_base.injective
    isClosedEmbedding_base.continuous)

/-- If `D` is not regular, neither is `KnasterDowkerBouquet D`. -/
theorem not_regularSpace_of_not (h : ¬RegularSpace D) :
    ¬RegularSpace (KnasterDowkerBouquet D) := fun _ ↦
  h isClosedEmbedding_base.isInducing.regularSpace

/-- If `D` is not completely regular, neither is `KnasterDowkerBouquet D`. -/
theorem not_completelyRegularSpace_of_not (h : ¬CompletelyRegularSpace D) :
    ¬CompletelyRegularSpace (KnasterDowkerBouquet D) := fun _ ↦
  h isClosedEmbedding_base.isInducing.completelyRegularSpace

/-- If `D` is not normal, neither is `KnasterDowkerBouquet D`. -/
theorem not_normalSpace_of_not (h : ¬NormalSpace D) :
    ¬NormalSpace (KnasterDowkerBouquet D) := fun _ ↦
  h isClosedEmbedding_base.normalSpace

/-- If `D` is not completely normal, neither is `KnasterDowkerBouquet D`. -/
theorem not_completelyNormalSpace_of_not (h : ¬CompletelyNormalSpace D) :
    ¬CompletelyNormalSpace (KnasterDowkerBouquet D) := fun _ ↦
  h isClosedEmbedding_base.isInducing.completelyNormalSpace

/-- If `D` is not perfectly normal, neither is `KnasterDowkerBouquet D`. -/
theorem not_perfectlyNormalSpace_of_not (h : ¬PerfectlyNormalSpace D) :
    ¬PerfectlyNormalSpace (KnasterDowkerBouquet D) := fun _ ↦
  h isClosedEmbedding_base.isInducing.perfectlyNormalSpace

end KnasterDowkerBouquet

end TopologyByExample
