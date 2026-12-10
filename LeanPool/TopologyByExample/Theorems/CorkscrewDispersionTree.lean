/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffCorkscrew
public import LeanPool.TopologyByExample.Spaces.HewittBands
public import LeanPool.TopologyByExample.Spaces.TychonoffCorkscrew
public import LeanPool.TopologyByExample.Theorems.ArcConnectedness
public import LeanPool.TopologyByExample.Theorems.BiconnectedObstructions
public import LeanPool.TopologyByExample.Theorems.ConnectednessExtremes
public import LeanPool.TopologyByExample.Theorems.CountableClosedMetacompactCover
public import LeanPool.TopologyByExample.Theorems.Disconnectedness
public import LeanPool.TopologyByExample.Theorems.DispersionCriteria
public import LeanPool.TopologyByExample.Theorems.DispersionLocallyConnectedObstructions
public import LeanPool.TopologyByExample.Theorems.SeparationVariants

/-!
# The Tychonoff corkscrew dispersion tree

Given a topological space `B`, we construct an `ω`-tree of copies of the two-ended Tychonoff
corkscrew `TopologyByExample.TychonoffCorkscrew.Space` rooted at `B` and converging at every upper
end `.pos` to a single global dispersion point `apex`.

Explicitly, the non-apex points form the inductive type `CorkscrewDispersionTree.Node B`:
* stage `0` consists of the base points `.base b` for `b : B`;
* for every already-constructed node `w : Node B`, we attach a fresh copy of the ordinary points
  `ℤ × DeletedTychonoffPlank` of the Tychonoff corkscrew, identifying its lower ideal end `.neg`
  with `w` and its upper ideal end `.pos` with the single global point `apex`.

The space `TopologyByExample.CorkscrewDispersionTree B` carries the final topology induced by the
base inclusion `base : B → CorkscrewDispersionTree B` and all corkscrew maps
`copy w : TychonoffCorkscrew.Space → CorkscrewDispersionTree B`.

## Main properties

* **Strong connectedness.** Every continuous real-valued function takes the same value on the two
  ideal ends of `TychonoffCorkscrew.Space`, hence satisfies `f (.node w) = f .apex` for every node
  `w`. Therefore `CorkscrewDispersionTree B` is unconditionally strongly connected (and connected).
* **T₁ and regularity.** If `B` is T₁ then `CorkscrewDispersionTree B` is T₁; if `B` is regular
  then `CorkscrewDispersionTree B` is regular, proved by inductive neighbourhood growth from open
  and closed seeds.
* **Dispersion point.** If `B` is T₁ and totally separated, then `{apex}ᶜ` is totally separated
  (hence totally disconnected), because clopen subsets of `B` and clopen sets in a single corkscrew
  missing both ideal ends extend to clopen descendant hulls in `{apex}ᶜ`. Thus `apex` is a
  dispersion point.
* **Countable metacompactness.** `B` embeds as a closed subspace and `CorkscrewDispersionTree B` is
  covered by `{apex}`, `range base`, and countably many closed bands each homeomorphic to a
  disjoint sum of copies of `DeletedTychonoffPlank`. Thus `CorkscrewDispersionTree B` is countably
  metacompact if and only if `B` is (when `B` is T₁).

In particular, taking `B = PUnit` and `B = RudinDowker.Space` refutes Conjecture 4 in ZFC and
realises both the countably metacompact and non-countably-metacompact regular, T₁, strongly
connected spaces with a dispersion point.

This file was written by Gemini (Google's AI model) working under the direction of David R. MacIver,
who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

namespace CorkscrewDispersionTree

open DoubleJones
open TychonoffCorkscrew (gluing)

/-- Non-apex points of the corkscrew dispersion tree over `B`: either a base point of `B` or an
ordinary point of the Tychonoff corkscrew attached at an existing node. -/
inductive Node (B : Type) : Type where
  /-- A stage-`0` base point. -/
  | base (b : B)
  /-- An ordinary point `(k, y)` of the corkscrew copy attached to `parent`. -/
  | child (parent : Node B) (k : ℤ) (y : DeletedTychonoffPlank)

/-- Tree depth of a node: `0` on `B` and `depth w + 1` on ordinary points of the copy at `w`. -/
def Node.depth {B : Type} : Node B → ℕ
  | .base _ => 0
  | .child w _ _ => w.depth + 1

/-- The stage-`0` base ancestor of a node. -/
def Node.root {B : Type} : Node B → B
  | .base b => b
  | .child w _ _ => w.root

end CorkscrewDispersionTree

/-- The Tychonoff corkscrew dispersion tree over `B`: one global dispersion apex together with all
nodes of the `ω`-tree of attached Tychonoff corkscrews. -/
inductive CorkscrewDispersionTree (B : Type) : Type where
  /-- The global dispersion point shared by the upper ends `.pos` of all corkscrews. -/
  | apex
  /-- A non-apex node in the corkscrew tree. -/
  | node (w : CorkscrewDispersionTree.Node B)

namespace CorkscrewDispersionTree

open DoubleJones
open TychonoffCorkscrew (gluing)

/-- Abbreviation for the two-ended Tychonoff corkscrew used as the bridge space. -/
abbrev Cork : Type := TychonoffCorkscrew.Space

section Basic

variable {B : Type}

/-- Inclusion of the base space `B` into `CorkscrewDispersionTree B`. -/
def base (b : B) : CorkscrewDispersionTree B := .node (.base b)

/-- The base inclusion is injective. -/
theorem base_injective : Function.Injective (base (B := B)) := by
  intro a b h
  cases h
  rfl

/-- Map from the Tychonoff corkscrew attached at `w : Node B` into `CorkscrewDispersionTree B`,
sending `.neg` to `.node w`, `.pos` to `.apex`, and `.point k y` to `.node (.child w k y)`. -/
def copy (w : Node B) : Cork → CorkscrewDispersionTree B
  | .neg => .node w
  | .pos => .apex
  | .point k y => .node (.child w k y)

instance : Nonempty (CorkscrewDispersionTree B) := ⟨.apex⟩

instance [Nonempty B] : Nontrivial (CorkscrewDispersionTree B) :=
  ⟨⟨.apex, base (Classical.arbitrary B), fun h ↦ by cases h⟩⟩

/-- `CorkscrewDispersionTree B` is not a subsingleton whenever `B` is nonempty. -/
theorem not_subsingleton [Nonempty B] : ¬Subsingleton (CorkscrewDispersionTree B) :=
  not_subsingleton_iff_nontrivial.mpr inferInstance

/-! ### Topology -/

variable [TopologicalSpace B]

/-- The final topology induced by `base` and all corkscrew attachments `copy w`. -/
instance : TopologicalSpace (CorkscrewDispersionTree B) where
  IsOpen s := IsOpen (base ⁻¹' s) ∧ ∀ w : Node B, IsOpen (copy w ⁻¹' s)
  isOpen_univ := ⟨isOpen_univ, fun _ ↦ isOpen_univ⟩
  isOpen_inter _ _ h₁ h₂ := ⟨h₁.1.inter h₂.1, fun w ↦ (h₁.2 w).inter (h₂.2 w)⟩
  isOpen_sUnion S hS := by
    refine ⟨?_, fun w ↦ ?_⟩
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun s hs ↦ (hS s hs).1
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun s hs ↦ (hS s hs).2 w

/-- Open sets are determined by their preimages in `B` and in every corkscrew copy. -/
theorem isOpen_iff {s : Set (CorkscrewDispersionTree B)} :
    IsOpen s ↔ IsOpen (base ⁻¹' s) ∧ ∀ w : Node B, IsOpen (copy w ⁻¹' s) :=
  Iff.rfl

/-- Closed sets are determined by their preimages in `B` and in every corkscrew copy. -/
theorem isClosed_iff {s : Set (CorkscrewDispersionTree B)} :
    IsClosed s ↔ IsClosed (base ⁻¹' s) ∧ ∀ w : Node B, IsClosed (copy w ⁻¹' s) := by
  simp only [← isOpen_compl_iff, isOpen_iff, preimage_compl]

/-- The base inclusion is continuous. -/
theorem continuous_base : Continuous (base (B := B)) :=
  continuous_def.mpr fun _ hs ↦ (isOpen_iff.mp hs).1

/-- Every corkscrew attachment map is continuous. -/
theorem continuous_copy (w : Node B) : Continuous (copy w) :=
  continuous_def.mpr fun _ hs ↦ (isOpen_iff.mp hs).2 w

/-- The base inclusion is a closed map. -/
theorem isClosedMap_base : IsClosedMap (base (B := B)) := by
  intro F hF
  refine isClosed_iff.mpr ⟨?_, fun w ↦ ?_⟩
  · simpa only [base_injective.preimage_image] using hF
  · apply Set.Finite.isClosed
    apply (show ({DoubleJones.Space.neg} : Set Cork).Finite by simp).subset
    rintro (_ | _ | ⟨k, y⟩) hx
    · exact mem_singleton _
    · rcases hx with ⟨b, -, hb⟩
      cases hb
    · rcases hx with ⟨b, -, hb⟩
      cases hb

/-- The base space `B` embeds as a closed subspace of `CorkscrewDispersionTree B`. -/
theorem isClosedEmbedding_base : IsClosedEmbedding (base (B := B)) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_base base_injective
    isClosedMap_base

/-! ### T₁ separation -/

/-- If `B` is T₁, then `CorkscrewDispersionTree B` is T₁. -/
instance instT1Space [T1Space B] : T1Space (CorkscrewDispersionTree B) := by
  constructor
  intro x
  refine isClosed_iff.mpr ⟨?_, fun w ↦ ?_⟩
  · cases x with
    | apex =>
      have hpre : base ⁻¹' ({.apex} : Set (CorkscrewDispersionTree B)) = ∅ := by
        ext b
        simp [base]
      rw [hpre]
      exact isClosed_empty
    | node u =>
      cases u with
      | base b₀ =>
        have hpre : base ⁻¹' ({.node (.base b₀)} : Set (CorkscrewDispersionTree B)) = {b₀} := by
          ext b
          simp [base]
        rw [hpre]
        exact isClosed_singleton
      | child p₀ k₀ y₀ =>
        have hpre : base ⁻¹' ({.node (.child p₀ k₀ y₀)} : Set (CorkscrewDispersionTree B)) = ∅ := by
          ext b
          simp [base]
        rw [hpre]
        exact isClosed_empty
  · cases x with
    | apex =>
      have hpre : copy w ⁻¹' ({.apex} : Set (CorkscrewDispersionTree B)) = {.pos} := by
        ext t
        cases t <;> simp [copy]
      rw [hpre]
      exact isClosed_singleton
    | node u =>
      cases u with
      | base b₀ =>
        apply Set.Finite.isClosed
        apply (show ({DoubleJones.Space.neg} : Set Cork).Finite by simp).subset
        rintro (_ | _ | ⟨k, y⟩) h
        · exact mem_singleton _
        · cases h
        · cases h
      | child p₀ k₀ y₀ =>
        apply Set.Finite.isClosed
        apply (show ({DoubleJones.Space.neg, DoubleJones.Space.point k₀ y₀} : Set Cork).Finite by
          simp).subset
        rintro (_ | _ | ⟨k, y⟩) h
        · exact Or.inl rfl
        · cases h
        · change CorkscrewDispersionTree.node (.child w k y) = .node (.child p₀ k₀ y₀) at h
          cases h
          exact Or.inr rfl

/-! ### Inductive neighbourhood growth and regularity -/

/-- Inductive reachability predicate used to build matched open and closed neighbourhoods in
`CorkscrewDispersionTree B`. -/
inductive Reached (a : Prop) (S₀ : Set B) (S Tneg Tpos : Node B → Set Cork) :
    CorkscrewDispersionTree B → Prop
  | apexSeed (ha : a) :
      Reached a S₀ S Tneg Tpos .apex
  | baseSeed (b : B) (hb : b ∈ S₀) :
      Reached a S₀ S Tneg Tpos (base b)
  | corkSeed (w : Node B) (k : ℤ) (y : DeletedTychonoffPlank)
      (hs : DoubleJones.Space.point k y ∈ S w) :
      Reached a S₀ S Tneg Tpos (.node (.child w k y))
  | childNeg (w : Node B) (k : ℤ) (y : DeletedTychonoffPlank)
      (hw : Reached a S₀ S Tneg Tpos (.node w))
      (ht : DoubleJones.Space.point k y ∈ Tneg w) :
      Reached a S₀ S Tneg Tpos (.node (.child w k y))
  | childPos (w : Node B) (k : ℤ) (y : DeletedTychonoffPlank)
      (ha : a)
      (ht : DoubleJones.Space.point k y ∈ Tpos w) :
      Reached a S₀ S Tneg Tpos (.node (.child w k y))

/-- The set of points reached by `Reached a S₀ S Tneg Tpos`. -/
def grow (a : Prop) (S₀ : Set B) (S Tneg Tpos : Node B → Set Cork) :
    Set (CorkscrewDispersionTree B) :=
  {x | Reached a S₀ S Tneg Tpos x}

section Grow

variable {a a' : Prop} {S₀ S₀' : Set B} {S S' Tneg Tneg' Tpos Tpos' : Node B → Set Cork}

omit [TopologicalSpace B] in
/-- Induction principle for `grow`. -/
theorem grow_subset {U : Set (CorkscrewDispersionTree B)}
    (ha : a → .apex ∈ U)
    (hb : ∀ b ∈ S₀, base b ∈ U)
    (hs : ∀ w k y, DoubleJones.Space.point k y ∈ S w →
      (CorkscrewDispersionTree.node (.child w k y)) ∈ U)
    (hneg : ∀ w k y, .node w ∈ U → DoubleJones.Space.point k y ∈ Tneg w →
      (CorkscrewDispersionTree.node (.child w k y)) ∈ U)
    (hpos : ∀ w k y, a → DoubleJones.Space.point k y ∈ Tpos w →
      (CorkscrewDispersionTree.node (.child w k y)) ∈ U) :
    grow a S₀ S Tneg Tpos ⊆ U := by
  intro x hx
  change Reached a S₀ S Tneg Tpos x at hx
  induction hx with
  | apexSeed h => exact ha h
  | baseSeed b h => exact hb b h
  | corkSeed w k y h => exact hs w k y h
  | childNeg w k y _ h ih => exact hneg w k y ih h
  | childPos w k y h ht => exact hpos w k y h ht

omit [TopologicalSpace B] in
/-- Monotonicity of `grow` in all seed and end-neighbourhood parameters. -/
theorem grow_mono (ha : a → a') (hb : S₀ ⊆ S₀') (hs : ∀ w, S w ⊆ S' w)
    (hneg : ∀ w, Tneg w ⊆ Tneg' w) (hpos : ∀ w, Tpos w ⊆ Tpos' w) :
    grow a S₀ S Tneg Tpos ⊆ grow a' S₀' S' Tneg' Tpos' :=
  grow_subset (fun h ↦ .apexSeed (ha h)) (fun b h ↦ .baseSeed b (hb h))
    (fun w k y h ↦ .corkSeed w k y (hs w h))
    (fun w k y hw ht ↦ .childNeg w k y hw (hneg w ht))
    (fun w k y h ht ↦ .childPos w k y (ha h) (hpos w ht))

omit [TopologicalSpace B] in
/-- The trace of `grow` on `B` is always the base seed `S₀`. -/
theorem preimage_base_grow : base ⁻¹' grow a S₀ S Tneg Tpos = S₀ := by
  ext b
  constructor
  · intro h
    cases (show Reached a S₀ S Tneg Tpos (base b) from h) with
    | baseSeed _ hb => exact hb
  · exact Reached.baseSeed b

omit [TopologicalSpace B] in
/-- The preimage of `grow` in each corkscrew copy `w`. -/
theorem preimage_copy_grow
    (hS : ∀ w, DoubleJones.Space.neg ∉ S w ∧ DoubleJones.Space.pos ∉ S w)
    (hneg : ∀ w, DoubleJones.Space.neg ∈ Tneg w ∧ DoubleJones.Space.pos ∉ Tneg w)
    (hpos : ∀ w, DoubleJones.Space.pos ∈ Tpos w ∧ DoubleJones.Space.neg ∉ Tpos w)
    (w : Node B) :
    copy w ⁻¹' grow a S₀ S Tneg Tpos =
      S w ∪ (⋃ (_ : .node w ∈ grow a S₀ S Tneg Tpos), Tneg w) ∪ (⋃ (_ : a), Tpos w) := by
  ext t
  cases t with
  | neg =>
    constructor
    · intro h
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨h, (hneg w).1⟩))
    · rintro ((h | h) | h)
      · exact ((hS w).1 h).elim
      · obtain ⟨hw, -⟩ := mem_iUnion.mp h
        exact hw
      · obtain ⟨-, hbad⟩ := mem_iUnion.mp h
        exact ((hpos w).2 hbad).elim
  | pos =>
    constructor
    · intro h
      cases (show Reached a S₀ S Tneg Tpos .apex from h) with
      | apexSeed ha => exact Or.inr (mem_iUnion.mpr ⟨ha, (hpos w).1⟩)
    · rintro ((h | h) | h)
      · exact ((hS w).2 h).elim
      · obtain ⟨-, hbad⟩ := mem_iUnion.mp h
        exact ((hneg w).2 hbad).elim
      · obtain ⟨ha, -⟩ := mem_iUnion.mp h
        exact Reached.apexSeed ha
  | point k y =>
    constructor
    · intro h
      cases (show Reached a S₀ S Tneg Tpos (.node (.child w k y)) from h) with
      | corkSeed _ _ _ hs => exact Or.inl (Or.inl hs)
      | childNeg _ _ _ hw ht => exact Or.inl (Or.inr (mem_iUnion.mpr ⟨hw, ht⟩))
      | childPos _ _ _ ha ht => exact Or.inr (mem_iUnion.mpr ⟨ha, ht⟩)
    · rintro ((hs | h) | h)
      · exact Reached.corkSeed w k y hs
      · obtain ⟨hw, ht⟩ := mem_iUnion.mp h
        exact Reached.childNeg w k y hw ht
      · obtain ⟨ha, ht⟩ := mem_iUnion.mp h
        exact Reached.childPos w k y ha ht

/-- Open seeds and open end neighbourhoods produce an open set via `grow`. -/
theorem isOpen_grow
    (hS : ∀ w, DoubleJones.Space.neg ∉ S w ∧ DoubleJones.Space.pos ∉ S w)
    (hneg : ∀ w, DoubleJones.Space.neg ∈ Tneg w ∧ DoubleJones.Space.pos ∉ Tneg w)
    (hpos : ∀ w, DoubleJones.Space.pos ∈ Tpos w ∧ DoubleJones.Space.neg ∉ Tpos w)
    (h₀ : IsOpen S₀) (ho : ∀ w, IsOpen (S w))
    (hnego : ∀ w, IsOpen (Tneg w)) (hposo : ∀ w, IsOpen (Tpos w)) :
    IsOpen (grow a S₀ S Tneg Tpos) := by
  refine isOpen_iff.mpr ⟨?_, fun w ↦ ?_⟩
  · rw [preimage_base_grow]
    exact h₀
  · rw [preimage_copy_grow hS hneg hpos]
    exact ((ho w).union (isOpen_iUnion fun _ ↦ hnego w)).union (isOpen_iUnion fun _ ↦ hposo w)

/-- Closed seeds and closed end neighbourhoods produce a closed set via `grow`. -/
theorem isClosed_grow
    (hS : ∀ w, DoubleJones.Space.neg ∉ S w ∧ DoubleJones.Space.pos ∉ S w)
    (hneg : ∀ w, DoubleJones.Space.neg ∈ Tneg w ∧ DoubleJones.Space.pos ∉ Tneg w)
    (hpos : ∀ w, DoubleJones.Space.pos ∈ Tpos w ∧ DoubleJones.Space.neg ∉ Tpos w)
    (h₀ : IsClosed S₀) (hc : ∀ w, IsClosed (S w))
    (hnegc : ∀ w, IsClosed (Tneg w)) (hposc : ∀ w, IsClosed (Tpos w)) :
    IsClosed (grow a S₀ S Tneg Tpos) := by
  refine isClosed_iff.mpr ⟨?_, fun w ↦ ?_⟩
  · rw [preimage_base_grow]
    exact h₀
  · rw [preimage_copy_grow hS hneg hpos]
    exact ((hc w).union (isClosed_iUnion_of_finite fun _ ↦ hnegc w)).union
      (isClosed_iUnion_of_finite fun _ ↦ hposc w)

end Grow

/-- If `B` is regular, then `CorkscrewDispersionTree B` is regular. -/
instance instRegularSpace [RegularSpace B] : RegularSpace (CorkscrewDispersionTree B) := by
  classical
  apply RegularSpace.of_exists_mem_nhds_isClosed_subset
  intro x W hW
  obtain ⟨U, hUW, hU, hxU⟩ := mem_nhds_iff.mp hW
  let boundNeg (w : Node B) : Set Cork :=
    {DoubleJones.Space.pos}ᶜ ∩ (if .node w ∈ U then copy w ⁻¹' U else univ)
  let boundPos (w : Node B) : Set Cork :=
    {DoubleJones.Space.neg}ᶜ ∩ (if .apex ∈ U then copy w ⁻¹' U else univ)
  have hboundNeg (w : Node B) : boundNeg w ∈ 𝓝 (DoubleJones.Space.neg : Cork) := by
    refine inter_mem (isOpen_compl_singleton.mem_nhds (by intro h; cases h)) ?_
    by_cases hw : .node w ∈ U
    · simpa [hw] using ((isOpen_iff.mp hU).2 w).mem_nhds hw
    · simp [hw]
  have hboundPos (w : Node B) : boundPos w ∈ 𝓝 (DoubleJones.Space.pos : Cork) := by
    refine inter_mem (isOpen_compl_singleton.mem_nhds (by intro h; cases h)) ?_
    by_cases ha : .apex ∈ U
    · simpa [ha] using ((isOpen_iff.mp hU).2 w).mem_nhds ha
    · simp [ha]
  choose Tneg hTneg hTnegSub using fun w ↦ (hasBasis_opens_closure _).mem_iff.mp (hboundNeg w)
  choose Tpos hTpos hTposSub using fun w ↦ (hasBasis_opens_closure _).mem_iff.mp (hboundPos w)
  have hnegCl (w : Node B) :
      DoubleJones.Space.neg ∈ closure (Tneg w) ∧ DoubleJones.Space.pos ∉ closure (Tneg w) :=
    ⟨subset_closure (hTneg w).1, fun h ↦ (hTnegSub w h).1 rfl⟩
  have hnegOp (w : Node B) :
      DoubleJones.Space.neg ∈ Tneg w ∧ DoubleJones.Space.pos ∉ Tneg w :=
    ⟨(hTneg w).1, fun h ↦ (hnegCl w).2 (subset_closure h)⟩
  have hposCl (w : Node B) :
      DoubleJones.Space.pos ∈ closure (Tpos w) ∧ DoubleJones.Space.neg ∉ closure (Tpos w) :=
    ⟨subset_closure (hTpos w).1, fun h ↦ (hTposSub w h).1 rfl⟩
  have hposOp (w : Node B) :
      DoubleJones.Space.pos ∈ Tpos w ∧ DoubleJones.Space.neg ∉ Tpos w :=
    ⟨(hTpos w).1, fun h ↦ (hposCl w).2 (subset_closure h)⟩
  cases x with
  | apex =>
    have hcl : IsClosed (grow True ∅ (fun _ ↦ ∅) (fun w ↦ closure (Tneg w))
        (fun w ↦ closure (Tpos w))) :=
      isClosed_grow (fun _ ↦ ⟨id, id⟩) hnegCl hposCl isClosed_empty (fun _ ↦ isClosed_empty)
        (fun _ ↦ isClosed_closure) (fun _ ↦ isClosed_closure)
    have hop : IsOpen (grow True ∅ (fun _ ↦ ∅) Tneg Tpos) :=
      isOpen_grow (fun _ ↦ ⟨id, id⟩) hnegOp hposOp isOpen_empty (fun _ ↦ isOpen_empty)
        (fun w ↦ (hTneg w).2) (fun w ↦ (hTpos w).2)
    refine ⟨_, mem_of_superset (hop.mem_nhds (Reached.apexSeed trivial))
      (grow_mono id Subset.rfl (fun _ ↦ Subset.rfl) (fun _ ↦ subset_closure)
        (fun _ ↦ subset_closure)), hcl, ?_⟩
    apply Subset.trans _ hUW
    apply grow_subset (fun _ ↦ hxU) (fun _ h ↦ False.elim h) (fun _ _ _ h ↦ False.elim h)
    · intro w k y hw hy
      simpa only [hw, ↓reduceIte, mem_preimage, copy] using (hTnegSub w hy).2
    · intro w k y _ hy
      simpa only [hxU, ↓reduceIte, mem_preimage, copy] using (hTposSub w hy).2
  | node u =>
    cases u with
    | base b₀ =>
      have hb₀ : b₀ ∈ base ⁻¹' U := hxU
      obtain ⟨V₀, ⟨hbV₀, hV₀o⟩, hV₀U⟩ :=
        (hasBasis_opens_closure b₀).mem_iff.mp (((isOpen_iff.mp hU).1).mem_nhds hb₀)
      have hcl : IsClosed (grow False (closure V₀) (fun _ ↦ ∅) (fun w ↦ closure (Tneg w))
          (fun w ↦ closure (Tpos w))) :=
        isClosed_grow (fun _ ↦ ⟨id, id⟩) hnegCl hposCl isClosed_closure (fun _ ↦ isClosed_empty)
          (fun _ ↦ isClosed_closure) (fun _ ↦ isClosed_closure)
      have hop : IsOpen (grow False V₀ (fun _ ↦ ∅) Tneg Tpos) :=
        isOpen_grow (fun _ ↦ ⟨id, id⟩) hnegOp hposOp hV₀o (fun _ ↦ isOpen_empty)
          (fun w ↦ (hTneg w).2) (fun w ↦ (hTpos w).2)
      refine ⟨_, mem_of_superset (hop.mem_nhds (Reached.baseSeed b₀ hbV₀))
        (grow_mono id subset_closure (fun _ ↦ Subset.rfl) (fun _ ↦ subset_closure)
          (fun _ ↦ subset_closure)), hcl, ?_⟩
      apply Subset.trans _ hUW
      apply grow_subset False.elim (fun b h ↦ hV₀U h) (fun _ _ _ h ↦ False.elim h)
      · intro w k y hw hy
        simpa only [hw, ↓reduceIte, mem_preimage, copy] using (hTnegSub w hy).2
      · intro _ _ _ h _
        exact h.elim
    | child w₀ k₀ y₀ =>
      let P : Set Cork := copy w₀ ⁻¹' U \ {DoubleJones.Space.neg, DoubleJones.Space.pos}
      have hP : IsOpen P := ((isOpen_iff.mp hU).2 w₀).sdiff
        (show ({DoubleJones.Space.neg, DoubleJones.Space.pos} : Set Cork).Finite by simp).isClosed
      have hxP : DoubleJones.Space.point k₀ y₀ ∈ P := ⟨hxU, by simp⟩
      obtain ⟨V, ⟨hxV, hVo⟩, hVP⟩ := (hasBasis_opens_closure _).mem_iff.mp (hP.mem_nhds hxP)
      let S (w : Node B) : Set Cork := if w = w₀ then V else ∅
      let C (w : Node B) : Set Cork := closure (S w)
      have hSo (w : Node B) : IsOpen (S w) := by dsimp [S]; split <;> simp [hVo]
      have hCsub (w : Node B) :
          C w ⊆ copy w ⁻¹' U \ {DoubleJones.Space.neg, DoubleJones.Space.pos} := by
        by_cases hw : w = w₀
        · subst hw
          simpa [C, S] using hVP
        · simp [C, S, hw]
      have hCends (w : Node B) :
          DoubleJones.Space.neg ∉ C w ∧ DoubleJones.Space.pos ∉ C w :=
        ⟨fun h ↦ (hCsub w h).2 (Or.inl rfl), fun h ↦ (hCsub w h).2 (Or.inr rfl)⟩
      have hSends (w : Node B) :
          DoubleJones.Space.neg ∉ S w ∧ DoubleJones.Space.pos ∉ S w :=
        ⟨fun h ↦ (hCends w).1 (subset_closure h), fun h ↦ (hCends w).2 (subset_closure h)⟩
      have hcl : IsClosed (grow False ∅ C (fun w ↦ closure (Tneg w)) (fun w ↦ closure (Tpos w))) :=
        isClosed_grow hCends hnegCl hposCl isClosed_empty (fun _ ↦ isClosed_closure)
          (fun _ ↦ isClosed_closure) (fun _ ↦ isClosed_closure)
      have hop : IsOpen (grow False ∅ S Tneg Tpos) :=
        isOpen_grow hSends hnegOp hposOp isOpen_empty hSo
          (fun w ↦ (hTneg w).2) (fun w ↦ (hTpos w).2)
      refine ⟨_, mem_of_superset (hop.mem_nhds (Reached.corkSeed w₀ k₀ y₀ (by simpa [S] using hxV)))
        (grow_mono id Subset.rfl (fun _ ↦ subset_closure) (fun _ ↦ subset_closure)
          (fun _ ↦ subset_closure)), hcl, ?_⟩
      apply Subset.trans _ hUW
      apply grow_subset False.elim (fun _ h ↦ False.elim h) (fun w k y h ↦ (hCsub w h).1)
      · intro w k y hw hy
        simpa only [hw, ↓reduceIte, mem_preimage, copy] using (hTnegSub w hy).2
      · intro _ _ _ h _
        exact h.elim

/-! ### Strong connectedness -/

/-- `CorkscrewDispersionTree B` is unconditionally strongly connected: every continuous real
function takes the same value at `.node w` and `.apex` via the attached Tychonoff corkscrew
`copy w`. -/
instance instStronglyConnectedSpace : StronglyConnectedSpace (CorkscrewDispersionTree B) where
  apply_eq_apply f x y := by
    have hEqApex : ∀ z : CorkscrewDispersionTree B, f z = f .apex := by
      intro z
      cases z with
      | apex => rfl
      | node w =>
        exact TychonoffCorkscrew.ideal_values_eq (f.continuous.comp (continuous_copy w))
    exact (hEqApex x).trans (hEqApex y).symm

/-- `CorkscrewDispersionTree B` is preconnected. -/
instance instPreconnectedSpace : PreconnectedSpace (CorkscrewDispersionTree B) :=
  StronglyConnectedSpace.preconnectedSpace

/-- `CorkscrewDispersionTree B` is connected. -/
instance instConnectedSpace : ConnectedSpace (CorkscrewDispersionTree B) :=
  ⟨inferInstance⟩

/-! ### Total separatedness of `{apex}ᶜ` and the dispersion point -/

/-- In the Tychonoff corkscrew, any ordinary point `.point k y` has a clopen neighbourhood avoiding
both ideal ends `.neg`, `.pos` and any specified other point `q`. -/
private theorem exists_isClopen_point_avoiding (k : ℤ) (y : DeletedTychonoffPlank)
    (q : Cork) (hne : DoubleJones.Space.point k y ≠ q) :
    ∃ W : Set Cork, IsClopen W ∧ DoubleJones.Space.point k y ∈ W ∧
      DoubleJones.Space.neg ∉ W ∧ DoubleJones.Space.pos ∉ W ∧ q ∉ W := by
  obtain ⟨r, hr⟩ := gluing.surjective_quotient (.point k y)
  cases r with
  | neg => contradiction
  | pos => contradiction
  | layer n z =>
    have hpt : gluing.chart n z = DoubleJones.Space.point k y := hr
    obtain ⟨K, hK, hxK⟩ := DeletedTychonoffCorkscrew.exists_compact_mem_nhds_chart n z
    let _ : ScatteredSpace Cork := TychonoffCorkscrew.scatteredSpace
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let F : Set Cork := {DoubleJones.Space.neg, DoubleJones.Space.pos, q}
    have hFcl : IsClosed F :=
      (show F.Finite by simp [F]).isClosed
    let O : Set Cork := interior K \ F
    have hO : IsOpen O := isOpen_interior.sdiff hFcl
    have hxO : DoubleJones.Space.point k y ∈ O := by
      refine ⟨mem_interior_iff_mem_nhds.mpr (hpt ▸ hxK), ?_⟩
      simp only [F, mem_insert_iff, mem_singleton_iff, not_or]
      refine ⟨?_, ?_, hne⟩ <;> intro h <;> cases h
    let xK : K := ⟨DoubleJones.Space.point k y, interior_subset hxO.1⟩
    obtain ⟨V, hV, hxV, hVO⟩ := exists_isClopen_mem_of_isOpen
      (hO.preimage (continuous_subtype_val (p := (· ∈ K)))) (show xK ∈ _ from hxO)
    let A : Set Cork := ((↑) : K → Cork) '' V
    have hAc : IsClosed A := hK.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ hV.1
    obtain ⟨U, hU, heU⟩ := isOpen_induced_iff.mp hV.2
    have heA : A = U ∩ O := by
      ext p
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨show u ∈ Subtype.val ⁻¹' U from heU.symm ▸ hu, hVO hu⟩
      · rintro ⟨hpU, hpO⟩
        exact ⟨⟨p, interior_subset hpO.1⟩,
          heU ▸ (show (⟨p, interior_subset hpO.1⟩ : K) ∈ Subtype.val ⁻¹' U from hpU), rfl⟩
    refine ⟨A, ⟨hAc, heA ▸ hU.inter hO⟩, ⟨xK, hxV, rfl⟩, ?_, ?_, ?_⟩
    · rw [heA]
      exact fun h ↦ h.2.2 (Or.inl rfl)
    · rw [heA]
      exact fun h ↦ h.2.2 (Or.inr (Or.inl rfl))
    · rw [heA]
      exact fun h ↦ h.2.2 (Or.inr (Or.inr rfl))

/-- For a node `w₀`, the first step taken out of `w₀` along the tree path from the base to `u`, or
`none` if `u` is not a strict descendant of `w₀`. -/
def childStep (w₀ : Node B) : Node B → Option (ℤ × DeletedTychonoffPlank)
  | .base _ => none
  | .child w k y => by
    classical
    exact if w = w₀ then some (k, y) else childStep w₀ w

omit [TopologicalSpace B] in
/-- If `childStep w₀ u = some (k, y)`, then `w₀` has strictly smaller depth than `u`. -/
theorem depth_lt_of_childStep_eq_some {w₀ u : Node B} {k : ℤ} {y : DeletedTychonoffPlank}
    (h : childStep w₀ u = some (k, y)) : w₀.depth < u.depth := by
  induction u with
  | base b => cases h
  | child w k' y' ih =>
    classical
    unfold childStep at h
    split_ifs at h with hw
    · subst hw
      simp [Node.depth]
    · exact Nat.lt_succ_of_lt (ih h)

omit [TopologicalSpace B] in
/-- A node `w₀` is not a strict descendant of itself. -/
theorem childStep_self (w₀ : Node B) : childStep w₀ w₀ = none := by
  cases h : childStep w₀ w₀ with
  | none => rfl
  | some p => exact (lt_irrefl _ (depth_lt_of_childStep_eq_some h)).elim

omit [TopologicalSpace B] in
/-- If `childStep w₀ v = some (k₀, y₀)` and `v.depth ≤ (Node.child w₀ k₀ y₀).depth`, then
`v = Node.child w₀ k₀ y₀`. -/
theorem eq_child_of_childStep_eq_some_of_depth_le {w₀ v : Node B} {k₀ : ℤ}
    {y₀ : DeletedTychonoffPlank}
    (hstep : childStep w₀ v = some (k₀, y₀))
    (hdep : v.depth ≤ (Node.child w₀ k₀ y₀).depth) :
    v = .child w₀ k₀ y₀ := by
  cases v with
  | base b => cases hstep
  | child w k y =>
    classical
    unfold childStep at hstep
    split_ifs at hstep with hw
    · subst hw
      cases hstep
      rfl
    · have hlt : w₀.depth < w.depth := depth_lt_of_childStep_eq_some hstep
      simp only [Node.depth] at hdep
      omega

/-- The descendant hull in `{apex}ᶜ` of a base subset `W ⊆ B`. -/
def baseHull (W : Set B) : Set (CorkscrewDispersionTree B) :=
  {x | match x with
    | .apex => False
    | .node w => w.root ∈ W}

/-- The descendant hull in `{apex}ᶜ` of a corkscrew subset `W ⊆ Cork` at node `w₀`. -/
def nodeHull (w₀ : Node B) (W : Set Cork) : Set (CorkscrewDispersionTree B) :=
  {x | match x with
    | .apex => False
    | .node u => ∃ k y, childStep w₀ u = some (k, y) ∧ DoubleJones.Space.point k y ∈ W}

/-- A set `U ⊆ {apex}ᶜ` is clopen in `{apex}ᶜ` whenever both `U` and `{apex}ᶜ \ U` are open in
`CorkscrewDispersionTree B`. -/
private theorem isClopen_subtype_of_isOpen_sdiff
    {U : Set (CorkscrewDispersionTree B)}
    (hU : IsOpen U) (hUc : IsOpen (({.apex}ᶜ : Set _) \ U)) :
    IsClopen (((↑) : ({.apex}ᶜ : Set (CorkscrewDispersionTree B)) →
      CorkscrewDispersionTree B) ⁻¹' U) := by
  refine ⟨?_, hU.preimage continuous_subtype_val⟩
  rw [← isOpen_compl_iff]
  have heq : (Subtype.val ⁻¹' U)ᶜ =
      ((↑) : ({.apex}ᶜ : Set (CorkscrewDispersionTree B)) →
        CorkscrewDispersionTree B) ⁻¹' (({.apex}ᶜ : Set _) \ U) := by
    ext ⟨x, hx⟩
    simp
  rw [heq]
  exact hUc.preimage continuous_subtype_val

/-- If `W ⊆ B` is clopen in `B`, then `baseHull W` is clopen in `{apex}ᶜ`. -/
theorem isClopen_baseHull {W : Set B} (hW : IsClopen W) :
    IsClopen (((↑) : ({.apex}ᶜ : Set (CorkscrewDispersionTree B)) →
      CorkscrewDispersionTree B) ⁻¹' baseHull W) := by
  have hopen_of : ∀ {A : Set B}, IsOpen A → IsOpen (baseHull A) := by
    intro A hA
    refine isOpen_iff.mpr ⟨by simpa [base, baseHull, Node.root] using hA, fun w ↦ ?_⟩
    by_cases hw : w.root ∈ A
    · have hpre : copy w ⁻¹' baseHull A = {DoubleJones.Space.pos}ᶜ := by
        ext t
        cases t <;> simp [copy, baseHull, Node.root, hw]
      rw [hpre]
      exact isOpen_compl_singleton
    · have hpre : copy w ⁻¹' baseHull A = ∅ := by
        ext t
        cases t <;> simp [copy, baseHull, Node.root, hw]
      rw [hpre]
      exact isOpen_empty
  have hdiff : (({.apex}ᶜ : Set (CorkscrewDispersionTree B)) \ baseHull W) = baseHull Wᶜ := by
    ext x
    cases x <;> simp [baseHull]
  exact isClopen_subtype_of_isOpen_sdiff (hopen_of hW.2) (hdiff ▸ hopen_of hW.1.isOpen_compl)

/-- If `W ⊆ Cork` is clopen and avoids `.neg` and `.pos`, then `nodeHull w₀ W` is clopen in
`{apex}ᶜ`. -/
theorem isClopen_nodeHull (w₀ : Node B) {W : Set Cork} (hW : IsClopen W)
    (hneg : DoubleJones.Space.neg ∉ W) (hpos : DoubleJones.Space.pos ∉ W) :
    IsClopen (((↑) : ({.apex}ᶜ : Set (CorkscrewDispersionTree B)) →
      CorkscrewDispersionTree B) ⁻¹' nodeHull w₀ W) := by
  classical
  have hbase_pre : base ⁻¹' nodeHull w₀ W = ∅ := by
    ext b
    simp [base, nodeHull, childStep]
  have hcopy_pre (w : Node B) :
      copy w ⁻¹' nodeHull w₀ W =
        if w = w₀ then W
        else if .node w ∈ nodeHull w₀ W then {DoubleJones.Space.pos}ᶜ
        else ∅ := by
    by_cases hw : w = w₀
    · subst hw
      simp only [↓reduceIte]
      ext t
      cases t with
      | neg =>
        simp [copy, nodeHull, childStep_self, hneg]
      | pos =>
        simp [copy, nodeHull, hpos]
      | point k y =>
        simp only [mem_preimage, copy, nodeHull, mem_ofPred_eq, childStep, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq]
        exact ⟨fun ⟨_, _, ⟨rfl, rfl⟩, h⟩ ↦ h, fun h ↦ ⟨k, y, ⟨rfl, rfl⟩, h⟩⟩
    · simp only [hw, ↓reduceIte]
      by_cases hmem : .node w ∈ nodeHull w₀ W
      · simp only [hmem, ↓reduceIte]
        ext t
        cases t with
        | neg => simpa [copy] using hmem
        | pos => simp [copy, nodeHull]
        | point k y =>
          simpa [copy, nodeHull, childStep, hw] using hmem
      · simp only [hmem, ↓reduceIte]
        ext t
        cases t with
        | neg => simpa [copy] using hmem
        | pos => simp [copy, nodeHull]
        | point k y =>
          simpa [copy, nodeHull, childStep, hw] using hmem
  have hU : IsOpen (nodeHull w₀ W) := by
    refine isOpen_iff.mpr ⟨hbase_pre ▸ isOpen_empty, fun w ↦ ?_⟩
    rw [hcopy_pre w]
    split_ifs
    · exact hW.2
    · exact isOpen_compl_singleton
    · exact isOpen_empty
  have hUc : IsOpen (({.apex}ᶜ : Set (CorkscrewDispersionTree B)) \ nodeHull w₀ W) := by
    refine isOpen_iff.mpr ⟨?_, fun w ↦ ?_⟩
    · have hb : base ⁻¹' (({.apex}ᶜ : Set (CorkscrewDispersionTree B)) \ nodeHull w₀ W) = univ := by
        ext b
        simp [base, nodeHull, childStep]
      rw [hb]
      exact isOpen_univ
    · have hcp : copy w ⁻¹' (({.apex}ᶜ : Set (CorkscrewDispersionTree B)) \ nodeHull w₀ W) =
          {DoubleJones.Space.pos}ᶜ \ (copy w ⁻¹' nodeHull w₀ W) := by
        ext t
        cases t <;> simp [copy]
      rw [hcp, hcopy_pre w]
      split_ifs
      · exact isOpen_compl_singleton.sdiff hW.1
      · simp
      · simp
  exact isClopen_subtype_of_isOpen_sdiff hU hUc

/-- When `B` is totally separated, `{apex}ᶜ` is totally separated. -/
theorem totallySeparatedSpace_compl_apex [TotallySeparatedSpace B] :
    TotallySeparatedSpace ({.apex}ᶜ : Set (CorkscrewDispersionTree B)) := by
  rw [totallySeparatedSpace_iff_exists_isClopen]
  have hge : ∀ u v : Node B, v.depth ≤ u.depth → u ≠ v →
      ∃ V : Set ({.apex}ᶜ : Set (CorkscrewDispersionTree B)),
        IsClopen V ∧
        (⟨.node u, by simp⟩ : ({.apex}ᶜ : Set _)) ∈ V ∧
        (⟨.node v, by simp⟩ : ({.apex}ᶜ : Set _)) ∉ V := by
    intro u v hdep huv
    cases u with
    | base b₁ =>
      cases v with
      | base b₂ =>
        have hb : b₁ ≠ b₂ := fun h ↦ huv (congrArg Node.base h)
        obtain ⟨W, hW, hb₁, hb₂⟩ := totallySeparatedSpace_iff_exists_isClopen.mp
          ‹TotallySeparatedSpace B› hb
        exact ⟨Subtype.val ⁻¹' baseHull W, isClopen_baseHull hW, hb₁, hb₂⟩
      | child w k y =>
        simp [Node.depth] at hdep
    | child w₀ k₀ y₀ =>
      cases hst : childStep w₀ v with
      | none =>
        obtain ⟨W, hW, hpt, hneg, hpos, _⟩ :=
          exists_isClopen_point_avoiding k₀ y₀ DoubleJones.Space.neg (by intro h; cases h)
        refine ⟨Subtype.val ⁻¹' nodeHull w₀ W, isClopen_nodeHull w₀ hW hneg hpos, ?_, ?_⟩
        · classical
          exact ⟨k₀, y₀, by simp [childStep], hpt⟩
        · rintro ⟨k, y, h, -⟩
          rw [hst] at h
          cases h
      | some p =>
        rcases p with ⟨k₁, y₁⟩
        have hne_pt : (DoubleJones.Space.point k₀ y₀ : Cork) ≠ .point k₁ y₁ := by
          intro heq
          cases heq
          exact huv (eq_child_of_childStep_eq_some_of_depth_le hst hdep).symm
        obtain ⟨W, hW, hpt, hneg, hpos, hnot⟩ :=
          exists_isClopen_point_avoiding k₀ y₀ (.point k₁ y₁) hne_pt
        refine ⟨Subtype.val ⁻¹' nodeHull w₀ W, isClopen_nodeHull w₀ hW hneg hpos, ?_, ?_⟩
        · classical
          exact ⟨k₀, y₀, by simp [childStep], hpt⟩
        · rintro ⟨k, y, h, hmem⟩
          rw [hst] at h
          cases h
          exact hnot hmem
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  cases x with
  | apex => exact (hx rfl).elim
  | node u =>
    cases y with
    | apex => exact (hy rfl).elim
    | node v =>
      have huv : u ≠ v := fun h ↦ hxy (Subtype.ext (congrArg CorkscrewDispersionTree.node h))
      rcases le_total v.depth u.depth with hle | hle
      · exact hge u v hle huv
      · obtain ⟨V, hV, hv, hu⟩ := hge v u hle huv.symm
        exact ⟨Vᶜ, hV.compl, hu, not_not.mpr hv⟩

/-- Removing `.apex` leaves a totally disconnected subspace whenever `B` is totally separated. -/
theorem isTotallyDisconnected_compl_apex [TotallySeparatedSpace B] :
    IsTotallyDisconnected ({.apex}ᶜ : Set (CorkscrewDispersionTree B)) := by
  rw [← totallyDisconnectedSpace_subtype_iff]
  let _ := totallySeparatedSpace_compl_apex (B := B)
  infer_instance

/-- When `B` is totally separated, `CorkscrewDispersionTree B` has `.apex` as a dispersion
point. -/
instance instHasDispersionPoint [TotallySeparatedSpace B] :
    HasDispersionPoint (CorkscrewDispersionTree B) where
  isPreconnected_univ := isPreconnected_univ
  exists_point := ⟨.apex, isTotallyDisconnected_compl_apex⟩

/-! ### Closed bands and countable metacompactness -/

/-- The `n`-th band across all corkscrew copies: a disjoint sum of copies of
`DeletedTychonoffPlank` indexed by `Node B`. -/
def bandMap (n : ℤ) (x : Σ _ : Node B, DeletedTychonoffPlank) : CorkscrewDispersionTree B :=
  copy x.1 (gluing.chart n x.2)

/-- Each band embeds as a closed subspace of `CorkscrewDispersionTree B`. -/
theorem closedEmbedding_bandMap (n : ℤ) : IsClosedEmbedding (bandMap (B := B) n) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_sigma fun w ↦ (continuous_copy w).comp (gluing.continuous_chart n))
  · rintro ⟨w₁, y₁⟩ ⟨w₂, y₂⟩ h
    change CorkscrewDispersionTree.node (.child w₁ (gluing.slot n y₁) y₁) =
      .node (.child w₂ (gluing.slot n y₂) y₂) at h
    obtain ⟨hw, -, hy⟩ := Node.child.inj (CorkscrewDispersionTree.node.inj h)
    exact Sigma.ext hw (heq_of_eq hy)
  · intro F hF
    refine isClosed_iff.mpr ⟨?_, fun w ↦ ?_⟩
    · have hpre : base ⁻¹' (bandMap n '' F) = ∅ := by
        ext b
        simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
        rintro ⟨w, y⟩ - h
        change CorkscrewDispersionTree.node (.child w (gluing.slot n y) y) = .node (.base b) at h
        cases h
      rw [hpre]
      exact isClosed_empty
    · let K : Set Cork :=
        gluing.chart n '' ((@Sigma.mk (Node B) (fun _ ↦ DeletedTychonoffPlank) w) ⁻¹' F)
      let G : Set Cork := copy w ⁻¹' (bandMap n '' F)
      have hKcl : IsClosed K := (gluing.closedEmbedding_chart n).isClosedMap _
        (hF.preimage continuous_sigmaMk)
      have hKG : K ⊆ G := by
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨⟨w, y⟩, hy, rfl⟩
      have hdiff : (G \ K).Finite := by
        apply (show ({DoubleJones.Space.neg} : Set Cork).Finite by simp).subset
        rintro (_ | _ | ⟨k, y⟩) hx
        · exact mem_singleton _
        · obtain ⟨⟨w', z⟩, -, he⟩ := hx.1
          change CorkscrewDispersionTree.node (.child w' (gluing.slot n z) z) = .apex at he
          cases he
        · obtain ⟨⟨w', z⟩, hz, he⟩ := hx.1
          change CorkscrewDispersionTree.node (.child w' (gluing.slot n z) z) =
            .node (.child w k y) at he
          obtain ⟨hw', hk', hz'⟩ := Node.child.inj (CorkscrewDispersionTree.node.inj he)
          subst hw'
          subst hz'
          exact (hx.2 ⟨z, hz, by simp [DoubleJones.Data.chart, hk']⟩).elim
      change IsClosed G
      simpa only [union_sdiff_cancel hKG] using hKcl.union hdiff.isClosed

/-- If `B` is T₁ and countably metacompact, then `CorkscrewDispersionTree B` is countably
metacompact. -/
theorem countablyMetacompactSpace [T1Space B] [CountablyMetacompactSpace B] :
    CountablyMetacompactSpace (CorkscrewDispersionTree B) := by
  let e := Equiv.intEquivNat.symm
  let C : ℕ → Set (CorkscrewDispersionTree B)
    | 0 => {.apex}
    | 1 => range (base (B := B))
    | k + 2 => range (bandMap (B := B) (e k))
  refine countablyMetacompactSpace_of_countable_closed_cover C ?_ ?_ ?_
  · intro k
    match k with
    | 0 => exact isClosed_singleton
    | 1 => exact isClosedEmbedding_base.isClosed_range
    | k + 2 => exact (closedEmbedding_bandMap (e k)).isClosed_range
  · apply eq_univ_of_forall
    intro x
    cases x with
    | apex => exact mem_iUnion.mpr ⟨0, rfl⟩
    | node w =>
      cases w with
      | base b => exact mem_iUnion.mpr ⟨1, ⟨b, rfl⟩⟩
      | child p k y =>
        obtain ⟨r, hr⟩ := gluing.surjective_quotient (.point k y)
        cases r with
        | neg => contradiction
        | pos => contradiction
        | layer n z =>
          obtain ⟨m, rfl⟩ := e.surjective n
          exact mem_iUnion.mpr ⟨m + 2, ⟨p, z⟩, congrArg (copy p) hr⟩
  · intro k
    match k with
    | 0 =>
      have : CompactSpace ({.apex} : Set (CorkscrewDispersionTree B)) :=
        isCompact_iff_compactSpace.mp isCompact_singleton
      infer_instance
    | 1 =>
      exact (Homeomorph.countablyMetacompactSpace_iff
        isClosedEmbedding_base.isEmbedding.toHomeomorph).mp inferInstance
    | k + 2 =>
      let _ : CountablyMetacompactSpace DeletedTychonoffPlank :=
        DeletedTychonoffPlank.countablyMetacompactSpace
      exact (Homeomorph.countablyMetacompactSpace_iff
        (closedEmbedding_bandMap (e k)).isEmbedding.toHomeomorph).mp
          (countablyMetacompactSpace_sigma fun _ ↦ inferInstance)

/-- Failure of countable metacompactness passes from `B` to `CorkscrewDispersionTree B` via the
closed embedding `base`. -/
theorem not_countablyMetacompactSpace_of_not (hB : ¬CountablyMetacompactSpace B) :
    ¬CountablyMetacompactSpace (CorkscrewDispersionTree B) := fun _ ↦
  hB isClosedEmbedding_base.countablyMetacompactSpace

/-! ### Complete 28-property profile when `B` is nonempty, T₁, regular, and totally separated -/

section StudyProfile

/-- `CorkscrewDispersionTree B` is T₀. -/
theorem t0Space [T1Space B] : T0Space (CorkscrewDispersionTree B) := inferInstance

/-- `CorkscrewDispersionTree B` is T₁. -/
theorem t1Space [T1Space B] : T1Space (CorkscrewDispersionTree B) := inferInstance

/-- `CorkscrewDispersionTree B` is Hausdorff. -/
theorem t2Space [T1Space B] [RegularSpace B] : T2Space (CorkscrewDispersionTree B) := inferInstance

/-- `CorkscrewDispersionTree B` is Urysohn. -/
theorem t25Space [T1Space B] [RegularSpace B] : T25Space (CorkscrewDispersionTree B) :=
  inferInstance

/-- `CorkscrewDispersionTree B` is regular. -/
theorem regularSpace [RegularSpace B] : RegularSpace (CorkscrewDispersionTree B) := inferInstance

/-- `CorkscrewDispersionTree B` is not functionally Hausdorff, being nontrivial and strongly
connected. -/
theorem not_functionallyHausdorffSpace [Nonempty B] :
    ¬FunctionallyHausdorffSpace (CorkscrewDispersionTree B) := fun _ ↦
  not_subsingleton (B := B) subsingleton_of_stronglyConnectedSpace_of_functionallyHausdorffSpace

/-- `CorkscrewDispersionTree B` is not completely regular. -/
theorem not_completelyRegularSpace [Nonempty B] [T1Space B] :
    ¬CompletelyRegularSpace (CorkscrewDispersionTree B) := fun _ ↦
  not_functionallyHausdorffSpace (B := B) inferInstance

/-- `CorkscrewDispersionTree B` is not normal. -/
theorem not_normalSpace [Nonempty B] [T1Space B] : ¬NormalSpace (CorkscrewDispersionTree B) :=
  fun _ ↦ not_completelyRegularSpace (B := B) inferInstance

/-- `CorkscrewDispersionTree B` is not completely normal. -/
theorem not_completelyNormalSpace [Nonempty B] [T1Space B] :
    ¬CompletelyNormalSpace (CorkscrewDispersionTree B) := fun _ ↦
  not_normalSpace (B := B) inferInstance

/-- `CorkscrewDispersionTree B` is not perfectly normal. -/
theorem not_perfectlyNormalSpace [Nonempty B] [T1Space B] :
    ¬PerfectlyNormalSpace (CorkscrewDispersionTree B) := fun _ ↦
  not_normalSpace (B := B) inferInstance

/-- `CorkscrewDispersionTree B` is connected. -/
theorem preconnectedSpace : PreconnectedSpace (CorkscrewDispersionTree B) := inferInstance

/-- `CorkscrewDispersionTree B` is biconnected. -/
theorem biconnectedSpace [TotallySeparatedSpace B] :
    BiconnectedSpace (CorkscrewDispersionTree B) := inferInstance

/-- `CorkscrewDispersionTree B` has a dispersion point. -/
theorem hasDispersionPoint [TotallySeparatedSpace B] :
    HasDispersionPoint (CorkscrewDispersionTree B) := inferInstance

/-- `CorkscrewDispersionTree B` is strongly connected. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace (CorkscrewDispersionTree B) := inferInstance

/-- `CorkscrewDispersionTree B` is totally path disconnected. -/
theorem totallyPathDisconnectedSpace [T1Space B] [TotallySeparatedSpace B] :
    TotallyPathDisconnectedSpace (CorkscrewDispersionTree B) :=
  totallyPathDisconnectedSpace_of_t1Space_of_hasDispersionPoint

/-- `CorkscrewDispersionTree B` is not path connected. -/
theorem not_pathPreconnectedSpace [Nonempty B] [T1Space B] [TotallySeparatedSpace B] :
    ¬PathPreconnectedSpace (CorkscrewDispersionTree B) := by
  intro hpc
  have : TotallyPathDisconnectedSpace (CorkscrewDispersionTree B) :=
    totallyPathDisconnectedSpace
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (CorkscrewDispersionTree B)
  exact hxy (TotallyPathDisconnectedSpace.eq_of_joined x y (hpc.joined x y))

/-- `CorkscrewDispersionTree B` is not arc connected. -/
theorem not_arcConnectedSpace [Nonempty B] [T1Space B] [TotallySeparatedSpace B] :
    ¬ArcConnectedSpace (CorkscrewDispersionTree B) := fun _ ↦
  not_pathPreconnectedSpace (B := B) inferInstance

/-- `CorkscrewDispersionTree B` is not locally connected. -/
theorem not_locallyConnectedSpace [Nonempty B] [T1Space B] [TotallySeparatedSpace B] :
    ¬LocallyConnectedSpace (CorkscrewDispersionTree B) := by
  intro _
  have : PathPreconnectedSpace (CorkscrewDispersionTree B) :=
    pathConnectedSpace_of_hasDispersionPoint_locallyConnected
  exact not_pathPreconnectedSpace (B := B) this

/-- `CorkscrewDispersionTree B` is not locally path connected. -/
theorem not_locallyPathConnectedSpace [Nonempty B] [T1Space B] [TotallySeparatedSpace B] :
    ¬LocallyPathConnectedSpace (CorkscrewDispersionTree B) := fun _ ↦
  not_locallyConnectedSpace (B := B) inferInstance

/-- `CorkscrewDispersionTree B` is not locally arc connected. -/
theorem not_locallyArcConnectedSpace [Nonempty B] [T1Space B] [TotallySeparatedSpace B] :
    ¬LocallyArcConnectedSpace (CorkscrewDispersionTree B) := fun _ ↦
  not_locallyPathConnectedSpace (B := B) inferInstance

/-- `CorkscrewDispersionTree B` is not totally disconnected. -/
theorem not_totallyDisconnectedSpace [Nonempty B] :
    ¬TotallyDisconnectedSpace (CorkscrewDispersionTree B) := by
  intro htd
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (CorkscrewDispersionTree B)
  exact hxy (htd.isTotallyDisconnected_univ univ (Subset.rfl) isPreconnected_univ
    (mem_univ x) (mem_univ y))

/-- `CorkscrewDispersionTree B` is not totally separated. -/
theorem not_totallySeparatedSpace [Nonempty B] :
    ¬TotallySeparatedSpace (CorkscrewDispersionTree B) := fun _ ↦
  not_totallyDisconnectedSpace (B := B) inferInstance

/-- `CorkscrewDispersionTree B` is not zero-dimensional. -/
theorem not_zeroDimensionalSpace [Nonempty B] [T1Space B] :
    ¬ZeroDimensionalSpace (CorkscrewDispersionTree B) := fun _ ↦
  not_completelyRegularSpace (B := B) inferInstance

/-- `CorkscrewDispersionTree B` is not scattered. -/
theorem not_scatteredSpace [Nonempty B] [T1Space B] :
    ¬ScatteredSpace (CorkscrewDispersionTree B) := fun _ ↦
  not_totallyDisconnectedSpace (B := B) inferInstance

/-- `CorkscrewDispersionTree B` is not discrete. -/
theorem not_discreteTopology [Nonempty B] :
    ¬DiscreteTopology (CorkscrewDispersionTree B) := fun _ ↦
  not_totallyDisconnectedSpace (B := B) inferInstance

/-- `CorkscrewDispersionTree B` is not metrizable. -/
theorem not_metrizableSpace [Nonempty B] [T1Space B] :
    ¬MetrizableSpace (CorkscrewDispersionTree B) := fun _ ↦
  let _ := metrizableSpaceMetric (CorkscrewDispersionTree B)
  not_normalSpace (B := B) inferInstance

/-- `CorkscrewDispersionTree B` is not completely metrizable. -/
theorem not_isCompletelyMetrizableSpace [Nonempty B] [T1Space B] :
    ¬IsCompletelyMetrizableSpace (CorkscrewDispersionTree B) := fun _ ↦
  not_metrizableSpace (B := B) inferInstance

end StudyProfile

end Basic

end CorkscrewDispersionTree

end TopologyByExample
