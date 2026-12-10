/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Connected.LocallyConnected
public import LeanPool.TopologyByExample.Spaces.MisraPart02
public import LeanPool.TopologyByExample.Theorems.DispersionPoint
public import LeanPool.TopologyByExample.Theorems.Metacompactness
import LeanPool.TopologyByExample.Theorems.CompactnessVariants

/-!
# Misra's spaces and related constructions (part 3)

Consolidated module combining the following components:
- `MisraLimitColour`: Compatible colourings of the all-pairs limit
- `MisraLimitRegularOpen`: Regular open extensions in the all-pairs limit
- `MisraLimitLocalConnectedness`: Failure of local connectedness in the all-pairs limit
- `MisraProperties`: Further properties of Misra's spaces
- `MisraPointFinite`: Point-finite families in Misra attachments
- `MisraLimitMetacompactness`: Metacompactness of the all-pairs limit

This file was written by Codex (OpenAI's AI model) and Gemini (Google's AI model) working under
the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

/-! ## Compatible colourings of the all-pairs limit -/

section
namespace TopologyByExample.MisraAllPairs
open MisraAttachment

/-- Colour a new copy by its first endpoint, except at the prescribed apices. -/
def copyColour {X : Type*} (c : X → Bool) (p : X × X) : MisraE0 → Bool
  | .apex s => c (allPairs p s)
  | .row _ => c p.1
  | .cell _ _ _ => c p.1

/-- Extend an arbitrary colouring across an all-pairs attachment. -/
def attachColour {X : Type*} (c : X → Bool) : Space (allPairs (X := X)) → Bool :=
  Quot.lift (Sum.elim c (fun p ↦ copyColour c p.1 p.2)) (by
    intro a b h
    cases h
    rfl)

/-- Old points retain their colours. -/
@[simp] theorem attachColour_base {X : Type*} (c : X → Bool) (x : X) :
    attachColour c (base allPairs x) = c x := rfl

/-- A copy whose endpoints have the same colour is monochromatic. -/
theorem attachColour_copy {X : Type*} (c : X → Bool) (x y : X) (h : c x = c y)
    (z : MisraE0) : attachColour c (copy allPairs (x, y) z) = c x := by
  cases z with
  | apex s => cases s <;> simp [attachColour, copy, copyColour, allPairs, h]
  | row _ => rfl
  | cell _ _ _ => rfl

/-- A compatible colouring of the finite stages, starting with the two sheets. -/
def stageColour : (n : ℕ) → Stage n → Bool
  | 0 => fun x ↦ match x with
    | .apex s => s
    | .row _ => false
    | .cell s _ _ => s
  | n + 1 => attachColour (stageColour n)

/-- Colours are preserved by each bonding map. -/
@[simp] theorem stageColour_step (n : ℕ) (x : Stage n) :
    stageColour (n + 1) (step n x) = stageColour n x := rfl

/-- The compatible colouring descends to the limit as a function of sets. -/
def colour : Limit → Bool :=
  Quot.lift (fun p : Σ n, Stage n ↦ stageColour p.1 p.2) (by
    intro a b h
    cases h
    rfl)

/-- The limit colouring has the prescribed trace on every stage. -/
@[simp] theorem colour_toLimit (n : ℕ) (x : Stage n) :
    colour (toLimit n x) = stageColour n x := rfl

/-- Advancing to a later stage preserves colours. -/
theorem stageColour_advance {n m : ℕ} (h : n ≤ m) (x : Stage n) :
    stageColour m (advance h x) = stageColour n x := by
  simpa only [colour_toLimit] using congrArg colour (toLimit_advance h x)

/-- Each colour class contains two distinct points already in the initial stage. -/
theorem colour_fibre_nontrivial (s : Bool) : Nontrivial {x : Limit // colour x = s} := by
  let a : {x : Limit // colour x = s} := ⟨toLimit 0 (MisraE0.apex s), rfl⟩
  let b : {x : Limit // colour x = s} := ⟨toLimit 0 (MisraE0.cell s ⊥ ⊥), rfl⟩
  refine ⟨⟨a, b, ?_⟩⟩
  intro h
  have he := toLimit_injective 0 (congrArg Subtype.val h)
  cases he

/-- Continuous maps on a colour class identify same-coloured points of each stage. -/
theorem fibre_apply_toLimit_eq {Y : Type*} [TopologicalSpace Y]
    [FirstCountableTopology Y] [T1Space Y] (s : Bool)
    {f : {z : Limit // colour z = s} → Y} (hf : Continuous f)
    (n : ℕ) (x y : Stage n) (hx : stageColour n x = s) (hy : stageColour n y = s) :
    f ⟨toLimit n x, hx⟩ = f ⟨toLimit n y, hy⟩ := by
  let g : MisraE0 → {z : Limit // colour z = s} := fun z ↦
    ⟨toLimit (n + 1) (copy allPairs (x, y) z),
      (attachColour_copy (stageColour n) x y (hx.trans hy.symm) z).trans hx⟩
  have hg : Continuous g :=
    ((continuous_toLimit (n + 1)).comp (continuous_copy allPairs (x, y))).subtype_mk _
  have he := MisraE0.apply_apex_eq (hf.comp hg)
  have hfalse : g (MisraE0.apex false) = ⟨toLimit n x, hx⟩ := by
    apply Subtype.ext
    change toLimit (n + 1) (copy allPairs (x, y) (MisraE0.apex false)) = _
    rw [copy_apex]
    exact (toLimit_step n x).symm
  have htrue : g (MisraE0.apex true) = ⟨toLimit n y, hy⟩ := by
    apply Subtype.ext
    change toLimit (n + 1) (copy allPairs (x, y) (MisraE0.apex true)) = _
    rw [copy_apex]
    exact (toLimit_step n y).symm
  change f (g (MisraE0.apex false)) = f (g (MisraE0.apex true)) at he
  rwa [hfalse, htrue] at he

/-- Every continuous map from one colour class to a first-countable T₁ space is constant. -/
theorem fibre_apply_eq {Y : Type*} [TopologicalSpace Y]
    [FirstCountableTopology Y] [T1Space Y] (s : Bool)
    {f : {z : Limit // colour z = s} → Y} (hf : Continuous f)
    (x y : {z : Limit // colour z = s}) : f x = f y := by
  obtain ⟨⟨n, a⟩, ha⟩ := Quot.exists_rep x.val
  obtain ⟨⟨m, b⟩, hb⟩ := Quot.exists_rep y.val
  change toLimit n a = x.val at ha
  change toLimit m b = y.val at hb
  let k := max n m
  let a' := advance (Nat.le_max_left n m) a
  let b' := advance (Nat.le_max_right n m) b
  have ha' : toLimit k a' = x.val := (toLimit_advance _ a).trans ha
  have hb' : toLimit k b' = y.val := (toLimit_advance _ b).trans hb
  have hca : stageColour k a' = s := (congrArg colour ha').trans x.property
  have hcb : stageColour k b' = s := (congrArg colour hb').trans y.property
  have he := fibre_apply_toLimit_eq s hf k a' b' hca hcb
  have hxa : (⟨toLimit k a', hca⟩ : {z : Limit // colour z = s}) = x :=
    Subtype.ext ha'
  have hyb : (⟨toLimit k b', hcb⟩ : {z : Limit // colour z = s}) = y :=
    Subtype.ext hb'
  rwa [hxa, hyb] at he

/-- Each colour class is strongly connected. -/
instance (s : Bool) : StronglyConnectedSpace {z : Limit // colour z = s} where
  apply_eq_apply f x y := fibre_apply_eq s f.continuous x y

/-- Both colour classes are connected and contain more than one point. -/
instance (s : Bool) : ConnectedSpace {z : Limit // colour z = s} := by
  let := colour_fibre_nontrivial s
  exact { toNonempty := inferInstance, toPreconnectedSpace := inferInstance }

/-- Each fibre of the colouring is connected as a subset of the limit. -/
theorem isConnected_colour_fibre (s : Bool) : IsConnected {z : Limit | colour z = s} :=
  isConnected_iff_connectedSpace.mpr
    (inferInstanceAs (ConnectedSpace {z : Limit // colour z = s}))

/-- The two colour classes give a partition into nondegenerate connected sets. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace Limit := by
  let C : Bool → Set Limit := fun s ↦ {z | colour z = s}
  have hc (s : Bool) : IsPreconnected (C s) :=
    isPreconnected_iff_preconnectedSpace.mpr
      (inferInstanceAs (PreconnectedSpace {z : Limit // colour z = s}))
  have hn (s : Bool) : ¬(C s).Subsingleton := by
    intro h
    let := colour_fibre_nontrivial s
    obtain ⟨x, y, hxy⟩ := exists_pair_ne {z : Limit // colour z = s}
    exact hxy (Subtype.ext (h x.property y.property))
  apply not_biconnectedSpace_of_partition (hc false) (hc true) _ _ (hn false) (hn true)
  · exact Set.disjoint_left.mpr (fun z hz hz' ↦ Bool.false_ne_true (hz.symm.trans hz'))
  · apply Set.eq_univ_of_forall
    intro z
    cases h : colour z
    · exact Or.inl h
    · exact Or.inr h

/-- The all-pairs limit has no dispersion point. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint Limit := by
  intro h
  let := h
  exact not_biconnectedSpace inferInstance

end TopologyByExample.MisraAllPairs
end

/-! ## Regular open extensions in the all-pairs limit -/

section
open Set Topology TopologicalSpace

namespace TopologyByExample.MisraAllPairs
open MisraAttachment

/-- A neighbourhood of an excluded old point meets an open set disjoint from its tail patch. -/
theorem exists_open_disjoint_tailPatch {X : Type*} [TopologicalSpace X]
    {U : Set X} {x : X} (hx : x ∉ U)
    {O : Set (Space (allPairs (X := X)))} (hO : IsOpen O) (hxo : base allPairs x ∈ O) :
    ∃ W : Set (Space (allPairs (X := X))), IsOpen W ∧ (O ∩ W).Nonempty ∧
      Disjoint W (tailPatch allPairs U ⊥).set := by
  classical
  have hV := hO.preimage (continuous_copy allPairs (x, x))
  have ha : MisraE0.apex false ∈ copy allPairs (x, x) ⁻¹' O := by
    simpa only [mem_preimage, copy_apex, allPairs, Bool.false_eq_true, ite_false] using hxo
  obtain ⟨δ, hδ⟩ := hV.2 false ha
  obtain ⟨α, hα⟩ := exists_gt δ
  obtain ⟨β, hβ, _⟩ := (hδ α hα).exists_mem_inter (hδ α hα)
  let z := MisraE0.cell false α β
  have hz : IsClopen ({z} : Set MisraE0) :=
    ⟨isClosed_singleton, MisraE0.isOpen_singleton_cell false α β⟩
  have hn : ∀ s, MisraE0.apex s ∉ ({z} : Set MisraE0) := by simp [z]
  let P := singlePatch (allPairs (X := X)) (x, x) {z} hn
  refine ⟨P.set, (isClopen_singlePatch allPairs (x, x) hz hn).isOpen,
    ⟨copy allPairs (x, x) z, hβ, ?_⟩, ?_⟩
  · simp [P, singlePatch]
  · apply Patch.disjoint
    · exact disjoint_bot_left
    · intro i
      by_cases hi : i = (x, x)
      · subst i
        simp [P, singlePatch, tailPatch, allPairs, hx]
      · simp [P, singlePatch, hi]

/-- Tail control after a fixed stage preserves disjointness from a later open extension. -/
theorem disjoint_limitSet_of_tail_bound (n : ℕ) {V : Set Limit}
    (hb : ∀ k, n ≤ k → toLimit (k + 1) ⁻¹' V ⊆
      (tailPatch allPairs (toLimit k ⁻¹' V) ⊥).set)
    {W : Set (Stage n)} (hd : Disjoint W (toLimit n ⁻¹' V)) :
    Disjoint (limitSet n W) V := by
  have hlate {k : ℕ} (h : n ≤ k) : Disjoint (forward h W) (toLimit k ⁻¹' V) := by
    induction k, h using Nat.le_induction with
    | base => simpa only [forward_self] using hd
    | succ k h ih =>
      rw [forward_succ h]
      exact (disjoint_tailPatch allPairs ih ⊥ ⊥).mono_right (hb k h)
  apply disjoint_left.2
  intro z hz hv
  obtain ⟨⟨m, x⟩, hx⟩ := Quot.exists_rep z
  change toLimit m x = z at hx
  let k := max n m
  let y := advance (Nat.le_max_right n m) x
  have hy : toLimit k y = z := (toLimit_advance _ x).trans hx
  have hyw : y ∈ forward (Nat.le_max_left n m) W := by
    have hmem : y ∈ toLimit k ⁻¹' limitSet n W := by simpa only [mem_preimage, hy] using hz
    simpa only [preimage_limitSet, thread, k, dite_eq_left (Nat.le_max_left n m)] using hmem
  exact disjoint_left.1 (hlate (Nat.le_max_left n m)) hyw (by
    change toLimit k y ∈ V
    rwa [hy])

/-- An open limit subset bounded by tail extensions eventually is regular open. -/
theorem isRegularOpen_of_tail_bound {V : Set Limit} (hV : IsOpen V) (n : ℕ)
    (hb : ∀ k, n ≤ k → toLimit (k + 1) ⁻¹' V ⊆
      (tailPatch allPairs (toLimit k ⁻¹' V) ⊥).set) : IsRegularOpen V := by
  apply le_antisymm
  · intro z hz
    by_contra hzV
    obtain ⟨⟨m, x⟩, hx⟩ := Quot.exists_rep z
    change toLimit m x = z at hx
    let k := max n m
    let y := advance (Nat.le_max_right n m) x
    have hy : toLimit k y = z := (toLimit_advance _ x).trans hx
    let O := toLimit (k + 1) ⁻¹' interior (closure V)
    have hO : IsOpen O := isOpen_interior.preimage (continuous_toLimit (k + 1))
    have hyo : base allPairs y ∈ O := by
      change toLimit (k + 1) (step k y) ∈ interior (closure V)
      rw [← toLimit_step, hy]
      exact hz
    have hyn : y ∉ toLimit k ⁻¹' V := by simpa only [mem_preimage, hy] using hzV
    obtain ⟨W, hW, ⟨a, haO, haW⟩, hd⟩ := exists_open_disjoint_tailPatch hyn hO hyo
    have hd' : Disjoint W (toLimit (k + 1) ⁻¹' V) :=
      hd.mono_right (hb k (Nat.le_max_left n m))
    have he := disjoint_limitSet_of_tail_bound (k + 1)
      (fun j hj ↦ hb j ((Nat.le_max_left n m).trans ((Nat.le_succ k).trans hj))) hd'
    have haL : toLimit (k + 1) a ∈ limitSet (k + 1) W := by
      change a ∈ toLimit (k + 1) ⁻¹' limitSet (k + 1) W
      exact (preimage_limitSet_self (k + 1) W).symm ▸ haW
    exact disjoint_left.1 (he.closure_right (isOpen_limitSet _ hW)) haL
      (interior_subset haO)
  · exact hV.subset_interior_closure

/-- Extend the trace of a prescribed limit subset, clipping each tail patch to that subset. -/
noncomputable def restrictedForward (O : Set Limit) {n m : ℕ} (h : n ≤ m) :
    Set (Stage m) :=
  Nat.leRecOn h (fun {k} V ↦
    (tailPatch (allPairs (X := Stage k)) V ⊥).set ∩ toLimit (k + 1) ⁻¹' O)
    (toLimit n ⁻¹' O)

@[simp] theorem restrictedForward_self (O : Set Limit) (n : ℕ) :
    restrictedForward O (le_refl n) = toLimit n ⁻¹' O :=
  Nat.leRecOn_self (motive := fun k ↦ Set (Stage k)) _

/-- Each clipped extension is the intersection of a tail patch and the prescribed trace. -/
theorem restrictedForward_succ (O : Set Limit) {n m : ℕ} (h : n ≤ m) :
    restrictedForward O (h.trans (Nat.le_succ m)) =
      (tailPatch allPairs (restrictedForward O h) ⊥).set ∩ toLimit (m + 1) ⁻¹' O :=
  Nat.leRecOn_succ (motive := fun k ↦ Set (Stage k)) h _

/-- Clipped extensions stay within the prescribed trace. -/
theorem restrictedForward_subset (O : Set Limit) {n m : ℕ} (h : n ≤ m) :
    restrictedForward O h ⊆ toLimit m ⁻¹' O := by
  induction m, h using Nat.le_induction with
  | base => simp only [restrictedForward_self, subset_refl]
  | succ m h _ => rw [restrictedForward_succ O h]; exact inter_subset_right

/-- Clipped extensions of an open subset are open at every stage. -/
theorem isOpen_restrictedForward {O : Set Limit} (hO : IsOpen O) {n m : ℕ} (h : n ≤ m) :
    IsOpen (restrictedForward O h) := by
  induction m, h using Nat.le_induction with
  | base => simpa only [restrictedForward_self] using hO.preimage (continuous_toLimit n)
  | succ m h ih =>
    rw [restrictedForward_succ O h]
    exact (isOpen_tailPatch allPairs ih ⊥).inter (hO.preimage (continuous_toLimit (m + 1)))

/-- Clipping retains exact traces on the preceding stage. -/
theorem preimage_restrictedForward_succ (O : Set Limit) {n m : ℕ} (h : n ≤ m) :
    step m ⁻¹' restrictedForward O (h.trans (Nat.le_succ m)) = restrictedForward O h := by
  rw [restrictedForward_succ O h]
  ext x
  change (x ∈ restrictedForward O h ∧ toLimit (m + 1) (step m x) ∈ O) ↔ _
  rw [← toLimit_step]
  exact ⟨And.left, fun hx ↦ ⟨hx, restrictedForward_subset O h hx⟩⟩

/-- The prescribed earlier traces and clipped later extensions form a compatible thread. -/
noncomputable def restrictedThread (O : Set Limit) (n k : ℕ) : Set (Stage k) :=
  if h : n ≤ k then restrictedForward O h else toLimit k ⁻¹' O

/-- Successive clipped-thread members have identical old-point traces. -/
theorem restrictedThread_compatible (O : Set Limit) (n k : ℕ) :
    step k ⁻¹' restrictedThread O n (k + 1) = restrictedThread O n k := by
  by_cases h : n ≤ k
  · rw [restrictedThread, dite_eq_left (h.trans (Nat.le_succ k)),
      restrictedThread, dite_eq_left h, preimage_restrictedForward_succ O h]
  · by_cases h' : n ≤ k + 1
    · have he : n = k + 1 := by omega
      subst n
      simp only [restrictedThread, dite_eq_left (le_refl (k + 1)),
        restrictedForward_self, dite_eq_right h]
      ext x
      exact Iff.of_eq (congrArg (fun z ↦ z ∈ O) (toLimit_step k x).symm)
    · simp only [restrictedThread, dite_eq_right h', dite_eq_right h]
      ext x
      exact Iff.of_eq (congrArg (fun z ↦ z ∈ O) (toLimit_step k x).symm)

/-- Descend the clipped thread to a subset of the limit. -/
noncomputable def restrictedSet (O : Set Limit) (n : ℕ) : Set Limit :=
  Set.ofPred <| Quot.lift (fun p : Σ k, Stage k ↦ p.2 ∈ restrictedThread O n p.1) (by
    intro a b h
    cases h with
    | next k x =>
      exact congrArg (fun V : Set (Stage k) ↦ x ∈ V)
        (restrictedThread_compatible O n k).symm)

/-- The trace of a clipped limit extension is its thread member. -/
@[simp] theorem preimage_restrictedSet (O : Set Limit) (n k : ℕ) :
    toLimit k ⁻¹' restrictedSet O n = restrictedThread O n k := rfl

/-- Clipped limit extensions are contained in the original subset. -/
theorem restrictedSet_subset (O : Set Limit) (n : ℕ) : restrictedSet O n ⊆ O := by
  intro z
  induction z using Quot.inductionOn with
  | h p =>
    change p.2 ∈ restrictedThread O n p.1 → toLimit p.1 p.2 ∈ O
    unfold restrictedThread
    split_ifs with h
    · intro hp
      exact restrictedForward_subset O h hp
    · exact id

/-- A clipped extension retains the complete prescribed trace at its starting stage. -/
theorem preimage_restrictedSet_self (O : Set Limit) (n : ℕ) :
    toLimit n ⁻¹' restrictedSet O n = toLimit n ⁻¹' O := by
  simp [restrictedThread]

/-- Clipping an open subset produces an open limit extension. -/
theorem isOpen_restrictedSet {O : Set Limit} (hO : IsOpen O) (n : ℕ) :
    IsOpen (restrictedSet O n) := by
  apply (isQuotientMap_quot_mk (r := Rel)).isOpen_preimage.mp
  apply isOpen_sigma_iff.2
  intro k
  change IsOpen (restrictedThread O n k)
  unfold restrictedThread
  split_ifs with h
  · exact isOpen_restrictedForward hO h
  · exact hO.preimage (continuous_toLimit k)

/-- Every clipped open extension is regular open. -/
theorem isRegularOpen_restrictedSet {O : Set Limit} (hO : IsOpen O) (n : ℕ) :
    IsRegularOpen (restrictedSet O n) := by
  apply isRegularOpen_of_tail_bound (isOpen_restrictedSet hO n) n
  intro k h
  simp only [preimage_restrictedSet, restrictedThread]
  rw [dite_eq_left (h.trans (Nat.le_succ k)), dite_eq_left h, restrictedForward_succ O h]
  exact inter_subset_left

/-- Every open neighbourhood contains a regular open one with the same trace at a chosen stage. -/
theorem exists_regularOpen_refinement {O : Set Limit} (hO : IsOpen O) (n : ℕ) :
    ∃ V : Set Limit, IsRegularOpen V ∧ V ⊆ O ∧ toLimit n ⁻¹' V = toLimit n ⁻¹' O :=
  ⟨restrictedSet O n, isRegularOpen_restrictedSet hO n, restrictedSet_subset O n,
    preimage_restrictedSet_self O n⟩

/-- The all-pairs limit has a base of regular open neighbourhoods. -/
instance : SemiregularSpace Limit := by
  refine ⟨isTopologicalBasis_of_isOpen_of_nhds (fun _ hs ↦ IsRegularOpen.isOpen hs) ?_⟩
  intro z O hz hO
  obtain ⟨⟨n, x⟩, hx⟩ := Quot.exists_rep z
  change toLimit n x = z at hx
  refine ⟨restrictedSet O n, isRegularOpen_restrictedSet hO n, ?_, restrictedSet_subset O n⟩
  rw [← hx] at hz ⊢
  change x ∈ toLimit n ⁻¹' restrictedSet O n
  rw [preimage_restrictedSet_self]
  exact hz

end TopologyByExample.MisraAllPairs
end

/-! ## Failure of local connectedness in the all-pairs limit -/

section
open Set Topology

namespace TopologyByExample.MisraAllPairs
open MisraAttachment

/-- Tail patches commute with binary unions. -/
theorem tailPatch_union {X ι : Type*} (t : ι → Bool → X) (U V : Set X) (δ : OmegaOne) :
    (tailPatch t (U ∪ V) δ).set = (tailPatch t U δ).set ∪ (tailPatch t V δ).set := by
  ext z
  induction z using Quot.inductionOn with
  | h p =>
    cases p with
    | inl x => rfl
    | inr p =>
      change p.2 ∈ (tailPatch t (U ∪ V) δ).fresh p.1 ↔
        p.2 ∈ (tailPatch t U δ).fresh p.1 ∨ p.2 ∈ (tailPatch t V δ).fresh p.1
      simp only [tailPatch, mem_iUnion, mem_union]
      aesop

/-- Forward extension commutes with binary unions. -/
theorem forward_union {n m : ℕ} (h : n ≤ m) (U V : Set (Stage n)) :
    forward h (U ∪ V) = forward h U ∪ forward h V := by
  induction m, h using Nat.le_induction with
  | base => simp only [forward_self]
  | succ m h ih =>
    rw [forward_succ h, forward_succ h, forward_succ h, ih, tailPatch_union]
    rfl

/-- Extending through an intermediate stage gives the same final extension. -/
theorem forward_trans {n m k : ℕ} (h : n ≤ m) (h' : m ≤ k) (U : Set (Stage n)) :
    forward h' (forward h U) = forward (h.trans h') U := by
  induction k, h' using Nat.le_induction with
  | base => simp only [forward_self]
  | succ k hk ih => rw [forward_succ hk, forward_succ (h.trans hk), ih]

/-- Limit subsets are equal if their traces agree on all sufficiently late stages. -/
theorem eq_of_eventual_preimage_eq {A B : Set Limit} (n : ℕ)
    (h : ∀ k, n ≤ k → toLimit k ⁻¹' A = toLimit k ⁻¹' B) : A = B := by
  ext z
  obtain ⟨⟨m, x⟩, hx⟩ := Quot.exists_rep z
  change toLimit m x = z at hx
  let k := max n m
  let y := advance (Nat.le_max_right n m) x
  have hy : toLimit k y = z := (toLimit_advance _ x).trans hx
  have he := congrArg (fun S : Set (Stage k) ↦ y ∈ S) (h k (Nat.le_max_left n m))
  change (toLimit k y ∈ A) = (toLimit k y ∈ B) at he
  rw [hy] at he
  exact Iff.of_eq he

/-- Limit extension commutes with binary unions. -/
theorem limitSet_union (n : ℕ) (U V : Set (Stage n)) :
    limitSet n (U ∪ V) = limitSet n U ∪ limitSet n V := by
  apply eq_of_eventual_preimage_eq n
  intro k h
  simp only [preimage_union, preimage_limitSet, thread, dite_eq_left h, forward_union]

/-- Restarting a tail extension at a later trace leaves its limit subset unchanged. -/
theorem limitSet_forward {n m : ℕ} (h : n ≤ m) (U : Set (Stage n)) :
    limitSet m (forward h U) = limitSet n U := by
  apply eq_of_eventual_preimage_eq m
  intro k hk
  simp only [preimage_limitSet, thread]
  rw [dite_eq_left hk, dite_eq_left (h.trans hk), forward_trans]

/-- No connected open neighbourhood of an initial point fits inside its canonical tail extension. -/
theorem no_connected_open_neighbourhood (x : Stage 0) {C : Set Limit}
    (hC : IsOpen C) (hx : toLimit 0 x ∈ C)
    (hsub : C ⊆ limitSet 0 (univ : Set (Stage 0))) : ¬IsPreconnected C := by
  classical
  let U : Set (Stage 1) := forward (Nat.zero_le 1) (univ : Set (Stage 0))
  have hU : IsOpen U := isOpen_forward _ isOpen_univ
  have htrace : limitSet 1 U = limitSet 0 (univ : Set (Stage 0)) :=
    limitSet_forward (Nat.zero_le 1) univ
  have hx1 : step 0 x ∈ toLimit 1 ⁻¹' C := by
    change toLimit 1 (step 0 x) ∈ C
    rwa [← toLimit_step]
  obtain ⟨y, hyC, hynew⟩ := exists_new_mem x (hC.preimage (continuous_toLimit 1)) hx1
  have hyx : y ≠ step 0 x := fun h ↦ hynew ⟨x, h.symm⟩
  obtain ⟨W, hW, hyW, hxW⟩ : ∃ W : Set (Stage 1), IsClopen W ∧ y ∈ W ∧ step 0 x ∉ W := by
    rcases base_or_new allPairs y with ⟨a, ha⟩ | ⟨i, z, hz, rfl⟩
    · exact False.elim (hynew ⟨a, ha.symm⟩)
    · exact exists_clopen_separator_new allPairs i hz hyx
  let A := limitSet 1 (U ∩ W)
  let B := limitSet 1 (U ∩ Wᶜ)
  have hA : IsOpen A := isOpen_limitSet 1 (hU.inter hW.isOpen)
  have hB : IsOpen B := isOpen_limitSet 1 (hU.inter hW.isClosed.isOpen_compl)
  have hAB : Disjoint A B := disjoint_limitSet 1 (by
    apply disjoint_left.2
    exact fun z hz hz' ↦ hz'.2 hz.2)
  have hcover : A ∪ B = limitSet 0 (univ : Set (Stage 0)) := by
    rw [← limitSet_union]
    have he : (U ∩ W) ∪ (U ∩ Wᶜ) = U := by ext z; simp
    rw [he]
    exact htrace
  have hyU : y ∈ U := by
    have hm := hsub hyC
    rw [← htrace] at hm
    exact (preimage_limitSet_self 1 U) ▸ hm
  have hxU : step 0 x ∈ U := by
    have hm := hsub hx
    rw [toLimit_step 0 x, ← htrace] at hm
    exact (preimage_limitSet_self 1 U) ▸ hm
  have hya : toLimit 1 y ∈ A := by
    change (y : Stage 1) ∈ toLimit 1 ⁻¹' limitSet 1 (U ∩ W)
    exact (preimage_limitSet_self 1 (U ∩ W)).symm ▸ ⟨hyU, hyW⟩
  have hxb : toLimit 0 x ∈ B := by
    rw [toLimit_step 0 x]
    change step 0 x ∈ toLimit 1 ⁻¹' limitSet 1 (U ∩ Wᶜ)
    exact (preimage_limitSet_self 1 (U ∩ Wᶜ)).symm ▸ ⟨hxU, hxW⟩
  intro hc
  have hs : C ⊆ A ∪ B := by rwa [hcover]
  rcases hc.subset_or_subset hA hB hAB hs with ha | hb
  · exact disjoint_left.1 hAB (ha hx) hxb
  · exact disjoint_left.1 hAB hya (hb hyC)

/-- The all-pairs Misra limit is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace Limit := by
  intro h
  let := h
  let x : Stage 0 := MisraE0.apex false
  let O := limitSet 0 (univ : Set (Stage 0))
  have hO : IsOpen O := isOpen_limitSet 0 isOpen_univ
  have hx : toLimit 0 x ∈ O := by
    change x ∈ toLimit 0 ⁻¹' limitSet 0 (univ : Set (Stage 0))
    exact (preimage_limitSet_self 0 (univ : Set (Stage 0))).symm ▸ mem_univ x
  obtain ⟨C, hsub, hC, hxC, hc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 h (toLimit 0 x) O (hO.mem_nhds hx)
  exact no_connected_open_neighbourhood x hC hxC hsub hc.isPreconnected

end TopologyByExample.MisraAllPairs
end

/-! ## Further properties of Misra's spaces -/

section
open Set Topology TopologicalSpace

namespace TopologyByExample

/-- Uncountably many isolated points rule out the countable chain condition. -/
theorem not_countableChainCondition_of_uncountable_isolated
    {X ι : Type*} [TopologicalSpace X] [Uncountable ι] {f : ι → X}
    (hf : Function.Injective f) (ho : ∀ i, IsOpen ({f i} : Set X)) :
    ¬∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
      S.PairwiseDisjoint id → S.Countable := by
  let U : ι → Set X := fun i ↦ {f i}
  have hinj : Function.Injective U := fun i j h ↦ hf (singleton_injective h)
  intro h
  have hc : (range U).Countable := h _ (by
    rintro _ ⟨i, rfl⟩
    exact ⟨ho i, singleton_nonempty _⟩) (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    apply disjoint_singleton.2
    intro heq
    exact hij (congrArg U (hf heq)))
  have hc' : (univ : Set ι).Countable :=
    countable_of_injective_of_countable_image hinj.injOn (by simpa using hc)
  exact not_countable_univ hc'

/-- A T₁ P-space with infinitely many isolated points is not pseudocompact. -/
theorem PSpace.not_pseudocompactSpace_of_isolated_sequence
    {X : Type*} [TopologicalSpace X] [PSpace X] [T1Space X] {f : ℕ → X}
    (hf : Function.Injective f) (ho : ∀ n, IsOpen ({f n} : Set X)) :
    ¬PseudocompactSpace X := by
  apply not_pseudocompactSpace_of_isClosed_of_isOpen_singleton
    (infinite_range_of_injective hf) (PSpace.isClosed_of_countable (countable_range f))
  rintro _ ⟨n, rfl⟩
  exact ho n

end TopologyByExample

namespace TopologyByExample.MisraE0

instance : ScatteredSpace MisraE0 := by
  refine ⟨fun S hS ↦ eq_empty_iff_forall_notMem.2 fun z hz ↦ ?_⟩
  have hcell (s : Bool) (α β : OmegaOne) (hc : cell s α β ∈ S) : False := by
    obtain ⟨y, ⟨hy, _⟩, hne⟩ := accPt_iff_nhds.1 (hS _ hc) _
      ((isOpen_singleton_cell s α β).mem_nhds (mem_singleton _))
    exact hne hy
  cases z with
  | cell s α β => exact hcell s α β hz
  | row α =>
    obtain ⟨y, ⟨hy, hyS⟩, hne⟩ := accPt_iff_nhds.1 (hS _ hz) _
      ((isOpen_rowNhd α).mem_nhds (by simp [rowNhd]))
    cases y with
    | apex s => simp [rowNhd] at hy
    | row γ => exact hne (congrArg row (by simpa [rowNhd] using hy))
    | cell s γ β => exact hcell s γ β hyS
  | apex s =>
    obtain ⟨y, ⟨hy, hyS⟩, hne⟩ := accPt_iff_nhds.1 (hS _ hz) _
      ((isOpen_apexNhd s ⊥).mem_nhds (by simp [apexNhd]))
    cases y with
    | apex t => exact hne (congrArg apex (by simpa [apexNhd] using hy))
    | row α => simp [apexNhd] at hy
    | cell t α β => exact hcell t α β hyS

/-- The row coordinate of a non-apex point; the value at an apex is immaterial. -/
noncomputable def rowIndex : MisraE0 → OmegaOne
  | apex _ => ⊥
  | row α => α
  | cell _ α _ => α

/-- Membership in a whole-row neighbourhood determines the row index. -/
theorem rowIndex_eq_of_mem_rowNhd {x : MisraE0} {α : OmegaOne} (h : x ∈ rowNhd α) :
    rowIndex x = α := by
  cases x with
  | apex s => simp [rowNhd] at h
  | row γ => simpa [rowIndex, rowNhd] using h
  | cell s γ β =>
    cases s <;> simpa [rowIndex, rowNhd] using h

/-- Refine a chosen neighbourhood according to the type of its point. -/
def coverPart (u : MisraE0 → Set MisraE0) : MisraE0 → Set MisraE0
  | apex s => u (apex s)
  | row α => u (row α) ∩ rowNhd α
  | cell s α β => {cell s α β}

/-- Each point meets only finitely many of these neighbourhood refinements. -/
theorem finite_coverPart_support (u : MisraE0 → Set MisraE0) (x : MisraE0) :
    {y | x ∈ coverPart u y}.Finite := by
  apply (show ({apex false, apex true, row (rowIndex x), x} : Set MisraE0).Finite by
    exact (finite_singleton x).insert _ |>.insert _ |>.insert _).subset
  intro y hy
  cases y with
  | apex s => cases s <;> simp
  | row α =>
    have heq := rowIndex_eq_of_mem_rowNhd hy.2
    simp [heq]
  | cell s α β =>
    have heq : x = cell s α β := hy
    simp [heq]

instance : MetacompactSpace MisraE0 := by
  classical
  refine ⟨fun U hUo hU ↦ ?_⟩
  have hcover (x : MisraE0) : ∃ u ∈ U, x ∈ u := mem_sUnion.1 (hU ▸ mem_univ x)
  choose u hu hxu using hcover
  refine ⟨range (coverPart u), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    cases x with
    | apex s => exact hUo _ (hu _)
    | row α => exact (hUo _ (hu _)).inter (isOpen_rowNhd α)
    | cell s α β => exact isOpen_singleton_cell s α β
  · apply eq_univ_of_forall
    intro x
    refine mem_sUnion.2 ⟨coverPart u x, mem_range_self x, ?_⟩
    cases x with
    | apex s => exact hxu _
    | row α => exact ⟨hxu _, by simp [rowNhd]⟩
    | cell s α β => exact mem_singleton _
  · intro x
    apply Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    apply ((finite_coverPart_support u x).image (coverPart u)).subset
    rintro _ ⟨⟨V, ⟨y, rfl⟩⟩, hx, rfl⟩
    exact ⟨y, hx, rfl⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨u x, hu x, ?_⟩
    cases x with
    | apex s => exact subset_rfl
    | row α => exact inter_subset_left
    | cell s α β => exact singleton_subset_iff.2 (hxu _)

/-- The isolated cells of one fixed row already violate the countable chain condition. -/
theorem not_countableChainCondition :
    ¬∀ S : Set (Set MisraE0), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
      S.PairwiseDisjoint id → S.Countable :=
  not_countableChainCondition_of_uncountable_isolated
    (f := cell false ⊥) (fun _ _ h ↦ (cell.inj h).2.2)
    (isOpen_singleton_cell false ⊥)

/-- A countable closed set of isolated cells witnesses failure of pseudocompactness. -/
theorem not_pseudocompactSpace : ¬PseudocompactSpace MisraE0 := by
  let e := Infinite.natEmbedding OmegaOne
  apply PSpace.not_pseudocompactSpace_of_isolated_sequence (f := fun n ↦ cell false ⊥ (e n))
  · intro m n h
    exact e.injective (cell.inj h).2.2
  · exact fun n ↦ isOpen_singleton_cell false ⊥ (e n)

end TopologyByExample.MisraE0

namespace TopologyByExample.MisraSubspace

instance : ScatteredSpace MisraSubspace :=
  ScatteredSpace.of_injective (f := (Subtype.val : MisraSubspace → MisraE0))
    Subtype.val_injective continuous_subtype_val

instance : MetacompactSpace MisraSubspace := by
  have h : IsClosedEmbedding (Subtype.val : MisraSubspace → MisraE0) :=
    MisraE0.isClosed_keep.isClosedEmbedding_subtypeVal
  exact h.metacompactSpace

/-- Every retained cell is isolated in the subspace. -/
theorem isOpen_singleton_cell (α β : OmegaOne) : IsOpen ({cell α β} : Set MisraSubspace) := by
  have heq : (Subtype.val : MisraSubspace → MisraE0) ⁻¹' {MisraE0.cell false α β} =
      {cell α β} := by
    ext x
    change x.val = MisraE0.cell false α β ↔ x = cell α β
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  exact heq ▸ (MisraE0.isOpen_singleton_cell false α β).preimage
    (continuous_subtype_val : Continuous (Subtype.val : MisraSubspace → MisraE0))

/-- The retained isolated cells violate the countable chain condition. -/
theorem not_countableChainCondition :
    ¬∀ S : Set (Set MisraSubspace), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
      S.PairwiseDisjoint id → S.Countable := by
  apply not_countableChainCondition_of_uncountable_isolated (f := cell ⊥)
  · intro β γ h
    exact (MisraE0.cell.inj (congrArg Subtype.val h)).2.2
  · exact isOpen_singleton_cell ⊥

/-- The retained countable isolated sequence also witnesses failure of pseudocompactness. -/
theorem not_pseudocompactSpace : ¬PseudocompactSpace MisraSubspace := by
  let e := Infinite.natEmbedding OmegaOne
  apply PSpace.not_pseudocompactSpace_of_isolated_sequence (f := fun n ↦ cell ⊥ (e n))
  · intro m n h
    exact e.injective (MisraE0.cell.inj (congrArg Subtype.val h)).2.2
  · exact fun n ↦ isOpen_singleton_cell ⊥ (e n)

/-- Splitting an uncountable row into two uncountable sets obstructs extremal disconnectedness. -/
theorem not_extremallyDisconnected : ¬ExtremallyDisconnected MisraSubspace := by
  classical
  have he : Cardinal.mk (Bool × OmegaOne) = Cardinal.mk OmegaOne := by
    open Cardinal in
      rw [mk_prod, lift_id, lift_id, mk_bool, OrdinalCardinalities.omegaOne, mul_comm]
      exact mul_eq_left (aleph0_le_aleph _)
        ((natCast_le_aleph0 (n := 2)).trans (aleph0_le_aleph _)) (by norm_num)
  let e : Bool × OmegaOne ≃ OmegaOne := Classical.choice (Cardinal.eq.mp he)
  let U : Bool → Set MisraSubspace := fun s ↦ range (fun β ↦ cell ⊥ (e (s, β)))
  have hUo : ∀ s, IsOpen (U s) := by
    intro s
    change IsOpen (range (fun β ↦ cell ⊥ (e (s, β))))
    rw [range_eq_iUnion]
    exact isOpen_iUnion (fun β ↦ isOpen_singleton_cell _ _)
  have hr : ∀ s, row ⊥ ∈ closure (U s) := by
    intro s
    apply mem_closure_iff.2
    intro V hV hrV
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
    have hc := hW.1 ⊥ hrV false
    have hex : ∃ β, MisraE0.cell false ⊥ (e (s, β)) ∈ W := by
      by_contra! hn
      have hi : Function.Injective (fun β : OmegaOne ↦ e (s, β)) := by
        intro β γ h
        exact (Prod.mk.inj (e.injective h)).2
      have hcount : (range (fun β : OmegaOne ↦ e (s, β))).Countable :=
        Set.Countable.mono (by rintro _ ⟨β, rfl⟩; exact hn β) hc
      exact not_countable_univ (countable_of_injective_of_countable_image hi.injOn
        (by simpa using hcount))
    obtain ⟨β, hβ⟩ := hex
    exact ⟨cell ⊥ (e (s, β)), hβ, mem_range_self β⟩
  have hd : Disjoint (U false) (U true) := by
    apply disjoint_left.2
    rintro x ⟨β, rfl⟩ ⟨γ, h⟩
    have hc := (MisraE0.cell.inj (congrArg Subtype.val h)).2.2
    have hs := (Prod.mk.inj (e.injective hc)).1
    exact Bool.noConfusion hs
  intro h
  let := h
  exact (ExtremallyDisconnected.disjoint_closure_of_disjoint_isOpen hd
    (hUo false) (hUo true)).le_bot ⟨hr false, hr true⟩

end TopologyByExample.MisraSubspace
end

/-! ## Point-finite families in Misra attachments -/

section
open Set Topology

namespace TopologyByExample.MisraAttachment

/-- Extending a point-finite indexed family by apex tails preserves point finiteness. -/
theorem finite_tailPatch_support {X ι κ : Type*} (t : ι → Bool → X)
    (U : κ → Set X) (hU : ∀ x, {j | x ∈ U j}.Finite) (δ : OmegaOne) (z : Space t) :
    {j | z ∈ (tailPatch t (U j) δ).set}.Finite := by
  induction z using Quot.inductionOn with
  | h z =>
    cases z with
    | inl x => exact hU x
    | inr p =>
      apply ((hU (t p.1 false)).union (hU (t p.1 true))).subset
      intro j hj
      obtain ⟨s, hs, _⟩ := mem_iUnion₂.1 hj
      cases s
      · exact Or.inl hs
      · exact Or.inr hs

/-- A cover piece at a fresh point, with the two apex pieces omitted. -/
def freshPart (u : MisraE0 → Set MisraE0) : MisraE0 → Set MisraE0
  | .apex _ => ∅
  | .row α => u (.row α) ∩ MisraE0.rowNhd α
  | .cell s α β => {MisraE0.cell s α β}

/-- No fresh cover piece contains either apex. -/
theorem apex_notMem_freshPart (u : MisraE0 → Set MisraE0) (x : MisraE0) (s : Bool) :
    MisraE0.apex s ∉ freshPart u x := by
  cases x <;> simp [freshPart, MisraE0.rowNhd]

/-- Open selected neighbourhoods give open fresh cover pieces. -/
theorem isOpen_freshPart (u : MisraE0 → Set MisraE0) (hu : ∀ x, IsOpen (u x))
    (x : MisraE0) : IsOpen (freshPart u x) := by
  cases x with
  | apex s => exact isOpen_empty
  | row α => exact (hu _).inter (MisraE0.isOpen_rowNhd α)
  | cell s α β => exact MisraE0.isOpen_singleton_cell s α β

/-- Each non-apex point belongs to the fresh piece assigned to it. -/
theorem mem_freshPart (u : MisraE0 → Set MisraE0) (hu : ∀ x, x ∈ u x)
    (x : MisraE0) (hx : ∀ s, x ≠ MisraE0.apex s) : x ∈ freshPart u x := by
  cases x with
  | apex s => exact False.elim (hx s rfl)
  | row α => exact ⟨hu _, by simp [MisraE0.rowNhd]⟩
  | cell s α β => exact mem_singleton _

/-- Fresh pieces refine the selected neighbourhoods. -/
theorem freshPart_subset (u : MisraE0 → Set MisraE0) (hu : ∀ x, x ∈ u x)
    (x : MisraE0) : freshPart u x ⊆ u x := by
  cases x with
  | apex s => exact empty_subset _
  | row α => exact inter_subset_left
  | cell s α β => exact singleton_subset_iff.2 (hu _)

/-- Fresh cover pieces form a point-finite indexed family. -/
theorem finite_freshPart_support (u : MisraE0 → Set MisraE0) (x : MisraE0) :
    {y | x ∈ freshPart u y}.Finite := by
  apply (MisraE0.finite_coverPart_support u x).subset
  intro y hy
  cases y with
  | apex s => exact False.elim hy
  | row α => exact hy
  | cell s α β => exact hy

/-- Descend a chosen fresh cover piece in one attached copy. -/
noncomputable def freshPatch {X ι : Type*} (t : ι → Bool → X)
    (u : ι → MisraE0 → Set MisraE0) (i : ι) (x : MisraE0) : Patch t :=
  singlePatch t i (freshPart (u i) x) (apex_notMem_freshPart (u i) x)

/-- Every descended fresh cover piece is open when the selected neighbourhoods are open. -/
theorem isOpen_freshPatch {X ι : Type*} [TopologicalSpace X] (t : ι → Bool → X)
    (u : ι → MisraE0 → Set MisraE0) (hu : ∀ i x, IsOpen (u i x)) (i : ι) (x : MisraE0) :
    IsOpen (freshPatch t u i x).set := by
  classical
  apply Patch.isOpen _ isOpen_empty
  intro j
  by_cases hj : j = i
  · subst j
    simpa [freshPatch, singlePatch] using isOpen_freshPart (u i) (hu i) x
  · simp [freshPatch, singlePatch, hj]

/-- Fresh cover pieces in all copies together are point finite in the adjunction. -/
theorem finite_freshPatch_support {X ι : Type*} (t : ι → Bool → X)
    (u : ι → MisraE0 → Set MisraE0) (z : Space t) :
    {p : ι × MisraE0 | z ∈ (freshPatch t u p.1 p.2).set}.Finite := by
  classical
  induction z using Quot.inductionOn with
  | h z =>
    cases z with
    | inl x =>
      have he : {p : ι × MisraE0 | base t x ∈ (freshPatch t u p.1 p.2).set} = ∅ := by
        ext p
        rfl
      change {p : ι × MisraE0 | base t x ∈ (freshPatch t u p.1 p.2).set}.Finite
      rw [he]
      exact finite_empty
    | inr q =>
      apply ((finite_freshPart_support (u q.1) q.2).image (Prod.mk q.1)).subset
      rintro ⟨i, x⟩ hx
      change q.2 ∈ (freshPatch t u i x).fresh q.1 at hx
      by_cases hi : q.1 = i
      · subst i
        exact ⟨x, by simpa [freshPatch, singlePatch] using hx, rfl⟩
      · simp [freshPatch, singlePatch, hi] at hx

end TopologyByExample.MisraAttachment

namespace TopologyByExample.MisraAllPairs
open MisraAttachment

/-- Iterated tail extension preserves point finiteness. -/
theorem finite_forward_support {κ : Type*} {n m : ℕ} (h : n ≤ m)
    (U : κ → Set (Stage n)) (hU : ∀ x, {i | x ∈ U i}.Finite) (x : Stage m) :
    {i | x ∈ forward h (U i)}.Finite := by
  induction m, h using Nat.le_induction with
  | base => simpa only [forward_self] using hU x
  | succ m h ih =>
    simp only [forward_succ h]
    exact finite_tailPatch_support allPairs (fun i ↦ forward h (U i)) ih ⊥ x

/-- Extending a point-finite family from a finite stage preserves point finiteness in the limit. -/
theorem finite_limitSet_support {κ : Type*} (n : ℕ) (U : κ → Set (Stage n))
    (hU : ∀ x, {i | x ∈ U i}.Finite) (z : Limit) : {i | z ∈ limitSet n (U i)}.Finite := by
  induction z using Quot.inductionOn with
  | h p =>
    change {i | p.2 ∈ thread n (U i) p.1}.Finite
    by_cases h : n ≤ p.1
    · simpa only [thread, dite_eq_left h] using finite_forward_support h U hU p.2
    · simpa only [thread, dite_eq_right h, mem_preimage] using
        hU (advance (Nat.le_of_lt (Nat.lt_of_not_ge h)) p.2)

end TopologyByExample.MisraAllPairs
end

/-! ## Metacompactness of the all-pairs limit -/

section
open Set Topology

namespace TopologyByExample.MisraAllPairs
open MisraAttachment

/-- Indices for neighbourhood pieces born at a given stage. -/
def Birth : ℕ → Type
  | 0 => MisraE0
  | n + 1 => (Stage n × Stage n) × MisraE0

/-- The point associated with a birth index. -/
def birthPoint : (n : ℕ) → Birth n → Stage n
  | 0 => id
  | _n + 1 => fun p ↦ copy allPairs p.1 p.2

/-- Fixed neighbourhood pieces, omitting the apex pieces at positive birth stages. -/
noncomputable def birthPiece : (n : ℕ) → Birth n → Set (Stage n)
  | 0 => MisraE0.coverPart (fun _ ↦ univ)
  | n + 1 => fun p ↦ (freshPatch (allPairs (X := Stage n)) (fun _ _ ↦ univ) p.1 p.2).set

/-- Every birth piece is open in its stage. -/
theorem isOpen_birthPiece (n : ℕ) (i : Birth n) : IsOpen (birthPiece n i) := by
  cases n with
  | zero =>
    cases i with
    | apex s => exact isOpen_univ
    | row α => exact isOpen_univ.inter (MisraE0.isOpen_rowNhd α)
    | cell s α β => exact MisraE0.isOpen_singleton_cell s α β
  | succ n => exact isOpen_freshPatch allPairs _ (fun _ _ ↦ isOpen_univ) i.1 i.2

/-- Birth pieces form a point-finite indexed family at each stage. -/
theorem finite_birthPiece_support (n : ℕ) (x : Stage n) :
    {i | x ∈ birthPiece n i}.Finite := by
  cases n with
  | zero => exact MisraE0.finite_coverPart_support _ x
  | succ n => exact finite_freshPatch_support allPairs _ x

/-- Positive-stage birth pieces contain no point of the preceding stage. -/
theorem step_notMem_birthPiece (n : ℕ) (i : Birth (n + 1)) (x : Stage n) :
    step n x ∉ birthPiece (n + 1) i := notMem_empty x

/-- A subset avoiding the preceding stage has a limit extension avoiding all earlier stages. -/
theorem notMem_limitSet_of_old_trace_empty {n m : ℕ} (h : m ≤ n)
    {U : Set (Stage (n + 1))} (hU : ∀ x, step n x ∉ U) (x : Stage m) :
    toLimit m x ∉ limitSet (n + 1) U := by
  intro hx
  have he : toLimit (n + 1) (step n (advance h x)) = toLimit m x :=
    (toLimit_step n (advance h x)).symm.trans (toLimit_advance h x)
  have hm : step n (advance h x) ∈ toLimit (n + 1) ⁻¹' limitSet (n + 1) U := by
    change toLimit (n + 1) (step n (advance h x)) ∈ limitSet (n + 1) U
    rwa [he]
  rw [preimage_limitSet_self] at hm
  exact hU _ hm

/-- A point represented at stage m belongs to no extension born after m. -/
theorem notMem_later_birthPiece {m n : ℕ} (h : m < n) (i : Birth n) (x : Stage m) :
    toLimit m x ∉ limitSet n (birthPiece n i) := by
  cases n with
  | zero => omega
  | succ n =>
    exact notMem_limitSet_of_old_trace_empty (n := n) (m := m) (by omega)
      (step_notMem_birthPiece n i) x

/-- All extended birth families together are point finite in the limit. -/
theorem finite_all_birth_support (z : Limit) :
    {p : Σ n, Birth n | z ∈ limitSet p.1 (birthPiece p.1 p.2)}.Finite := by
  obtain ⟨⟨m, x⟩, hx⟩ := Quot.exists_rep z
  change toLimit m x = z at hx
  have hf (n : ℕ) : {i | z ∈ limitSet n (birthPiece n i)}.Finite :=
    finite_limitSet_support n (birthPiece n) (finite_birthPiece_support n) z
  apply ((finite_Iic m).biUnion (fun n _ ↦ (hf n).image (Sigma.mk n))).subset
  rintro ⟨n, i⟩ hi
  have hn : n ≤ m := by
    by_contra hn
    exact notMem_later_birthPiece (Nat.lt_of_not_ge hn) i x (hx.symm ▸ hi)
  exact mem_iUnion₂.2 ⟨n, hn, ⟨i, hi, rfl⟩⟩

/-- Every limit point is the centre of a birth piece containing it. -/
theorem exists_birth_centre (z : Limit) :
    ∃ n, ∃ i : Birth n, toLimit n (birthPoint n i) = z ∧ birthPoint n i ∈ birthPiece n i := by
  have hs (n : ℕ) (x : Stage n) :
      ∃ k, ∃ i : Birth k, toLimit k (birthPoint k i) = toLimit n x ∧
        birthPoint k i ∈ birthPiece k i := by
    induction n with
    | zero =>
      refine ⟨0, x, rfl, ?_⟩
      cases x with
      | apex s => exact mem_univ _
      | row α =>
        refine ⟨mem_univ _, ?_⟩
        change MisraE0.row α ∈ MisraE0.rowNhd α
        simp [MisraE0.rowNhd]
      | cell s α β => exact mem_singleton _
    | succ n ih =>
      rcases base_or_new allPairs x with ⟨y, rfl⟩ | ⟨i, y, hy, rfl⟩
      · obtain ⟨k, i, hi, hmem⟩ := ih y
        exact ⟨k, i, hi.trans (toLimit_step n y), hmem⟩
      · refine ⟨n + 1, (i, y), rfl, ?_⟩
        change copy allPairs i y ∈ (freshPatch allPairs (fun _ _ ↦ univ) i y).set
        classical
        simpa [freshPatch, singlePatch] using mem_freshPart (fun _ ↦ univ) (fun _ ↦ mem_univ _) y hy
  induction z using Quot.inductionOn with
  | h p => exact hs p.1 p.2

/-- The fixed birth pieces yield point-finite refinements of arbitrary open covers. -/
instance : MetacompactSpace Limit := by
  classical
  refine ⟨fun U hUo hU ↦ ?_⟩
  have hcover (z : Limit) : ∃ u ∈ U, z ∈ u := mem_sUnion.1 (hU ▸ mem_univ z)
  choose u hu hzu using hcover
  let F (p : Σ n, Birth n) : Set Limit :=
    limitSet p.1 (birthPiece p.1 p.2) ∩ u (toLimit p.1 (birthPoint p.1 p.2))
  refine ⟨range F, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact (isOpen_limitSet p.1 (isOpen_birthPiece p.1 p.2)).inter (hUo _ (hu _))
  · apply eq_univ_of_forall
    intro z
    obtain ⟨n, i, hi, hmem⟩ := exists_birth_centre z
    refine mem_sUnion.2 ⟨F ⟨n, i⟩, mem_range_self _, ?_⟩
    change z ∈ limitSet n (birthPiece n i) ∩ u (toLimit n (birthPoint n i))
    rw [← hi]
    refine ⟨?_, hzu _⟩
    change birthPoint n i ∈ toLimit n ⁻¹' limitSet n (birthPiece n i)
    exact (preimage_limitSet_self n (birthPiece n i)).symm ▸ hmem
  · intro z
    apply Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    apply ((finite_all_birth_support z).image F).subset
    rintro _ ⟨⟨V, ⟨p, rfl⟩⟩, hz, rfl⟩
    exact ⟨p, hz.1, rfl⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨u _, hu _, inter_subset_right⟩

end TopologyByExample.MisraAllPairs
end
