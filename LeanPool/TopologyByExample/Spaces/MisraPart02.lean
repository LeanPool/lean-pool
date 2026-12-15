/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.SetTheory.Cardinal.Ordinal
public import LeanPool.TopologyByExample.Spaces.MisraPart01
public import LeanPool.TopologyByExample.Theorems.OrdinalCardinalities
public import LeanPool.TopologyByExample.Theorems.Paracompactness

/-!
# Misra's spaces and related constructions (part 2)

Consolidated module combining the following components:
- `MisraSparseLimit`: A nonconstant function on the iterated sparse attachment limit
- `MisraInvariantNeighbourhoods`: Invariant clopen neighbourhoods of non-apex points
- `MisraLimitEnumeration`: The increasing enumeration of nonzero countable limit ordinals
- `MisraSparseMaps`: Continuous maps on the sparse Misra limit
- `MisraSparseUnbounded`: An unbounded real function on the sparse Misra limit
- `MisraSubspace`: Misra's deleted-sheet subspace
- `MisraCardinality`: Cardinalities of Misra's spaces
- `MisraCountableParacompactness`: Countable paracompactness obstructions for Misra's spaces
- `MisraLimitCardinality`: Cardinality of the all-pairs Misra limit
- `MisraLimitProperties`: Initial property analysis of the all-pairs Misra limit
- `MisraLimitClosedStages`: Closed stages in the all-pairs Misra limit

This file was written by Codex (OpenAI's AI model) and Gemini (Google's AI model) working under
the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

/-! ## A nonconstant function on the iterated sparse attachment limit -/

section
open Set Topology

namespace TopologyByExample.MisraSparse
open MisraAttachment

/-- A strand, an edge type, and its ordinal index. -/
abbrev Edge := Option (Bool × OmegaOne) × Bool × OmegaOne

/-- Restore the printed orientation of enumeration edges; successor edges keep their order. -/
noncomputable def printedTargets (e : OmegaOne → OmegaOne) (i : Edge) (s : Bool) : MisraE0 :=
  targets e i (if i.2.1 then s else !s)

/-- The first successor endpoint is the indexed strand point. -/
@[simp] theorem printedTargets_successor_false (e : OmegaOne → OmegaOne)
    (d : Option (Bool × OmegaOne)) (β : OmegaOne) :
    printedTargets e (d, true, β) false = strand d β := rfl

/-- The second successor endpoint is the next strand point. -/
@[simp] theorem printedTargets_successor_true (e : OmegaOne → OmegaOne)
    (d : Option (Bool × OmegaOne)) (β : OmegaOne) :
    printedTargets e (d, true, β) true = strand d (Order.succ β) := rfl

/-- The first enumeration endpoint is indexed by the enumeration value. -/
@[simp] theorem printedTargets_enumeration_false (e : OmegaOne → OmegaOne)
    (d : Option (Bool × OmegaOne)) (β : OmegaOne) :
    printedTargets e (d, false, β) false = strand d (e β) := rfl

/-- The second enumeration endpoint is indexed by the enumeration argument. -/
@[simp] theorem printedTargets_enumeration_true (e : OmegaOne → OmegaOne)
    (d : Option (Bool × OmegaOne)) (β : OmegaOne) :
    printedTargets e (d, false, β) true = strand d β := rfl

/-- A finite attachment layer together with the copies whose strands are used next. -/
structure Layer where
  /-- The old space at this step. -/
  Carrier : Type
  /-- Its topology. -/
  topology : TopologicalSpace Carrier
  /-- Indices of the copies added at this step, or the initial copy. -/
  Copies : Type
  /-- The canonical maps of those copies into the layer. -/
  copyMap : Copies → MisraE0 → Carrier

instance (L : Layer) : TopologicalSpace L.Carrier := L.topology

/-- The initial layer consists of one E₀. -/
def initial : Layer where
  Carrier := MisraE0
  topology := inferInstance
  Copies := Unit
  copyMap _ := id

/-- Attach only along strands in the designated copies of the preceding layer. -/
noncomputable def attachment (e : OmegaOne → OmegaOne) (L : Layer)
    (i : L.Copies × Edge) (s : Bool) : L.Carrier := L.copyMap i.1 (printedTargets e i.2 s)

/-- A successor layer remembers exactly its newly attached copies. -/
noncomputable def next (e : OmegaOne → OmegaOne) (L : Layer) : Layer where
  Carrier := Space (attachment e L)
  topology := inferInstance
  Copies := L.Copies × Edge
  copyMap := copy (attachment e L)

/-- The finite sparse attachment stages. -/
noncomputable def layer (e : OmegaOne → OmegaOne) : ℕ → Layer
  | 0 => initial
  | n + 1 => next e (layer e n)

/-- The canonical bonding map. -/
noncomputable def step (e : OmegaOne → OmegaOne) (n : ℕ) :
    (layer e n).Carrier → (layer e (n + 1)).Carrier := base (attachment e (layer e n))

/-- Continuous functions agreeing on every pair selected for the next attachment. -/
structure Section (e : OmegaOne → OmegaOne) (L : Layer) where
  /-- The function on this layer. -/
  value : L.Carrier → Bool
  /-- Continuity in the layer topology. -/
  continuous_value : Continuous value
  /-- Agreement at the prescribed attachment endpoints. -/
  agrees : ∀ i, value (attachment e L i false) = value (attachment e L i true)

/-- Extend a section constantly over every fresh copy. -/
noncomputable def Section.next {e : OmegaOne → OmegaOne} {L : Layer} (f : Section e L) :
    Section e (next e L) where
  value := extend f.value f.agrees
  continuous_value := continuous_extend f.continuous_value f.agrees
  agrees i := by
    change extend f.value f.agrees (copy (attachment e L) i.1 _) =
      extend f.value f.agrees (copy (attachment e L) i.1 _)
    rfl

/-- Iterate compatible continuous sections. -/
noncomputable def sections {e : OmegaOne → OmegaOne} (f : Section e initial) :
    (n : ℕ) → Section e (layer e n)
  | 0 => f
  | n + 1 => (sections f n).next

/-- Values are retained on the old part at each extension. -/
theorem sections_step {e : OmegaOne → OmegaOne} (f : Section e initial)
    (n : ℕ) (x : (layer e n).Carrier) :
    (sections f (n + 1)).value (step e n x) = (sections f n).value x := rfl

/-- Successive-stage identifications defining the sparse limit. -/
inductive Rel (e : OmegaOne → OmegaOne) :
    (Σ n, (layer e n).Carrier) → (Σ n, (layer e n).Carrier) → Prop
  | step (n : ℕ) (x : (layer e n).Carrier) : Rel e ⟨n, x⟩ ⟨n + 1, MisraSparse.step e n x⟩

/-- The final-topology quotient limit of the sparse stages. -/
def Limit (e : OmegaOne → OmegaOne) := Quot (Rel e)

instance (e : OmegaOne → OmegaOne) : TopologicalSpace (Limit e) :=
  inferInstanceAs (TopologicalSpace (Quot (Rel e)))

/-- A canonical finite-stage map into the sparse limit. -/
def toLimit (e : OmegaOne → OmegaOne) (n : ℕ) (x : (layer e n).Carrier) : Limit e :=
  Quot.mk _ ⟨n, x⟩

/-- Compatible sections descend to the sparse limit. -/
noncomputable def limitFunction {e : OmegaOne → OmegaOne} (f : Section e initial) :
    Limit e → Bool :=
  Quot.lift (fun p : Σ n, (layer e n).Carrier ↦ (sections f p.1).value p.2) (by
    intro a b h
    cases h
    rfl)

/-- The descended function is continuous in the quotient topology. -/
theorem continuous_limitFunction {e : OmegaOne → OmegaOne} (f : Section e initial) :
    Continuous (limitFunction f) := by
  apply continuous_quot_lift
  exact continuous_sigma (fun n ↦ (sections f n).continuous_value)

/-- The descended function retains its initial values. -/
theorem limitFunction_zero {e : OmegaOne → OmegaOne} (f : Section e initial) (x : MisraE0) :
    limitFunction f (toLimit e 0 x) = f.value x := rfl

/-- The sparse pattern admits an initial section separating a cell from an apex. -/
theorem exists_initial_section (e : OmegaOne → OmegaOne) (he : Function.Injective e) :
    ∃ f : Section e initial,
      f.value (MisraE0.cell false ⊥ ⊥) = true ∧ f.value (MisraE0.apex false) = false := by
  classical
  obtain ⟨U, hU, hx, ha, hpair⟩ := exists_invariant_clopen e he
  have hp (i : Edge) : U.boolIndicator (targets e i false) =
      U.boolIndicator (targets e i true) := by
    simp only [Set.boolIndicator, ← hpair i]
  let f : Section e initial := {
    value := U.boolIndicator
    continuous_value := (continuous_boolIndicator_iff_isClopen U).2 hU
    agrees := by
      intro i
      change U.boolIndicator (printedTargets e i.2 false) =
        U.boolIndicator (printedTargets e i.2 true)
      cases h : i.2.2.1
      · simpa [printedTargets, h] using (hp i.2).symm
      · simpa [printedTargets, h] using hp i.2 }
  exact ⟨f, (U.mem_iff_boolIndicator _).1 hx, (U.notMem_iff_boolIndicator _).1 ha⟩

/-- The nonconstant Boolean function survives all sparse attachment stages and the limit. -/
theorem exists_nonconstant_map (e : OmegaOne → OmegaOne) (he : Function.Injective e) :
    ∃ g : Limit e → Bool, Continuous g ∧
      g (toLimit e 0 (MisraE0.cell false ⊥ ⊥)) = true ∧
      g (toLimit e 0 (MisraE0.apex false)) = false := by
  obtain ⟨f, hx, ha⟩ := exists_initial_section e he
  exact ⟨limitFunction f, continuous_limitFunction f, hx, ha⟩

/-- The sparse limit is not preconnected for any injective enumeration parameter. -/
theorem not_preconnectedSpace (e : OmegaOne → OmegaOne) (he : Function.Injective e) :
    ¬PreconnectedSpace (Limit e) := by
  intro h
  let := h
  obtain ⟨g, hg, hx, ha⟩ := exists_nonconstant_map e he
  have hconst := hg.isConst_of_preconnectedSpace
    (toLimit e 0 (MisraE0.cell false ⊥ ⊥)) (toLimit e 0 (MisraE0.apex false))
  rw [hx, ha] at hconst
  cases hconst

/-- In particular, the printed sparse attachment limit cannot be connected. -/
theorem not_connectedSpace (e : OmegaOne → OmegaOne) (he : Function.Injective e) :
    ¬ConnectedSpace (Limit e) := by
  intro h
  exact not_preconnectedSpace e he h.toPreconnectedSpace

instance (e : OmegaOne → OmegaOne) (n : ℕ) : PSpace (layer e n).Carrier := by
  induction n with
  | zero => exact inferInstanceAs (PSpace MisraE0)
  | succ n ih =>
    let := ih
    exact inferInstanceAs (PSpace (Space (attachment e (layer e n))))

instance (e : OmegaOne → OmegaOne) (n : ℕ) : T2Space (layer e n).Carrier := by
  induction n with
  | zero => exact inferInstanceAs (T2Space MisraE0)
  | succ n ih =>
    let := ih
    exact inferInstanceAs (T2Space (Space (attachment e (layer e n))))

instance (e : OmegaOne → OmegaOne) : PSpace (Limit e) :=
  PSpace.of_isQuotientMap (isQuotientMap_quot_mk (r := Rel e))

end TopologyByExample.MisraSparse
end

/-! ## Invariant clopen neighbourhoods of non-apex points -/

section
open Set Topology
namespace TopologyByExample.MisraSparse
open MisraAttachment

/-- Non-apex points have clopen neighbourhoods avoiding apices and invariant under all edges. -/
theorem exists_invariant_neighbourhood (e : OmegaOne → OmegaOne) (he : Function.Injective e)
    (x : MisraE0) (hx : ∀ s, x ≠ MisraE0.apex s) :
    ∃ U : Set MisraE0, IsClopen U ∧ x ∈ U ∧ (∀ s, MisraE0.apex s ∉ U) ∧
      ∀ i, printedTargets e i false ∈ U ↔ printedTargets e i true ∈ U := by
  classical
  let f : Bool → OmegaOne → OmegaOne := fun b ↦ if b then Order.succ else e
  have hf : ∀ b, Function.Injective (f b) := by
    intro b
    cases b
    · exact he
    · exact Order.succ_injective
  have hp {U : Set MisraE0}
      (h : ∀ i : Edge, targets e i false ∈ U ↔ targets e i true ∈ U) :
      ∀ i, printedTargets e i false ∈ U ↔ printedTargets e i true ∈ U := by
    intro i
    cases hi : i.2.1
    · simpa [printedTargets, hi] using (h i).symm
    · simpa [printedTargets, hi] using h i
  cases x with
  | apex s => exact False.elim (hx s rfl)
  | cell s α β =>
    obtain ⟨C, hC, hβ, hCf⟩ := exists_countable_invariant_of_injective f hf β
    let U : Set MisraE0 := MisraE0.cell s α '' C
    have hstrand (d : Option (Bool × OmegaOne)) (γ : OmegaOne) (b : Bool) :
        strand d γ ∈ U ↔ strand d (f b γ) ∈ U := by
      cases d with
      | none => simp [strand, U]
      | some p =>
        rcases p with ⟨t, δ⟩
        simp only [strand, U, mem_image, MisraE0.cell.injEq]
        constructor
        · rintro ⟨ε, hε, hs, hα, rfl⟩
          exact ⟨f b ε, (hCf b ε).2 hε, hs, hα, rfl⟩
        · rintro ⟨ε, hε, hs, hα, hεγ⟩
          exact ⟨γ, (hCf b γ).1 (hεγ ▸ hε), hs, hα, rfl⟩
    refine ⟨U, MisraE0.isClopen_cell_image s α hC, ⟨β, hβ, rfl⟩,
      fun t ↦ by simp [U], hp ?_⟩
    intro i
    simpa only [targets, Bool.false_eq_true, ite_false, ite_true, f, ite_apply] using
      hstrand i.1 i.2.2 i.2.1
  | row α =>
    obtain ⟨C, hC, hα, hCf⟩ := exists_countable_invariant_of_injective f hf α
    let : Countable C := hC.to_subtype
    let U : Set MisraE0 := ⋃ γ : C, MisraE0.rowNhd γ
    have hclosed : IsClosed U := by
      apply isOpen_compl_iff.1
      simpa only [U, compl_iUnion] using
        PSpace.isOpen_iInter (fun γ : C ↦ (MisraE0.rowNhd γ)ᶜ)
          (fun γ ↦ (MisraE0.isClosed_rowNhd γ).isOpen_compl)
    have hrow (γ : OmegaOne) : MisraE0.row γ ∈ U ↔ γ ∈ C := by
      simp [U, MisraE0.rowNhd]
    have hcell (s : Bool) (γ δ : OmegaOne) : MisraE0.cell s γ δ ∈ U ↔ γ ∈ C := by
      cases s <;> simp [U, MisraE0.rowNhd]
    refine ⟨U, ⟨hclosed, isOpen_iUnion (fun γ : C ↦ MisraE0.isOpen_rowNhd γ)⟩,
      (hrow α).2 hα, fun s ↦ by simp [U, MisraE0.rowNhd], hp ?_⟩
    rintro ⟨d, b, β⟩
    cases d with
    | none =>
      simpa [targets, strand, f, ite_apply] using
        (hrow β).trans ((hCf b β).symm.trans (hrow (f b β)).symm)
    | some p =>
      rcases p with ⟨s, γ⟩
      simp [targets, strand, hcell]

end TopologyByExample.MisraSparse
end

/-! ## The increasing enumeration of nonzero countable limit ordinals -/

section
open Set Order
open scoped Ordinal

namespace TopologyByExample.MisraSparse
open MisraAttachment

/-- The ordinal formula for the increasing enumeration of nonzero limit ordinals. -/
noncomputable def limitOrdinal (α : Ordinal) : Ordinal := ω * (1 + α)

/-- The formula preserves countability. -/
theorem limitOrdinal_lt_omega_one {α : Ordinal} (hα : α < ω₁) : limitOrdinal α < ω₁ := by
  apply Ordinal.isPrincipal_mul_omega 1 Ordinal.omega0_lt_omega_one
  exact Ordinal.isPrincipal_add_omega 1
    (lt_trans Ordinal.one_lt_omega0 Ordinal.omega0_lt_omega_one) hα

/-- The formula is strictly increasing. -/
theorem strictMono_limitOrdinal : StrictMono limitOrdinal := by
  intro α β h
  exact mul_lt_mul_of_pos_left ((add_lt_add_iff_left 1).2 h) Ordinal.omega0_pos

/-- Each value is a nonzero limit ordinal. -/
theorem isSuccLimit_limitOrdinal (α : Ordinal) : IsSuccLimit (limitOrdinal α) := by
  apply Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0
  exact lt_of_lt_of_le (show (0 : Ordinal) < 1 from zero_lt_one) le_self_add

/-- Every nonzero limit ordinal occurs in the formula. -/
theorem exists_limitOrdinal_eq {γ : Ordinal} (hγ : IsSuccLimit γ) :
    ∃ α, limitOrdinal α = γ := by
  obtain ⟨δ, hδ⟩ := Ordinal.isSuccPrelimit_iff_omega0_dvd.1 hγ.isSuccPrelimit
  have hδpos : 0 < δ := by
    apply pos_iff_ne_zero.2
    intro h
    subst δ
    simp only [mul_zero] at hδ
    exact hγ.ne_bot hδ
  refine ⟨δ - 1, ?_⟩
  dsimp [limitOrdinal]
  rw [Ordinal.add_sub_cancel_of_le (one_le_iff_pos.2 hδpos)]
  exact hδ.symm

/-- The source enumeration, using the convention that limit ordinals are nonzero. -/
noncomputable def limitEnumeration (x : OmegaOne) : OmegaOne :=
  OmegaOne.mk ⟨limitOrdinal (OmegaOne.toOrd x),
    limitOrdinal_lt_omega_one (OmegaOne.toOrd_lt_omega_one x)⟩

/-- The small-type enumeration has the stated ordinal value. -/
theorem toOrd_limitEnumeration (x : OmegaOne) :
    OmegaOne.toOrd (limitEnumeration x) = limitOrdinal (OmegaOne.toOrd x) :=
  OmegaOne.toOrd_mk _

/-- The source enumeration is strictly increasing. -/
theorem strictMono_limitEnumeration : StrictMono limitEnumeration := by
  intro x y h
  apply OmegaOne.toOrd_lt_toOrd.1
  rw [toOrd_limitEnumeration, toOrd_limitEnumeration]
  exact strictMono_limitOrdinal (OmegaOne.toOrd_strictMono h)

/-- In particular the source enumeration is an admissible injective parameter. -/
theorem injective_limitEnumeration : Function.Injective limitEnumeration :=
  strictMono_limitEnumeration.injective

/-- The ordinal index does not exceed its enumerated limit ordinal. -/
theorem le_limitOrdinal (α : Ordinal) : α ≤ limitOrdinal α :=
  le_add_self.trans (Ordinal.le_mul_right (1 + α) Ordinal.omega0_pos)

/-- The range consists exactly of the nonzero countable limit ordinals. -/
theorem range_limitEnumeration :
    range limitEnumeration = {x | IsSuccLimit (OmegaOne.toOrd x)} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [mem_ofPred_eq, toOrd_limitEnumeration]
    exact isSuccLimit_limitOrdinal _
  · intro hx
    obtain ⟨α, hα⟩ := exists_limitOrdinal_eq hx
    have hcount : α < ω₁ :=
      (le_limitOrdinal α).trans_lt (hα ▸ OmegaOne.toOrd_lt_omega_one x)
    refine ⟨OmegaOne.mk ⟨α, hcount⟩, OmegaOne.toOrd_injective ?_⟩
    rw [toOrd_limitEnumeration, OmegaOne.toOrd_mk]
    exact hα

/-- The enumeration is increasing and covers exactly the nonzero countable limit ordinals. -/
theorem increasing_limitEnumeration :
    StrictMono limitEnumeration ∧
      range limitEnumeration = {x | IsSuccLimit (OmegaOne.toOrd x)} :=
  ⟨strictMono_limitEnumeration, range_limitEnumeration⟩

/-- The inverse enumeration assigns each nonzero countable limit its unique index. -/
noncomputable def limitIndex (x : {x : OmegaOne | IsSuccLimit (OmegaOne.toOrd x)}) : OmegaOne :=
  Function.invFun limitEnumeration x

/-- Evaluating the enumeration at its inverse index recovers the limit ordinal. -/
theorem limitEnumeration_limitIndex
    (x : {x : OmegaOne | IsSuccLimit (OmegaOne.toOrd x)}) :
    limitEnumeration (limitIndex x) = x := by
  have hx : (x : OmegaOne) ∈ range limitEnumeration := by
    rw [range_limitEnumeration]
    exact x.property
  obtain ⟨y, hy⟩ := hx
  change limitEnumeration (Function.invFun limitEnumeration (x : OmegaOne)) = x
  rw [← hy]
  exact Function.apply_invFun_apply

/-- Taking the inverse index recovers the original argument. -/
theorem limitIndex_limitEnumeration (x : OmegaOne) :
    limitIndex ⟨limitEnumeration x, by
      change IsSuccLimit (OmegaOne.toOrd (limitEnumeration x))
      rw [toOrd_limitEnumeration]
      exact isSuccLimit_limitOrdinal _⟩ = x :=
  Function.leftInverse_invFun injective_limitEnumeration x

/-- With the inverse index, an enumeration edge is exactly the source's ordered pair. -/
theorem printedTargets_limitIndex (d : Option (Bool × OmegaOne))
    (γ : {x : OmegaOne | IsSuccLimit (OmegaOne.toOrd x)}) :
    printedTargets limitEnumeration (d, false, limitIndex γ) false = strand d γ ∧
      printedTargets limitEnumeration (d, false, limitIndex γ) true = strand d (limitIndex γ) := by
  simp only [printedTargets_enumeration_false, printedTargets_enumeration_true,
    limitEnumeration_limitIndex, and_self]

/-- The sparse limit using the increasing enumeration of nonzero countable limit ordinals. -/
abbrev EnumeratedLimit := Limit limitEnumeration

/-- The concrete enumerated limit is disconnected. -/
theorem not_connectedSpace_enumerated : ¬ConnectedSpace EnumeratedLimit :=
  not_connectedSpace limitEnumeration injective_limitEnumeration

end TopologyByExample.MisraSparse
end

/-! ## Continuous maps on the sparse Misra limit -/

section
open Set Topology
namespace TopologyByExample.MisraSparse
open MisraAttachment

/-- Continuous functions agreeing on every pair selected for the next attachment. -/
structure MapSection (Y : Type*) [TopologicalSpace Y]
    (e : OmegaOne → OmegaOne) (L : Layer) where
  /-- The function on this layer. -/
  value : L.Carrier → Y
  /-- Continuity in the layer topology. -/
  continuous_value : Continuous value
  /-- Agreement at the prescribed attachment endpoints. -/
  agrees : ∀ i, value (attachment e L i false) = value (attachment e L i true)

variable {Y : Type*} [TopologicalSpace Y]

/-- Extend a section constantly over every fresh copy. -/
noncomputable def MapSection.next {e : OmegaOne → OmegaOne} {L : Layer} (f : MapSection Y e L) :
    MapSection Y e (next e L) where
  value := extend f.value f.agrees
  continuous_value := continuous_extend f.continuous_value f.agrees
  agrees i := by
    change extend f.value f.agrees (copy (attachment e L) i.1 _) =
      extend f.value f.agrees (copy (attachment e L) i.1 _)
    rfl

/-- Iterate compatible continuous sections. -/
noncomputable def mapSections {e : OmegaOne → OmegaOne} (f : MapSection Y e initial) :
    (n : ℕ) → MapSection Y e (layer e n)
  | 0 => f
  | n + 1 => (mapSections f n).next

/-- Values are retained on the old part at each extension. -/
theorem mapSections_step {e : OmegaOne → OmegaOne} (f : MapSection Y e initial)
    (n : ℕ) (x : (layer e n).Carrier) :
    (mapSections f (n + 1)).value (step e n x) = (mapSections f n).value x := rfl

/-- Compatible sections descend to the sparse limit. -/
noncomputable def limitMap {e : OmegaOne → OmegaOne} (f : MapSection Y e initial) :
    Limit e → Y :=
  Quot.lift (fun p : Σ n, (layer e n).Carrier ↦ (mapSections f p.1).value p.2) (by
    intro a b h
    cases h
    rfl)

/-- The descended function is continuous in the quotient topology. -/
theorem continuous_limitMap {e : OmegaOne → OmegaOne} (f : MapSection Y e initial) :
    Continuous (limitMap f) := by
  apply continuous_quot_lift
  exact continuous_sigma (fun n ↦ (mapSections f n).continuous_value)

/-- The descended function retains its initial values. -/
theorem limitMap_zero {e : OmegaOne → OmegaOne} (f : MapSection Y e initial) (x : MisraE0) :
    limitMap f (toLimit e 0 x) = f.value x := rfl

end TopologyByExample.MisraSparse
end

/-! ## An unbounded real function on the sparse Misra limit -/

section
open Set Topology
namespace TopologyByExample.MisraSparse
open MisraAttachment

/-- Functions supported on countably many isolated cells of E₀ are continuous. -/
theorem continuous_of_countable_cell_support (g : MisraE0 → ℝ)
    {S : Set MisraE0} (hS : S.Countable)
    (hcell : ∀ x ∈ S, ∃ s α β, x = MisraE0.cell s α β)
    (hg : ∀ x ∉ S, g x = 0) : Continuous g := by
  apply continuous_iff_continuousAt.2
  intro x
  by_cases hx : x ∈ S
  · obtain ⟨s, α, β, rfl⟩ := hcell x hx
    apply Filter.EventuallyEq.continuousAt (y := g (MisraE0.cell s α β))
    filter_upwards [(MisraE0.isOpen_singleton_cell s α β).mem_nhds (mem_singleton _)] with y hy
    exact congrArg g (mem_singleton_iff.1 hy)
  · apply Filter.EventuallyEq.continuousAt (y := (0 : ℝ))
    filter_upwards [(PSpace.isClosed_of_countable hS).isOpen_compl.mem_nhds hx] with y hy
    exact hg y hy

/-- An initial continuous section takes arbitrarily large natural-number values. -/
theorem exists_unbounded_initial_section (e : OmegaOne → OmegaOne) (he : Function.Injective e) :
    ∃ f : MapSection ℝ e initial, ∀ n : ℕ, ∃ x : MisraE0, f.value x = n := by
  classical
  let r := Infinite.natEmbedding OmegaOne
  let edges : Bool → OmegaOne → OmegaOne := fun b ↦ if b then Order.succ else e
  have hedges : ∀ b, Function.Injective (edges b) := by
    intro b
    cases b
    · exact he
    · exact Order.succ_injective
  obtain ⟨C, hC, h₀, hCf⟩ := exists_countable_invariant_of_injective edges hedges ⊥
  let S : Set MisraE0 := (fun p : OmegaOne × OmegaOne ↦ MisraE0.cell false p.1 p.2) ''
    (range r ×ˢ C)
  let g : MisraE0 → ℝ
    | .cell s α β => if s = false ∧ α ∈ range r ∧ β ∈ C then (Function.invFun r α : ℕ) else 0
    | _ => 0
  have hg : Continuous g := by
    apply continuous_of_countable_cell_support g
      (((countable_range r).prod hC).image _) (S := S)
    · rintro x ⟨⟨α, β⟩, _, rfl⟩
      exact ⟨false, α, β, rfl⟩
    · intro x hx
      cases x with
      | apex s => rfl
      | row α => rfl
      | cell s α β =>
        have hh : ¬(s = false ∧ α ∈ range r ∧ β ∈ C) := by
          rintro ⟨rfl, hα, hβ⟩
          exact hx ⟨(α, β), ⟨hα, hβ⟩, rfl⟩
        simp only [g, ite_eq_right hh]
  have hp (i : Edge) : g (targets e i false) = g (targets e i true) := by
    rcases i with ⟨d, b, β⟩
    have hc := hCf b β
    cases d with
    | none => rfl
    | some p =>
      rcases p with ⟨s, α⟩
      cases b <;> simp_all [targets, strand, g, edges]
  let f : MapSection ℝ e initial := {
    value := g
    continuous_value := hg
    agrees := by
      intro i
      change g (printedTargets e i.2 false) = g (printedTargets e i.2 true)
      cases h : i.2.2.1
      · simpa [printedTargets, h] using (hp i.2).symm
      · simpa [printedTargets, h] using hp i.2 }
  refine ⟨f, fun n ↦ ⟨MisraE0.cell false (r n) ⊥, ?_⟩⟩
  change g (MisraE0.cell false (r n) ⊥) = n
  simp [g, h₀, Function.leftInverse_invFun r.injective n]

/-- A continuous real function on the sparse limit takes every natural-number value. -/
theorem exists_unbounded_map (e : OmegaOne → OmegaOne) (he : Function.Injective e) :
    ∃ g : Limit e → ℝ, Continuous g ∧ ∀ n : ℕ, ∃ x, g x = n := by
  obtain ⟨f, hf⟩ := exists_unbounded_initial_section e he
  refine ⟨limitMap f, continuous_limitMap f, fun n ↦ ?_⟩
  obtain ⟨x, hx⟩ := hf n
  exact ⟨toLimit e 0 x, hx⟩

/-- The sparse limit is not pseudocompact. -/
theorem not_pseudocompactSpace (e : OmegaOne → OmegaOne) (he : Function.Injective e) :
    ¬PseudocompactSpace (Limit e) := by
  intro h
  let := h
  obtain ⟨g, hg, hvalues⟩ := exists_unbounded_map e he
  obtain ⟨b, hb⟩ := (PseudocompactSpace.bddAbove_and_bddBelow_range ⟨g, hg⟩).1
  obtain ⟨n, hn⟩ := exists_nat_gt b
  obtain ⟨x, hx⟩ := hvalues n
  exact hn.not_ge (hb ⟨x, hx⟩)

end TopologyByExample.MisraSparse
end

/-! ## Misra's deleted-sheet subspace -/

section
open Set Topology TopologicalSpace

namespace TopologyByExample

/-- Keep one apex, its sheet of cells, and all row points. -/
def MisraE0.keep : MisraE0 → Prop
  | .apex s => s = false
  | .row _ => True
  | .cell s _ _ => s = false

/-- The retained points form a closed subset of E₀. -/
theorem MisraE0.isClosed_keep : IsClosed {x : MisraE0 | x.keep} := by
  have heq : {x : MisraE0 | x.keep}ᶜ = MisraE0.apexPart true univ := by
    ext x
    cases x with
    | apex s => cases s <;> simp [MisraE0.keep, MisraE0.apexPart]
    | row α => simp [MisraE0.keep, MisraE0.apexPart]
    | cell s α β => cases s <;> simp [MisraE0.keep, MisraE0.apexPart]
  apply isOpen_compl_iff.1
  rw [heq]
  exact MisraE0.isOpen_apexPart isOpen_univ (mem_univ _)

/-- The subspace obtained by deleting the second apex and its sheet of cells. -/
def MisraSubspace := {x : MisraE0 // x.keep}

namespace MisraSubspace

instance : TopologicalSpace MisraSubspace := inferInstanceAs (TopologicalSpace (Subtype _))
instance : T2Space MisraSubspace := inferInstanceAs (T2Space (Subtype _))
instance : PSpace MisraSubspace := PSpace.of_isInducing
  (f := (Subtype.val : MisraSubspace → MisraE0)) ⟨rfl⟩
instance : Nonempty MisraSubspace := ⟨⟨MisraE0.apex false, rfl⟩⟩

/-- At most one point of the subspace is an apex. -/
theorem ne_apex_of_ne {x y : MisraSubspace} (hxy : x ≠ y) :
    (∀ s, x.val ≠ MisraE0.apex s) ∨ (∀ s, y.val ≠ MisraE0.apex s) := by
  classical
  by_cases hx : ∀ s, x.val ≠ MisraE0.apex s
  · exact Or.inl hx
  · right
    push Not at hx
    obtain ⟨s, hs⟩ := hx
    have hsfalse : s = false := by simpa only [hs, MisraE0.keep] using x.property
    intro t ht
    have htfalse : t = false := by simpa only [ht, MisraE0.keep] using y.property
    exact hxy (Subtype.ext (hs.trans ((congrArg MisraE0.apex
      (hsfalse.trans htfalse.symm)).trans ht.symm)))

/-- A non-apex point can be separated from any distinct point by a clopen set. -/
theorem exists_clopen_separating {x y : MisraSubspace} (hxy : x ≠ y)
    (hx : ∀ s, x.val ≠ MisraE0.apex s) :
    ∃ V : Set MisraSubspace, IsClopen V ∧ x ∈ V ∧ y ∉ V := by
  obtain ⟨U, hU, hxU, hsub⟩ := MisraE0.exists_isClopen_subset_of_ne_apex hx
    (isClosed_singleton.isOpen_compl : IsOpen ({y.val}ᶜ : Set MisraE0))
    (show x.val ∈ ({y.val}ᶜ : Set MisraE0) from fun h ↦ hxy (Subtype.ext h))
  exact ⟨Subtype.val ⁻¹' U, hU.preimage continuous_subtype_val, hxU,
    fun hyU ↦ hsub hyU rfl⟩

instance : T25Space MisraSubspace where
  t2_5 x y hxy := by
    have hsep : ∃ V : Set MisraSubspace, IsClopen V ∧ x ∈ V ∧ y ∉ V := by
      rcases ne_apex_of_ne hxy with hx | hy
      · exact exists_clopen_separating hxy hx
      · obtain ⟨V, hV, hyV, hxV⟩ := exists_clopen_separating hxy.symm hy
        exact ⟨Vᶜ, hV.compl, hxV, by simpa using hyV⟩
    obtain ⟨V, hV, hxV, hyV⟩ := hsep
    apply ((𝓝 x).basis_sets.lift'_closure.disjoint_iff (𝓝 y).basis_sets.lift'_closure).2
    refine ⟨V, hV.isOpen.mem_nhds hxV, Vᶜ, hV.isClosed.isOpen_compl.mem_nhds hyV, ?_⟩
    change Disjoint (closure V) (closure Vᶜ)
    rw [hV.isClosed.closure_eq, hV.isOpen.isClosed_compl.closure_eq]
    exact disjoint_compl_right

/-- Clopen sets separate every two distinct retained points. -/
instance : TotallySeparatedSpace MisraSubspace := by
  apply totallySeparatedSpace_iff_exists_isClopen.2
  intro x y hxy
  rcases ne_apex_of_ne hxy with hx | hy
  · exact exists_clopen_separating hxy hx
  · obtain ⟨V, hV, hyV, hxV⟩ := exists_clopen_separating hxy.symm hy
    exact ⟨Vᶜ, hV.compl, hxV, by simpa using hyV⟩

/-- The retained apex. -/
def apex : MisraSubspace := ⟨MisraE0.apex false, rfl⟩

/-- A retained row point. -/
def row (α : OmegaOne) : MisraSubspace := ⟨MisraE0.row α, trivial⟩

/-- A retained isolated cell. -/
def cell (α β : OmegaOne) : MisraSubspace := ⟨MisraE0.cell false α β, rfl⟩

/-- A row-large ambient set accumulates at the row point even after deleting the other sheet. -/
theorem row_mem_closure_preimage {U : Set MisraE0} {α : OmegaOne}
    (hU : MisraE0.RowLarge U false α) :
    row α ∈ closure ((Subtype.val : MisraSubspace → MisraE0) ⁻¹' U) := by
  apply mem_closure_iff.2
  intro V hV hαV
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
  have hrow : MisraE0.row α ∈ W := hαV
  obtain ⟨β, hβU, hβW⟩ := hU.exists_mem_inter (hW.1 α hrow false)
  exact ⟨cell α β, hβW, hβU⟩

/-- A row-large set has the corresponding row point in the interior of its relative closure. -/
theorem row_mem_interior_closure_preimage {U : Set MisraE0} {α : OmegaOne}
    (hU : MisraE0.RowLarge U false α) :
    row α ∈ interior (closure ((Subtype.val : MisraSubspace → MisraE0) ⁻¹' U)) := by
  let C : Set OmegaOne := {β | MisraE0.cell false α β ∉ U}
  let V : Set MisraSubspace := Subtype.val ⁻¹' MisraE0.rowTail α C
  have hV : IsOpen V := (MisraE0.isOpen_rowTail α hU).preimage continuous_subtype_val
  apply mem_interior_iff_mem_nhds.2
  refine Filter.mem_of_superset (hV.mem_nhds ?_) ?_
  · change MisraE0.row α ∈ MisraE0.rowTail α C
    simp [MisraE0.rowTail]
  · intro x hx
    obtain ⟨x, hxkeep⟩ := x
    cases x with
    | apex s =>
      change MisraE0.apex s ∈ MisraE0.rowTail α C at hx
      simp [MisraE0.rowTail] at hx
    | row γ =>
      change MisraE0.row γ ∈ MisraE0.rowTail α C at hx
      have hγα : γ = α := by simpa [V, MisraE0.rowTail] using hx
      subst γ
      exact row_mem_closure_preimage hU
    | cell s γ β =>
      change MisraE0.cell s γ β ∈ MisraE0.rowTail α C at hx
      have hs : s = false := hxkeep
      subst s
      have hcell : γ = α ∧ β ∉ C := by
        simpa [V, MisraE0.rowTail, and_comm] using hx
      obtain ⟨rfl, hβ⟩ := hcell
      apply subset_closure
      change MisraE0.cell false γ β ∈ U
      simpa only [C, mem_ofPred_eq, not_not] using hβ

/-- Every apex neighbourhood has high row points in the interior of its closure. -/
theorem exists_tail_rows_interior_closure {V : Set MisraSubspace}
    (hV : IsOpen V) (haV : apex ∈ V) :
    ∃ δ : OmegaOne, ∀ α, δ < α → row α ∈ interior (closure V) := by
  obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.1 hV
  have haU : MisraE0.apex false ∈ U := haV
  obtain ⟨δ, hδ⟩ := hU.2 false haU
  exact ⟨δ, fun α hα ↦ row_mem_interior_closure_preimage (hδ α hα)⟩

/-- The deleted-sheet subspace is not semiregular. -/
theorem not_semiregularSpace : ¬SemiregularSpace MisraSubspace := by
  intro h
  let U : Set MisraSubspace := Subtype.val ⁻¹' MisraE0.apexPart false univ
  have hU : IsOpen U :=
    (MisraE0.isOpen_apexPart isOpen_univ (mem_univ _)).preimage continuous_subtype_val
  have haU : apex ∈ U := rfl
  obtain ⟨V, hV, haV, hVU⟩ :=
    (semiregularSpace_iff_isRegularOpen.1 h).exists_subset_of_mem_open haU hU
  obtain ⟨δ, hδ⟩ := exists_tail_rows_interior_closure hV.isOpen haV
  obtain ⟨α, hα⟩ := exists_gt δ
  have hr : row α ∈ V := hV ▸ hδ α hα
  exact hVU hr

end MisraSubspace
end TopologyByExample
end

/-! ## Cardinalities of Misra's spaces -/

section
open Cardinal

namespace TopologyByExample

/-- Misra's two-sheet space has cardinality aleph one. -/
theorem MisraE0.cardinality : #MisraE0 = aleph 1 := by
  let f : MisraE0 → OmegaOne × OmegaOne × (Bool ⊕ Option Bool)
    | .apex s => (⊥, ⊥, Sum.inl s)
    | .row α => (α, ⊥, Sum.inr none)
    | .cell s α β => (α, β, Sum.inr (some s))
  have hf : Function.Injective f := by
    intro x y h
    cases x <;> cases y <;> simp_all [f]
  apply le_antisymm
  · calc
      #MisraE0 ≤ #(OmegaOne × OmegaOne × (Bool ⊕ Option Bool)) := mk_le_of_injective hf
      _ ≤ aleph 1 * (aleph 1 * aleph0) := by
        simp only [mk_prod, lift_id, OrdinalCardinalities.omegaOne]
        exact mul_le_mul' le_rfl (mul_le_mul' le_rfl mk_le_aleph0)
      _ = aleph 1 := by
        rw [mul_eq_left (aleph0_le_aleph _) (aleph0_le_aleph _) aleph0_ne_zero]
        exact mul_eq_self (aleph0_le_aleph _)
  · rw [← OrdinalCardinalities.omegaOne]
    exact mk_le_of_injective (f := MisraE0.row) (by intro a b h; cases h; rfl)

/-- The deleted-sheet subspace still has cardinality aleph one. -/
theorem MisraSubspace.cardinality : #MisraSubspace = aleph 1 := by
  apply le_antisymm
  · exact (mk_le_of_injective (Subtype.val_injective (p := MisraE0.keep))).trans_eq
      MisraE0.cardinality
  · rw [← OrdinalCardinalities.omegaOne]
    apply mk_le_of_injective (f := MisraSubspace.row)
    intro a b h
    exact MisraE0.row.inj (congrArg Subtype.val h)

end TopologyByExample
end

/-! ## Countable paracompactness obstructions for Misra's spaces -/

section
open Set Cardinal Topology
namespace TopologyByExample

/-- An uncountable closed discrete row whose open enlargements accumulate at a fixed point
obstructs countable paracompactness. -/
theorem not_countablyParacompactSpace_of_uncountable_rows
    {X : Type*} [TopologicalSpace X] (r : OmegaOne → X) (a : X)
    (hc : ∀ A : Set OmegaOne, IsClosed (r '' A))
    (ha : ∀ U : Set X, IsOpen U → ¬(r ⁻¹' U).Countable → a ∈ closure U)
    (hr : Function.Injective r) : ¬CountablyParacompactSpace X := by
  classical
  have he : #(ℕ × OmegaOne) = #OmegaOne := by
    rw [mk_prod, lift_id, lift_id, mk_nat, OrdinalCardinalities.omegaOne, mul_comm]
    exact mul_eq_left (aleph0_le_aleph _) (aleph0_le_aleph _) aleph0_ne_zero
  let e : OmegaOne ≃ ℕ × OmegaOne := (Classical.choice (Cardinal.eq.mp he)).symm
  let F : ℕ → Set X := fun n ↦ r '' {α | n ≤ (e α).1}
  have hFc : ∀ n, IsClosed (F n) := fun n ↦ hc _
  have hFa : Antitone F := by
    intro n m hnm
    exact image_mono (fun α hα ↦ hnm.trans hα)
  have hFe : ⋂ n, F n = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    intro x hx
    obtain ⟨α, _, rfl⟩ := mem_iInter.1 hx 0
    obtain ⟨β, hβ, heq⟩ := mem_iInter.1 hx ((e α).1 + 1)
    have : β = α := hr heq
    subst β
    exact Nat.not_succ_le_self _ hβ
  intro h
  let := h
  obtain ⟨G, hGo, hFG, _, hGe⟩ :=
    CountablyParacompactSpace.exists_open_iInter_closure_eq_empty hFc hFa hFe
  have hag : a ∈ ⋂ n, closure (G n) := by
    apply mem_iInter.2
    intro n
    apply ha _ (hGo n)
    intro hcount
    have hi : Function.Injective (fun β : OmegaOne ↦ e.symm (n, β)) := by
      intro β γ hβγ
      exact (Prod.mk.inj (e.symm.injective hβγ)).2
    have hsub : range (fun β : OmegaOne ↦ e.symm (n, β)) ⊆ r ⁻¹' G n := by
      rintro _ ⟨β, rfl⟩
      apply hFG n
      exact ⟨e.symm (n, β), by simp, rfl⟩
    have hcr := hcount.mono hsub
    exact not_countable_univ (countable_of_injective_of_countable_image hi.injOn
      (by simpa using hcr))
  rw [hGe] at hag
  exact hag

namespace MisraE0

/-- Every subset consisting of row points is closed. -/
theorem isClosed_row_image (A : Set OmegaOne) : IsClosed (row '' A) := by
  apply isOpen_compl_iff.1
  constructor
  · intro α _ s
    have he : {β | cell s α β ∉ (row '' A)ᶜ} = ∅ := by
      ext β
      simp
    change {β | cell s α β ∉ (row '' A)ᶜ}.Countable
    rw [he]
    exact countable_empty
  · intro s _
    refine ⟨⊥, fun α _ ↦ ?_⟩
    have he : {β | cell s α β ∉ (row '' A)ᶜ} = ∅ := by
      ext β
      simp
    change {β | cell s α β ∉ (row '' A)ᶜ}.Countable
    rw [he]
    exact countable_empty

/-- An open set containing uncountably many row points accumulates at either apex. -/
theorem apex_mem_closure_of_uncountable_rows {U : Set MisraE0} (hU : IsOpen U)
    (hunc : ¬(row ⁻¹' U).Countable) (s : Bool) : apex s ∈ closure U := by
  apply mem_closure_iff.2
  intro V hV hs
  obtain ⟨δ, hδ⟩ := hV.2 s hs
  have hex : ∃ α, row α ∈ U ∧ δ < α := by
    by_contra! hn
    exact hunc ((OmegaOne.countable_Iic δ).mono (fun α hα ↦ hn α hα))
  obtain ⟨α, hα, hδα⟩ := hex
  obtain ⟨β, hβU, hβV⟩ := (hU.1 α hα s).exists_mem_inter (hδ α hδα)
  exact ⟨cell s α β, hβV, hβU⟩

/-- Misra's E₀ is not countably paracompact. -/
theorem not_countablyParacompactSpace : ¬CountablyParacompactSpace MisraE0 :=
  not_countablyParacompactSpace_of_uncountable_rows row (apex false) isClosed_row_image
    (fun _ hU hunc ↦ apex_mem_closure_of_uncountable_rows hU hunc false)
    (fun _ _ h ↦ row.inj h)

end MisraE0

namespace MisraSubspace

/-- All subsets of the retained row points are closed. -/
theorem isClosed_row_image (A : Set OmegaOne) : IsClosed (row '' A) := by
  have he : row '' A = (Subtype.val : MisraSubspace → MisraE0) ⁻¹' (MisraE0.row '' A) := by
    ext x
    constructor
    · rintro ⟨α, hα, rfl⟩
      exact ⟨α, hα, rfl⟩
    · rintro ⟨α, hα, hx⟩
      exact ⟨α, hα, Subtype.ext hx⟩
  rw [he]
  exact (MisraE0.isClosed_row_image A).preimage continuous_subtype_val

/-- An open set with uncountably many row points accumulates at the retained apex. -/
theorem apex_mem_closure_of_uncountable_rows {U : Set MisraSubspace} (hU : IsOpen U)
    (hunc : ¬(row ⁻¹' U).Countable) : apex ∈ closure U := by
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hU
  apply mem_closure_iff.2
  intro V hV ha
  obtain ⟨Z, hZ, rfl⟩ := isOpen_induced_iff.1 hV
  obtain ⟨δ, hδ⟩ := hZ.2 false ha
  have hex : ∃ α, row α ∈ (Subtype.val : MisraSubspace → MisraE0) ⁻¹' W ∧ δ < α := by
    by_contra! hn
    exact hunc ((OmegaOne.countable_Iic δ).mono (fun α hα ↦ hn α hα))
  obtain ⟨α, hα, hδα⟩ := hex
  obtain ⟨β, hβW, hβZ⟩ := (hW.1 α hα false).exists_mem_inter (hδ α hδα)
  exact ⟨cell α β, hβZ, hβW⟩

/-- The deleted-sheet subspace is not countably paracompact. -/
theorem not_countablyParacompactSpace : ¬CountablyParacompactSpace MisraSubspace :=
  not_countablyParacompactSpace_of_uncountable_rows row apex isClosed_row_image
    (fun _ hU hunc ↦ apex_mem_closure_of_uncountable_rows hU hunc)
    (fun _ _ h ↦ MisraE0.row.inj (congrArg Subtype.val h))

end MisraSubspace
end TopologyByExample
end

/-! ## Cardinality of the all-pairs Misra limit -/

section
open Cardinal

namespace TopologyByExample.MisraAllPairs
open MisraAttachment

/-- Every finite all-pairs stage has cardinality aleph one. -/
theorem cardinality_stage (n : ℕ) : #(Stage n) = aleph 1 := by
  induction n with
  | zero => exact MisraE0.cardinality
  | succ n ih =>
    apply le_antisymm
    · have hq := mk_le_of_surjective (Quot.exists_rep (r := MisraAttachment.Rel
        (allPairs (X := Stage n))))
      calc
        #(Stage (n + 1)) ≤ #(Stage n ⊕ (Σ _ : Stage n × Stage n, MisraE0)) := hq
        _ = aleph 1 := by
          rw [mk_sum, lift_id, lift_id,
            mk_congr (Equiv.sigmaEquivProd (Stage n × Stage n) MisraE0)]
          simp only [mk_prod, lift_id, ih, MisraE0.cardinality]
          rw [mul_eq_self (aleph0_le_aleph _), mul_eq_self (aleph0_le_aleph _),
            add_eq_self (aleph0_le_aleph _)]
    · rw [← ih]
      exact mk_le_of_injective (isClosedEmbedding_step n).injective

/-- The all-pairs direct limit has cardinality aleph one. -/
theorem cardinality_limit : #Limit = aleph 1 := by
  apply le_antisymm
  · calc
      #Limit ≤ #(Σ n, Stage n) := mk_le_of_surjective (Quot.exists_rep (r := Rel))
      _ = aleph 1 := by
        rw [mk_sigma]
        simp only [cardinality_stage]
        rw [sum_const, mk_nat, mul_comm]
        simp only [lift_id]
        exact mul_eq_left (aleph0_le_aleph _) (aleph0_le_aleph _) aleph0_ne_zero
  · rw [← MisraE0.cardinality]
    exact mk_le_of_injective toLimit_zero_injective

end TopologyByExample.MisraAllPairs
end

/-! ## Initial property analysis of the all-pairs Misra limit -/

section
open Set Cardinal Topology

namespace TopologyByExample.MisraAllPairs

/-- The embedded initial E₀ prevents Urysohn separation in the limit. -/
theorem not_t25Space : ¬T25Space Limit := by
  intro h
  let := h
  exact MisraE0.not_t25Space (isEmbedding_toLimit 0).t25Space

/-- A countably compact T₁ P-space is finite, whereas this limit has cardinality aleph one. -/
theorem not_countablyCompactSpace : ¬CountablyCompactSpace Limit := by
  intro h
  let := h
  let := PSpace.finite_of_countablyCompactSpace (X := Limit)
  have hc : #Limit ≤ aleph0 := mk_le_aleph0
  rw [cardinality_limit] at hc
  exact aleph0_lt_aleph_one.not_ge hc

/-- The singletons of an initial row extend to an uncountable family of disjoint open sets. -/
theorem not_countableChainCondition :
    ¬∀ S : Set (Set Limit), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
      S.PairwiseDisjoint id → S.Countable := by
  let U : OmegaOne → Set Limit := fun β ↦ limitSet 0 {MisraE0.cell false ⊥ β}
  have hinj : Function.Injective U := by
    intro β γ h
    have he := congrArg (fun V : Set Limit ↦ toLimit 0 ⁻¹' V) h
    have hc : ({MisraE0.cell false ⊥ β} : Set (Stage 0)) = {MisraE0.cell false ⊥ γ} := by
      simpa only [U, preimage_limitSet_self] using he
    exact (MisraE0.cell.inj (singleton_injective hc)).2.2
  have ho : ∀ β, IsOpen (U β) := fun β ↦
    isOpen_limitSet 0 (MisraE0.isOpen_singleton_cell false ⊥ β)
  have hn : ∀ β, (U β).Nonempty := by
    intro β
    refine ⟨toLimit 0 (MisraE0.cell false ⊥ β), ?_⟩
    change MisraE0.cell false ⊥ β ∈ toLimit 0 ⁻¹' U β
    rw [show U β = limitSet 0 {MisraE0.cell false ⊥ β} from rfl, preimage_limitSet_self]
    exact mem_singleton _
  intro h
  have hc : (range U).Countable := h _ (by
    rintro _ ⟨β, rfl⟩
    exact ⟨ho β, hn β⟩) (by
    rintro _ ⟨β, rfl⟩ _ ⟨γ, rfl⟩ hne
    apply disjoint_limitSet 0
    apply disjoint_singleton.2
    intro he
    exact hne (congrArg U (MisraE0.cell.inj he).2.2))
  exact not_countable_univ (countable_of_injective_of_countable_image hinj.injOn
    (by simpa using hc))

end TopologyByExample.MisraAllPairs
end

/-! ## Closed stages in the all-pairs Misra limit -/

section
open Set Topology

namespace TopologyByExample.MisraAllPairs
open MisraAttachment

/-- Each composite of finite-stage bonding maps is a closed embedding. -/
theorem isClosedEmbedding_advance {n m : ℕ} (h : n ≤ m) :
    IsClosedEmbedding (advance h) := by
  induction m, h using Nat.le_induction with
  | base =>
    have he : advance (le_refl n) = (id : Stage n → Stage n) := funext (advance_self n)
    rw [he]
    exact IsClosedEmbedding.id
  | succ m h ih =>
    have he : advance (h.trans (Nat.le_succ m)) = step m ∘ advance h :=
      funext (advance_succ h)
    rw [he]
    exact (isClosedEmbedding_step m).comp ih

/-- A stage's image meets a later stage in exactly its finite bonding image. -/
theorem preimage_range_toLimit_of_le {n m : ℕ} (h : n ≤ m) :
    toLimit m ⁻¹' range (toLimit n) = range (advance h) := by
  ext x
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, (toLimit_injective m) ?_⟩
    exact (toLimit_advance h y).trans hy
  · rintro ⟨y, rfl⟩
    exact ⟨y, (toLimit_advance h y).symm⟩

/-- Every earlier stage lies in the image of a later stage. -/
theorem preimage_range_toLimit_of_ge {n m : ℕ} (h : m ≤ n) :
    toLimit m ⁻¹' range (toLimit n) = univ := by
  apply eq_univ_of_forall
  intro x
  exact ⟨advance h x, toLimit_advance h x⟩

/-- Every finite stage has closed image in the limit. -/
theorem isClosed_range_toLimit (n : ℕ) : IsClosed (range (toLimit n)) := by
  apply (isQuotientMap_quot_mk (r := Rel)).isClosed_preimage.mp
  apply isClosed_sigma_iff.2
  intro m
  change IsClosed (toLimit m ⁻¹' range (toLimit n))
  rcases le_total n m with h | h
  · rw [preimage_range_toLimit_of_le h]
    exact (isClosedEmbedding_advance h).isClosed_range
  · rw [preimage_range_toLimit_of_ge h]
    exact isClosed_univ

/-- Each finite stage is a closed subspace of the limit. -/
theorem isClosedEmbedding_toLimit (n : ℕ) : IsClosedEmbedding (toLimit n) :=
  ⟨isEmbedding_toLimit n, isClosed_range_toLimit n⟩

/-- The closed initial E₀ obstructs countable paracompactness of the limit. -/
theorem not_countablyParacompactSpace : ¬CountablyParacompactSpace Limit := by
  intro h
  let := h
  exact MisraE0.not_countablyParacompactSpace
    (isClosedEmbedding_toLimit 0).countablyParacompactSpace

/-- Every neighbourhood of an old point in an all-pairs attachment meets a fresh cell. -/
theorem exists_new_mem {X : Type*} [TopologicalSpace X] (x : X)
    {U : Set (Space (allPairs (X := X)))} (hU : IsOpen U) (hx : base allPairs x ∈ U) :
    ∃ z ∈ U, z ∉ range (base (allPairs (X := X))) := by
  have hV := hU.preimage (continuous_copy allPairs (x, x))
  have ha : MisraE0.apex false ∈ copy allPairs (x, x) ⁻¹' U := by
    change copy allPairs (x, x) (MisraE0.apex false) ∈ U
    simpa only [copy_apex, allPairs, Bool.false_eq_true, ite_false] using hx
  obtain ⟨δ, hδ⟩ := hV.2 false ha
  obtain ⟨α, hα⟩ := exists_gt δ
  obtain ⟨β, hβ, _⟩ := (hδ α hα).exists_mem_inter (hδ α hα)
  refine ⟨copy allPairs (x, x) (MisraE0.cell false α β), hβ, ?_⟩
  rintro ⟨a, ha⟩
  have he := congrArg (oldLabel allPairs) ha
  change (some a : Option X) = none at he
  contradiction

/-- Every finite stage has empty interior in the limit. -/
theorem interior_range_toLimit (n : ℕ) : interior (range (toLimit n)) = ∅ := by
  apply eq_empty_iff_forall_notMem.2
  intro z hz
  obtain ⟨x, rfl⟩ := interior_subset hz
  let U : Set (Stage (n + 1)) := toLimit (n + 1) ⁻¹' interior (range (toLimit n))
  have hU : IsOpen U := isOpen_interior.preimage (continuous_toLimit (n + 1))
  have hx : step n x ∈ U := by
    change toLimit (n + 1) (step n x) ∈ interior (range (toLimit n))
    rwa [← toLimit_step]
  obtain ⟨y, hy, hnew⟩ := exists_new_mem x hU hx
  apply hnew
  have hr : y ∈ toLimit (n + 1) ⁻¹' range (toLimit n) := by
    change toLimit (n + 1) y ∈ range (toLimit n)
    exact interior_subset (show toLimit (n + 1) y ∈ interior (range (toLimit n)) from hy)
  rw [preimage_range_toLimit_of_le (Nat.le_succ n)] at hr
  obtain ⟨a, ha⟩ := hr
  refine ⟨a, ?_⟩
  have he : advance (Nat.le_succ n) a = step n a := by
    rw [advance_succ (le_refl n), advance_self]
  exact he.symm.trans ha

/-- Each finite stage is nowhere dense in the limit. -/
theorem isNowhereDense_range_toLimit (n : ℕ) : IsNowhereDense (range (toLimit n)) := by
  change interior (closure (range (toLimit n))) = ∅
  rw [(isClosed_range_toLimit n).closure_eq]
  exact interior_range_toLimit n

/-- The finite-stage images cover the limit. -/
theorem iUnion_range_toLimit : ⋃ n, range (toLimit n) = (univ : Set Limit) := by
  apply eq_univ_of_forall
  intro z
  induction z using Quot.inductionOn with
  | h p => exact mem_iUnion.2 ⟨p.1, p.2, rfl⟩

/-- The all-pairs limit is meagre, being a countable union of closed nowhere dense stages. -/
theorem isMeagre_univ : IsMeagre (univ : Set Limit) := by
  rw [← iUnion_range_toLimit]
  exact isMeagre_iUnion (fun n ↦ (isNowhereDense_range_toLimit n).isMeagre)

end TopologyByExample.MisraAllPairs
end
