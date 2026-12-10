/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Data.Nat.Pairing
public import LeanPool.TopologyByExample.Theorems.CoherentOpenUnion
public import LeanPool.TopologyByExample.Theorems.CompactOpenFiniteAvoidance
public import LeanPool.TopologyByExample.Theorems.Connectedness
public import LeanPool.TopologyByExample.Theorems.CountableClopenSeparation
public import LeanPool.TopologyByExample.Theorems.DiscreteCompactExtensionHeightPreservation
public import LeanPool.TopologyByExample.Theorems.DiscreteFiniteGroups
public import LeanPool.TopologyByExample.Theorems.OrdinalLadderDiscrete
public import LeanPool.TopologyByExample.Theorems.WellFoundedCoherentChoice

/-!
# Nyikos's spaces and related constructions (part 1)

Consolidated module combining the following components:
- `NyikosPieces`: Compact pieces for a Nyikos successor block
- `NyikosSeparationData`: Simultaneous preservation of the Nyikos separation sets
- `NyikosBlockCarriers`: Exact carriers for the block recursion
- `NyikosBlockHistory`: Coherent topology before the next ordinal block
- `NyikosNewSeparators`: New separation records at a Nyikos stage
- `NyikosSuccessor`: The Nyikos topology through a new ordinal block
- `NyikosRecords`: Fixed separation records through the ordinal history
- `NyikosStageData`: Data and invariants for the Nyikos ordinal recursion
- `NyikosScheduled`: Scheduled countable sets and ladder centres
- `NyikosEarlier`: The earlier physical strip in the recursive construction

This file was written by Codex (OpenAI's AI model) and Gemini (Google's AI model) working under
the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

/-! ## Compact pieces for a Nyikos successor block -/

noncomputable section
open Set Filter Topology

namespace TopologyByExample.NyikosDowker

open OrdinalCombinatorics

/-- Positions of the new points inside a countable block. -/
abbrev NewIndex := ℕ × ℕ

/-- A new point and a position in its convergent sequence of old pieces. -/
abbrev SequenceIndex := NewIndex × ℕ

/-- A piece centre, including its vertical coordinate bounded by the new point's height. -/
abbrev PointIndex := Σ t : SequenceIndex, Fin (t.1.2 + 1)

/-- A fixed partition of a ladder into countably many infinite sequences. -/
def tripleEquiv : SequenceIndex ≃ ℕ :=
  (Nat.pairEquiv.prodCongr (Equiv.refl ℕ)).trans Nat.pairEquiv

/-- The old ladder point at a prescribed sequence position and height. -/
def centre {a : OmegaOne} (L : Ladder a) (s : PointIndex) : InitialStrip a :=
  L.ladderPoint (tripleEquiv s.1, s.2.val)

/-- Different sequence positions and vertical coordinates specify different centres. -/
theorem injective_centreIndex :
    Function.Injective (fun s : PointIndex ↦ (tripleEquiv s.1, s.2.val)) := by
  rintro ⟨s, i⟩ ⟨t, j⟩ h
  have hst : s = t := tripleEquiv.injective (congrArg Prod.fst h)
  subst t
  have hij : i = j := Fin.ext (congrArg Prod.snd h)
  subst j
  rfl

/-- The centres form a discrete family in the earlier strip. -/
theorem discrete_centres {a : OmegaOne} (L : Ladder a)
    [TopologicalSpace (InitialStrip a)] [T1Space (InitialStrip a)]
    (hrect : ∀ b k, IsOpen {x : InitialStrip a | x.val.1 < b ∧ x.val.2 < k}) :
    IsDiscreteFamily (fun s ↦ ({centre L s} : Set (InitialStrip a))) :=
  (L.discrete_ladderPoints hrect).comp_injective injective_centreIndex

/-- Along every one of the partition sequences, the ladder eventually exceeds any earlier bound. -/
theorem partition_eventually_above {a : OmegaOne} (L : Ladder a)
    (j : NewIndex) {b : OmegaOne} (hb : b < a) :
    ∃ m, ∀ n, m ≤ n → b < L.point (tripleEquiv (j, n)) := by
  obtain ⟨N, hN⟩ := L.cofinal b hb
  have hi : Function.Injective (fun n ↦ tripleEquiv (j, n)) :=
    tripleEquiv.injective.comp (fun _ _ h ↦ (Prod.mk.inj h).2)
  have hf : {n | L.point (tripleEquiv (j, n)) ≤ b}.Finite := by
    apply ((finite_Iio N).preimage hi.injOn).subset
    intro n hn
    change tripleEquiv (j, n) < N
    by_contra h
    exact (not_lt_of_ge hn) (hN.trans_le (L.strictMono.monotone (Nat.le_of_not_gt h)))
  obtain ⟨m, hm⟩ := hf.bddAbove
  refine ⟨m + 1, fun n hn ↦ ?_⟩
  by_contra h
  exact (not_lt_of_ge (hm (le_of_not_gt h))) (lt_of_lt_of_le (Nat.lt_succ_self m) hn)

/-- The finite-avoidance depth at a sequence position. -/
def avoidanceDepth (t : SequenceIndex) : ℕ := t.1.1 + t.1.2 + t.2

/-- The compact-open successor pieces exist with all prescribed local and avoidance conditions. -/
theorem exists_successor_pieces {a : OmegaOne} (L : Ladder a)
    [TopologicalSpace (InitialStrip a)] [T1Space (InitialStrip a)]
    [CollectionwiseNormalSpace (InitialStrip a)] [ZeroDimensionalSpace (InitialStrip a)]
    [WeaklyLocallyCompactSpace (InitialStrip a)]
    (hrect : ∀ b k, IsOpen {x : InitialStrip a | x.val.1 < b ∧ x.val.2 < k})
    (O : PointIndex → Set (InitialStrip a)) (hOo : ∀ s, IsOpen (O s))
    (hcO : ∀ s, centre L s ∈ O s) (F : ℕ → Set (InitialStrip a))
    (hFc : ∀ m, IsClosed (F m)) :
    ∃ D : DiscreteCompactExtension.Data (X := InitialStrip a) (ι := NewIndex),
      (∀ t i, centre L ⟨t, i⟩ ∈ D.piece t) ∧
      (∀ t, D.piece t ⊆ ⋃ i, O ⟨t, i⟩) ∧
      ∀ t m, m ≤ avoidanceDepth t → (∀ i, centre L ⟨t, i⟩ ∉ F m) →
        Disjoint (D.piece t) (F m) := by
  obtain ⟨K, hKc, hKo, hcK, hKO, hKd, hKa⟩ :=
    discrete_compact_isClopen_expansion_avoiding (centre L) (discrete_centres L hrect)
      O hOo hcO F hFc (fun s ↦ avoidanceDepth s.1)
  let D : DiscreteCompactExtension.Data (X := InitialStrip a) (ι := NewIndex) :=
    { piece := fun t ↦ ⋃ i, K ⟨t, i⟩
      discrete := hKd.sigma_iUnion
      clopen := isClopen_finite_group hKo
      compact := isCompact_finite_group hKc }
  refine ⟨D, (fun t i ↦ mem_iUnion.2 ⟨i, hcK ⟨t, i⟩⟩), ?_, ?_⟩
  · intro t
    exact iUnion_mono (fun i ↦ hKO ⟨t, i⟩)
  · intro t m hm hcF
    exact disjoint_iUnion_left.2 (fun i ↦ hKa ⟨t, i⟩ m hm (hcF i))

end TopologyByExample.NyikosDowker
end

/-! ## Simultaneous preservation of the Nyikos separation sets -/

noncomputable section
open Set Filter Topology

namespace TopologyByExample.NyikosDowker

open OrdinalCombinatorics

/-- An earlier separation set and the exact part of the space where it is closed. -/
structure SeparationSet (a : OmegaOne) [TopologicalSpace (InitialStrip a)] where
  /-- The actual earlier set, retained unchanged at subsequent stages. -/
  carrier : Set (InitialStrip a)
  /-- A strict bound for its first-coordinate support. -/
  bound : OmegaOne
  below : bound < a
  support : ∀ x ∈ carrier, x.val.1 < bound
  /-- `none` means global closedness; `some k` means closedness below height `k`. -/
  cut : Option ℕ
  isOpen : IsOpen carrier
  closed : match cut with
    | none => IsClosed carrier
    | some k => IsOpen {x | x.val.2 < k ∧ x ∉ carrier}

namespace SeparationSet

variable {a : OmegaOne} [TopologicalSpace (InitialStrip a)] (R : SeparationSet a)

/-- A height is relevant to the closedness condition exactly below the specified cut. -/
def relevant (q : ℕ) : Prop := ∀ k, R.cut = some k → q < k

/-- Beyond the bounded support, a point of relevant height is outside the closure. -/
theorem notMem_closure_of_bound {x : InitialStrip a}
    (hx : R.bound ≤ x.val.1) (hq : R.relevant x.val.2) : x ∉ closure R.carrier := by
  have hxR : x ∉ R.carrier := fun h ↦ (not_lt_of_ge hx) (R.support x h)
  cases hc : R.cut with
  | none =>
    have hclosed : IsClosed R.carrier := by simpa only [hc] using R.closed
    simpa only [hclosed.closure_eq] using hxR
  | some k =>
    have hopen : IsOpen {y : InitialStrip a | y.val.2 < k ∧ y ∉ R.carrier} := by
      simpa only [hc] using R.closed
    have hsub : R.carrier ⊆ {y : InitialStrip a | y.val.2 < k ∧ y ∉ R.carrier}ᶜ := by
      intro y hy h
      exact h.2 hy
    exact fun h ↦ (closure_minimal hsub hopen.isClosed_compl h) ⟨hq k hc, hxR⟩

/-- Relevance passes to every lower height. -/
theorem relevant_mono {p q : ℕ} (hpq : p ≤ q) (hq : R.relevant q) : R.relevant p :=
  fun k hk ↦ hpq.trans_lt (hq k hk)

end SeparationSet

/-- A successor extension satisfying the common height and separation invariants. -/
structure SuccessorPieces {a : OmegaOne} [TopologicalSpace (InitialStrip a)]
    (L : Ladder a) (R : ℕ → SeparationSet a) where
  /-- The compact clopen pieces used in the new sequence neighbourhoods. -/
  data : DiscreteCompactExtension.Data (X := InitialStrip a) (ι := NewIndex)
  centres : ∀ t i, centre L ⟨t, i⟩ ∈ data.piece t
  height : ∀ j n x, x ∈ data.piece (j, n) → x.val.2 ≤ j.2
  avoids : ∀ m j, (R m).relevant j.2 →
    ∃ N, ∀ n, N ≤ n → Disjoint (R m).carrier (data.piece (j, n))

/-- All earlier separation sets can be preserved by one actual family of successor pieces. -/
theorem exists_preserving_successor_pieces {a : OmegaOne} (L : Ladder a)
    [TopologicalSpace (InitialStrip a)] [T1Space (InitialStrip a)]
    [CollectionwiseNormalSpace (InitialStrip a)] [ZeroDimensionalSpace (InitialStrip a)]
    [WeaklyLocallyCompactSpace (InitialStrip a)]
    (hrect : ∀ b k, IsOpen {x : InitialStrip a | x.val.1 < b ∧ x.val.2 < k})
    (R : ℕ → SeparationSet a) : Nonempty (SuccessorPieces L R) := by
  let O (s : PointIndex) : Set (InitialStrip a) := {x | x.val.2 < s.2.val + 1}
  have hOo : ∀ s, IsOpen (O s) := by
    intro s
    convert hrect a (s.2.val + 1) using 1
    ext x
    exact (and_iff_right x.property).symm
  have hcO : ∀ s, centre L s ∈ O s := fun s ↦ Nat.lt_succ_self s.2.val
  obtain ⟨D, hcD, hDO, hDa⟩ := exists_successor_pieces L hrect O hOo hcO
    (fun m ↦ closure (R m).carrier) (fun _ ↦ isClosed_closure)
  refine ⟨⟨D, hcD, ?_, ?_⟩⟩
  · intro j n x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hDO (j, n) hx)
    exact (Nat.le_of_lt_succ hi).trans (Nat.le_of_lt_succ i.isLt)
  · intro m j hj
    obtain ⟨N, hN⟩ := partition_eventually_above L j (R m).below
    refine ⟨max m N, fun n hn ↦ ?_⟩
    have havoid : Disjoint (D.piece (j, n)) (closure (R m).carrier) := by
      apply hDa (j, n) m
      · exact (le_max_left m N).trans hn |>.trans (Nat.le_add_left n _)
      · intro i
        apply (R m).notMem_closure_of_bound
        · exact (hN n ((le_max_right m N).trans hn)).le
        · exact (R m).relevant_mono (Nat.le_of_lt_succ i.isLt) hj
    exact havoid.symm.mono_left subset_closure

namespace SuccessorPieces

variable {a : OmegaOne} [TopologicalSpace (InitialStrip a)]
variable {L : Ladder a} {R : ℕ → SeparationSet a} (P : SuccessorPieces L R)

/-- A globally closed bookkeeping set stays clopen after adjoining the next block. -/
theorem isClopen_old_image {m : ℕ} (hm : (R m).cut = none) :
    IsClopen (P.data.old '' (R m).carrier) := by
  apply P.data.isClopen_image_old_of_eventually_disjoint
  · exact ⟨by simpa only [hm] using (R m).closed, (R m).isOpen⟩
  · intro j
    exact P.avoids m j (by simp [SeparationSet.relevant, hm])

/-- A relatively closed bookkeeping set stays clopen below its specified height. -/
theorem isClopen_old_trace {m k : ℕ} (hm : (R m).cut = some k) :
    IsClopen {z : {z | P.data.height (fun x ↦ x.val.2) Prod.snd z < k} |
      z.val ∈ P.data.old '' (R m).carrier} := by
  apply P.data.isClopen_old_trace_of_eventually_disjoint
    (fun x ↦ x.val.2) Prod.snd (R m).isOpen
  · simpa only [hm] using (R m).closed
  · exact P.height
  · intro j hj
    exact P.avoids m j (by simpa [SeparationSet.relevant, hm] using hj)

end SuccessorPieces

end TopologyByExample.NyikosDowker
end

/-! ## Exact carriers for the block recursion -/

noncomputable section
open Set

namespace TopologyByExample.NyikosDowker

open OrdinalCombinatorics

/-- Block index, finite ordinal position, and vertical height. -/
abbrev Point := OmegaOne × NewIndex

/-- The original ordinal-strip point represented by block coordinates. -/
def physicalEquiv : Point ≃ OrdinalStrip :=
  (Equiv.prodAssoc OmegaOne ℕ ℕ).symm.trans blockStripEquiv

/-- The original first coordinate of a block point is `ω * a + p`. -/
@[simp]
theorem physicalEquiv_apply (a : OmegaOne) (p q : ℕ) :
    physicalEquiv (a, (p, q)) = (blockCoordinate a p, q) := rfl

/-- The points present before the block at `a` is added. -/
abbrev Before (a : OmegaOne) := {x : Point // x.1 < a}

/-- The points present through the whole block at `a`. -/
abbrev Through (a : OmegaOne) := {x : Point // x.1 ≤ a}

/-- Earlier blocks identify with precisely the corresponding physical initial strip. -/
def beforeEquiv (a : OmegaOne) : Before a ≃ InitialStrip (blockCoordinate a 0) where
  toFun x := ⟨physicalEquiv x.val, (blockCoordinate_lt_start_iff _ _ _).2 x.property⟩
  invFun x := ⟨physicalEquiv.symm x.val, by
    have h : blockCoordinate (physicalEquiv.symm x.val).1 (physicalEquiv.symm x.val).2.1 =
        x.val.1 := congrArg Prod.fst (physicalEquiv.apply_symm_apply x.val)
    exact (blockCoordinate_lt_start_iff _ _ _).1 (h ▸ x.property)⟩
  left_inv x := Subtype.ext (physicalEquiv.symm_apply_apply x.val)
  right_inv x := Subtype.ext (physicalEquiv.apply_symm_apply x.val)

/-- The initial-strip identification preserves the vertical coordinate. -/
@[simp]
theorem beforeEquiv_height (a : OmegaOne) (x : Before a) :
    (beforeEquiv a x).val.2 = x.val.2.2 := rfl

/-- Every proper block initial segment is countable. -/
instance (a : OmegaOne) : Countable (Before a) :=
  (beforeEquiv a).injective.countable

/-- The natural inclusion of all earlier blocks. -/
def oldPoint (a : OmegaOne) (x : Before a) : Through a := ⟨x.val, x.property.le⟩

/-- The point in the newly added block. -/
def newPoint (a : OmegaOne) (j : NewIndex) : Through a := ⟨(a, j), le_rfl⟩

/-- Adjoining a block gives exactly the required ordinal initial carrier. -/
def successorEquiv (a : OmegaOne) : Before a ⊕ NewIndex ≃ Through a :=
  Equiv.ofBijective (Sum.elim (oldPoint a) (newPoint a)) (by
    constructor
    · intro x y h
      cases x with
      | inl x =>
        cases y with
        | inl y => exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : Through a ↦ z.val) h))
        | inr j =>
          have ha := congrArg (fun z : Through a ↦ z.val.1) h
          exact False.elim ((ne_of_lt x.property) ha)
      | inr i =>
        cases y with
        | inl y =>
          have ha := congrArg (fun z : Through a ↦ z.val.1) h
          exact False.elim ((ne_of_lt y.property) ha.symm)
        | inr j => exact congrArg Sum.inr (congrArg (fun z : Through a ↦ z.val.2) h)
    · intro x
      rcases lt_or_eq_of_le x.property with h | h
      · exact ⟨Sum.inl ⟨x.val, h⟩, rfl⟩
      · exact ⟨Sum.inr x.val.2, Subtype.ext (Prod.ext h.symm rfl)⟩)

/-- The successor identification agrees with the earlier inclusion. -/
@[simp]
theorem successorEquiv_inl (a : OmegaOne) (x : Before a) :
    successorEquiv a (.inl x) = oldPoint a x := rfl

/-- The successor identification agrees with the newly adjoined point. -/
@[simp]
theorem successorEquiv_inr (a : OmegaOne) (j : NewIndex) :
    successorEquiv a (.inr j) = newPoint a j := rfl

/-- Every stage through a block is still countable. -/
instance (a : OmegaOne) : Countable (Through a) :=
  (successorEquiv a).symm.injective.countable

/-- A completed earlier block includes into a later completed stage. -/
def throughInclusion {a b : OmegaOne} (h : a ≤ b) : Through a → Through b :=
  fun x ↦ ⟨x.val, x.property.trans h⟩

/-- A completed earlier block includes into the carrier before a later block. -/
def beforeInclusion {a b : OmegaOne} (h : a < b) : Through a → Before b :=
  fun x ↦ ⟨x.val, x.property.trans_lt h⟩

end TopologyByExample.NyikosDowker
end

/-! ## Coherent topology before the next ordinal block -/

noncomputable section
open Set Filter Topology

namespace TopologyByExample.NyikosDowker

open OrdinalCombinatorics

/-- The coherent completed stages strictly before a specified block. -/
structure History (a : OmegaOne) where
  /-- The topology already chosen through each earlier block. -/
  topology : ∀ b : Iio a, TopologicalSpace (Through b.val)
  coherent : ∀ (b c : Iio a) (h : b ≤ c),
    @IsOpenEmbedding (Through b.val) (Through c.val) (topology b) (topology c)
      (throughInclusion h)

namespace History

variable {a : OmegaOne} (H : History a)

/-- A completed earlier stage with its specified topology. -/
def Stage (_H : History a) (b : Iio a) := Through b.val

instance (b : Iio a) : TopologicalSpace (H.Stage b) := H.topology b

/-- The earlier completed stage as a subset of the carrier before the next block. -/
def stageSet (_H : History a) (b : Iio a) : Set (Before a) := {x | x.val.1 ≤ b.val}

/-- The nested-subtype description has exactly the earlier stage's carrier. -/
def stageEquiv (b : Iio a) : H.stageSet b ≃ H.Stage b where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, x.property.trans_lt b.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coherent open-union data associated to the previous blocks. -/
def unionData : CoherentOpenUnion.Data (Before a) (Iio a) where
  stage := H.stageSet
  monotone := by
    intro b c h x hx
    change x.val.1 ≤ b.val at hx
    change x.val.1 ≤ c.val
    exact hx.trans h
  cover := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    refine ⟨⟨x.val.1, x.property⟩, ?_⟩
    change x.val.1 ≤ x.val.1
    exact le_rfl
  topology b := TopologicalSpace.induced (H.stageEquiv b) inferInstance
  openEmbedding b c h := by
    let Tb : TopologicalSpace (H.stageSet b) :=
      TopologicalSpace.induced (H.stageEquiv b) inferInstance
    let Tc : TopologicalSpace (H.stageSet c) :=
      TopologicalSpace.induced (H.stageEquiv c) inferInstance
    let eb : H.stageSet b ≃ₜ H.Stage b :=
      (H.stageEquiv b).toHomeomorphOfIsInducing ⟨rfl⟩
    let ec : H.stageSet c ≃ₜ H.Stage c :=
      (H.stageEquiv c).toHomeomorphOfIsInducing ⟨rfl⟩
    have hbc : IsOpenEmbedding (show H.Stage b → H.Stage c from throughInclusion h) :=
      H.coherent b c h
    exact ec.isOpenEmbedding.of_comp _ (hbc.comp eb.isOpenEmbedding)

/-- The topology on the carrier before the next block. -/
def Space (_H : History a) := Before a

instance : TopologicalSpace H.Space := inferInstanceAs (TopologicalSpace H.unionData.Space)

/-- Every earlier completed stage is homeomorphic to its stage in the union data. -/
def stageHomeomorph (b : Iio a) : H.unionData.Stage b ≃ₜ H.Stage b :=
  (show H.unionData.Stage b ≃ H.Stage b from H.stageEquiv b).toHomeomorphOfIsInducing ⟨rfl⟩

/-- The actual earlier-stage inclusion into the topology before the next block. -/
def inclusion (b : Iio a) : H.Stage b → H.Space := beforeInclusion b.property

/-- Every earlier topology is retained as an open subspace. -/
theorem isOpenEmbedding_inclusion (b : Iio a) : IsOpenEmbedding (H.inclusion b) := by
  change IsOpenEmbedding (H.unionData.inclusion b ∘ (H.stageHomeomorph b).symm)
  exact (H.unionData.isOpenEmbedding_inclusion b).comp (H.stageHomeomorph b).symm.isOpenEmbedding

/-- A set before the next block is open precisely when all its earlier traces are open. -/
theorem isOpen_iff (U : Set H.Space) : IsOpen U ↔ ∀ b, IsOpen (H.inclusion b ⁻¹' U) := by
  refine (H.unionData.isOpen_iff (U : Set H.unionData.Space)).trans ?_
  apply forall_congr'
  intro b
  exact ((H.stageHomeomorph b).symm.isOpen_preimage).symm

/-- To check openness it suffices to check all completed stages after any fixed earlier one. -/
theorem isOpen_of_eventually_isOpen (b : Iio a) {U : Set H.Space}
    (hU : ∀ c : Iio a, b ≤ c → IsOpen (H.inclusion c ⁻¹' U)) : IsOpen U := by
  apply (H.isOpen_iff U).2
  intro c
  rcases le_total b c with h | h
  · exact hU c h
  · have hcb : IsOpenEmbedding (show H.Stage c → H.Stage b from throughInclusion h) :=
      H.coherent c b h
    exact (hU b le_rfl).preimage hcb.continuous

/-- Closedness is likewise preserved when every sufficiently late stage has closed trace. -/
theorem isClosed_of_eventually_isClosed (b : Iio a) {F : Set H.Space}
    (hF : ∀ c : Iio a, b ≤ c → IsClosed (H.inclusion c ⁻¹' F)) : IsClosed F := by
  rw [← isOpen_compl_iff]
  exact H.isOpen_of_eventually_isOpen b (fun c hc ↦ (hF c hc).isOpen_compl)

/-- First countability of all earlier completed stages passes to the current carrier. -/
instance [∀ b, FirstCountableTopology (H.Stage b)] : FirstCountableTopology H.Space := by
  let (b : Iio a) : FirstCountableTopology (H.unionData.Stage b) :=
    (H.stageHomeomorph b).isEmbedding.firstCountableTopology
  exact inferInstanceAs (FirstCountableTopology H.unionData.Space)

/-- Hausdorffness of all earlier completed stages passes to the current carrier. -/
instance [∀ b, T2Space (H.Stage b)] : T2Space H.Space := by
  let (b : Iio a) : T2Space (H.unionData.Stage b) :=
    (H.stageHomeomorph b).isEmbedding.t2Space
  exact inferInstanceAs (T2Space H.unionData.Space)

/-- Compact neighbourhoods from earlier stages remain compact neighbourhoods. -/
instance [∀ b, T2Space (H.Stage b)] [∀ b, WeaklyLocallyCompactSpace (H.Stage b)] :
    LocallyCompactSpace H.Space := by
  let (b : Iio a) : T2Space (H.unionData.Stage b) :=
    (H.stageHomeomorph b).isEmbedding.t2Space
  let (b : Iio a) : LocallyCompactSpace (H.unionData.Stage b) :=
    (H.stageHomeomorph b).isOpenEmbedding.locallyCompactSpace
  exact inferInstanceAs (LocallyCompactSpace H.unionData.Space)

/-- Zero-dimensionality passes through the exact earlier-stage identifications. -/
instance [∀ b, T2Space (H.Stage b)] [∀ b, WeaklyLocallyCompactSpace (H.Stage b)]
    [∀ b, ZeroDimensionalSpace (H.Stage b)] : ZeroDimensionalSpace H.Space := by
  let (b : Iio a) : T2Space (H.unionData.Stage b) :=
    (H.stageHomeomorph b).isEmbedding.t2Space
  let (b : Iio a) : LocallyCompactSpace (H.unionData.Stage b) :=
    (H.stageHomeomorph b).isOpenEmbedding.locallyCompactSpace
  let (b : Iio a) : ZeroDimensionalSpace (H.unionData.Stage b) :=
    zeroDimensionalSpace_of_isInducing (H.stageHomeomorph b).isInducing
  exact inferInstanceAs (ZeroDimensionalSpace H.unionData.Space)

end History

end TopologyByExample.NyikosDowker
end

/-! ## New separation records at a Nyikos stage -/

noncomputable section
open Set Topology

namespace TopologyByExample.NyikosDowker

open OrdinalCombinatorics

/-- Open initial rectangles give open initial first-coordinate strips. -/
theorem isOpen_first_lt {a : OmegaOne} [TopologicalSpace (InitialStrip a)]
    (hrect : ∀ b k, IsOpen {x : InitialStrip a | x.val.1 < b ∧ x.val.2 < k})
    (b : OmegaOne) : IsOpen {x : InitialStrip a | x.val.1 < b} := by
  have he : {x : InitialStrip a | x.val.1 < b} =
      ⋃ k : ℕ, {x | x.val.1 < b ∧ x.val.2 < k} := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.2 ⟨x.val.2 + 1, hx, Nat.lt_succ_self _⟩
    · intro hx
      obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      exact hk.1
  rw [he]
  exact isOpen_iUnion (hrect b)

/-- Open initial rectangles give open finite-height strips. -/
theorem isOpen_height_lt {a : OmegaOne} [TopologicalSpace (InitialStrip a)]
    (hrect : ∀ b k, IsOpen {x : InitialStrip a | x.val.1 < b ∧ x.val.2 < k})
    (k : ℕ) : IsOpen {x : InitialStrip a | x.val.2 < k} := by
  convert hrect a k using 1
  ext x
  exact (and_iff_right x.property).symm

/-- The exact `Z` and `W` records introduced for the current listed set. -/
structure NewSeparators {a : OmegaOne} [TopologicalSpace (InitialStrip a)]
    (A : Set (InitialStrip a)) where
  /-- The globally clopen separation record. -/
  z : SeparationSet a
  /-- The separation record for each finite-height strip. -/
  w : ℕ → SeparationSet a
  z_cut : z.cut = none
  w_cut : ∀ k, (w k).cut = some k
  z_contains : IsClosed A → A ⊆ z.carrier
  z_empty : ¬ IsClosed A → z.carrier = ∅
  w_height : ∀ k, (w k).carrier ⊆ {x | x.val.2 < k}
  w_contains : ∀ k, ¬ IsClosed A → A ⊆ {x | x.val.2 < k} →
    IsClosed ((Subtype.val : {x : InitialStrip a | x.val.2 < k} → InitialStrip a) ⁻¹' A) →
      A ⊆ (w k).carrier
  w_empty : ∀ k, IsClosed A → (w k).carrier = ∅

/-- The new bounded separation records exist at every countable well-behaved stage. -/
theorem exists_newSeparators {a : OmegaOne} [TopologicalSpace (InitialStrip a)]
    [T2Space (InitialStrip a)] [WeaklyLocallyCompactSpace (InitialStrip a)]
    [ZeroDimensionalSpace (InitialStrip a)]
    (hrect : ∀ b k, IsOpen {x : InitialStrip a | x.val.1 < b ∧ x.val.2 < k})
    (A : Set (InitialStrip a)) (b : OmegaOne) (hb : b < a)
    (hAb : A ⊆ {x | x.val.1 < b}) : Nonempty (NewSeparators A) := by
  classical
  have hz : ∃ Z : Set (InitialStrip a), IsClopen Z ∧ Z ⊆ {x | x.val.1 < b} ∧
      (IsClosed A → A ⊆ Z) ∧ (¬ IsClosed A → Z = ∅) := by
    by_cases hA : IsClosed A
    · obtain ⟨Z, hZ, hAZ, hZb⟩ := exists_clopen_separator_of_countable_locallyCompact
        hA (isOpen_first_lt hrect b) hAb
      exact ⟨Z, hZ, hZb, fun _ ↦ hAZ, fun hn ↦ (hn hA).elim⟩
    · exact ⟨∅, isClopen_empty, empty_subset _, fun h ↦ (hA h).elim, fun _ ↦ rfl⟩
  obtain ⟨Z, hZ, hZb, hAZ, hZempty⟩ := hz
  have hw (k : ℕ) : ∃ W : Set (InitialStrip a), IsOpen W ∧
      W ⊆ {x | x.val.2 < k} ∩ {x | x.val.1 < b} ∧
      IsOpen {x | x.val.2 < k ∧ x ∉ W} ∧
      (¬ IsClosed A → A ⊆ {x | x.val.2 < k} →
        IsClosed ((Subtype.val : {x : InitialStrip a | x.val.2 < k} → InitialStrip a) ⁻¹' A) →
          A ⊆ W) ∧ (IsClosed A → W = ∅) := by
    by_cases hA : ¬ IsClosed A ∧ A ⊆ {x | x.val.2 < k} ∧
        IsClosed ((Subtype.val : {x : InitialStrip a | x.val.2 < k} → InitialStrip a) ⁻¹' A)
    · obtain ⟨W, hW, hAW, hWH, hWc⟩ :=
        exists_relatively_clopen_separator_of_countable_locallyCompact
          (isOpen_height_lt hrect k) (isOpen_first_lt hrect b) hA.2.2 hA.2.1 hAb
      exact ⟨W, hW, hWH, hWc, fun _ _ _ ↦ hAW, fun h ↦ (hA.1 h).elim⟩
    · refine ⟨∅, isOpen_empty, empty_subset _, ?_, ?_, fun _ ↦ rfl⟩
      · simpa only [mem_empty_iff_false, not_false_eq_true, and_true] using isOpen_height_lt hrect k
      · intro h₁ h₂ h₃
        exact (hA ⟨h₁, h₂, h₃⟩).elim
  choose W hWo hWb hWc hAW hWempty using hw
  refine ⟨{
    z := {
      carrier := Z
      bound := b
      below := hb
      support := fun _ hx ↦ hZb hx
      cut := none
      isOpen := hZ.isOpen
      closed := hZ.isClosed }
    w := fun k ↦ {
      carrier := W k
      bound := b
      below := hb
      support := fun _ hx ↦ (hWb k hx).2
      cut := some k
      isOpen := hWo k
      closed := hWc k }
    z_cut := rfl
    w_cut := fun _ ↦ rfl
    z_contains := hAZ
    z_empty := hZempty
    w_height := fun k _ hx ↦ (hWb k hx).1
    w_contains := hAW
    w_empty := hWempty }⟩

end TopologyByExample.NyikosDowker
end

/-! ## The Nyikos topology through a new ordinal block -/

noncomputable section
open Set Filter Topology

namespace TopologyByExample.NyikosDowker

open OrdinalCombinatorics

namespace SuccessorPieces

variable {a : OmegaOne} [TopologicalSpace (InitialStrip (blockCoordinate a 0))]
variable {L : Ladder (blockCoordinate a 0)} {R : ℕ → SeparationSet (blockCoordinate a 0)}
variable (P : SuccessorPieces L R)

/-- The physical coordinates of an old point or a point in the newly added block. -/
def coordinates (z : P.data.Model) : OrdinalStrip :=
  Sum.elim Subtype.val (fun j ↦ (blockCoordinate a j.1, j.2)) (P.data.pointEquiv.symm z)

/-- Old points retain their original physical coordinates. -/
@[simp]
theorem coordinates_old (x : InitialStrip (blockCoordinate a 0)) :
    P.coordinates (P.data.old x) = x.val := by
  change Sum.elim _ _ (P.data.pointEquiv.symm (P.data.pointEquiv (.inl x))) = _
  rw [P.data.pointEquiv.symm_apply_apply]
  rfl

/-- New points have the designated ordinal and height coordinates. -/
@[simp]
theorem coordinates_added (j : NewIndex) :
    P.coordinates (P.data.added j) = (blockCoordinate a j.1, j.2) := by
  change Sum.elim _ _ (P.data.pointEquiv.symm (P.data.pointEquiv (.inr j))) = _
  rw [P.data.pointEquiv.symm_apply_apply]
  rfl

/-- A new point's tail has only that new point and earlier points of no greater height. -/
theorem tail_support {j : NewIndex} {m : ℕ} {z : P.data.Model}
    (hz : z ∈ P.data.tail j m) : z = P.data.added j ∨
      ((P.coordinates z).1 < blockCoordinate a 0 ∧ (P.coordinates z).2 ≤ j.2) := by
  rcases (P.data.mem_tail_iff j m z).1 hz with h | ⟨n, _, x, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨by simpa only [P.coordinates_old] using x.val.property,
      by simpa only [P.coordinates_old] using P.height j n x.val x.property⟩

/-- Every initial physical rectangle is open after the new block is attached. -/
theorem isOpen_rectangle
    (hrect : ∀ b k, IsOpen {x : InitialStrip (blockCoordinate a 0) |
      x.val.1 < b ∧ x.val.2 < k}) (b : OmegaOne) (k : ℕ) :
    IsOpen {z | (P.coordinates z).1 < b ∧ (P.coordinates z).2 < k} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨w, rfl⟩ := P.data.bijective_pointMap.surjective z
  rcases w with x | j
  · have hx : x.val.1 < b ∧ x.val.2 < k := by
      simpa only [Sum.elim_inl, mem_ofPred_eq, P.coordinates_old] using hz
    have hU := P.data.isOpenEmbedding_old.isOpenMap _ (hrect b k)
    refine mem_of_superset (hU.mem_nhds (mem_image_of_mem _ hx)) ?_
    rintro _ ⟨y, hy, rfl⟩
    simpa only [mem_ofPred_eq, P.coordinates_old] using hy
  · have hj : blockCoordinate a j.1 < b ∧ j.2 < k := by
      simpa only [Sum.elim_inr, mem_ofPred_eq, P.coordinates_added, Prod.fst, Prod.snd] using hz
    refine mem_of_superset
      ((P.data.isOpen_tail j 0).mem_nhds (P.data.added_mem_tail j 0)) ?_
    intro z hz
    rcases P.tail_support hz with rfl | h
    · simpa only [mem_ofPred_eq, P.coordinates_added, Prod.fst, Prod.snd] using hj
    · exact ⟨h.1.trans ((start_le_blockCoordinate a j.1).trans_lt hj.1), h.2.trans_lt hj.2⟩

/-- Every prescribed ladder centre belongs to all applicable tail neighbourhoods. -/
theorem centre_mem_tail (j : NewIndex) {m n : ℕ} (hmn : m ≤ n) (i : Fin (j.2 + 1)) :
    P.data.old (centre L ⟨(j, n), i⟩) ∈ P.data.tail j m :=
  (P.data.old_mem_tail_iff j m _).2 ⟨n, hmn, P.centres (j, n) i⟩

/-- The exact carrier identification from the completed block to the extension model. -/
def blockModelEquiv : Through a ≃ P.data.Model :=
  ((successorEquiv a).symm.trans
    ((beforeEquiv a).sumCongr (Equiv.refl NewIndex))).trans P.data.pointEquiv

/-- The topology through the new block, on its actual ordinal carrier. -/
def Space (_P : SuccessorPieces L R) := Through a

instance : TopologicalSpace P.Space :=
  TopologicalSpace.induced P.blockModelEquiv inferInstance

/-- The completed carrier is homeomorphic to the compactified-sum construction. -/
def modelHomeomorph : P.Space ≃ₜ P.data.Model :=
  (show P.Space ≃ P.data.Model from P.blockModelEquiv).toHomeomorphOfIsInducing ⟨rfl⟩

/-- Model coordinates agree exactly with the original ordinal-strip identification. -/
theorem coordinates_blockModelEquiv (x : Through a) :
    P.coordinates (P.blockModelEquiv x) = physicalEquiv x.val := by
  obtain ⟨w, rfl⟩ := (successorEquiv a).surjective x
  dsimp only [blockModelEquiv, Equiv.trans_apply]
  rw [(successorEquiv a).symm_apply_apply]
  cases w with
  | inl x =>
    change P.coordinates (P.data.old (beforeEquiv a x)) = _
    rw [P.coordinates_old]
    rfl
  | inr j =>
    change P.coordinates (P.data.added j) = _
    rw [P.coordinates_added]
    rfl

/-- The earlier physical strip includes as an open subspace with its original topology. -/
def oldInclusion (x : InitialStrip (blockCoordinate a 0)) : P.Space :=
  oldPoint a ((beforeEquiv a).symm x)

/-- The new-block model sends the old strip inclusion to the original embedding. -/
@[simp]
theorem modelHomeomorph_old (x : InitialStrip (blockCoordinate a 0)) :
    P.modelHomeomorph (P.oldInclusion x) = P.data.old x := by
  change P.data.pointEquiv
    (((beforeEquiv a).sumCongr (Equiv.refl NewIndex))
      ((successorEquiv a).symm (successorEquiv a (.inl ((beforeEquiv a).symm x))))) = _
  rw [(successorEquiv a).symm_apply_apply]
  simp only [Equiv.sumCongr_apply, Sum.map_inl, (beforeEquiv a).apply_symm_apply]
  rfl

/-- The earlier stage remains exactly the same open subspace. -/
theorem isOpenEmbedding_oldInclusion : IsOpenEmbedding P.oldInclusion := by
  apply P.modelHomeomorph.isOpenEmbedding.of_comp
  simpa only [Function.comp_def, P.modelHomeomorph_old] using P.data.isOpenEmbedding_old

/-- The completed block is Hausdorff when the earlier stage is Hausdorff. -/
instance [T2Space (InitialStrip (blockCoordinate a 0))] : T2Space P.Space := by
  let := P.data.t2Space_model
  exact P.modelHomeomorph.isEmbedding.t2Space

/-- The completed block is first countable when the earlier stage is first countable. -/
instance [FirstCountableTopology (InitialStrip (blockCoordinate a 0))] :
    FirstCountableTopology P.Space := by
  let := P.data.firstCountable_model
  exact P.modelHomeomorph.isEmbedding.firstCountableTopology

/-- Local compactness is retained by the exact carrier transport. -/
instance [T2Space (InitialStrip (blockCoordinate a 0))]
    [WeaklyLocallyCompactSpace (InitialStrip (blockCoordinate a 0))] :
    LocallyCompactSpace P.Space := by
  let := P.data.locallyCompact_model
  exact P.modelHomeomorph.isOpenEmbedding.locallyCompactSpace

/-- The new topology retains a clopen basis. -/
instance [T2Space (InitialStrip (blockCoordinate a 0))]
    [WeaklyLocallyCompactSpace (InitialStrip (blockCoordinate a 0))]
    [ZeroDimensionalSpace (InitialStrip (blockCoordinate a 0))] : ZeroDimensionalSpace P.Space := by
  let := P.data.zeroDimensional_model
  exact zeroDimensionalSpace_of_isInducing P.modelHomeomorph.isInducing

end SuccessorPieces

end TopologyByExample.NyikosDowker
end

/-! ## Fixed separation records through the ordinal history -/

noncomputable section
open Set Topology

namespace TopologyByExample.NyikosDowker

open OrdinalCombinatorics

/-- A fixed bounded subset of the original carrier, with its closedness height. -/
structure Record where
  /-- The same point set is used at every subsequent stage. -/
  carrier : Set Point
  /-- A strict bound for its physical first coordinates. -/
  bound : OmegaOne
  support : ∀ x ∈ carrier, (physicalEquiv x).1 < bound
  /-- `none` requires global closedness, while `some k` requires a closed trace below `k`. -/
  cut : Option ℕ

namespace Record

/-- The topological invariant of a record in a space mapped into the original carrier. -/
structure Valid (r : Record) {X : Type*} [TopologicalSpace X] (f : X → Point) : Prop where
  isOpen : IsOpen (f ⁻¹' r.carrier)
  closed : match r.cut with
    | none => IsClosed (f ⁻¹' r.carrier)
    | some k => IsOpen {x | (f x).2.2 < k ∧ f x ∉ r.carrier}

/-- Restricting a valid record along a continuous map preserves validity. -/
theorem Valid.preimage {r : Record} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → Point} (h : r.Valid f) {g : X → Y} (hg : Continuous g) : r.Valid (f ∘ g) := by
  constructor
  · exact h.isOpen.preimage hg
  · cases hc : r.cut with
    | none =>
      have hF : IsClosed (f ⁻¹' r.carrier) := by simpa only [hc] using h.closed
      exact hF.preimage hg
    | some k =>
      have hF : IsOpen {x | (f x).2.2 < k ∧ f x ∉ r.carrier} := by
        simpa only [hc] using h.closed
      exact hF.preimage hg

/-- Validity at all sufficiently late completed stages gives validity before the next block. -/
theorem valid_history {a : OmegaOne} (H : History a) (r : Record) (b : Iio a)
    (h : ∀ c : Iio a, b ≤ c → r.Valid (fun x : H.Stage c ↦ x.val)) :
    r.Valid (fun x : H.Space ↦ x.val) := by
  constructor
  · exact H.isOpen_of_eventually_isOpen b (fun c hc ↦ (h c hc).isOpen)
  · cases hc : r.cut with
    | none =>
      apply H.isClosed_of_eventually_isClosed b
      intro c hbc
      change IsClosed ((fun x : H.Stage c ↦ x.val) ⁻¹' r.carrier)
      simpa only [hc] using (h c hbc).closed
    | some k =>
      apply H.isOpen_of_eventually_isOpen b
      intro c hbc
      change IsOpen {x : H.Stage c | x.val.2.2 < k ∧ x.val ∉ r.carrier}
      simpa only [hc] using (h c hbc).closed

/-- The actual original-carrier point corresponding to an initial-strip point. -/
def physicalPoint {a : OmegaOne} (x : InitialStrip a) : Point := physicalEquiv.symm x.val

/-- Converting a bounded valid original record to the successor selection interface. -/
def toSeparationSet {a : OmegaOne} [TopologicalSpace (InitialStrip a)]
    (r : Record) (hr : r.bound < a) (hvalid : r.Valid (physicalPoint (a := a))) :
    SeparationSet a where
  carrier := physicalPoint ⁻¹' r.carrier
  bound := r.bound
  below := hr
  support x hx := by
    have h := r.support (physicalPoint x) hx
    simpa only [physicalPoint, physicalEquiv.apply_symm_apply] using h
  cut := r.cut
  isOpen := hvalid.isOpen
  closed := by
    cases hc : r.cut with
    | none => simpa only [hc] using hvalid.closed
    | some k =>
      have hheight (x : InitialStrip a) : (physicalPoint x).2.2 = x.val.2 :=
        congrArg Prod.snd (physicalEquiv.apply_symm_apply x.val)
      simpa only [hc, hheight, mem_preimage] using hvalid.closed

/-- A newly selected separation set becomes a fixed subset of the original carrier. -/
def ofSeparationSet {a : OmegaOne} [TopologicalSpace (InitialStrip a)]
    (r : SeparationSet a) : Record where
  carrier := physicalEquiv ⁻¹' (Subtype.val '' r.carrier)
  bound := r.bound
  support := by
    rintro x ⟨y, hy, he⟩
    rw [← he]
    exact r.support y hy
  cut := r.cut

/-- The fixed record restricts back to the exact newly selected separation set. -/
theorem ofSeparationSet_preimage {a : OmegaOne} [TopologicalSpace (InitialStrip a)]
    (r : SeparationSet a) : physicalPoint ⁻¹' (ofSeparationSet r).carrier = r.carrier := by
  ext x
  change physicalEquiv (physicalEquiv.symm x.val) ∈ Subtype.val '' r.carrier ↔ _
  rw [physicalEquiv.apply_symm_apply]
  exact Subtype.val_injective.mem_set_image

/-- A newly selected separation set has the required original-carrier validity. -/
theorem valid_ofSeparationSet {a : OmegaOne} [TopologicalSpace (InitialStrip a)]
    (r : SeparationSet a) : (ofSeparationSet r).Valid (physicalPoint (a := a)) := by
  constructor
  · rw [ofSeparationSet_preimage]
    exact r.isOpen
  · have hheight (x : InitialStrip a) : (physicalPoint x).2.2 = x.val.2 :=
      congrArg Prod.snd (physicalEquiv.apply_symm_apply x.val)
    have hcar (x : InitialStrip a) :
        physicalPoint x ∈ (ofSeparationSet r).carrier ↔ x ∈ r.carrier := by
      change x ∈ physicalPoint ⁻¹' (ofSeparationSet r).carrier ↔ _
      rw [ofSeparationSet_preimage]
    change match r.cut with
      | none => IsClosed ((physicalPoint (a := a)) ⁻¹' (ofSeparationSet r).carrier)
      | some k => IsOpen {x : InitialStrip a | (physicalPoint x).2.2 < k ∧
          physicalPoint x ∉ (ofSeparationSet r).carrier}
    cases hc : r.cut with
    | none =>
      rw [ofSeparationSet_preimage]
      simpa only [hc] using r.closed
    | some k =>
      simp_rw [hheight, hcar]
      simpa only [hc] using r.closed

end Record

end TopologyByExample.NyikosDowker
end

/-! ## Data and invariants for the Nyikos ordinal recursion -/

noncomputable section
open Set Filter Topology

namespace TopologyByExample.NyikosDowker

open OrdinalCombinatorics

/-- Indices for the one `Z` record and the two sequences `W` and `G`. -/
abbrev BookIndex := Unit ⊕ (ℕ ⊕ ℕ)

/-- The globally clopen record index. -/
def zIndex : BookIndex := .inl ()

/-- The finite-height containment record index. -/
def wIndex (k : ℕ) : BookIndex := .inr (.inl k)

/-- The deleted-rectangle separation record index. -/
def gIndex (k : ℕ) : BookIndex := .inr (.inr k)

/-- An empty fixed record, used when no separation requirement is scheduled. -/
def emptyRecord (b : OmegaOne) (cut : Option ℕ) : Record where
  carrier := ∅
  bound := b
  support := by simp
  cut := cut

/-- All choices made when the block at `a` is attached. -/
structure StageDatum (a : OmegaOne) where
  /-- The actual topology through the completed block. -/
  topology : TopologicalSpace (Through a)
  /-- The new records, kept as fixed subsets of the final carrier. -/
  record : BookIndex → Record
  /-- The new points' compact clopen tail neighbourhoods. -/
  neighbourhood : NewIndex → ℕ → Set Point

instance (a : OmegaOne) : Nonempty (StageDatum a) :=
  ⟨⟨⊥, fun _ ↦ emptyRecord (blockCoordinate a 0) none, fun _ _ ↦ ∅⟩⟩

namespace StageDatum

variable {a : OmegaOne} (d : StageDatum a)

/-- A completed stage with its chosen topology. -/
def Space (_d : StageDatum a) := Through a

instance : TopologicalSpace d.Space := d.topology

/-- The original-carrier trace map on a completed stage. -/
def point (x : d.Space) : Point := x.val

/-- The stage-local invariants, including the exact new neighbourhoods and separation records. -/
structure LocalGood : Prop where
  firstCountable : FirstCountableTopology d.Space
  hausdorff : T2Space d.Space
  locallyCompact : LocallyCompactSpace d.Space
  zeroDimensional : ZeroDimensionalSpace d.Space
  rectangles : ∀ b k, IsOpen {x : d.Space |
    (physicalEquiv x.val).1 < b ∧ x.val.2.2 < k}
  record_valid : ∀ i, (d.record i).Valid d.point
  record_bound : ∀ i, (d.record i).bound ≤ blockCoordinate a 0
  z_cut : (d.record zIndex).cut = none
  w_cut : ∀ k, (d.record (wIndex k)).cut = some k
  g_cut : ∀ k, (d.record (gIndex k)).cut = some k
  w_height : ∀ k, (d.record (wIndex k)).carrier ⊆ {x | x.2.2 < k}
  g_contains : ∀ k (x : Before a), k ≤ x.val.2.2 → x.val ∈ (d.record (gIndex k)).carrier
  basis : ∀ j, (𝓝 (show d.Space from newPoint a j)).HasBasis (fun _ : ℕ ↦ True)
    (fun n ↦ d.point ⁻¹' d.neighbourhood j n)
  compact : ∀ j n, IsCompact (d.point ⁻¹' d.neighbourhood j n)
  clopen : ∀ j n, IsClopen (d.point ⁻¹' d.neighbourhood j n)
  support : ∀ j n x, x ∈ d.neighbourhood j n →
    x = (a, j) ∨ (x.1 < a ∧ x.2.2 ≤ j.2)

/-- Compatibility with all previously chosen stages and their actual separation sets. -/
structure Good (h : ∀ b, b < a → StageDatum b) : Prop extends LocalGood d where
  coherent : ∀ b (hb : b < a),
    @IsOpenEmbedding (Through b) (Through a) (h b hb).topology d.topology
      (throughInclusion hb.le)
  records_preserved : ∀ b (hb : b < a) i, ((h b hb).record i).Valid d.point

/-- A valid earlier family determines the coherent history used for the next step. -/
def history (h : ∀ b, b < a → StageDatum b)
    (hg : ∀ b (hb : b < a), (h b hb).Good (fun c hc ↦ h c (hc.trans hb))) : History a where
  topology b := (h b.val b.property).topology
  coherent b c hbc := by
    rcases lt_or_eq_of_le hbc with hlt | heq
    · exact (hg c.val c.property).coherent b.val hlt
    · subst c
      let : TopologicalSpace (Through b.val) := (h b.val b.property).topology
      exact IsOpenEmbedding.id

/-- The history retains the earlier first-countable topologies. -/
theorem history_firstCountable (h : ∀ b, b < a → StageDatum b)
    (hg : ∀ b (hb : b < a), (h b hb).Good (fun c hc ↦ h c (hc.trans hb)))
    (b : Iio a) : FirstCountableTopology ((history h hg).Stage b) :=
  (hg b.val b.property).firstCountable

/-- The history retains the earlier Hausdorff topologies. -/
theorem history_t2Space (h : ∀ b, b < a → StageDatum b)
    (hg : ∀ b (hb : b < a), (h b hb).Good (fun c hc ↦ h c (hc.trans hb)))
    (b : Iio a) : T2Space ((history h hg).Stage b) :=
  (hg b.val b.property).hausdorff

/-- The history retains the earlier locally compact topologies. -/
theorem history_locallyCompact (h : ∀ b, b < a → StageDatum b)
    (hg : ∀ b (hb : b < a), (h b hb).Good (fun c hc ↦ h c (hc.trans hb)))
    (b : Iio a) : LocallyCompactSpace ((history h hg).Stage b) :=
  (hg b.val b.property).locallyCompact

/-- The history retains the earlier clopen bases. -/
theorem history_zeroDimensional (h : ∀ b, b < a → StageDatum b)
    (hg : ∀ b (hb : b < a), (h b hb).Good (fun c hc ↦ h c (hc.trans hb)))
    (b : Iio a) : ZeroDimensionalSpace ((history h hg).Stage b) :=
  (hg b.val b.property).zeroDimensional

/-- Every earlier separation record remains valid in the topology before the next block. -/
theorem history_record_valid (h : ∀ b, b < a → StageDatum b)
    (hg : ∀ b (hb : b < a), (h b hb).Good (fun c hc ↦ h c (hc.trans hb)))
    (b : Iio a) (i : BookIndex) :
    ((h b.val b.property).record i).Valid
      (fun x : (history h hg).Space ↦ x.val) := by
  apply Record.valid_history (history h hg) _ b
  intro c hbc
  rcases lt_or_eq_of_le hbc with hlt | heq
  · exact (hg c.val c.property).records_preserved b.val hlt i
  · subst c
    exact (hg b.val b.property).record_valid i

end StageDatum

end TopologyByExample.NyikosDowker
end

/-! ## Scheduled countable sets and ladder centres -/

noncomputable section
open Set Filter Topology

namespace TopologyByExample.NyikosDowker

open OrdinalCombinatorics

/-- The actual countable set scheduled at a nonzero block boundary. -/
def scheduled (E : StripEnumeration) (a : OmegaOne) (ha : 0 < a.toOrd.val) : Set Point :=
  physicalEquiv ⁻¹' E.listed ⟨blockCoordinate a 0, isSuccLimit_blockStart a ha⟩

/-- The scheduled set has a strict physical bound before the new block. -/
theorem scheduled_bounded (E : StripEnumeration) (a : OmegaOne) (ha : 0 < a.toOrd.val) :
    ∃ b < blockCoordinate a 0, ∀ x ∈ scheduled E a ha, (physicalEquiv x).1 < b := by
  obtain ⟨b, hb, hE⟩ := E.bounded ⟨blockCoordinate a 0, isSuccLimit_blockStart a ha⟩
  exact ⟨b, hb, fun x hx ↦ hE hx⟩

/-- Every point scheduled at a block already belongs to its earlier carrier. -/
theorem scheduled_before (E : StripEnumeration) (a : OmegaOne) (ha : 0 < a.toOrd.val) :
    scheduled E a ha ⊆ {x | x.1 < a} := by
  obtain ⟨b, hb, h⟩ := scheduled_bounded E a ha
  intro x hx
  exact (blockCoordinate_lt_start_iff x.1 a x.2.1).1 ((h x hx).trans hb)

/-- No countable subset is lost by passing from limit ordinals to block indices. -/
theorem exists_scheduled (E : StripEnumeration) (A : Set Point) (hA : A.Countable) :
    ∃ a : OmegaOne, ∃ ha : 0 < a.toOrd.val, scheduled E a ha = A := by
  obtain ⟨b, hb⟩ := E.enumerates (physicalEquiv '' A) (hA.image physicalEquiv)
  obtain ⟨a, ha, hab⟩ := exists_blockStart b
  refine ⟨a, ha, ?_⟩
  dsimp only [scheduled]
  rw [hab, hb]
  exact preimage_image_eq A physicalEquiv.injective

namespace StageDatum

variable {a : OmegaOne} (d : StageDatum a)

/-- The current stage fulfils its scheduled separation and specified ladder requirements. -/
structure Selected (E : StripEnumeration) (G : GuessingLadderSystem) : Prop where
  closed_cover : ∀ ha : 0 < a.toOrd.val, IsClosed (d.point ⁻¹' scheduled E a ha) →
    scheduled E a ha ⊆ (d.record zIndex).carrier
  relative_cover : ∀ (ha : 0 < a.toOrd.val) k,
    scheduled E a ha ⊆ {x | x.2.2 < k} →
    IsClosed ((fun x : {x : d.Space | x.val.2.2 < k} ↦ x.val.val) ⁻¹' scheduled E a ha) →
      scheduled E a ha ⊆ (d.record zIndex).carrier ∨
        scheduled E a ha ⊆ (d.record (wIndex k)).carrier
  centres : ∀ (ha : 0 < a.toOrd.val) (j : NewIndex) (m n : ℕ), m ≤ n →
    ∀ i : Fin (j.2 + 1),
      physicalEquiv.symm
        ((G.ladder ⟨blockCoordinate a 0, isSuccLimit_blockStart a ha⟩).point
          (tripleEquiv (j, n)), i.val) ∈ d.neighbourhood j m

end StageDatum

end TopologyByExample.NyikosDowker
end

/-! ## The earlier physical strip in the recursive construction -/

noncomputable section
open Set Filter Topology

namespace TopologyByExample.NyikosDowker.StageDatum

open OrdinalCombinatorics

variable {a : OmegaOne} (h : ∀ b, b < a → StageDatum b)
variable (hg : ∀ b (hb : b < a), (h b hb).Good (fun c hc ↦ h c (hc.trans hb)))

/-- The earlier stage on its original physical ordinal-strip carrier. -/
def Earlier (_h : ∀ b, b < a → StageDatum b)
    (_hg : ∀ b (hb : b < a), (_h b hb).Good (fun c hc ↦ _h c (hc.trans hb))) :=
  InitialStrip (blockCoordinate a 0)

instance : TopologicalSpace (Earlier h hg) :=
  TopologicalSpace.induced (show Earlier h hg → (history h hg).Space from (beforeEquiv a).symm)
    inferInstance

/-- Exact identification with the coherent open union of the previous stages. -/
def earlierHomeomorph : Earlier h hg ≃ₜ (history h hg).Space :=
  Equiv.toHomeomorphOfIsInducing
    (show Earlier h hg ≃ (history h hg).Space from (beforeEquiv a).symm) ⟨rfl⟩

/-- The history identification preserves the actual point of the final carrier. -/
@[simp]
theorem earlierHomeomorph_point (x : Earlier h hg) :
    (earlierHomeomorph h hg x).val = physicalEquiv.symm x.val := rfl

/-- The earlier physical strip is countable. -/
instance : Countable (Earlier h hg) := inferInstanceAs
  (Countable (InitialStrip (blockCoordinate a 0)))

/-- First countability holds before the next block is attached. -/
instance : FirstCountableTopology (Earlier h hg) := by
  let (b : Iio a) : FirstCountableTopology ((history h hg).Stage b) :=
    history_firstCountable h hg b
  exact (earlierHomeomorph h hg).isEmbedding.firstCountableTopology

/-- Hausdorffness holds before the next block is attached. -/
instance : T2Space (Earlier h hg) := by
  let (b : Iio a) : T2Space ((history h hg).Stage b) := history_t2Space h hg b
  exact (earlierHomeomorph h hg).isEmbedding.t2Space

/-- Local compactness holds before the next block is attached. -/
instance : LocallyCompactSpace (Earlier h hg) := by
  let (b : Iio a) : T2Space ((history h hg).Stage b) := history_t2Space h hg b
  let (b : Iio a) : LocallyCompactSpace ((history h hg).Stage b) :=
    history_locallyCompact h hg b
  exact (earlierHomeomorph h hg).isOpenEmbedding.locallyCompactSpace

/-- The earlier topology has a clopen basis. -/
instance : ZeroDimensionalSpace (Earlier h hg) := by
  let (b : Iio a) : T2Space ((history h hg).Stage b) := history_t2Space h hg b
  let (b : Iio a) : LocallyCompactSpace ((history h hg).Stage b) :=
    history_locallyCompact h hg b
  let (b : Iio a) : ZeroDimensionalSpace ((history h hg).Stage b) :=
    history_zeroDimensional h hg b
  exact zeroDimensionalSpace_of_isInducing (earlierHomeomorph h hg).isInducing

/-- The discrete expansion hypothesis follows from countability and local compactness. -/
instance : CollectionwiseNormalSpace (Earlier h hg) :=
  collectionwiseNormalSpace_of_countable_locallyCompact

/-- All physical initial rectangles are open before the new block. -/
theorem earlier_rectangles (b : OmegaOne) (k : ℕ) :
    IsOpen {x : Earlier h hg | x.val.1 < b ∧ x.val.2 < k} := by
  have hU : IsOpen {x : (history h hg).Space |
      (physicalEquiv x.val).1 < b ∧ x.val.2.2 < k} := by
    apply ((history h hg).isOpen_iff _).2
    intro c
    exact (hg c.val c.property).rectangles b k
  have hheight (x : Earlier h hg) : (physicalEquiv.symm x.val).2.2 = x.val.2 :=
    congrArg Prod.snd (physicalEquiv.apply_symm_apply x.val)
  convert hU.preimage (earlierHomeomorph h hg).continuous using 1
  ext x
  simp only [mem_preimage, mem_ofPred_eq, earlierHomeomorph_point,
    physicalEquiv.apply_symm_apply, hheight]

include hg in
/-- An earlier record's bound is strictly below the current physical boundary. -/
theorem earlier_record_bound (b : Iio a) (i : BookIndex) :
    ((h b.val b.property).record i).bound < blockCoordinate a 0 :=
  ((hg b.val b.property).record_bound i).trans_lt
    ((blockCoordinate_lt_start_iff b.val a 0).2 b.property)

/-- Earlier fixed records satisfy precisely the successor selection invariant. -/
theorem earlier_record_valid (b : Iio a) (i : BookIndex) :
    ((h b.val b.property).record i).Valid
      (fun x : Earlier h hg ↦ physicalEquiv.symm x.val) := by
  exact (history_record_valid h hg b i).preimage (earlierHomeomorph h hg).continuous

end TopologyByExample.NyikosDowker.StageDatum
end
