/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.NyikosPart01

/-!
# Nyikos's spaces and related constructions (part 2)

Consolidated module combining the following components:
- `NyikosAttachment`: One simultaneous successor attachment
- `NyikosChoice`: Choosing the next Nyikos attachment from a valid history
- `NyikosRecordExtension`: Fixed records in a successor topology
- `NyikosStageExtension`: The completed successor stage and its local invariants
- `NyikosInitialBlock`: The initial discrete block
- `NyikosStep`: Extending a valid Nyikos history by its next block
- `NyikosSelectedStep`: The successor fulfils the scheduled requirements
- `NyikosRecursion`: The complete ordinal recursion for the Nyikos space
- `NyikosConstruction`: The recursively constructed Nyikos topology
- `NyikosGlobalBases`: Global neighbourhoods and separation records
- `NyikosClosure`: Propagation of a ladder row through later blocks

This file was written by Codex (OpenAI's AI model) and Gemini (Google's AI model) working under
the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

/-! ## One simultaneous successor attachment -/

noncomputable section
open Set Topology

namespace TopologyByExample.NyikosDowker

open OrdinalCombinatorics

/-- The earlier records together with the current `Z` and `W` records. -/
def attachmentRecord {a : OmegaOne} [TopologicalSpace (InitialStrip a)] {ι : Type*}
    (old : ι → SeparationSet a) {A : Set (InitialStrip a)} (s : NewSeparators A) :
    ι ⊕ Option ℕ → SeparationSet a :=
  Sum.elim old (Option.elim · s.z s.w)

/-- The simultaneous choices for adjoining a complete new block. -/
structure Attachment {a : OmegaOne} [TopologicalSpace (InitialStrip a)] {ι : Type*}
    (L : Ladder a) (A : Set (InitialStrip a)) (old : ι → SeparationSet a) where
  /-- Actual bounded separation sets chosen for the current scheduled set. -/
  separators : NewSeparators A
  /-- One list containing all earlier and newly chosen separation records. -/
  enumerate : ℕ → (ι ⊕ Option ℕ)
  surjective : Function.Surjective enumerate
  /-- The actual compact clopen pieces preserving every listed record. -/
  pieces : SuccessorPieces L (attachmentRecord old separators ∘ enumerate)

/-- A single concrete attachment preserves all countably many earlier and current records. -/
theorem exists_attachment {a : OmegaOne} [TopologicalSpace (InitialStrip a)]
    [T2Space (InitialStrip a)] [WeaklyLocallyCompactSpace (InitialStrip a)]
    [ZeroDimensionalSpace (InitialStrip a)]
    (hrect : ∀ b k, IsOpen {x : InitialStrip a | x.val.1 < b ∧ x.val.2 < k})
    {ι : Type*} [Countable ι] (L : Ladder a) (A : Set (InitialStrip a))
    (old : ι → SeparationSet a) (b : OmegaOne) (hb : b < a)
    (hAb : A ⊆ {x | x.val.1 < b}) : Nonempty (Attachment L A old) := by
  let := collectionwiseNormalSpace_of_countable_locallyCompact (X := InitialStrip a)
  obtain ⟨s⟩ := exists_newSeparators hrect A b hb hAb
  obtain ⟨e, he⟩ := exists_surjective_nat (ι ⊕ Option ℕ)
  obtain ⟨P⟩ := exists_preserving_successor_pieces L hrect (attachmentRecord old s ∘ e)
  exact ⟨⟨s, e, he, P⟩⟩

namespace Attachment

variable {a : OmegaOne} [TopologicalSpace (InitialStrip a)] {ι : Type*}
variable {L : Ladder a} {A : Set (InitialStrip a)} {old : ι → SeparationSet a}
variable (T : Attachment L A old)

/-- Every earlier record occurs in the actual finite-avoidance list. -/
theorem old_occurs (i : ι) :
    ∃ n, (attachmentRecord old T.separators ∘ T.enumerate) n = old i := by
  obtain ⟨n, hn⟩ := T.surjective (.inl i)
  exact ⟨n, by simp only [Function.comp_apply, hn, attachmentRecord, Sum.elim_inl]⟩

/-- The new globally clopen record occurs in the actual finite-avoidance list. -/
theorem z_occurs :
    ∃ n, (attachmentRecord old T.separators ∘ T.enumerate) n = T.separators.z := by
  obtain ⟨n, hn⟩ := T.surjective (.inr none)
  exact ⟨n, by
    simp only [Function.comp_apply, hn, attachmentRecord, Sum.elim_inr, Option.elim_none]⟩

/-- Every new finite-height record occurs in the actual finite-avoidance list. -/
theorem w_occurs (k : ℕ) :
    ∃ n, (attachmentRecord old T.separators ∘ T.enumerate) n = T.separators.w k := by
  obtain ⟨n, hn⟩ := T.surjective (.inr (some k))
  exact ⟨n, by
    simp only [Function.comp_apply, hn, attachmentRecord, Sum.elim_inr, Option.elim_some]⟩

end Attachment

end TopologyByExample.NyikosDowker
end

/-! ## Choosing the next Nyikos attachment from a valid history -/

noncomputable section
open Set Topology

namespace TopologyByExample.NyikosDowker.StageDatum

open OrdinalCombinatorics

variable {a : OmegaOne} (h : ∀ b, b < a → StageDatum b)
variable (hg : ∀ b (hb : b < a), (h b hb).Good (fun c hc ↦ h c (hc.trans hb)))

/-- The earlier topology written explicitly on the physical initial-strip type. -/
@[instance_reducible]
def earlierTopology : TopologicalSpace (InitialStrip (blockCoordinate a 0)) :=
  inferInstanceAs (TopologicalSpace (Earlier h hg))

/-- The earlier fixed records in the exact interface required by the compact-piece selector. -/
def earlierSeparations :
    letI := earlierTopology h hg
    Iio a × BookIndex → SeparationSet (blockCoordinate a 0) := by
  letI := earlierTopology h hg
  intro i
  exact ((h i.1.val i.1.property).record i.2).toSeparationSet
    (earlier_record_bound h hg i.1 i.2) (earlier_record_valid h hg i.1 i.2)

/-- The scheduled countable set as a subset of the actual earlier physical strip. -/
def earlierScheduled (E : StripEnumeration) (ha : 0 < a.toOrd.val) :
    Set (InitialStrip (blockCoordinate a 0)) :=
  Record.physicalPoint ⁻¹' scheduled E a ha

/-- The actual attachment chosen from the previous stages at a nonzero block. -/
def chooseAttachment (E : StripEnumeration) (G : GuessingLadderSystem)
    (ha : 0 < a.toOrd.val) :
    letI := earlierTopology h hg
    Attachment (G.ladder ⟨blockCoordinate a 0, isSuccLimit_blockStart a ha⟩)
      (earlierScheduled E ha) (earlierSeparations h hg) := by
  letI := earlierTopology h hg
  let : T2Space (InitialStrip (blockCoordinate a 0)) := inferInstanceAs (T2Space (Earlier h hg))
  let : LocallyCompactSpace (InitialStrip (blockCoordinate a 0)) :=
    inferInstanceAs (LocallyCompactSpace (Earlier h hg))
  let : ZeroDimensionalSpace (InitialStrip (blockCoordinate a 0)) :=
    inferInstanceAs (ZeroDimensionalSpace (Earlier h hg))
  apply Classical.choice
  obtain ⟨b, hb, hE⟩ := E.bounded ⟨blockCoordinate a 0, isSuccLimit_blockStart a ha⟩
  have hrect : ∀ b k, IsOpen {x : InitialStrip (blockCoordinate a 0) |
      x.val.1 < b ∧ x.val.2 < k} := earlier_rectangles h hg
  apply exists_attachment hrect
    (G.ladder ⟨blockCoordinate a 0, isSuccLimit_blockStart a ha⟩)
    (earlierScheduled E ha) (earlierSeparations h hg) b hb
  intro x hx
  apply hE
  simpa only [earlierScheduled, scheduled, mem_preimage, Record.physicalPoint,
    physicalEquiv.apply_symm_apply] using hx

end TopologyByExample.NyikosDowker.StageDatum
end

/-! ## Fixed records in a successor topology -/

noncomputable section
open Set Topology

namespace TopologyByExample.NyikosDowker.SuccessorPieces

open OrdinalCombinatorics

variable {a : OmegaOne} [TopologicalSpace (InitialStrip (blockCoordinate a 0))]
variable {L : Ladder (blockCoordinate a 0)} {R : ℕ → SeparationSet (blockCoordinate a 0)}
variable (P : SuccessorPieces L R)

/-- The point of the original carrier represented by a point in the extension model. -/
def modelPoint (z : P.data.Model) : Point := physicalEquiv.symm (P.coordinates z)

/-- The model point agrees with the exact completed-block carrier identification. -/
theorem modelPoint_eq (z : P.data.Model) :
    P.modelPoint z = (P.blockModelEquiv.symm z).val := by
  have he := P.coordinates_blockModelEquiv (P.blockModelEquiv.symm z)
  rw [P.blockModelEquiv.apply_symm_apply] at he
  simpa only [modelPoint, physicalEquiv.symm_apply_apply] using congrArg physicalEquiv.symm he

/-- Distinct model points represent distinct points of the original carrier. -/
theorem injective_modelPoint : Function.Injective P.modelPoint := by
  intro x y hxy
  apply P.blockModelEquiv.symm.injective
  apply Subtype.ext
  simpa only [P.modelPoint_eq] using hxy

/-- The original point of a point in the transported completed stage is unchanged. -/
@[simp]
theorem modelPoint_modelHomeomorph (x : P.Space) :
    P.modelPoint (P.modelHomeomorph x) = x.val := by
  rw [P.modelPoint_eq]
  exact congrArg Subtype.val (P.blockModelEquiv.symm_apply_apply x)

/-- An old model point is the original earlier physical-strip point. -/
@[simp]
theorem modelPoint_old (x : InitialStrip (blockCoordinate a 0)) :
    P.modelPoint (P.data.old x) = Record.physicalPoint x := by
  simp only [modelPoint, P.coordinates_old, Record.physicalPoint]

/-- A newly added model point is the designated point of the new block. -/
@[simp]
theorem modelPoint_added (j : NewIndex) : P.modelPoint (P.data.added j) = (a, j) := by
  apply physicalEquiv.injective
  simp only [modelPoint, physicalEquiv.apply_symm_apply, P.coordinates_added]
  rfl

/-- Model heights are the actual vertical coordinates of the original points. -/
theorem modelPoint_height (z : P.data.Model) :
    (P.modelPoint z).2.2 = P.data.height (fun x ↦ x.val.2) Prod.snd z := by
  obtain ⟨w, rfl⟩ := P.data.bijective_pointMap.surjective z
  cases w with
  | inl x =>
    simp only [Sum.elim_inl, P.modelPoint_old, P.data.height_old]
    exact congrArg Prod.snd (physicalEquiv.apply_symm_apply x.val)
  | inr j => simp only [Sum.elim_inr, P.modelPoint_added, P.data.height_added]

/-- An earlier bounded fixed record contains exactly its old points in the extension model. -/
theorem record_preimage (r : Record) (hr : r.bound < blockCoordinate a 0) :
    P.modelPoint ⁻¹' r.carrier = P.data.old '' (Record.physicalPoint ⁻¹' r.carrier) := by
  ext z
  obtain ⟨w, rfl⟩ := P.data.bijective_pointMap.surjective z
  cases w with
  | inl x =>
    simp only [Sum.elim_inl, mem_preimage, P.modelPoint_old, P.data.old_mem_image]
  | inr j =>
    change P.modelPoint (P.data.added j) ∈ r.carrier ↔ _
    rw [P.modelPoint_added]
    have hj : (a, j) ∉ r.carrier := by
      intro h
      have hb := (r.support (a, j) h).trans hr
      exact (not_lt_of_ge (start_le_blockCoordinate a j.1)) hb
    exact iff_of_false hj (P.data.added_notMem_image _ j)

/-- Any earlier record represented in the finite-avoidance list remains valid in the model. -/
theorem valid_model_record (r : Record) (hr : r.bound < blockCoordinate a 0)
    (m : ℕ) (hcarrier : Record.physicalPoint ⁻¹' r.carrier = (R m).carrier)
    (hcut : r.cut = (R m).cut) : r.Valid P.modelPoint := by
  have he : P.modelPoint ⁻¹' r.carrier = P.data.old '' (R m).carrier := by
    rw [P.record_preimage r hr, hcarrier]
  constructor
  · rw [he]
    exact P.data.isOpenEmbedding_old.isOpenMap _ (R m).isOpen
  · cases hc : r.cut with
    | none =>
      rw [he]
      exact (P.isClopen_old_image (hcut.symm.trans hc)).isClosed
    | some k =>
      have hmc : (R m).cut = some k := hcut.symm.trans hc
      have hcompl : IsOpen {x | x.val.2 < k ∧ x ∉ (R m).carrier} := by
        simpa only [hmc] using (R m).closed
      have hO := P.data.isOpen_height_sdiff_old_image (fun x ↦ x.val.2) Prod.snd
        hcompl P.height (fun j hj ↦ P.avoids m j (by
          simpa [SeparationSet.relevant, hmc] using hj))
      have hmem (z : P.data.Model) : P.modelPoint z ∈ r.carrier ↔
          z ∈ P.data.old '' (R m).carrier := by
        change z ∈ P.modelPoint ⁻¹' r.carrier ↔ _
        rw [he]
      simpa only [P.modelPoint_height, hmem] using hO

/-- The same fixed record is valid in the actual completed ordinal carrier. -/
theorem valid_stage_record (r : Record) (hr : r.bound < blockCoordinate a 0)
    (m : ℕ) (hcarrier : Record.physicalPoint ⁻¹' r.carrier = (R m).carrier)
    (hcut : r.cut = (R m).cut) : r.Valid (fun x : P.Space ↦ x.val) := by
  simpa only [Function.comp_def, P.modelPoint_modelHomeomorph] using
    (P.valid_model_record r hr m hcarrier hcut).preimage P.modelHomeomorph.continuous

/-- The new `G` separator is a fixed record with bound at the beginning of the new block. -/
def gRecord (k : ℕ) : Record where
  carrier := P.modelPoint '' P.data.separator Prod.snd k
  bound := blockCoordinate a 0
  support := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, rfl⟩ := P.data.separator_subset_old Prod.snd k hz
    simpa only [P.modelPoint_old, Record.physicalPoint, physicalEquiv.apply_symm_apply]
      using x.property
  cut := some k

/-- The new `G` record has open complement below its designated height. -/
theorem valid_gRecord_model
    (hopen : ∀ n, IsOpen {x : InitialStrip (blockCoordinate a 0) | x.val.2 < n})
    (k : ℕ) : (P.gRecord k).Valid P.modelPoint := by
  have he : P.modelPoint ⁻¹' (P.gRecord k).carrier = P.data.separator Prod.snd k :=
    preimage_image_eq _ P.injective_modelPoint
  constructor
  · rw [he]
    exact P.data.isOpen_separator Prod.snd k
  · change IsOpen {z | (P.modelPoint z).2.2 < k ∧ P.modelPoint z ∉ (P.gRecord k).carrier}
    have hmem (z : P.data.Model) :
        P.modelPoint z ∈ (P.gRecord k).carrier ↔ z ∈ P.data.separator Prod.snd k := by
      change z ∈ P.modelPoint ⁻¹' (P.gRecord k).carrier ↔ _
      rw [he]
    simp_rw [P.modelPoint_height, hmem]
    have hcl := (P.data.isClopen_separator_trace (fun x ↦ x.val.2) Prod.snd k).isClosed
    have hU := P.data.isOpen_height_lt (fun x ↦ x.val.2) Prod.snd hopen P.height k
    have himage : {z | P.data.height (fun x ↦ x.val.2) Prod.snd z < k ∧
        z ∉ P.data.separator Prod.snd k} =
        Subtype.val '' ({z : {z | P.data.height (fun x ↦ x.val.2) Prod.snd z < k} |
          z.val ∈ P.data.separator Prod.snd k}ᶜ) := by
      ext z
      constructor
      · intro hz
        exact ⟨⟨z, hz.1⟩, hz.2, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.property, hz⟩
    rw [himage]
    exact hU.isOpenEmbedding_subtypeVal.isOpenMap _ hcl.isOpen_compl

end TopologyByExample.NyikosDowker.SuccessorPieces
end

/-! ## The completed successor stage and its local invariants -/

noncomputable section
open Set Filter Topology

namespace TopologyByExample.NyikosDowker

open OrdinalCombinatorics

namespace SuccessorPieces

variable {a : OmegaOne} [TopologicalSpace (InitialStrip (blockCoordinate a 0))]
variable {L : Ladder (blockCoordinate a 0)} {R : ℕ → SeparationSet (blockCoordinate a 0)}
variable (P : SuccessorPieces L R)

/-- A new point is sent to its designated sequence limit by the exact model identification. -/
@[simp]
theorem modelHomeomorph_new (j : NewIndex) :
    P.modelHomeomorph (show P.Space from newPoint a j) = P.data.added j := by
  apply P.injective_modelPoint
  rw [P.modelPoint_modelHomeomorph, P.modelPoint_added]
  rfl

/-- The new-point neighbourhood as a fixed subset of the final carrier. -/
def neighbourhood (j : NewIndex) (n : ℕ) : Set Point := P.modelPoint '' P.data.tail j n

/-- Restriction of a fixed neighbourhood agrees exactly with the model tail. -/
theorem neighbourhood_trace (j : NewIndex) (n : ℕ) :
    (fun x : P.Space ↦ x.val) ⁻¹' P.neighbourhood j n =
      P.modelHomeomorph ⁻¹' P.data.tail j n := by
  ext x
  change x.val ∈ P.modelPoint '' P.data.tail j n ↔ _
  rw [← P.modelPoint_modelHomeomorph x, P.injective_modelPoint.mem_set_image]
  rfl

/-- The fixed tail sets give the required countable neighbourhood basis at a new point. -/
theorem hasBasis_neighbourhood (j : NewIndex) :
    (𝓝 (show P.Space from newPoint a j)).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ (fun x : P.Space ↦ x.val) ⁻¹' P.neighbourhood j n) := by
  simp_rw [P.neighbourhood_trace]
  have hb := (P.data.hasBasis_nhds_added j).comap P.modelHomeomorph
  have he := P.modelHomeomorph.nhds_eq_comap (show P.Space from newPoint a j)
  rw [P.modelHomeomorph_new] at he
  exact he.symm ▸ hb

/-- The fixed neighbourhoods have exactly the original first-coordinate and height support. -/
theorem neighbourhood_support (j : NewIndex) (n : ℕ) {x : Point}
    (hx : x ∈ P.neighbourhood j n) : x = (a, j) ∨ (x.1 < a ∧ x.2.2 ≤ j.2) := by
  obtain ⟨z, hz, rfl⟩ := hx
  rcases P.tail_support hz with rfl | hz
  · exact Or.inl (P.modelPoint_added j)
  · have he : physicalEquiv (P.modelPoint z) = P.coordinates z :=
      physicalEquiv.apply_symm_apply _
    have hfirst : blockCoordinate (P.modelPoint z).1 (P.modelPoint z).2.1 <
        blockCoordinate a 0 := by
      change (physicalEquiv (P.modelPoint z)).1 < _
      rw [he]
      exact hz.1
    refine Or.inr ⟨(blockCoordinate_lt_start_iff _ _ _).1 hfirst, ?_⟩
    change (physicalEquiv (P.modelPoint z)).2 ≤ j.2
    rw [he]
    exact hz.2

/-- The new deleted-rectangle record is valid on the actual completed carrier. -/
theorem valid_gRecord_stage
    (hopen : ∀ n, IsOpen {x : InitialStrip (blockCoordinate a 0) | x.val.2 < n}) (k : ℕ) :
    (P.gRecord k).Valid (fun x : P.Space ↦ x.val) := by
  simpa only [Function.comp_def, P.modelPoint_modelHomeomorph] using
    (P.valid_gRecord_model hopen k).preimage P.modelHomeomorph.continuous

end SuccessorPieces

namespace Attachment

variable {a : OmegaOne} [TopologicalSpace (InitialStrip (blockCoordinate a 0))]
variable {ι : Type*} {L : Ladder (blockCoordinate a 0)}
variable {A : Set (InitialStrip (blockCoordinate a 0))}
variable {old : ι → SeparationSet (blockCoordinate a 0)} (T : Attachment L A old)

/-- The complete new block, its actual neighbourhoods and its newly chosen fixed records. -/
def stageDatum : StageDatum a where
  topology := inferInstanceAs (TopologicalSpace T.pieces.Space)
  record := Sum.elim (fun _ ↦ Record.ofSeparationSet T.separators.z)
    (Sum.elim (fun k ↦ Record.ofSeparationSet (T.separators.w k)) T.pieces.gRecord)
  neighbourhood := T.pieces.neighbourhood

/-- All new separation records are valid in the completed topology. -/
theorem stage_record_valid
    (hrect : ∀ b k, IsOpen {x : InitialStrip (blockCoordinate a 0) |
      x.val.1 < b ∧ x.val.2 < k}) (i : BookIndex) :
    (T.stageDatum.record i).Valid T.stageDatum.point := by
  rcases i with ⟨⟩ | (k | k)
  · change (Record.ofSeparationSet T.separators.z).Valid (fun x : T.pieces.Space ↦ x.val)
    obtain ⟨m, hm⟩ := T.z_occurs
    apply T.pieces.valid_stage_record _ T.separators.z.below m
    · rw [Record.ofSeparationSet_preimage, hm]
    · change T.separators.z.cut = _
      rw [hm]
  · change (Record.ofSeparationSet (T.separators.w k)).Valid
      (fun x : T.pieces.Space ↦ x.val)
    obtain ⟨m, hm⟩ := T.w_occurs k
    apply T.pieces.valid_stage_record _ (T.separators.w k).below m
    · rw [Record.ofSeparationSet_preimage, hm]
    · change (T.separators.w k).cut = _
      rw [hm]
  · exact T.pieces.valid_gRecord_stage (isOpen_height_lt hrect) k

/-- The actual successor stage satisfies all local topological and bookkeeping invariants. -/
theorem stageDatum_localGood [T2Space (InitialStrip (blockCoordinate a 0))]
    [FirstCountableTopology (InitialStrip (blockCoordinate a 0))]
    [WeaklyLocallyCompactSpace (InitialStrip (blockCoordinate a 0))]
    [ZeroDimensionalSpace (InitialStrip (blockCoordinate a 0))]
    (hrect : ∀ b k, IsOpen {x : InitialStrip (blockCoordinate a 0) |
      x.val.1 < b ∧ x.val.2 < k}) : T.stageDatum.LocalGood := by
  refine {
    firstCountable := inferInstanceAs (FirstCountableTopology T.pieces.Space)
    hausdorff := inferInstanceAs (T2Space T.pieces.Space)
    locallyCompact := inferInstanceAs (LocallyCompactSpace T.pieces.Space)
    zeroDimensional := inferInstanceAs (ZeroDimensionalSpace T.pieces.Space)
    rectangles := ?_
    record_valid := T.stage_record_valid hrect
    record_bound := ?_
    z_cut := T.separators.z_cut
    w_cut := T.separators.w_cut
    g_cut := fun _ ↦ rfl
    w_height := ?_
    g_contains := ?_
    basis := T.pieces.hasBasis_neighbourhood
    compact := ?_
    clopen := ?_
    support := fun j n _ hx ↦ T.pieces.neighbourhood_support j n hx }
  · intro b k
    have hO := (T.pieces.isOpen_rectangle hrect b k).preimage T.pieces.modelHomeomorph.continuous
    change IsOpen {x : T.pieces.Space | (physicalEquiv x.val).1 < b ∧ x.val.2.2 < k}
    have he : {x : T.pieces.Space | (physicalEquiv x.val).1 < b ∧ x.val.2.2 < k} =
        T.pieces.modelHomeomorph ⁻¹'
          {z | (T.pieces.coordinates z).1 < b ∧ (T.pieces.coordinates z).2 < k} := by
      ext x
      change _ ↔ (T.pieces.coordinates (T.pieces.blockModelEquiv x)).1 < b ∧
        (T.pieces.coordinates (T.pieces.blockModelEquiv x)).2 < k
      exact Iff.of_eq (congrArg (fun q : OrdinalStrip ↦ q.1 < b ∧ q.2 < k)
        (T.pieces.coordinates_blockModelEquiv (show Through a from x)).symm)
    rw [he]
    exact hO
  · rintro (⟨⟩ | (k | k))
    · exact T.separators.z.below.le
    · exact (T.separators.w k).below.le
    · exact le_rfl
  · intro k x hx
    obtain ⟨y, hy, he⟩ := hx
    have hh := T.separators.w_height k hy
    have heq : y.val.2 = x.2.2 := congrArg Prod.snd he
    change x.2.2 < k
    exact heq ▸ hh
  · intro k x hx
    refine ⟨T.pieces.data.old (beforeEquiv a x), ?_, ?_⟩
    · exact T.pieces.data.old_mem_separator_of_le (fun y ↦ y.val.2) Prod.snd
        T.pieces.height k hx
    · rw [T.pieces.modelPoint_old]
      exact physicalEquiv.symm_apply_apply x.val
  · intro j n
    change IsCompact ((fun x : T.pieces.Space ↦ x.val) ⁻¹' T.pieces.neighbourhood j n)
    rw [T.pieces.neighbourhood_trace]
    exact T.pieces.modelHomeomorph.isCompact_preimage.2 (T.pieces.data.isCompact_tail j n)
  · intro j n
    change IsClopen ((fun x : T.pieces.Space ↦ x.val) ⁻¹' T.pieces.neighbourhood j n)
    rw [T.pieces.neighbourhood_trace]
    exact (T.pieces.data.isClopen_tail j n).preimage T.pieces.modelHomeomorph.continuous

end Attachment

end TopologyByExample.NyikosDowker
end

/-! ## The initial discrete block -/

noncomputable section
open Set Filter Topology

namespace TopologyByExample.NyikosDowker.StageDatum

open OrdinalCombinatorics

/-- No block precedes the index representing ordinal zero. -/
theorem not_lt_of_toOrd_zero {a : OmegaOne} (ha : a.toOrd.val = 0) (b : OmegaOne) : ¬ b < a := by
  intro hb
  have ho := (toOrd_lt_iff b a).2 hb
  rw [ha] at ho
  exact not_lt_of_ge (show (0 : Ordinal) ≤ b.toOrd.val from zero_le) ho

/-- The initial countable block has the discrete topology and empty separation records. -/
def initialDatum (a : OmegaOne) : StageDatum a where
  topology := ⊥
  record := Sum.elim (fun _ ↦ emptyRecord (blockCoordinate a 0) none)
    (Sum.elim (fun k ↦ emptyRecord (blockCoordinate a 0) (some k))
      (fun k ↦ emptyRecord (blockCoordinate a 0) (some k)))
  neighbourhood := fun j _ ↦ {(a, j)}

instance (a : OmegaOne) : DiscreteTopology (initialDatum a).Space := ⟨rfl⟩

/-- A fixed singleton neighbourhood restricts to the corresponding singleton stage point. -/
theorem initial_neighbourhood_trace (a : OmegaOne) (j : NewIndex) (n : ℕ) :
    (initialDatum a).point ⁻¹' (initialDatum a).neighbourhood j n =
      {(show (initialDatum a).Space from newPoint a j)} := by
  ext x
  change x.val = (a, j) ↔ x = (show (initialDatum a).Space from newPoint a j)
  constructor
  · intro hx
    exact @Subtype.ext Point (fun p ↦ p.1 ≤ a) x (newPoint a j) hx
  · exact congrArg (fun y : (initialDatum a).Space ↦ y.val)

/-- The actual initial discrete stage satisfies every local invariant. -/
theorem initialDatum_localGood (a : OmegaOne) (ha : a.toOrd.val = 0) :
    (initialDatum a).LocalGood := by
  refine {
    firstCountable := inferInstance
    hausdorff := inferInstance
    locallyCompact := inferInstance
    zeroDimensional := inferInstance
    rectangles := fun _ _ ↦ isOpen_discrete _
    record_valid := ?_
    record_bound := ?_
    z_cut := rfl
    w_cut := fun _ ↦ rfl
    g_cut := fun _ ↦ rfl
    w_height := fun _ ↦ empty_subset _
    g_contains := ?_
    basis := ?_
    compact := ?_
    clopen := fun _ _ ↦ ⟨isClosed_discrete _, isOpen_discrete _⟩
    support := ?_ }
  · rintro (⟨⟩ | (k | k))
    · exact ⟨isOpen_discrete _, isClosed_discrete _⟩
    · exact ⟨isOpen_discrete _, isOpen_discrete _⟩
    · exact ⟨isOpen_discrete _, isOpen_discrete _⟩
  · rintro (⟨⟩ | (k | k)) <;> exact le_rfl
  · intro _ x _
    exact (not_lt_of_toOrd_zero ha x.val.1 x.property).elim
  · intro j
    simp_rw [initial_neighbourhood_trace]
    rw [hasBasis_iff]
    intro U
    simp only [nhds_discrete, true_and, exists_const]
    change (show (initialDatum a).Space from newPoint a j) ∈ U ↔ _
    exact singleton_subset_iff.symm
  · intro j n
    rw [initial_neighbourhood_trace]
    exact isCompact_singleton
  · intro j _ x hx
    exact Or.inl hx

/-- There are no earlier compatibility or preservation requirements at the first block. -/
theorem initialDatum_good (a : OmegaOne) (ha : a.toOrd.val = 0)
    (h : ∀ b, b < a → StageDatum b) : (initialDatum a).Good h where
  toLocalGood := initialDatum_localGood a ha
  coherent b hb := (not_lt_of_toOrd_zero ha b hb).elim
  records_preserved b hb := (not_lt_of_toOrd_zero ha b hb).elim

/-- The first block has no scheduled nonzero-limit requirement. -/
theorem initialDatum_selected (a : OmegaOne) (ha : a.toOrd.val = 0)
    (E : StripEnumeration) (G : GuessingLadderSystem) : (initialDatum a).Selected E G where
  closed_cover hp := (not_lt_of_ge (ha ▸ le_rfl) hp).elim
  relative_cover hp := (not_lt_of_ge (ha ▸ le_rfl) hp).elim
  centres hp := (not_lt_of_ge (ha ▸ le_rfl) hp).elim

end TopologyByExample.NyikosDowker.StageDatum
end

/-! ## Extending a valid Nyikos history by its next block -/

noncomputable section
open Set Topology

namespace TopologyByExample.NyikosDowker.StageDatum

open OrdinalCombinatorics

variable {a : OmegaOne} (h : ∀ b, b < a → StageDatum b)
variable (hg : ∀ b (hb : b < a), (h b hb).Good (fun c hc ↦ h c (hc.trans hb)))

/-- An earlier completed stage included in the current physical initial strip. -/
def inclusionEarlier (b : Iio a) : (h b.val b.property).Space → Earlier h hg :=
  (earlierHomeomorph h hg).symm ∘ (history h hg).inclusion b

/-- The inclusion of an earlier completed stage is open with exactly its chosen topology. -/
theorem isOpenEmbedding_inclusionEarlier (b : Iio a) :
    IsOpenEmbedding (inclusionEarlier h hg b) :=
  (earlierHomeomorph h hg).symm.isOpenEmbedding.comp
    ((history h hg).isOpenEmbedding_inclusion b)

/-- The physical inclusion preserves the original point coordinates. -/
@[simp]
theorem inclusionEarlier_val (b : Iio a) (x : (h b.val b.property).Space) :
    (inclusionEarlier h hg b x).val = physicalEquiv x.val := rfl

/-- The actual next block datum chosen from the previous valid stages. -/
def nextDatum (E : StripEnumeration) (G : GuessingLadderSystem) (ha : 0 < a.toOrd.val) :
    StageDatum a :=
  letI := earlierTopology h hg
  (chooseAttachment h hg E G ha).stageDatum

/-- The next block has all required local properties. -/
theorem nextDatum_localGood (E : StripEnumeration) (G : GuessingLadderSystem)
    (ha : 0 < a.toOrd.val) : (nextDatum h hg E G ha).LocalGood := by
  let := earlierTopology h hg
  let : T2Space (InitialStrip (blockCoordinate a 0)) := inferInstanceAs (T2Space (Earlier h hg))
  let : LocallyCompactSpace (InitialStrip (blockCoordinate a 0)) :=
    inferInstanceAs (LocallyCompactSpace (Earlier h hg))
  let : FirstCountableTopology (InitialStrip (blockCoordinate a 0)) :=
    inferInstanceAs (FirstCountableTopology (Earlier h hg))
  let : ZeroDimensionalSpace (InitialStrip (blockCoordinate a 0)) :=
    inferInstanceAs (ZeroDimensionalSpace (Earlier h hg))
  have hrect : ∀ b k, IsOpen {x : InitialStrip (blockCoordinate a 0) |
      x.val.1 < b ∧ x.val.2 < k} := earlier_rectangles h hg
  exact (chooseAttachment h hg E G ha).stageDatum_localGood hrect

/-- The next block keeps all earlier topologies and all earlier actual separation sets. -/
theorem nextDatum_good (E : StripEnumeration) (G : GuessingLadderSystem)
    (ha : 0 < a.toOrd.val) : (nextDatum h hg E G ha).Good h := by
  let := earlierTopology h hg
  let T := chooseAttachment h hg E G ha
  refine {
    toLocalGood := nextDatum_localGood h hg E G ha
    coherent := ?_
    records_preserved := ?_ }
  · intro b hb
    have hcomp := T.pieces.isOpenEmbedding_oldInclusion.comp
      (isOpenEmbedding_inclusionEarlier h hg ⟨b, hb⟩)
    have he : T.pieces.oldInclusion ∘ inclusionEarlier h hg ⟨b, hb⟩ =
        (show (h b hb).Space → T.pieces.Space from throughInclusion hb.le) := by
      funext x
      apply Subtype.ext
      change ((beforeEquiv a).symm
        ((beforeEquiv a) ((history h hg).inclusion ⟨b, hb⟩ x))).val = x.val
      exact congrArg (fun y : Before a ↦ y.val) ((beforeEquiv a).symm_apply_apply
        (show Before a from (history h hg).inclusion ⟨b, hb⟩
          (show (history h hg).Stage ⟨b, hb⟩ from x)))
    rw [he] at hcomp
    exact hcomp
  · intro b hb i
    obtain ⟨m, hm⟩ := T.old_occurs (⟨b, hb⟩, i)
    apply T.pieces.valid_stage_record ((h b hb).record i)
      (earlier_record_bound h hg ⟨b, hb⟩ i) m
    · rw [hm]
      rfl
    · rw [hm]
      rfl

end TopologyByExample.NyikosDowker.StageDatum
end

/-! ## The successor fulfils the scheduled requirements -/

noncomputable section
open Set Topology

namespace TopologyByExample.NyikosDowker

open OrdinalCombinatorics

namespace SuccessorPieces

variable {a : OmegaOne} [TopologicalSpace (InitialStrip (blockCoordinate a 0))]
variable {L : Ladder (blockCoordinate a 0)} {R : ℕ → SeparationSet (blockCoordinate a 0)}
variable (P : SuccessorPieces L R)

/-- The old physical inclusion has the same final-carrier point. -/
@[simp]
theorem oldInclusion_val (x : InitialStrip (blockCoordinate a 0)) :
    (P.oldInclusion x).val = Record.physicalPoint x := rfl

/-- The old physical inclusion preserves vertical heights. -/
theorem oldInclusion_height (x : InitialStrip (blockCoordinate a 0)) :
    (P.oldInclusion x).val.2.2 = x.val.2 :=
  congrArg Prod.snd (physicalEquiv.apply_symm_apply x.val)

/-- A closed set in the completed carrier has closed earlier trace. -/
theorem isClosed_old_trace {S : Set Point}
    (hS : IsClosed ((fun x : P.Space ↦ x.val) ⁻¹' S)) :
    IsClosed ((Record.physicalPoint (a := blockCoordinate a 0)) ⁻¹' S) :=
  hS.preimage P.isOpenEmbedding_oldInclusion.continuous

/-- Relative closedness below a height cut also restricts to the earlier strip. -/
theorem isClosed_old_height_trace {S : Set Point} (k : ℕ)
    (hS : IsClosed ((fun x : {x : P.Space | x.val.2.2 < k} ↦ x.val.val) ⁻¹' S)) :
    IsClosed ((fun x : {x : InitialStrip (blockCoordinate a 0) | x.val.2 < k} ↦
      Record.physicalPoint x.val) ⁻¹' S) := by
  let f : {x : InitialStrip (blockCoordinate a 0) | x.val.2 < k} →
      {x : P.Space | x.val.2.2 < k} :=
    fun x ↦ ⟨P.oldInclusion x.val, by
      simpa only [mem_ofPred_eq, P.oldInclusion_height] using x.property⟩
  have hf : Continuous f :=
    (P.isOpenEmbedding_oldInclusion.continuous.comp continuous_subtype_val).subtype_mk _
  exact hS.preimage hf

end SuccessorPieces

namespace Record

/-- Containment of the earlier trace gives containment of the same bounded original set. -/
theorem subset_ofSeparationSet {a : OmegaOne} [TopologicalSpace (InitialStrip a)]
    (r : SeparationSet a) {S : Set Point} (hS : ∀ x ∈ S, (physicalEquiv x).1 < a)
    (hr : physicalPoint ⁻¹' S ⊆ r.carrier) : S ⊆ (ofSeparationSet r).carrier := by
  intro x hx
  let y : InitialStrip a := ⟨physicalEquiv x, hS x hx⟩
  refine ⟨y, hr ?_, rfl⟩
  change physicalEquiv.symm (physicalEquiv x) ∈ S
  rw [physicalEquiv.symm_apply_apply]
  exact hx

end Record

namespace StageDatum

variable {a : OmegaOne} (h : ∀ b, b < a → StageDatum b)
variable (hg : ∀ b (hb : b < a), (h b hb).Good (fun c hc ↦ h c (hc.trans hb)))

/-- The chosen successor handles its scheduled countable set and its prescribed ladder centres. -/
theorem nextDatum_selected (E : StripEnumeration) (G : GuessingLadderSystem)
    (ha : 0 < a.toOrd.val) : (nextDatum h hg E G ha).Selected E G := by
  let := earlierTopology h hg
  let T := chooseAttachment h hg E G ha
  have hbound : ∀ x ∈ scheduled E a ha, (physicalEquiv x).1 < blockCoordinate a 0 := by
    obtain ⟨b, hb, hE⟩ := scheduled_bounded E a ha
    exact fun x hx ↦ (hE x hx).trans hb
  refine { closed_cover := ?_, relative_cover := ?_, centres := ?_ }
  · intro _ hclosed
    apply Record.subset_ofSeparationSet T.separators.z hbound
    apply T.separators.z_contains
    exact T.pieces.isClosed_old_trace hclosed
  · intro _ k hheight hclosed
    by_cases hA : IsClosed (earlierScheduled E ha)
    · exact Or.inl (Record.subset_ofSeparationSet T.separators.z hbound
        (T.separators.z_contains hA))
    · apply Or.inr
      apply Record.subset_ofSeparationSet (T.separators.w k) hbound
      apply T.separators.w_contains k hA
      · intro x hx
        have hh := hheight hx
        have he : (Record.physicalPoint x).2.2 = x.val.2 :=
          congrArg Prod.snd (physicalEquiv.apply_symm_apply x.val)
        change x.val.2 < k
        exact he ▸ hh
      · exact T.pieces.isClosed_old_height_trace k hclosed
  · intro _ j m n hmn i
    refine ⟨T.pieces.data.old (centre _ ⟨(j, n), i⟩),
      T.pieces.centre_mem_tail j hmn i, ?_⟩
    rw [T.pieces.modelPoint_old]
    rfl

end StageDatum

end TopologyByExample.NyikosDowker
end

/-! ## The complete ordinal recursion for the Nyikos space -/

noncomputable section
namespace TopologyByExample.NyikosDowker

open OrdinalCombinatorics

/-- The concrete recursive step, using the valid earlier topology whenever it is available. -/
def stageStep (E : StripEnumeration) (G : GuessingLadderSystem) (a : OmegaOne)
    (h : ∀ b, b < a → StageDatum b) : StageDatum a := by
  classical
  exact if hg : ∀ b (hb : b < a), (h b hb).Good (fun c hc ↦ h c (hc.trans hb)) then
    if ha : 0 < a.toOrd.val then StageDatum.nextDatum h hg E G ha else StageDatum.initialDatum a
    else StageDatum.initialDatum a

/-- The actual recursively constructed family of topologies and fixed separation records. -/
def stageFamily (E : StripEnumeration) (G : GuessingLadderSystem) : ∀ a, StageDatum a :=
  WellFounded.fix wellFounded_lt (stageStep E G)

/-- The final family is tied to the concrete recursive attachment step. -/
theorem stageFamily_eq (E : StripEnumeration) (G : GuessingLadderSystem) (a : OmegaOne) :
    stageFamily E G a = stageStep E G a (fun b _ ↦ stageFamily E G b) :=
  WellFounded.fix_eq _ _ _

/-- All stages of the actual recursive family satisfy the topology and source obligations. -/
theorem stageFamily_valid (E : StripEnumeration) (G : GuessingLadderSystem) (a : OmegaOne) :
    (stageFamily E G a).Good (fun b _ ↦ stageFamily E G b) ∧
      (stageFamily E G a).Selected E G := by
  classical
  induction a using
      (wellFounded_lt : WellFounded ((· < ·) : OmegaOne → OmegaOne → Prop)).induction with
  | h a ih =>
    have hg := fun b hb ↦ (ih b hb).1
    rw [stageFamily_eq E G a]
    dsimp only [stageStep]
    rw [dite_eq_left hg]
    by_cases ha : 0 < a.toOrd.val
    · rw [dite_eq_left ha]
      exact ⟨StageDatum.nextDatum_good _ hg E G ha, StageDatum.nextDatum_selected _ hg E G ha⟩
    · rw [dite_eq_right ha]
      have hzero : a.toOrd.val = 0 := le_antisymm (le_of_not_gt ha) zero_le
      exact ⟨StageDatum.initialDatum_good a hzero _, StageDatum.initialDatum_selected a hzero E G⟩

/-- Every stage retains all earlier topologies and fixed separation records. -/
theorem stageFamily_good (E : StripEnumeration) (G : GuessingLadderSystem) (a : OmegaOne) :
    (stageFamily E G a).Good (fun b _ ↦ stageFamily E G b) :=
  (stageFamily_valid E G a).1

/-- Every stage fulfils its actual enumeration and ladder obligations. -/
theorem stageFamily_selected (E : StripEnumeration) (G : GuessingLadderSystem) (a : OmegaOne) :
    (stageFamily E G a).Selected E G :=
  (stageFamily_valid E G a).2

/-- A complete family exists for the fixed delayed enumeration and guessing ladders. -/
theorem exists_stageFamily (E : StripEnumeration) (G : GuessingLadderSystem) :
    ∃ f : ∀ a, StageDatum a, ∀ a,
      (f a).Good (fun b _ ↦ f b) ∧ (f a).Selected E G :=
  ⟨stageFamily E G, stageFamily_valid E G⟩

end TopologyByExample.NyikosDowker
end

/-! ## The recursively constructed Nyikos topology -/

noncomputable section
open Set Filter Topology
open scoped Cardinal

namespace TopologyByExample.NyikosDowker

open OrdinalCombinatorics

/-- The coherent open family of all actual completed stages. -/
def globalData (E : StripEnumeration) (G : GuessingLadderSystem) :
    CoherentOpenUnion.Data Point OmegaOne where
  stage a := {x | x.1 ≤ a}
  monotone := fun _ _ h _ hx ↦ hx.trans h
  cover := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true, mem_ofPred_eq]
    exact ⟨x.1, le_rfl⟩
  topology a := (stageFamily E G a).topology
  openEmbedding a b h := by
    rcases lt_or_eq_of_le h with hab | rfl
    · exact (stageFamily_good E G b).coherent a hab
    · let : TopologicalSpace (Through a) := (stageFamily E G a).topology
      exact IsOpenEmbedding.id

/-- The final space in the exact block coordinates of the original ordinal strip. -/
def BlockSpace (E : StripEnumeration) (G : GuessingLadderSystem) := (globalData E G).Space

instance (E : StripEnumeration) (G : GuessingLadderSystem) : TopologicalSpace (BlockSpace E G) :=
  inferInstanceAs (TopologicalSpace (globalData E G).Space)

variable (E : StripEnumeration) (G : GuessingLadderSystem)

/-- The original inclusion of a completed stage into the final space. -/
def stageInclusion (a : OmegaOne) : (stageFamily E G a).Space → BlockSpace E G := Subtype.val

/-- Every completed stage remains an open subspace with its exact chosen topology. -/
theorem isOpenEmbedding_stageInclusion (a : OmegaOne) : IsOpenEmbedding (stageInclusion E G a) :=
  (globalData E G).isOpenEmbedding_inclusion a

/-- First countability holds at every point of the recursively constructed space. -/
instance : FirstCountableTopology (BlockSpace E G) := by
  let (a : OmegaOne) : FirstCountableTopology ((globalData E G).Stage a) :=
    (stageFamily_good E G a).firstCountable
  exact inferInstanceAs (FirstCountableTopology (globalData E G).Space)

/-- The recursively constructed space is Hausdorff. -/
instance : T2Space (BlockSpace E G) := by
  let (a : OmegaOne) : T2Space ((globalData E G).Stage a) :=
    (stageFamily_good E G a).hausdorff
  exact inferInstanceAs (T2Space (globalData E G).Space)

/-- The recursively constructed space is locally compact. -/
instance : LocallyCompactSpace (BlockSpace E G) := by
  let (a : OmegaOne) : T2Space ((globalData E G).Stage a) :=
    (stageFamily_good E G a).hausdorff
  let (a : OmegaOne) : LocallyCompactSpace ((globalData E G).Stage a) :=
    (stageFamily_good E G a).locallyCompact
  exact inferInstanceAs (LocallyCompactSpace (globalData E G).Space)

/-- The recursively constructed space has a clopen basis. -/
instance : ZeroDimensionalSpace (BlockSpace E G) := by
  let (a : OmegaOne) : T2Space ((globalData E G).Stage a) :=
    (stageFamily_good E G a).hausdorff
  let (a : OmegaOne) : LocallyCompactSpace ((globalData E G).Stage a) :=
    (stageFamily_good E G a).locallyCompact
  let (a : OmegaOne) : ZeroDimensionalSpace ((globalData E G).Stage a) :=
    (stageFamily_good E G a).zeroDimensional
  exact inferInstanceAs (ZeroDimensionalSpace (globalData E G).Space)

/-- Every point has a countable open neighbourhood. -/
theorem exists_countable_open_nhds (x : BlockSpace E G) :
    ∃ U : Set (BlockSpace E G), U.Countable ∧ IsOpen U ∧ x ∈ U := by
  let a : OmegaOne := x.1
  let y : (stageFamily E G a).Space := ⟨x, le_rfl⟩
  have : Countable (stageFamily E G a).Space := inferInstanceAs (Countable (Through a))
  exact ⟨range (stageInclusion E G a), countable_range _,
    (isOpenEmbedding_stageInclusion E G a).isOpen_range, ⟨y, rfl⟩⟩

/-- The original ordinal strip has the topology transported from its exact block coordinates. -/
def PhysicalSpace (_E : StripEnumeration) (_G : GuessingLadderSystem) := OrdinalStrip

instance : TopologicalSpace (PhysicalSpace E G) :=
  TopologicalSpace.induced (show PhysicalSpace E G → BlockSpace E G from physicalEquiv.symm)
    inferInstance

/-- Exact identification of the final topology with the original `ω₁ × ℕ` carrier. -/
def physicalHomeomorph : PhysicalSpace E G ≃ₜ BlockSpace E G :=
  Equiv.toHomeomorphOfIsInducing
    (show PhysicalSpace E G ≃ BlockSpace E G from physicalEquiv.symm) ⟨rfl⟩

/-- The original carrier has cardinality exactly `ℵ₁`. -/
theorem cardinal_physicalSpace : Cardinal.mk (PhysicalSpace E G) = ℵ₁ := cardinal_ordinalStrip

/-- The original-carrier construction is first countable. -/
instance : FirstCountableTopology (PhysicalSpace E G) :=
  (physicalHomeomorph E G).isEmbedding.firstCountableTopology

/-- The original-carrier construction is Hausdorff. -/
instance : T2Space (PhysicalSpace E G) := (physicalHomeomorph E G).isEmbedding.t2Space

/-- The original-carrier construction is locally compact. -/
instance : LocallyCompactSpace (PhysicalSpace E G) :=
  (physicalHomeomorph E G).isOpenEmbedding.locallyCompactSpace

/-- The original-carrier construction has a clopen basis. -/
instance : ZeroDimensionalSpace (PhysicalSpace E G) :=
  zeroDimensionalSpace_of_isInducing (physicalHomeomorph E G).isInducing

end TopologyByExample.NyikosDowker
end

/-! ## Global neighbourhoods and separation records -/

noncomputable section
open Set Filter Topology

namespace TopologyByExample.NyikosDowker

open OrdinalCombinatorics

variable (E : StripEnumeration) (G : GuessingLadderSystem)

/-- A chosen new-point neighbourhood, as the same subset of the final space. -/
def basic (a : OmegaOne) (j : NewIndex) (n : ℕ) : Set (BlockSpace E G) :=
  (stageFamily E G a).neighbourhood j n

/-- Passing to the final space does not add points to a chosen neighbourhood. -/
theorem image_stage_basic (a : OmegaOne) (j : NewIndex) (n : ℕ) :
    stageInclusion E G a ''
      ((stageFamily E G a).point ⁻¹' (stageFamily E G a).neighbourhood j n) =
      basic E G a j n := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    have hxle : x.1 ≤ a := by
      rcases (stageFamily_good E G a).support j n x hx with rfl | h
      · exact le_rfl
      · exact h.1.le
    exact ⟨⟨x, hxle⟩, hx, rfl⟩

/-- The original chosen tails form a neighbourhood basis in the final space. -/
theorem hasBasis_basic (a : OmegaOne) (j : NewIndex) :
    (𝓝 (show BlockSpace E G from (a, j))).HasBasis (fun _ : ℕ ↦ True)
      (basic E G a j) := by
  have hb := ((stageFamily_good E G a).basis j).map (stageInclusion E G a)
  have he : Filter.map (stageInclusion E G a)
      (𝓝 (show (stageFamily E G a).Space from newPoint a j)) =
      𝓝 (show BlockSpace E G from (a, j)) :=
    (isOpenEmbedding_stageInclusion E G a).map_nhds_eq _
  have hb' := he ▸ hb
  simpa only [image_stage_basic] using hb'

/-- Every chosen global tail remains compact. -/
theorem isCompact_basic (a : OmegaOne) (j : NewIndex) (n : ℕ) :
    IsCompact (basic E G a j n) :=
  image_stage_basic E G a j n ▸ ((stageFamily_good E G a).compact j n).image
    (isOpenEmbedding_stageInclusion E G a).continuous

/-- Every chosen global tail remains clopen. -/
theorem isClopen_basic (a : OmegaOne) (j : NewIndex) (n : ℕ) :
    IsClopen (basic E G a j n) := by
  refine ⟨(isCompact_basic E G a j n).isClosed, ?_⟩
  exact image_stage_basic E G a j n ▸
    (isOpenEmbedding_stageInclusion E G a).isOpenMap _
      ((stageFamily_good E G a).clopen j n).isOpen

/-- The exact first-coordinate and height support is retained globally. -/
theorem basic_support (a : OmegaOne) (j : NewIndex) (n : ℕ) {x : BlockSpace E G}
    (hx : x ∈ basic E G a j n) : x = (a, j) ∨ (x.1 < a ∧ x.2.2 ≤ j.2) :=
  (stageFamily_good E G a).support j n x hx

/-- Every physical initial rectangle is open in the final space. -/
theorem isOpen_rectangle (b : OmegaOne) (k : ℕ) :
    IsOpen {x : BlockSpace E G | (physicalEquiv x).1 < b ∧ x.2.2 < k} := by
  apply ((globalData E G).isOpen_iff _).2
  intro a
  exact (stageFamily_good E G a).rectangles b k

/-- Every finite-height strip is open in the final space. -/
theorem isOpen_global_height_lt (k : ℕ) : IsOpen {x : BlockSpace E G | x.2.2 < k} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hbase := (hasBasis_basic E G x.1 x.2).mem_of_mem (i := 0) trivial
  apply mem_of_superset hbase
  intro y hy
  rcases basic_support E G x.1 x.2 0 hy with rfl | hy
  · exact hx
  · exact hy.2.trans_lt hx

namespace Record

/-- A fixed bookkeeping record is countable because its physical first coordinates are bounded. -/
theorem countable (r : Record) : r.carrier.Countable := by
  let f : r.carrier → InitialStrip r.bound :=
    fun x ↦ ⟨physicalEquiv x.val, r.support x.val x.property⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact physicalEquiv.injective (congrArg (fun z : InitialStrip r.bound ↦ z.val) h)
  let : Countable r.carrier := hf.countable
  exact to_countable _

end Record

/-- Every original separation record remains valid throughout the final union. -/
theorem global_record_valid (a : OmegaOne) (i : BookIndex) :
    ((stageFamily E G a).record i).Valid (show BlockSpace E G → Point from id) := by
  let r := (stageFamily E G a).record i
  have hv (b : OmegaOne) : r.Valid (fun x : (stageFamily E G b).Space ↦ x.val) := by
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact (stageFamily_good E G b).records_preserved a hab i
    · exact (stageFamily_good E G a).record_valid i
    · have he : IsOpenEmbedding
          (show (stageFamily E G b).Space → (stageFamily E G a).Space from
            throughInclusion hba.le) := (stageFamily_good E G a).coherent b hba
      exact ((stageFamily_good E G a).record_valid i).preimage he.continuous
  constructor
  · apply ((globalData E G).isOpen_iff _).2
    exact fun b ↦ (hv b).isOpen
  · change match r.cut with
      | none => IsClosed ((show BlockSpace E G → Point from id) ⁻¹' r.carrier)
      | some k => IsOpen {x : BlockSpace E G | x.2.2 < k ∧ x ∉ r.carrier}
    cases hc : r.cut with
    | none =>
      rw [← isOpen_compl_iff]
      apply ((globalData E G).isOpen_iff _).2
      intro b
      have hclosed : IsClosed ((fun x : (stageFamily E G b).Space ↦ x.val) ⁻¹' r.carrier) := by
        simpa only [hc] using (hv b).closed
      exact hclosed.isOpen_compl
    | some k =>
      apply ((globalData E G).isOpen_iff _).2
      intro b
      change IsOpen {x : (stageFamily E G b).Space | x.val.2.2 < k ∧ x.val ∉ r.carrier}
      simpa only [hc] using (hv b).closed

end TopologyByExample.NyikosDowker
end

/-! ## Propagation of a ladder row through later blocks -/

noncomputable section
open Set Filter Topology

namespace TopologyByExample.NyikosDowker

open OrdinalCombinatorics

variable (E : StripEnumeration) (G : GuessingLadderSystem)

/-- The chosen ladder at a nonzero block boundary, placed in one horizontal row. -/
def ladderRow (a : OmegaOne) (ha : 0 < a.toOrd.val) (k : ℕ) : Set (BlockSpace E G) :=
  range (fun n ↦ physicalEquiv.symm
    ((G.ladder ⟨blockCoordinate a 0, isSuccLimit_blockStart a ha⟩).point n, k))

/-- The prescribed centres lie in the corresponding global tail neighbourhoods. -/
theorem centre_mem_basic (a : OmegaOne) (ha : 0 < a.toOrd.val)
    (j : NewIndex) (m n : ℕ) (hmn : m ≤ n) (i : Fin (j.2 + 1)) :
    physicalEquiv.symm
      ((G.ladder ⟨blockCoordinate a 0, isSuccLimit_blockStart a ha⟩).point
        (tripleEquiv (j, n)), i.val) ∈ basic E G a j m :=
  (stageFamily_selected E G a).centres ha j m n hmn i

/-- A ladder row accumulates at every point of the immediately attached block above its height. -/
theorem mem_closure_ladderRow_same (a : OmegaOne) (ha : 0 < a.toOrd.val)
    (k : ℕ) (j : NewIndex) (hkj : k ≤ j.2) :
    (show BlockSpace E G from (a, j)) ∈ closure (ladderRow E G a ha k) := by
  apply (mem_closure_iff_nhds_basis (hasBasis_basic E G a j)).2
  intro m _
  exact ⟨_, ⟨tripleEquiv (j, m), rfl⟩,
    centre_mem_basic E G a ha j m m le_rfl ⟨k, Nat.lt_succ_of_le hkj⟩⟩

/-- The closure of a chosen ladder row contains every later block at the same or greater height. -/
theorem mem_closure_ladderRow_later (a : OmegaOne) (ha : 0 < a.toOrd.val) (k : ℕ)
    (b : OmegaOne) (hab : a ≤ b) (j : NewIndex) (hkj : k ≤ j.2) :
    (show BlockSpace E G from (b, j)) ∈ closure (ladderRow E G a ha k) := by
  induction b using
      (wellFounded_lt : WellFounded ((· < ·) : OmegaOne → OmegaOne → Prop)).induction
      generalizing j with
  | h b ih =>
    rcases eq_or_lt_of_le hab with rfl | hab
    · exact mem_closure_ladderRow_same E G a ha k j hkj
    · have hb : 0 < b.toOrd.val := ha.trans ((toOrd_lt_iff a b).2 hab)
      let L := G.ladder ⟨blockCoordinate b 0, isSuccLimit_blockStart b hb⟩
      have hbound : blockCoordinate a 0 < blockCoordinate b 0 :=
        (blockCoordinate_lt_start_iff a b 0).2 hab
      obtain ⟨N, hN⟩ := partition_eventually_above L j hbound
      have hclose : (show BlockSpace E G from (b, j)) ∈
          closure (closure (ladderRow E G a ha k)) := by
        apply (mem_closure_iff_nhds_basis (hasBasis_basic E G b j)).2
        intro m _
        let n := max m N
        let y : BlockSpace E G := physicalEquiv.symm (L.point (tripleEquiv (j, n)), k)
        have hy : physicalEquiv y = (L.point (tripleEquiv (j, n)), k) :=
          physicalEquiv.apply_symm_apply _
        have hyb : y.1 < b := by
          apply (blockCoordinate_lt_start_iff y.1 b y.2.1).1
          change (physicalEquiv y).1 < blockCoordinate b 0
          rw [hy]
          exact L.below _
        have hay : a ≤ y.1 := by
          by_contra hn
          have hlt := (blockCoordinate_lt_start_iff y.1 a y.2.1).2 (lt_of_not_ge hn)
          have hlt' : (physicalEquiv y).1 < blockCoordinate a 0 := hlt
          rw [hy] at hlt'
          exact (not_lt_of_ge (hN n (le_max_right m N)).le) hlt'
        have hyheight : y.2.2 = k := congrArg Prod.snd hy
        refine ⟨y, ?_, ?_⟩
        · exact ih y.1 hyb hay y.2 (by rw [hyheight])
        · exact centre_mem_basic E G b hb j m n (le_max_left m N)
            ⟨k, Nat.lt_succ_of_le hkj⟩
      simpa only [closure_closure] using hclose

/-- In original ordinal coordinates, the ladder row closes over the whole upper-right rectangle. -/
theorem upper_rectangle_subset_closure_ladderRow
    (a : OmegaOne) (ha : 0 < a.toOrd.val) (k : ℕ) :
    {x : BlockSpace E G | blockCoordinate a 0 ≤ (physicalEquiv x).1 ∧ k ≤ x.2.2} ⊆
      closure (ladderRow E G a ha k) := by
  intro x hx
  have hax : a ≤ x.1 := by
    by_contra h
    have hlt := (blockCoordinate_lt_start_iff x.1 a x.2.1).2 (lt_of_not_ge h)
    exact (not_lt_of_ge hx.1) hlt
  exact mem_closure_ladderRow_later E G a ha k x.1 hax x.2 hx.2

end TopologyByExample.NyikosDowker
end
