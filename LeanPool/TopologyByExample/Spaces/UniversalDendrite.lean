/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ArcAttachmentPorts
public import LeanPool.TopologyByExample.Theorems.DendriteArcAttachments
public import LeanPool.TopologyByExample.Theorems.DendritePlanarity
public import LeanPool.TopologyByExample.Theorems.DendriteUniversality
public import LeanPool.TopologyByExample.Theorems.InfiniteComponentBoundaryOrder
public import LeanPool.TopologyByExample.Theorems.NestedSubcontinua
public import LeanPool.TopologyByExample.Theorems.PunctureComponents
public import LeanPool.TopologyByExample.Theorems.SinglePointBoundaries
public import LeanPool.TopologyByExample.Theorems.SplitInverseSequenceDensity
public import LeanPool.TopologyByExample.Theorems.SplitInverseSequences
public import LeanPool.TopologyByExample.Theorems.TwoPiecePunctures

/-!
# The universal dendrite and its properties

Consolidated module combining the following components:
- `UniversalDendrite`: A scheduled inverse limit of actual dendrite attachments
- `UniversalDendriteFiniteBranches`: No undesignated branch points in a finite attachment stage
- `UniversalDendriteRetainedStages`: Retained finite stages of the universal dendrite
- `UniversalDendriteBranchCuts`: Persistent branch cuts in the constructed dendrite
- `UniversalDendriteSubcontinua`: Continuumwise density of the retained ports
- `UniversalDendriteInfiniteBranches`: Countably infinite branching on a continuumwise-dense set
- `UniversalDendriteBranches`: The exact branch set of the universal dendrite
- `UniversalDendriteOrder`: Neighborhood order of universal-dendrite branch points
- `UniversalDendriteUniversality`: Universality of the scheduled dendrite
- `UniversalDendriteProperties`: Property profile of the universal dendrite

This file was written by Codex (OpenAI's AI model) and Gemini (Google's AI model)
working under the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

/-! ## A scheduled inverse limit of actual dendrite attachments -/

noncomputable section
open Set Topology TopologicalSpace unitInterval

namespace TopologyByExample.UniversalDendriteConstruction

open DendriteTheory

/-- One actual compact metric dendrite with a retained rational port sequence. -/
structure Stage where
  /-- The stage's carrier. -/
  carrier : Type
  /-- The compatible metric. -/
  [metric : MetricSpace carrier]
  /-- Compactness of the stage. -/
  [compact : CompactSpace carrier]
  /-- Connectedness and nonemptiness of the stage. -/
  [connected : ConnectedSpace carrier]
  /-- Local connectedness of the stage. -/
  [locallyConnected : LocallyConnectedSpace carrier]
  /-- At least two points remain at every stage. -/
  [nontrivial : Nontrivial carrier]
  /-- The stage contains no simple closed curve. -/
  noCircle : NoSimpleClosedCurve carrier
  /-- The compact linear cover giving continuumwise-dense rational points. -/
  cover : CountableLinearCover carrier
  /-- The retained points available for future attachments. -/
  port : ℕ → carrier
  /-- Every rational cover point occurs in the port sequence. -/
  coversRationals : cover.rationalSet ⊆ range port

attribute [instance] Stage.metric Stage.compact Stage.connected
  Stage.locallyConnected Stage.nontrivial

/-- Each stage satisfies the standard dendrite definition. -/
theorem Stage.dendriteSpace (A : Stage) : DendriteSpace A.carrier :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, A.noCircle⟩

/-- Ports meet every nondegenerate subcontinuum of their stage. -/
theorem Stage.port_meets_subcontinuum (A : Stage) {S : Set A.carrier}
    (hS : IsCompact S) (hSc : IsPreconnected S) (hSn : ¬S.Subsingleton) :
    (S ∩ range A.port).Nonempty := by
  obtain ⟨x, hxS, hx⟩ := A.cover.rationalSet_meets_subcontinuum hS hSc hSn
  exact ⟨x, hxS, A.coversRationals hx⟩

/-- The initial interval, with its rational ports. -/
def initialStage : Stage := by
  let : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let D := CountableLinearCover.ofRealInjection
    (⟨Subtype.val, continuous_subtype_val⟩ : C(I, ℝ)) Subtype.val_injective
  have hI : HereditarilyUnicoherentSpace I := fun _ _ _ hS _ hT ↦
    (hS.ordConnected.inter hT.ordConnected).isPreconnected
  exact {
    carrier := I
    noCircle := hI.noSimpleClosedCurve
    cover := D
    port := rationalIntervalPort
    coversRationals := by
      intro x hx
      obtain ⟨n, y, hy, rfl⟩ := mem_iUnion.mp hx
      rw [range_rationalIntervalPort]
      exact hy }

/-- Construct the next actual stage by attaching an interval at a specified point. -/
def nextStage (A : Stage) (p : A.carrier) : Stage := by
  let : Nontrivial (ArcAttachment.Space p) := (ArcAttachment.surjective_projection p).nontrivial
  exact {
    carrier := ArcAttachment.Space p
    noCircle := (ArcAttachment.dendriteSpace p A.dendriteSpace).2.2.2.2
    cover := ArcAttachment.linearCover A.cover p
    port := ArcAttachment.nextPort p A.port
    coversRationals := ArcAttachment.rationalSet_subset_range_nextPort A.cover p
      A.port A.coversRationals }

/-- The source stage scheduled for a given attachment. -/
def scheduledStage (n : ℕ) : ℕ := (Nat.unpair n).1

/-- The source port scheduled for a given attachment. -/
def scheduledPort (n : ℕ) : ℕ := (Nat.unpair (Nat.unpair n).2).1

/-- Every scheduled source already exists when it is requested. -/
theorem scheduledStage_le (n : ℕ) : scheduledStage n ≤ n := Nat.unpair_left_le n

/-- Convert a retained source port to its index at the current stage. -/
def currentPortIndex (n : ℕ) : ℕ := 2 ^ (n - scheduledStage n) * scheduledPort n

/-- Every source-stage and port pair is scheduled at arbitrarily large times. -/
theorem schedule_unbounded (k i N : ℕ) :
    ∃ n ≥ N, scheduledStage n = k ∧ scheduledPort n = i := by
  refine ⟨Nat.pair k (Nat.pair i N), ?_, ?_, ?_⟩
  · exact (Nat.right_le_pair i N).trans (Nat.right_le_pair k _)
  · simp [scheduledStage]
  · simp [scheduledPort]

/-- The actual recursive sequence of finite arc attachments. -/
def stage : ℕ → Stage
  | 0 => initialStage
  | n + 1 => nextStage (stage n) ((stage n).port (currentPortIndex n))

/-- The point at which the next interval is actually attached. -/
def attachmentPoint (n : ℕ) : (stage n).carrier := (stage n).port (currentPortIndex n)

/-- The retraction forgetting the newest interval. -/
def bonding (n : ℕ) : C((stage (n + 1)).carrier, (stage n).carrier) :=
  ArcAttachment.projection (attachmentPoint n)

/-- The retained inclusion into the next stage. -/
def inclusion (n : ℕ) : C((stage n).carrier, (stage (n + 1)).carrier) :=
  ArcAttachment.base (attachmentPoint n)

/-- The retraction is a left inverse of the retained inclusion. -/
theorem bonding_inclusion (n : ℕ) (x : (stage n).carrier) : bonding n (inclusion n x) = x := rfl

/-- The retained port's next index is exactly twice its old index. -/
theorem inclusion_port (n i : ℕ) : inclusion n ((stage n).port i) = (stage (n + 1)).port (2 * i) :=
  (ArcAttachment.nextPort_even (attachmentPoint n) (stage n).port i).symm

/-- Every actual bonding map is surjective. -/
theorem surjective_bonding (n : ℕ) : Function.Surjective (bonding n) :=
  ArcAttachment.surjective_projection (attachmentPoint n)

/-- Every actual bonding map has connected fibres. -/
theorem hasConnectedFibers_bonding (n : ℕ) : HasConnectedFibers (bonding n) :=
  ArcAttachment.hasConnectedFibers_projection (attachmentPoint n)

/-- The actual inverse-limit carrier of the universal-dendrite construction. -/
abbrev Space := SequentialInverseLimit.Limit (X := fun n ↦ (stage n).carrier) bonding

/-- The constructed inverse limit is a dendrite in the standard sense. -/
theorem dendriteSpace : DendriteSpace Space :=
  SequentialInverseLimit.dendriteSpace (X := fun n ↦ (stage n).carrier) bonding
    (fun n ↦ (stage n).dendriteSpace) hasConnectedFibers_bonding

instance : CompactSpace Space := dendriteSpace.1
instance : MetrizableSpace Space := dendriteSpace.2.1
instance : ConnectedSpace Space := dendriteSpace.2.2.1
instance : LocallyConnectedSpace Space := dendriteSpace.2.2.2.1

instance : Nontrivial Space :=
  (SequentialInverseLimit.surjective_projection (X := fun n ↦ (stage n).carrier)
    bonding surjective_bonding 0).nontrivial

end TopologyByExample.UniversalDendriteConstruction
end

/-! ## No undesignated branch points in a finite attachment stage -/

noncomputable section
open Set Topology

namespace TopologyByExample.UniversalDendriteConstruction

open DendriteTheory

/-- A nonport point of a finite stage has a puncture covered by two connected pieces. -/
theorem twoPreconnectedCover_stage_nonport (n : ℕ) (c : (stage n).carrier)
    (hc : c ∉ range (stage n).port) : TwoPreconnectedCover ({c}ᶜ : Set (stage n).carrier) := by
  induction n with
  | zero => exact twoPreconnectedCover_interval_puncture c
  | succ n ih =>
    change c ∉ range (ArcAttachment.nextPort (attachmentPoint n) (stage n).port) at hc
    change TwoPreconnectedCover ({c}ᶜ : Set (ArcAttachment.Space (attachmentPoint n)))
    by_cases ht : ArcAttachment.height (attachmentPoint n) c = 0
    · let q := ArcAttachment.projection (attachmentPoint n) c
      have he : ArcAttachment.base (attachmentPoint n) q = c :=
        Subtype.ext (Prod.ext rfl ht.symm)
      have hq : q ∉ range (stage n).port := by
        rintro ⟨i, hi⟩
        apply hc
        refine ⟨2 * i, ?_⟩
        rw [ArcAttachment.nextPort_even, hi]
        exact he
      have hqp : q ≠ attachmentPoint n := by
        intro h
        exact hq ⟨currentPortIndex n, h.symm⟩
      rw [← he]
      exact ArcAttachment.twoPreconnectedCover_base_puncture (attachmentPoint n) hqp (ih q hq)
    · have hp : ArcAttachment.projection (attachmentPoint n) c = attachmentPoint n :=
        c.property.resolve_left ht
      have he : ArcAttachment.arm (attachmentPoint n)
          (ArcAttachment.height (attachmentPoint n) c) = c :=
        Subtype.ext (Prod.ext hp.symm rfl)
      rw [← he]
      exact ArcAttachment.twoPreconnectedCover_arm_puncture (attachmentPoint n) ht

/-- Three distinct complementary components at a finite stage force a designated port. -/
theorem stage_nonport_atMostTwo (n : ℕ) (c : (stage n).carrier)
    (hc : c ∉ range (stage n).port) : AtMostTwoPunctureComponents c :=
  (twoPreconnectedCover_stage_nonport n c hc).atMostTwo

end TopologyByExample.UniversalDendriteConstruction
end

/-! ## Retained finite stages of the universal dendrite -/

noncomputable section
open Set Topology TopologicalSpace

namespace TopologyByExample.UniversalDendriteConstruction

open SequentialInverseLimit

/-- The actual inclusion of a finite attachment stage into the constructed dendrite. -/
def retained (n : ℕ) : C((stage n).carrier, Space) :=
  retainedStage (X := fun n ↦ (stage n).carrier) bonding inclusion bonding_inclusion n

/-- The retained inclusion is injective. -/
theorem injective_retained (n : ℕ) : Function.Injective (retained n) :=
  injective_retainedStage (X := fun n ↦ (stage n).carrier) bonding inclusion bonding_inclusion n

/-- Retained copies of successive stages agree under their actual inclusions. -/
theorem retained_inclusion (n : ℕ) (x : (stage n).carrier) :
    retained (n + 1) (inclusion n x) = retained n x :=
  retainedStage_inclusion (X := fun n ↦ (stage n).carrier) bonding inclusion bonding_inclusion n x

/-- A port retains its exact power-of-two index under any finite forward inclusion. -/
theorem forward_port (m n : ℕ) (hmn : m ≤ n) (i : ℕ) :
    forward (X := fun n ↦ (stage n).carrier) inclusion m n hmn ((stage m).port i) =
      (stage n).port (2 ^ (n - m) * i) := by
  induction n, hmn using Nat.le_induction with
  | base => simp only [forward_self, ContinuousMap.id_apply, Nat.sub_self, pow_zero, one_mul]
  | succ n hn ih =>
    rw [forward_succ inclusion m n hn]
    change inclusion n (forward inclusion m n hn ((stage m).port i)) = _
    rw [ih, inclusion_port]
    congr 1
    rw [show n + 1 - m = n - m + 1 by omega, pow_succ]
    ring

/-- Each earlier port is the exact target of arbitrarily late new attachments. -/
theorem attachments_at_retained_port (k i N : ℕ) :
    ∃ (n : ℕ) (hkn : k ≤ n), N ≤ n ∧ attachmentPoint n =
      forward (X := fun n ↦ (stage n).carrier) inclusion k n hkn ((stage k).port i) := by
  obtain ⟨n, hnN, hnk, hni⟩ := schedule_unbounded k i N
  have hkn : k ≤ n := hnk ▸ scheduledStage_le n
  refine ⟨n, hkn, hnN, ?_⟩
  rw [forward_port]
  simp only [attachmentPoint, currentPortIndex, hnk, hni]

end TopologyByExample.UniversalDendriteConstruction
end

/-! ## Persistent branch cuts in the constructed dendrite -/

noncomputable section
open Set Topology

namespace TopologyByExample.UniversalDendriteConstruction

open SequentialInverseLimit DendriteTheory

/-- The inverse-limit point at which an arm is attached. -/
def armCenter (n : ℕ) : Space := retained n (attachmentPoint n)

/-- The retained tip of the interval added at a specified step. -/
def armTip (n : ℕ) : Space := retained (n + 1) (ArcAttachment.arm (attachmentPoint n) 1)

/-- Pull the new arm region back through all later finite stages. -/
def futureRegion (n m : ℕ) (hnm : n + 1 ≤ m) : Set (stage m).carrier :=
  Nat.leRecOn hnm (fun {k} U ↦ bonding k ⁻¹' U)
    {x : (stage (n + 1)).carrier | ArcAttachment.height (attachmentPoint n) x ≠ 0}

/-- At its first stage the arm region is exactly the nonzero-height part. -/
theorem futureRegion_self (n : ℕ) : futureRegion n (n + 1) le_rfl =
    {x | ArcAttachment.height (attachmentPoint n) x ≠ 0} := Nat.leRecOn_self _

/-- Future arm regions pull back under each actual bonding retraction. -/
theorem futureRegion_succ (n m : ℕ) (hnm : n + 1 ≤ m) :
    futureRegion n (m + 1) (Nat.le_succ_of_le hnm) = bonding m ⁻¹' futureRegion n m hnm :=
  Nat.leRecOn_succ hnm _

/-- Every finite-stage future region has just the retained center as a possible boundary point. -/
theorem pointBoundary_futureRegion (n m : ℕ) (hnm : n + 1 ≤ m) :
    PointBoundary (futureRegion n m hnm)
      (forward (X := fun n ↦ (stage n).carrier) inclusion (n + 1) m hnm
        (inclusion n (attachmentPoint n))) := by
  induction m, hnm using Nat.le_induction with
  | base =>
    rw [futureRegion_self, forward_self]
    exact ArcAttachment.pointBoundary_newArm (attachmentPoint n)
  | succ m hnm ih =>
    rw [futureRegion_succ n m hnm, forward_succ inclusion (n + 1) m hnm]
    exact ArcAttachment.PointBoundary.preimage_projection (attachmentPoint m) ih

/-- The center in a later finite stage is the projection of the actual retained center. -/
theorem projection_armCenter_above (n m : ℕ) (hnm : n + 1 ≤ m) :
    projection (X := fun n ↦ (stage n).carrier) bonding m (armCenter n) =
      forward (X := fun n ↦ (stage n).carrier) inclusion (n + 1) m hnm
        (inclusion n (attachmentPoint n)) := by
  change projection (X := fun n ↦ (stage n).carrier) bonding m (retained n (attachmentPoint n)) = _
  rw [← retained_inclusion n (attachmentPoint n)]
  exact projection_retainedStage (X := fun n ↦ (stage n).carrier)
    bonding inclusion bonding_inclusion (n + 1) m hnm _

/-- The arm's open branch in the full constructed dendrite. -/
def armRegion (n : ℕ) : Set Space :=
  {z | ArcAttachment.height (attachmentPoint n)
    (projection (X := fun n ↦ (stage n).carrier) bonding (n + 1) z) ≠ 0}

/-- The full inverse-limit arm region has no boundary point except its retained center. -/
theorem pointBoundary_armRegion (n : ℕ) : PointBoundary (armRegion n) (armCenter n) := by
  let U : ∀ m, Set (stage m).carrier := fun m ↦
    if h : n + 1 ≤ m then futureRegion n m h else ∅
  have hU (m : ℕ) (hnm : n + 1 ≤ m) : PointBoundary (U m) ((armCenter n).val m) := by
    simp only [U, dite_eq_left hnm]
    change PointBoundary _ (projection (X := fun n ↦ (stage n).carrier) bonding m (armCenter n))
    rw [projection_armCenter_above n m hnm]
    exact pointBoundary_futureRegion n m hnm
  have hb (m : ℕ) (hnm : n + 1 ≤ m) : U (m + 1) = bonding m ⁻¹' U m := by
    simp only [U, dite_eq_left hnm, dite_eq_left (Nat.le_succ_of_le hnm)]
    exact futureRegion_succ n m hnm
  have h := pointBoundary_limit (X := fun n ↦ (stage n).carrier)
    bonding (armCenter n) (n + 1) U hU hb
  convert h using 1
  ext z
  simp only [armRegion, U, dite_eq_left le_rfl, futureRegion_self, mem_ofPred_eq]
  rfl

/-- The retained tip belongs to its arm region. -/
theorem armTip_mem_armRegion (n : ℕ) : armTip n ∈ armRegion n := by
  change ArcAttachment.height (attachmentPoint n)
    (projection (X := fun n ↦ (stage n).carrier) bonding (n + 1)
      (retained (n + 1) (ArcAttachment.arm (attachmentPoint n) 1))) ≠ 0
  rw [show projection (X := fun n ↦ (stage n).carrier) bonding (n + 1)
      (retained (n + 1) (ArcAttachment.arm (attachmentPoint n) 1)) =
        ArcAttachment.arm (attachmentPoint n) 1 from
    projection_retainedStage_self (X := fun n ↦ (stage n).carrier)
      bonding inclusion bonding_inclusion (n + 1) _]
  exact one_ne_zero

/-- Projection of the retained center back to its source stage is its attachment point. -/
theorem projection_armCenter (n : ℕ) :
    projection (X := fun n ↦ (stage n).carrier) bonding n (armCenter n) = attachmentPoint n :=
  projection_retainedStage_self (X := fun n ↦ (stage n).carrier)
    bonding inclusion bonding_inclusion n _

/-- Every point in an arm region projects to its attachment point in the preceding stage. -/
theorem projection_of_mem_armRegion {n : ℕ} {z : Space} (hz : z ∈ armRegion n) :
    projection (X := fun n ↦ (stage n).carrier) bonding n z = attachmentPoint n := by
  rw [← bonding_projection (X := fun n ↦ (stage n).carrier) bonding n z]
  exact (projection (X := fun n ↦ (stage n).carrier) bonding (n + 1) z).property.resolve_left hz

/-- Distinct arms at the same retained center have disjoint open branches. -/
theorem disjoint_armRegion_of_lt {m n : ℕ} (hmn : m < n) (hc : armCenter m = armCenter n) :
    Disjoint (armRegion m) (armRegion n) := by
  apply disjoint_left.mpr
  intro z hzM hzN
  have hn : projection (X := fun n ↦ (stage n).carrier) bonding n z =
      projection (X := fun n ↦ (stage n).carrier) bonding n (armCenter n) :=
    (projection_of_mem_armRegion hzN).trans (projection_armCenter n).symm
  have hm := projection_eq_of_le (X := fun n ↦ (stage n).carrier) bonding
    (show m + 1 ≤ n by omega) hn
  have hcM : armCenter n ∈ armRegion m := by
    change ArcAttachment.height (attachmentPoint m)
      (projection (X := fun n ↦ (stage n).carrier) bonding (m + 1) (armCenter n)) ≠ 0
    rw [← hm]
    exact hzM
  exact (pointBoundary_armRegion m).not_mem (hc ▸ hcM)

/-- Retaining a point after any finite number of inclusions gives the same limit point. -/
theorem retained_forward (m n : ℕ) (hmn : m ≤ n) (x : (stage m).carrier) :
    retained n (forward (X := fun n ↦ (stage n).carrier) inclusion m n hmn x) = retained m x := by
  induction n, hmn using Nat.le_induction with
  | base => rw [forward_self]; rfl
  | succ n hmn ih =>
    rw [forward_succ inclusion m n hmn]
    change retained (n + 1) (inclusion n (forward inclusion m n hmn x)) = _
    rw [retained_inclusion]
    exact ih

/-- Each retained rational port is the center of arbitrarily late distinct new arms. -/
theorem armCenter_at_retained_port (k i N : ℕ) :
    ∃ n ≥ N, armCenter n = retained k ((stage k).port i) := by
  obtain ⟨n, hkn, hnN, hn⟩ := attachments_at_retained_port k i N
  refine ⟨n, hnN, ?_⟩
  change retained n (attachmentPoint n) = _
  rw [hn, retained_forward]

end TopologyByExample.UniversalDendriteConstruction
end

/-! ## Continuumwise density of the retained ports -/

noncomputable section
open Set Topology TopologicalSpace

namespace TopologyByExample.UniversalDendriteConstruction

open SequentialInverseLimit

/-- Retaining a nondegenerate coordinate image stays inside every later image of a continuum. -/
theorem forward_mem_projection_image {C : Set Space} (hC : IsPreconnected C)
    {n : ℕ} (hCn : ¬(projection (X := fun n ↦ (stage n).carrier) bonding n '' C).Subsingleton)
    (m : ℕ) (hnm : n ≤ m) {y : (stage n).carrier}
    (hy : y ∈ projection (X := fun n ↦ (stage n).carrier) bonding n '' C) :
    forward (X := fun n ↦ (stage n).carrier) inclusion n m hnm y ∈
      projection (X := fun n ↦ (stage n).carrier) bonding m '' C := by
  induction m, hnm using Nat.le_induction with
  | base => simpa only [forward_self, ContinuousMap.id_apply] using hy
  | succ m hnm ih =>
    obtain ⟨z, hzC, hz⟩ := ih
    rw [forward_succ inclusion n m hnm]
    change inclusion m (forward inclusion n m hnm y) ∈ _
    rw [← hz, ← bonding_projection (X := fun n ↦ (stage n).carrier) bonding m z]
    apply DendriteTheory.ArcAttachment.base_projection_mem
      (attachmentPoint m) (hC.image _
        (projection (X := fun n ↦ (stage n).carrier) bonding (m + 1)).continuous.continuousOn)
      ?_ (mem_image_of_mem _ hzC)
    change ¬(bonding m ''
      (projection (X := fun n ↦ (stage n).carrier) bonding (m + 1) '' C)).Subsingleton
    rw [bonding_projection_image (X := fun n ↦ (stage n).carrier) bonding C m]
    exact not_subsingleton_projection_image_of_le (X := fun n ↦ (stage n).carrier) bonding hnm hCn

/-- A compact subcontinuum contains the retained copy of every nondegenerate projection. -/
theorem retained_mem_subcontinuum {C : Set Space} (hCc : IsCompact C) (hC : IsPreconnected C)
    {n : ℕ} (hCn : ¬(projection (X := fun n ↦ (stage n).carrier) bonding n '' C).Subsingleton)
    {y : (stage n).carrier}
    (hy : y ∈ projection (X := fun n ↦ (stage n).carrier) bonding n '' C) :
    retained n y ∈ C := by
  apply (mem_compact_iff_projections (X := fun n ↦ (stage n).carrier) bonding hCc _).mpr
  intro m
  rcases le_total n m with hnm | hmn
  · rw [show projection (X := fun n ↦ (stage n).carrier) bonding m (retained n y) =
        forward inclusion n m hnm y from
      projection_retainedStage (X := fun n ↦ (stage n).carrier)
        bonding inclusion bonding_inclusion n m hnm y]
    exact forward_mem_projection_image hC hCn m hnm hy
  · obtain ⟨z, hzC, hz⟩ := hy
    refine ⟨z, hzC, ?_⟩
    apply projection_eq_of_le (X := fun n ↦ (stage n).carrier) bonding hmn
    exact hz.trans (projection_retainedStage_self (X := fun n ↦ (stage n).carrier)
      bonding inclusion bonding_inclusion n y).symm

/-- The countable set of all rational ports retained from all finite stages. -/
def retainedPorts : Set Space := ⋃ n, range (fun i ↦ retained n ((stage n).port i))

/-- The retained-port set is countable. -/
theorem countable_retainedPorts : retainedPorts.Countable :=
  countable_iUnion fun _ ↦ countable_range _

/-- Every nondegenerate subcontinuum contains a retained rational port. -/
theorem retainedPorts_meets_subcontinuum {C : Set Space} (hCc : IsCompact C)
    (hC : IsPreconnected C) (hCn : ¬C.Subsingleton) : (C ∩ retainedPorts).Nonempty := by
  obtain ⟨n, hn⟩ := exists_not_subsingleton_projection_image
    (X := fun n ↦ (stage n).carrier) bonding hCn
  obtain ⟨y, hyC, i, hi⟩ := (stage n).port_meets_subcontinuum
    (hCc.image (projection (X := fun n ↦ (stage n).carrier) bonding n).continuous)
    (hC.image _ (projection (X := fun n ↦ (stage n).carrier) bonding n).continuous.continuousOn) hn
  exact ⟨retained n y, retained_mem_subcontinuum hCc hC hn hyC,
    mem_iUnion.mpr ⟨n, i, congrArg (retained n) hi⟩⟩

end TopologyByExample.UniversalDendriteConstruction
end

/-! ## Countably infinite branching on a continuumwise-dense set -/

noncomputable section
open Set Topology TopologicalSpace

namespace TopologyByExample.UniversalDendriteConstruction

open DendriteTheory

/-- Times at which an actual new interval is attached at the given limit point. -/
def centerTimes (c : Space) : Set ℕ := {n | armCenter n = c}

/-- A retained rational port is the center of infinitely many actual attachments. -/
theorem infinite_centerTimes (k i : ℕ) :
    (centerTimes (retained k ((stage k).port i))).Infinite := by
  apply infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  obtain ⟨n, hn, hc⟩ := armCenter_at_retained_port k i (N + 1)
  have hnN := hN hc
  omega

/-- An arm tip differs from the center at which that arm was attached. -/
theorem armTip_ne_center {c : Space} (n : centerTimes c) : armTip n.val ≠ c := by
  intro he
  have hn : armCenter n.val = c := n.property
  have hc := pointBoundary_armRegion n.val
  rw [hn] at hc
  exact hc.not_mem (Eq.mp (congrArg (fun x : Space ↦ x ∈ armRegion n.val) he)
    (armTip_mem_armRegion n.val))

/-- The component of a retained arm tip in the puncture at its common center. -/
def tipComponent (c : Space) (n : centerTimes c) : ConnectedComponents ({c}ᶜ : Set Space) :=
  ConnectedComponents.mk ⟨armTip n.val, armTip_ne_center n⟩

/-- Distinct arms at a common center give distinct components of its puncture. -/
theorem injective_tipComponent (c : Space) : Function.Injective (tipComponent c) := by
  intro m n he
  apply Subtype.ext
  by_contra hmn
  have hn : armCenter n.val = c := n.property
  have hcut := pointBoundary_armRegion n.val
  rw [hn] at hcut
  have hconn : (⟨armTip m.val, armTip_ne_center m⟩ : ({c}ᶜ : Set Space)) ∈
      connectedComponent (⟨armTip n.val, armTip_ne_center n⟩ : ({c}ᶜ : Set Space)) :=
    ConnectedComponents.coe_eq_coe'.mp he
  have hmN : armTip m.val ∈ armRegion n.val :=
    hcut.isClopen_puncture.connectedComponent_subset (armTip_mem_armRegion n.val) hconn
  have hdis : Disjoint (armRegion m.val) (armRegion n.val) := by
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · exact disjoint_armRegion_of_lt hlt (m.property.trans n.property.symm)
    · exact (disjoint_armRegion_of_lt hlt (n.property.trans m.property.symm)).symm
  exact disjoint_left.mp hdis (armTip_mem_armRegion m.val) hmN

/-- Removing a retained rational port leaves infinitely many connected components. -/
theorem infinite_components_at_port (k i : ℕ) :
    Infinite (ConnectedComponents ({retained k ((stage k).port i)}ᶜ : Set Space)) := by
  let : Infinite (centerTimes (retained k ((stage k).port i))) :=
    infinite_coe_iff.mpr (infinite_centerTimes k i)
  exact Infinite.of_injective (tipComponent _) (injective_tipComponent _)

/-- Every puncture of the constructed dendrite has at most countably many components. -/
theorem countable_components (c : Space) : Countable (ConnectedComponents ({c}ᶜ : Set Space)) :=
  countable_puncture_components c

/-- Retained rational ports have countably infinitely many complementary components. -/
theorem countably_infinite_components_at_port (k i : ℕ) :
    Countable (ConnectedComponents ({retained k ((stage k).port i)}ᶜ : Set Space)) ∧
      Infinite (ConnectedComponents ({retained k ((stage k).port i)}ᶜ : Set Space)) :=
  ⟨countable_components _, infinite_components_at_port k i⟩

/-- Every nondegenerate subcontinuum contains a point with countably infinite branching. -/
theorem subcontinuum_contains_infinite_order_point {C : Set Space} (hCc : IsCompact C)
    (hC : IsPreconnected C) (hCn : ¬C.Subsingleton) :
    ∃ c ∈ C, Countable (ConnectedComponents ({c}ᶜ : Set Space)) ∧
      Infinite (ConnectedComponents ({c}ᶜ : Set Space)) := by
  obtain ⟨c, hc, hport⟩ := retainedPorts_meets_subcontinuum hCc hC hCn
  obtain ⟨k, i, rfl⟩ := mem_iUnion.mp hport
  exact ⟨_, hc, countably_infinite_components_at_port k i⟩

end TopologyByExample.UniversalDendriteConstruction
end

/-! ## The exact branch set of the universal dendrite -/

noncomputable section
open Set Topology TopologicalSpace

namespace TopologyByExample.UniversalDendriteConstruction

open DendriteTheory SequentialInverseLimit

/-- Every point other than a retained port has at most two complementary components. -/
theorem nonport_atMostTwo {c : Space} (hc : c ∉ retainedPorts) :
    AtMostTwoPunctureComponents c := by
  apply atMostTwo_of_dense_union c (fun n ↦ range (retained n))
    (monotone_retainedStage_range (X := fun n ↦ (stage n).carrier)
      bonding inclusion bonding_inclusion)
    (dense_retainedStage_union (X := fun n ↦ (stage n).carrier)
      bonding inclusion bonding_inclusion)
  intro n
  by_cases hn : c ∈ range (retained n)
  · obtain ⟨q, rfl⟩ := hn
    have hq : q ∉ range (stage n).port := by
      rintro ⟨i, rfl⟩
      exact hc (mem_iUnion.mpr ⟨n, mem_range_self i⟩)
    exact (stage_nonport_atMostTwo n q hq).trace_image (retained n) (injective_retained n)
  · exact traceAtMostTwo_of_preconnected (isPreconnected_range (retained n).continuous) hn

/-- Retained ports are exactly the points with infinitely many complementary components. -/
theorem infinite_components_iff_retainedPort (c : Space) :
    Infinite (ConnectedComponents ({c}ᶜ : Set Space)) ↔ c ∈ retainedPorts := by
  constructor
  · intro hi
    by_contra hc
    exact hi.not_finite (nonport_atMostTwo hc).finite
  · intro hc
    obtain ⟨k, i, rfl⟩ := mem_iUnion.mp hc
    exact infinite_components_at_port k i

/-- Retained ports are exactly the points with more than two complementary components. -/
theorem branch_iff_retainedPort (c : Space) :
    ¬AtMostTwoPunctureComponents c ↔ c ∈ retainedPorts := by
  constructor
  · intro hc
    by_contra hp
    exact hc (nonport_atMostTwo hp)
  · intro hp htwo
    exact ((infinite_components_iff_retainedPort c).mpr hp).not_finite htwo.finite

end TopologyByExample.UniversalDendriteConstruction
end

/-! ## Neighborhood order of universal-dendrite branch points -/

noncomputable section
open Set Topology TopologicalSpace

namespace TopologyByExample.UniversalDendriteConstruction

open DendriteTheory

/-- Every neighborhood contains one with finite boundary, at every point of the actual dendrite. -/
theorem finite_boundary_basis (c : Space) {U : Set Space} (hU : IsOpen U) (hc : c ∈ U) :
    ∃ V : Set Space, IsOpen V ∧ c ∈ V ∧ V ⊆ U ∧ (frontier V).Finite := by
  let := metrizableSpaceMetric Space
  let : LocallyPathConnectedSpace Space := LocallyConnectedPaths.locallyPathConnectedSpace
  let : ArcConnectedSpace Space := Peano.arcConnectedSpace
  exact exists_finite_boundary_neighborhood dendriteSpace.2.2.2.2 c hU hc

/-- Every branch point has unbounded finite neighborhood-boundary order. -/
theorem branch_unbounded_boundary_order (c : Space) (hc : ¬AtMostTwoPunctureComponents c)
    (n : ℕ) : ∃ U : Set Space, IsOpen U ∧ c ∈ U ∧
      ∀ V : Set Space, IsOpen V → c ∈ V → V ⊆ U → Nonempty (Fin (n + 1) ↪ frontier V) := by
  let : Infinite (ConnectedComponents ({c}ᶜ : Set Space)) :=
    (infinite_components_iff_retainedPort c).mpr ((branch_iff_retainedPort c).mp hc)
  exact infinite_components_unbounded_boundaries c n

end TopologyByExample.UniversalDendriteConstruction
end

/-! ## Universality of the scheduled dendrite -/

noncomputable section
open Set Topology TopologicalSpace

namespace TopologyByExample.UniversalDendriteConstruction

open DendriteTheory

/-- The actual constructed dendrite contains an embedded copy of every dendrite. -/
theorem universal {X : Type*} [TopologicalSpace X] (hX : DendriteSpace X) :
    ∃ e : C(X, Space), IsClosedEmbedding e := by
  let : CompactSpace X := hX.1
  let : MetrizableSpace X := hX.2.1
  let : ConnectedSpace X := hX.2.2.1
  let : LocallyConnectedSpace X := hX.2.2.2.1
  let := metrizableSpaceMetric X
  let := metrizableSpaceMetric Space
  let : LocallyPathConnectedSpace X := LocallyConnectedPaths.locallyPathConnectedSpace
  let : ArcConnectedSpace X := Peano.arcConnectedSpace
  let : LocallyPathConnectedSpace Space := LocallyConnectedPaths.locallyPathConnectedSpace
  let : ArcConnectedSpace Space := Peano.arcConnectedSpace
  let a : X := Classical.choice inferInstance
  have hP : MeetsSubcontinua retainedPorts := by
    intro C hCc hC hCn
    obtain ⟨c, hc, hp⟩ := retainedPorts_meets_subcontinuum hCc hC hCn
    exact ⟨c, hc, hp⟩
  have hbranch (c : Space) (hc : c ∈ retainedPorts) :
      Infinite (ConnectedComponents ({c}ᶜ : Set Space)) := by
    obtain ⟨k, i, rfl⟩ := mem_iUnion.mp hc
    exact infinite_components_at_port k i
  exact exists_embedding_into_branching_target hX.2.2.2.2 a (denseSeq X) retainedPorts
    dendriteSpace.2.2.2.2 hP countable_retainedPorts hbranch (denseRange_denseSeq X)
      ⟨retained 0 ((stage 0).port 0), mem_iUnion.mpr ⟨0, mem_range_self 0⟩⟩

end TopologyByExample.UniversalDendriteConstruction
end

/-! ## Property profile of the universal dendrite -/

noncomputable section
open Set Topology TopologicalSpace

namespace TopologyByExample.UniversalDendriteConstruction

/-- The actual universal dendrite has an actual closed plane realization. -/
theorem planar : ∃ e : C(Space, ℝ × ℝ), IsClosedEmbedding e :=
  dendriteSpace.exists_plane_embedding

/-- The constructed dendrite has a countable base. -/
theorem secondCountableTopology : SecondCountableTopology Space := by
  let := metrizableSpaceMetric Space
  infer_instance

/-- Distinct points of the constructed dendrite are joined by an arc. -/
theorem arcConnectedSpace : ArcConnectedSpace Space := Peano.arcConnectedSpace

/-- The constructed dendrite is locally arc connected. -/
theorem locallyArcConnectedSpace : LocallyArcConnectedSpace Space := Peano.locallyArcConnectedSpace

/-- The constructed dendrite is infinite, since it contains the actual initial interval. -/
theorem infinite : Infinite Space := by
  let : Infinite (stage 0).carrier := by
    change Infinite unitInterval
    exact (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).to_subtype
  exact Infinite.of_injective (retained 0) (injective_retained 0)

/-- A nondegenerate compact metrizable continuum is not biconnected. -/
theorem not_biconnected : ¬BiconnectedSpace Space := by
  let := metrizableSpaceMetric Space
  exact not_biconnected_of_compact_metric

/-- Every nondegenerate subcontinuum contains an actual branch point. -/
theorem subcontinuum_contains_branch {C : Set Space} (hCc : IsCompact C)
    (hC : IsPreconnected C) (hCn : ¬C.Subsingleton) :
    ∃ c ∈ C, ¬DendriteTheory.AtMostTwoPunctureComponents c := by
  obtain ⟨c, hc, hp⟩ := retainedPorts_meets_subcontinuum hCc hC hCn
  exact ⟨c, hc, (branch_iff_retainedPort c).mpr hp⟩

/-- The actual carrier is a nondegenerate dendrite. -/
theorem nondegenerate_dendrite : DendriteSpace Space ∧ Nontrivial Space :=
  ⟨dendriteSpace, inferInstance⟩

/-- The branch set is exactly the countable retained-port set, with infinite component counts. -/
theorem branch_characterization :
    (∀ c : Space, ¬DendriteTheory.AtMostTwoPunctureComponents c ↔ c ∈ retainedPorts) ∧
    retainedPorts.Countable ∧
    ∀ c ∈ retainedPorts, Countable (ConnectedComponents ({c}ᶜ : Set Space)) ∧
      Infinite (ConnectedComponents ({c}ᶜ : Set Space)) :=
  ⟨branch_iff_retainedPort, countable_retainedPorts, fun c hc ↦
    ⟨countable_components c, (infinite_components_iff_retainedPort c).mpr hc⟩⟩

/-- Each branch point has a finite-boundary neighborhood basis but no uniform finite bound. -/
theorem branch_neighborhood_order (c : Space) (hc : ¬DendriteTheory.AtMostTwoPunctureComponents c) :
    (∀ U : Set Space, IsOpen U → c ∈ U →
      ∃ V : Set Space, IsOpen V ∧ c ∈ V ∧ V ⊆ U ∧ (frontier V).Finite) ∧
    (∀ n : ℕ, ∃ U : Set Space, IsOpen U ∧ c ∈ U ∧
      ∀ V : Set Space, IsOpen V → c ∈ V → V ⊆ U → Nonempty (Fin (n + 1) ↪ frontier V)) :=
  ⟨fun _ hU hcU ↦ finite_boundary_basis c hU hcU, branch_unbounded_boundary_order c hc⟩

end TopologyByExample.UniversalDendriteConstruction
end
