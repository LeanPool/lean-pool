/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ClopenTransversalSeedPorts
public import LeanPool.TopologyByExample.Theorems.CompleteBiconnectedPart04

/-!
# A complete metric tree of compact-transversal seeds

Copies of the seed are indexed by finite lists. The root of the copy at
`n :: s` is glued to child port `n` in copy `s`. Padding embeds this gluing
in the complete metric amalgam construction. Retractions onto individual
copies will identify its topology and connected subsets.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace Metric

namespace TopologyByExample.ClopenDispersionTree

open MetricAmalgam

/-- The finite addresses of the copies, written with the newest edge first. -/
abbrev Node := List ℕ

/-- The bounded complete seed used in every copy. -/
abbrev Seed := ClopenTransversalSeed.NormalizedSeed

/-- The root of a seed. -/
def seedRoot : Seed := ClopenTransversalSeed.normalizedHomeomorph.symm
  ClopenTransversalSeed.root

/-- A child port of a seed. -/
def seedChild (n : ℕ) : Seed := ClopenTransversalSeed.normalizedHomeomorph.symm
  (ClopenTransversalSeed.childPort n)

/-- Root and child ports are indexed by the optional natural numbers. -/
def seedPort : Option ℕ → Seed
  | none => seedRoot
  | some n => seedChild n

/-- Distinct seed ports are at unit distance. -/
theorem seedPort_dist {a b : Option ℕ} (hab : a ≠ b) : dist (seedPort a) (seedPort b) = 1 := by
  cases a with
  | none =>
    cases b with
    | none => exact False.elim (hab rfl)
    | some n =>
      exact ClopenTransversalSeed.normalized_dist_eq_one (Or.inl (Or.inl rfl))
        (Or.inl (Or.inr (mem_range_self n))) (ClopenTransversalSeed.root_ne_childPort n)
  | some n =>
    cases b with
    | none =>
      rw [dist_comm]
      exact ClopenTransversalSeed.normalized_dist_eq_one (Or.inl (Or.inl rfl))
        (Or.inl (Or.inr (mem_range_self n))) (ClopenTransversalSeed.root_ne_childPort n)
    | some m =>
      exact ClopenTransversalSeed.normalized_dist_eq_one
        (Or.inl (Or.inr (mem_range_self n))) (Or.inl (Or.inr (mem_range_self m)))
        (fun h ↦ hab (congrArg some (ClopenTransversalSeed.childPort_injective h)))

/-- Root and child ports are all distinct. -/
theorem seedPort_injective : Function.Injective seedPort := by
  intro a b hab
  by_contra hne
  have hd := seedPort_dist hne
  rw [hab, dist_self] at hd
  norm_num at hd

/-- The labels occurring in one original seed copy. -/
def labels (s : Node) : Set Node := {s} ∪ range (fun n ↦ n :: s)

/-- A local label is either the root or one of the child labels. -/
def localIndex (s : Node) (k : labels s) : Option ℕ :=
  if k.val = s then none else k.val.head?

/-- The local root has index `none`. -/
@[simp] theorem localIndex_self (s : Node) : localIndex s ⟨s, Or.inl rfl⟩ = none := by
  simp [localIndex]

/-- A child label has its corresponding index. -/
@[simp] theorem localIndex_cons (s : Node) (n : ℕ) :
    localIndex s ⟨n :: s, Or.inr (mem_range_self n)⟩ = some n := by
  have hne : n :: s ≠ s := by intro h; have := congrArg List.length h; simp at this
  simp [localIndex, hne]

/-- A local index recovers the entire local label. -/
theorem localIndex_injective (s : Node) : Function.Injective (localIndex s) := by
  rintro ⟨k, hk⟩ ⟨l, hl⟩ he
  rcases hk with rfl | ⟨n, rfl⟩ <;> rcases hl with rfl | ⟨m, rfl⟩
  · rfl
  · simp only [localIndex_self, localIndex_cons] at he
    contradiction
  · simp only [localIndex_self, localIndex_cons] at he
    contradiction
  · simp only [localIndex_cons, Option.some.injEq] at he
    subst m
    rfl

/-- The actual point associated to a label in one seed. -/
def localPort (s : Node) (k : labels s) : Seed := seedPort (localIndex s k)

/-- The padded complete piece ofSeeds isolated copies of its missing labels. -/
abbrev Piece (s : Node) := Padding Seed Node (labels s)

/-- The unit-discrete common core. -/
abbrev Core := DiscreteCore Node

/-- The inclusion of the common core in each padded piece. -/
def port (s : Node) : Core → Piece s := Padding.port (labels s) (localPort s)

/-- Every core inclusion is isometric. -/
theorem isometry_port (s : Node) : Isometry (port s) :=
  Padding.isometry_port (labels s) (localPort s) fun _ _ hab ↦
    seedPort_dist (fun h ↦ hab (localIndex_injective s h))

/-- The complete metric tree of seed copies. -/
abbrev Tree := MetricAmalgam.Space port isometry_port

/-- The inclusion of an original seed copy. -/
def ofSeed (s : Node) (x : Seed) : Tree :=
  ofPiece port isometry_port s (UnitSum.inl x)

/-- The original copies embed isometrically. -/
theorem isometry_ofSeed (s : Node) : Isometry (ofSeed s) :=
  (isometry_ofPiece port isometry_port s).comp
    (UnitSum.isometry_inl BoundedMetric.dist_le_one)

/-- The point carrying a core label. -/
def node (s : Node) : Tree := core port isometry_port ⟨s⟩

/-- A node is the root of its own copy. -/
theorem node_eq_ofSeed_root (s : Node) : node s = ofSeed s seedRoot := by
  rw [node, core_eq_ofPiece port isometry_port s]
  congr 1
  rw [port, Padding.port_mem (labels s) (localPort s) s (Or.inl rfl)]
  simp only [localPort, localIndex_self, seedPort]

/-- A child root is identified with its parent child port. -/
theorem node_cons (s : Node) (n : ℕ) : node (n :: s) = ofSeed s (seedChild n) := by
  rw [node, core_eq_ofPiece port isometry_port s]
  congr 1
  rw [port, Padding.port_mem (labels s) (localPort s) (n :: s) (Or.inr (mem_range_self n))]
  simp only [localPort, localIndex_cons, seedPort]

/-- Every point belongs to an original seed copy. -/
theorem exists_ofSeed (x : Tree) : ∃ s y, ofSeed s y = x := by
  obtain ⟨s, ⟨y | k⟩, rfl⟩ := exists_piece port isometry_port x
  · exact ⟨s, y, rfl⟩
  · refine ⟨k.val.val, seedRoot, ?_⟩
    rw [← node_eq_ofSeed_root, node, core_eq_ofPiece port isometry_port s]
    congr 1
    exact Padding.port_notMem (labels s) (localPort s) _ k.val.property

/-- Which branch of a fixed piece contains a node. -/
def route (s : Node) : Node → Option ℕ
  | [] => none
  | n :: t => if t = s then some n else route s t

/-- Nodes no deeper than the target piece retract to its root. -/
theorem route_eq_none_of_length_le (s t : Node) (h : t.length ≤ s.length) : route s t = none := by
  induction t with
  | nil => rfl
  | cons n t ih =>
    have hne : t ≠ s := by intro he; simp [he] at h
    simp only [route, ite_eq_right hne]
    exact ih (by simpa using (Nat.le_trans (Nat.le_succ _) h))

/-- A node retracts to the root of its own piece. -/
@[simp] theorem route_self (s : Node) : route s s = none := route_eq_none_of_length_le s s le_rfl

/-- The retraction prescribed on the core labels. -/
def coreRetraction (s t : Node) : Seed := seedPort (route s t)

/-- The map on a piece is the identity for the target and constant otherwise. -/
def pieceRetraction (s t : Node) : Seed → Seed :=
  if t = s then id else fun _ ↦ coreRetraction s t

/-- Each piecewise retraction is nonexpanding. -/
theorem lipschitz_pieceRetraction (s t : Node) : LipschitzWith 1 (pieceRetraction s t) := by
  classical
  by_cases h : t = s
  · simpa only [pieceRetraction, ite_eq_left h] using LipschitzWith.id
  · simpa only [pieceRetraction, ite_eq_right h] using
      ((LipschitzWith.const (coreRetraction s t)).weaken (by norm_num))

/-- Retractions agree with the core label at every local port. -/
theorem pieceRetraction_localPort (s t : Node) (k : labels t) :
    pieceRetraction s t (localPort t k) = coreRetraction s k.val := by
  classical
  rcases k with ⟨k, hk⟩
  rcases hk with hk | ⟨n, rfl⟩
  · have hk : k = t := hk
    subst k
    by_cases h : t = s
    · subst t
      simp [pieceRetraction, localPort, coreRetraction, seedPort]
    · simp [pieceRetraction, h]
  · by_cases h : t = s
    · subst t
      simp [pieceRetraction, localPort, coreRetraction, route]
    · simp [pieceRetraction, coreRetraction, route, h]

/-- The padded retraction on each complete piece. -/
def paddedRetraction (s t : Node) : Piece t → Seed :=
  Padding.map (labels t) (pieceRetraction s t) (coreRetraction s)

/-- The padded retractions are nonexpanding. -/
theorem lipschitz_paddedRetraction (s t : Node) : LipschitzWith 1 (paddedRetraction s t) :=
  Padding.lipschitz_map (labels t) (pieceRetraction s t) (coreRetraction s)
    (lipschitz_pieceRetraction s t) BoundedMetric.dist_le_one

/-- The padded retractions agree at every common core label. -/
theorem paddedRetraction_port (s t : Node) (k : Core) :
    paddedRetraction s t (port t k) = coreRetraction s k.val :=
  Padding.map_port (labels t) (localPort t) (pieceRetraction s t) (coreRetraction s)
    (pieceRetraction_localPort s t) k

/-- Retraction of the entire tree onto one original seed. -/
def retract (s : Node) : Tree → Seed :=
  MetricAmalgam.map port isometry_port (paddedRetraction s) (fun k ↦ coreRetraction s k.val)
    (lipschitz_paddedRetraction s) (paddedRetraction_port s)

/-- Every retraction is nonexpanding. -/
theorem lipschitz_retract (s : Node) : LipschitzWith 1 (retract s) :=
  MetricAmalgam.lipschitz_map port isometry_port (paddedRetraction s)
    (fun k ↦ coreRetraction s k.val) (lipschitz_paddedRetraction s) (paddedRetraction_port s)

/-- Retractions have their prescribed restriction to each seed. -/
theorem retract_ofSeed (s t : Node) (x : Seed) :
    retract s (ofSeed t x) = pieceRetraction s t x := rfl

/-- A retraction fixes its target copy. -/
@[simp] theorem retract_ofSeed_self (s : Node) (x : Seed) : retract s (ofSeed s x) = x := by
  simp [retract_ofSeed, pieceRetraction]

/-- Retractions agree with their core prescription. -/
theorem retract_node (s t : Node) : retract s (node t) = coreRetraction s t :=
  MetricAmalgam.map_core port isometry_port (paddedRetraction s)
    (fun k ↦ coreRetraction s k.val) (lipschitz_paddedRetraction s) (paddedRetraction_port s) ⟨t⟩

/-- A route takes child `n` exactly on the descendants of that child. -/
theorem route_eq_some_iff (s t : Node) (n : ℕ) : route s t = some n ↔ (n :: s) <:+ t := by
  induction t with
  | nil => simp [route]
  | cons m t ih =>
    by_cases h : t = s
    · subst t
      have hn : ¬(n :: s) <:+ s := by
        intro hs
        have := hs.length_le
        simp at this
      simp [route, List.suffix_cons_iff, hn, eq_comm]
    · rw [route, ite_eq_right h, ih, List.suffix_cons_iff]
      have hne : n :: s ≠ m :: t := fun he ↦ h (List.cons.inj he).2.symm
      simp [hne]

/-- All routes together determine their node. -/
theorem routes_injective {s t : Node} (h : ∀ u, route u s = route u t) : s = t := by
  have hst : s <:+ t := by
    cases s with
    | nil => exact List.nil_suffix
    | cons n s =>
      apply (route_eq_some_iff s t n).mp
      rw [← h s]
      simp [route]
  have hts : t <:+ s := by
    cases t with
    | nil => exact List.nil_suffix
    | cons n t =>
      apply (route_eq_some_iff t s n).mp
      rw [h t]
      simp [route]
  exact hst.eq_of_length_le hts.length_le

/-- Every core retraction value is itself a local port. -/
theorem exists_localPort_coreRetraction (s t : Node) :
    ∃ k : labels s, localPort s k = coreRetraction s t := by
  cases he : route s t with
  | none =>
    exact ⟨⟨s, Or.inl rfl⟩, by simp [localPort, coreRetraction, he]⟩
  | some n =>
    exact ⟨⟨n :: s, Or.inr (mem_range_self n)⟩, by simp [localPort, coreRetraction, he]⟩

/-- A local port is the corresponding core node. -/
theorem ofSeed_localPort (s : Node) (k : labels s) : ofSeed s (localPort s k) = node k.val := by
  rw [node, core_eq_ofPiece port isometry_port s]
  change ofPiece port isometry_port s (UnitSum.inl (localPort s k)) = _
  congr 1
  exact (Padding.port_mem (labels s) (localPort s) k.val k.property).symm

/-- The retractions jointly separate points of the actual tree. -/
theorem retractions_injective : Function.Injective (fun x : Tree ↦ fun s ↦ retract s x) := by
  intro x y h
  have he : ∀ s, retract s x = retract s y := fun s ↦ congrFun h s
  obtain ⟨s, a, rfl⟩ := exists_ofSeed x
  obtain ⟨t, b, rfl⟩ := exists_ofSeed y
  by_cases hst : s = t
  · subst t
    have hab := he s
    simpa using congrArg (ofSeed s) hab
  · have ha : a = coreRetraction s t := by
      have hh := he s
      simpa [retract_ofSeed, pieceRetraction, Ne.symm hst] using hh
    have hb : b = coreRetraction t s := by
      have hh := (he t).symm
      simpa [retract_ofSeed, pieceRetraction, hst] using hh
    obtain ⟨k, hk⟩ := exists_localPort_coreRetraction s t
    obtain ⟨l, hl⟩ := exists_localPort_coreRetraction t s
    have hx : ofSeed s a = node k.val := by rw [ha, ← hk, ofSeed_localPort]
    have hy : ofSeed t b = node l.val := by rw [hb, ← hl, ofSeed_localPort]
    rw [hx, hy]
    congr 1
    apply routes_injective
    intro u
    apply seedPort_injective
    change coreRetraction u k.val = coreRetraction u l.val
    simpa only [hx, hy, retract_node] using he u

instance : TotallyDisconnectedSpace Tree := by
  constructor
  exact isTotallyDisconnected_of_image
    (continuous_pi (fun s ↦ (lipschitz_retract s).continuous)).continuousOn
    retractions_injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)

instance : SeparableSpace Seed :=
  ClopenTransversalSeed.normalizedHomeomorph.symm.surjective.denseRange.separableSpace
    ClopenTransversalSeed.normalizedHomeomorph.symm.continuous

instance : SeparableSpace Tree := by
  let f : Node × Seed → Tree := fun p ↦ ofSeed p.1 p.2
  let : TopologicalSpace Node := ⊥
  have : DiscreteTopology Node := ⟨rfl⟩
  have hf : Continuous f := by
    apply continuous_prod_of_discrete_left.mpr
    exact fun s ↦ (isometry_ofSeed s).continuous
  exact (show Function.Surjective f from fun x ↦ by
    obtain ⟨s, a, ha⟩ := exists_ofSeed x
    exact ⟨(s, a), ha⟩).denseRange.separableSpace hf

instance : PolishSpace Tree := inferInstance

end TopologyByExample.ClopenDispersionTree
