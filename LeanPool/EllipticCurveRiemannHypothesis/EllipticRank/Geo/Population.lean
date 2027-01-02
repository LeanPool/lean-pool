/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Tower
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Lanes
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Occupancy

/-! # Phases, grids, nodes and slots -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise

variable {p : Stage}

open scoped Classical in
/-- The phase type `Fin p.half`. -/
abbrev Phase (p : Stage) := Fin p.half
open scoped Classical in
/-- Words of length `p.e.d` over `Fin s.gridN`. -/
abbrev Grid (s : Board p) := Pad p.e.d s.gridN
open scoped Classical in
/-- Triples of a lane, a phase and a grid point on board `s`. -/
abbrev FloorPop (s : Board p) := Lane s × Phase p × Grid s

open scoped Classical in
/-- Stage slots within one batch (all states). -/
abbrev Node (p : Stage) := Σ s : Board p, FloorPop s

namespace Node

variable (x : Node p)

open scoped Classical in
/-- The board of a node. -/
abbrev s := x.1
open scoped Classical in
/-- The lane of a node. -/
abbrev lane := x.2.1
open scoped Classical in
/-- The tape underlying the lane of a node. -/
abbrev tape := x.lane.val
open scoped Classical in
/-- The phase of a node. -/
abbrev phase := x.2.2.1
open scoped Classical in
/-- The grid point of a node. -/
abbrev grid := x.2.2.2

open scoped Classical in
/-- The node on board `s` with given lane, phase and grid point. -/
abbrev run (s : Board p) (l : Lane s) (k : Phase p) (g : Grid s) : Node p :=
  ⟨s,l,k,g⟩

open scoped Classical in
theorem on : On x.s x.tape := x.lane.property

end Node

open scoped Classical in
/-- Hub share. -/
abbrev Share (p : Stage) := Σ x : Node p, Fin x.s.shares

open scoped Classical in
/-- Layer plus replica within the layer. -/
abbrev Fork (p : Stage) := Σ j : Layer p, Fin j.echo

open scoped Classical in
/-- Fork and copy index (`Stage.copies` batches per fork). -/
abbrev Batch (p : Stage) := Fork p × Fin p.copies

open scoped Classical in
/-- Slots. Hub (left) vs stage (right). -/
abbrev Slot (p : Stage) := (Fork p × Share p) ⊕ (Batch p × Node p)

open scoped Classical in
/-- The node underlying a slot. -/
def Slot.node : Slot p → Node p := Sum.elim (fun u => u.2.1) Prod.snd
open scoped Classical in
/-- The fork underlying a slot. -/
def Slot.fork : Slot p → Fork p := Sum.elim Prod.fst (fun u => u.1.1)
open scoped Classical in
/-- The layer of a slot's fork. -/
def Slot.layer (t : Slot p) : Layer p := t.fork.1

open scoped Classical in
/-- The hub slot of a fork and a share. -/
abbrev hub (f : Fork p) (s : Share p) : Slot p := .inl (f,s)
open scoped Classical in
/-- The slot of a batch at a node. -/
abbrev stageSlot (b : Batch p) (x : Node p) : Slot p := .inr (b,x)

open scoped Classical in
instance (s : Board p) : Nonempty (Lane s) :=
  Fintype.card_pos_iff.mp (by rw [card_lane]; exact s.lanes_pos)

open scoped Classical in
instance : Nonempty (Node p) := ⟨Node.run p.blank (Classical.ofNonempty) 0 0⟩
open scoped Classical in
instance : Nonempty (Share p) := ⟨⟨Classical.ofNonempty,0⟩⟩
open scoped Classical in
instance : Nonempty (Fork p) := ⟨⟨0,0⟩⟩
open scoped Classical in
instance : Nonempty (Slot p) := by infer_instance

open scoped Classical in
theorem card_sigma_le {ι : Type} [Fintype ι] {X : ι → Type} [∀ i, Fintype (X i)]
    (w : ℝ) (h : ∀ i, (Fintype.card (X i) : ℝ) ≤ w) :
    (Fintype.card (Σ i, X i) : ℝ) ≤ Fintype.card ι * w := by
  rw [Fintype.card_sigma,Nat.cast_sum]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

open scoped Classical in
theorem Stage.card_pad_le {n : ℕ} (h : (n : ℝ) ≤ 1 / p.e.s ^ 10000) :
    (Fintype.card (Pad p.e.d n) : ℝ) ≤ p.e.zmin := by
  rw [card_pad,Nat.cast_pow]
  exact (pow_le_pow_left₀ (by positivity) h _).trans p.grid_budget

namespace Stage

open scoped Classical in
@[scoped lcash_rule lhs] theorem card_grid (s : Board p) :
    (Fintype.card (Grid s) : ℝ) ≤ p.e.zmin :=
  card_pad_le (by grows)

open scoped Classical in
@[scoped lcash_rule lhs] theorem card_node (p : Stage) :
    (Fintype.card (Node p) : ℝ) ≤ p.e.zmin^10 := by
  apply le_trans (card_sigma_le (p.e.zmin^5) (fun s => ?_)) (by grows)
  rw [Fintype.card_prod,card_lane,Fintype.card_prod,Fintype.card_fin]
  grows

open scoped Classical in
@[scoped lcash_rule lhs] theorem card_share (p : Stage) :
    (Fintype.card (Share p) : ℝ) ≤ p.e.zmin^20 := by
  apply le_trans (card_sigma_le (p.e.zmin^3) (fun x => ?_)) (by grows)
  rw [Fintype.card_fin]
  grows

open scoped Classical in
@[scoped lcash_rule lhs] theorem card_fork (p : Stage) :
    (Fintype.card (Fork p) : ℝ) ≤ p.e.zmin^400 := by
  refine le_trans (card_sigma_le (p.e.zmin^350) ?_) ?_
  · intro j
    rw [Fintype.card_fin]
    grows
  · rw [Fintype.card_fin]
    grows

open scoped Classical in
@[scoped lcash_rule lhs] theorem card_batch (p : Stage) :
    (Fintype.card (Batch p) : ℝ) ≤ p.e.zmin^450 := by
  rw [Fintype.card_prod,Fintype.card_fin]
  grows

open scoped Classical in
@[scoped lcash_rule lhs] theorem card_slot (p : Stage) :
    (Fintype.card (Slot p) : ℝ) ≤ p.e.zmin^500 := by
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod]
  grows

end Stage
end OAI.NumberTheory.EllipticRank.Geo
