/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.SimplicialMap
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.RimGridData
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ConseqCells

/-!
# A simplicial mapping cylinder capped by a cone

Give each attaching circle its own inner ring and central vertex.
The outer vertices may repeat, including along constant intervals.
On those intervals the outer triangle degenerates to an edge.
-/
@[expose] public section

open Set Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

variable {K L F : Type u} {D : Simplices K L}

/-- Cyclic boundary samples and face incidences used to attach a simplicial cap. -/
structure CapPlan (D : Simplices K L) (F : Type u) where
  /-- The number of rim segments used for each cap. -/
  n : F → ℕ
  /-- The cyclic parametrization of a cap's rim. -/
  grid : ∀ j, RimGrid (n j)
  /-- The old vertex used at each sample point of the rim. -/
  p : ∀ j, Fin (n j) → K
  edge : ∀ j i, ∃ l, p j i ∈ D.face l ∧ p j ((grid j).next i) ∈ D.face l

namespace CapPlan
variable (P : CapPlan D F)

/-- The cap and rim-position indices of the new ring vertices. -/
abbrev Keys := Σ j : F, Fin (P.n j)
/-- The old vertices, cap centers, and new ring vertices. -/
abbrev Vertex := K ⊕ (F ⊕ P.Keys)
/-- The old faces and the three new triangles for each rim segment. -/
abbrev Tiles := L ⊕ (P.Keys × Fin 3)

/-- View an original vertex in the cap's vertex type. -/
def old (i : K) : P.Vertex := .inl i
/-- The new vertex at the center of a cap. -/
def center (j : F) : P.Vertex := .inr (.inl j)
/-- The ring vertex belonging to the indicated cap and rim position. -/
def ring (j : F) (i : Fin (P.n j)) : P.Vertex := .inr (.inr ⟨j,i⟩)

/-- The canonical embedding of the original vertices into the enlarged vertex type. -/
def oldEmb : K ↪ P.Vertex := ⟨P.old,Sum.inl_injective⟩

open scoped Classical in
/-- The vertex set of a selected triangle of a cap segment. -/
def tile (j : F) (i : Fin (P.n j)) : Fin 3 → Finset P.Vertex
  | 0 => {P.center j,P.ring j i,P.ring j ((P.grid j).next i)}
  | 1 => {P.old (P.p j i),P.ring j i,P.ring j ((P.grid j).next i)}
  | 2 => {P.old (P.p j i),P.old (P.p j ((P.grid j).next i)),P.ring j ((P.grid j).next i)}

open scoped Classical in
theorem shape_small (t : P.Tiles) :
    (Sum.elim (fun l => (D.face l).map P.oldEmb)
      (fun t => P.tile t.1.1 t.1.2 t.2) t).card ≤ 3 := by
  rcases t with l|⟨⟨j,i⟩,s⟩
  · simpa only [Sum.elim_inl,Finset.card_map] using D.small l
  have le (a b c : P.Vertex) : ({a,b,c} : Finset _).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))
  fin_cases s <;> apply le

open scoped Classical in
theorem shape_cover (v : P.Vertex) :
    ∃ t : P.Tiles, v ∈ Sum.elim (fun l => (D.face l).map P.oldEmb)
      (fun t => P.tile t.1.1 t.1.2 t.2) t := by
  rcases v with i|j|⟨j,i⟩
  · obtain ⟨l,h⟩ := D.cover i
    exact ⟨.inl l,Finset.mem_map.mpr ⟨i,h,rfl⟩⟩
  · let y : Period.S := ⟨1,by simp [Period.S]⟩
    obtain ⟨i,_,_⟩ := (P.grid j).onto y
    exact ⟨.inr (⟨j,i⟩,0),Finset.mem_insert_self _ _⟩
  · exact ⟨.inr (⟨j,i⟩,0),Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩

open scoped Classical in
/-- The old simplicial complex with a triangulated cap along each selected rim. -/
def shape : Simplices P.Vertex P.Tiles where
  face := Sum.elim (fun l => (D.face l).map P.oldEmb) (fun t => P.tile t.1.1 t.1.2 t.2)
  small := P.shape_small
  cover := P.shape_cover

/-- Include the original simplicial complex into the capped complex. -/
def base : D.Inclusion P.shape where
  vertex := P.old
  inj := P.oldEmb.injective
  faces l := ⟨.inl l,fun i hi => Finset.mem_map.mpr ⟨i,hi,rfl⟩⟩

@[simp] theorem center_ne_ring (j k : F) (i : Fin (P.n k)) : P.center j ≠ P.ring k i :=
  fun h => by cases h

@[simp] theorem ring_inj (j : F) (i k : Fin (P.n j)) : P.ring j i = P.ring j k ↔ i = k := by
  simp [ring]

end CapPlan
end WhiteheadDirect
