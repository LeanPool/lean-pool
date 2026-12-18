/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.MixedBoundary
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PlanMark
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.BigonFibres
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.FiberProjection

/-!
# Projection after adding parallel edges

Keep the original edges as a section. Every copied edge is the left arc
of its bigon, and the right arc is its original in the section. Moving
the copies across their bigons contracts every fibre of the projection
on the enlarged lower space. The old disks keep their parameters.
-/

@[expose] public section

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon.Mixed
universe u

attribute [local instance] Stage.internal

private def orient (b : Bool) (t : I) : I := if b then t else σ t

private theorem orient_twice (b : Bool) (t : I) : orient b (orient b t) = t := by
  cases b <;> simp [orient]

private theorem orient_inside (b : Bool) (t : I) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    orient b t ≠ 0 ∧ orient b t ≠ 1 := by
  cases b <;> simp [orient, h0, h1]

variable {m : Model.{u}} {P : Polygon m} {i : Fin m.dirs} {H : Finset (Fin m.positions)}
    {positive : 0 < (mixedEdges m.X i H).card} (S : (P.mixedPlan i H positive).Space.{u})

theorem equiv (p : C(S.A.stage.carrier, m.src.carrier))
    (low : ∀ a t, p (S.A.base ((P.mixedPlan i H positive).walk S.G a t)).val =
      m.walk P.src.edge (m.forgetE i H a.1, a.2) t)
    (disk : ∀ j z, p (S.A.disks.chart (.inl j) z) = m.faceAt (P.face j) z)
    (big : ∀ e z, p (S.A.disks.chart (.inr e) z) =
      m.walk P.src.edge (e.val, m.plus e.val) (Bigon.clock z))
    (q : C(S.G.space, EdgeMap.graph m.src.carrier))
    (s : C(EdgeMap.graph m.src.carrier, S.G.space))
    (sec : ∀ y, q (s y) = y)
    (qe : ∀ a t, q ((P.mixedPlan i H positive).walk S.G a t) =
      walkPoint P (m.forgetE i H a.1, a.2) t)
    (se : ∀ e t, s (EdgeMap.path (X := m.src.carrier) (P.src.edge e) t) = S.G.path (.inl e) t)
    (cover : ∀ x, (∃ y, s y = x) ∨ ∃ e t, S.G.path (.inr e) t = x)
    (away : ∀ e t, t ≠ 0 → t ≠ 1 → ∀ y, S.G.path (.inr e) t ≠ s y)
    (onGraph : ∀ x, p (S.A.base x).val = (q x).val) :
    ∃ E : ContinuousMap.HomotopyEquiv S.A.stage.carrier m.src.carrier, E.toFun = p := by
  let : CWComplex.Finite S.A.stage.carrier := S.A.finite
  let : CWComplex.Finite m.src.carrier := m.sf
  let : CompactSpace S.A.stage.carrier :=
    isCompact_iff_compactSpace.mp (CyclicTowers.CWStage.finite_compact _)
  let : CompactSpace m.src.carrier :=
    isCompact_iff_compactSpace.mp (CyclicTowers.CWStage.finite_compact _)
  let a := attachmentPart S.A.disks
  let base := actualAttachment (X := m.src.carrier) 2 m.src.dim
  let : CompactSpace base.lower := isCompact_iff_compactSpace.mp base.closed_lower.isCompact
  let : CompactSpace (EdgeMap.graph m.src.carrier) := ‹CompactSpace base.lower›
  let b := TargetData.renumberDisks base P.face
  have mem (x : a.lower) : p x.val ∈ EdgeMap.graph m.src.carrier := by
    rcases (attachmentPart.mem_lower_iff S.A.disks _).mp x.property with h|⟨e, z, he⟩
    · obtain ⟨y, hy⟩ := S.A.base.surjective ⟨x.val, h⟩
      have hh : (S.A.base y).val = x.val := congrArg Subtype.val hy
      rw [← hh, onGraph]
      exact (q y).property
    · rw [← he, big, ← walk_old]
      exact Subtype.property _
  let proj : C(a.lower, EdgeMap.graph m.src.carrier) :=
    ⟨fun x => ⟨p x.val, mem x⟩, (p.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let incl : C(EdgeMap.graph m.src.carrier, a.lower) :=
    ⟨fun y => ⟨(S.A.base (s y)).val, (attachmentPart.mem_lower_iff S.A.disks _).mpr
      (.inl (S.A.base (s y)).property)⟩,
      (continuous_subtype_val.comp (S.A.base.continuous.comp s.continuous)).subtype_mk _⟩
  have section_eq (y) : proj (incl y) = y :=
    Subtype.ext ((onGraph (s y)).trans (congrArg Subtype.val (sec y)))
  have onto : Function.Surjective p := by
    intro x
    obtain ⟨y|⟨j, z⟩, rfl⟩ := b.quotient.surjective x
    · exact ⟨(incl y).val, congrArg Subtype.val (section_eq y)⟩
    · exact ⟨_, disk j z⟩
  have arc (e : ↥(mixedEdges m.X i H)) (t : I) :
      (bigonPoint S.A.disks e t 0).val =
        (S.A.base (S.G.path (.inr e) (orient (m.plus e.val) t))).val := left S e t
  suffices defm : ∃ K : C(I × a.lower, a.lower), (∀ x, K (0, x) = x) ∧
      (∀ t x, proj (K (t, x)) = proj x) ∧
      ∀ x y, proj x = proj y → K (1, x) = K (1, y) by
    obtain ⟨K, h0, hp, h1⟩ := defm
    exact fiberProjection a b p onto proj (fun _ => rfl) disk K h0 hp h1
  refine attachedDeform S.A.disks proj incl section_eq (fun y => (S.A.base (s y)).property)
    ?_ ?_ ?_ (fun j => S.sides (.inr j)) ?_ ?_
  · intro x
    obtain ⟨u, rfl⟩ := S.A.base.surjective x
    rcases cover u with ⟨y, rfl⟩|⟨e, t, rfl⟩
    · exact .inl ⟨y, rfl⟩
    · refine .inr ⟨e, orient (m.plus e.val) t, ?_⟩
      exact (arc e _).trans (congrArg (fun r => (S.A.base (S.G.path (.inr e) r)).val)
        (orient_twice _ _))
  · intro e t r
    apply Subtype.ext
    change p (S.A.disks.chart (.inr e) (Bigon.bend (t, r))) =
      p (S.A.disks.chart (.inr e) (Bigon.bend (t, 1)))
    rw [big, Bigon.clock_bend, right, low]
    rfl
  · intro e t
    have mid : proj (bigonPoint S.A.disks e t 1) =
        q ((P.mixedPlan i H positive).walk S.G (.inl e.val, m.plus e.val) t) := by
      apply Subtype.ext
      change p (S.A.disks.chart (.inr e) (Bigon.bend (t, 1))) = _
      rw [right, onGraph]
    rw [mid, qe]
    apply Subtype.ext
    change (S.A.base (s (EdgeMap.path (X := m.src.carrier) (P.src.edge e.val)
      (orient (m.plus e.val) t)))).val = S.A.disks.chart (.inr e) (Bigon.bend (t, 1))
    rw [se, right]
    rfl
  · intro e t h0 h1 y he
    obtain ⟨h0', h1'⟩ := orient_inside (m.plus e.val) t h0 h1
    exact away e _ h0' h1' y (S.A.base.injective (Subtype.ext
      ((arc e t).symm.trans (congrArg Subtype.val he))))
  · intro e f t v h0 h1 he
    obtain ⟨h0', h1'⟩ := orient_inside (m.plus e.val) t h0 h1
    have eq := congrArg Subtype.val he
    rw [arc, arc] at eq
    obtain ⟨h, ht⟩ := S.G.disj (.inr e) (.inr f) _ _ h0' h1'
      (S.A.base.injective (Subtype.ext eq))
    obtain rfl := Sum.inr.inj h
    exact ⟨rfl, (orient_twice _ _).symm.trans
      ((congrArg (orient (m.plus e.val)) ht).trans (orient_twice _ _))⟩

end WhiteheadDirect.Model.Polygon.Mixed
