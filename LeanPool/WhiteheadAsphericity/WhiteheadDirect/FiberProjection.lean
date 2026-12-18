/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ConseqCells
public import LeanPool.WhiteheadAsphericity.CyclicTowers.CWHEP

/-!
# Projections that change only the lower skeleton

A projection preserving the parameters of all disks is injective away
from the lower skeleton. A homotopy contracting each lower fibre inside
itself therefore suffices for homotopy equivalence. After extension
across the disks, the terminal map and the projected homotopy descend
through the quotient.
-/

@[expose] public section

open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open CyclicTowers.DiskHEP (Boundary boundaryInclusion)
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect

variable {X Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

namespace Cells

/-- Extend a homotopy on the lower skeleton across an entire attachment. -/
theorem extendHomotopy (a : Attachment X J n) (f : C(X, Y)) (h : C(I × a.lower, Y))
    (start : ∀ x : a.lower, h (0,x) = f x.val) :
    ∃ G : C(I × X,Y), (∀ x, G (0,x) = f x) ∧ ∀ t (x : a.lower), G (t,x.val) = h (t,x) := by
  let l := (h.comp ContinuousMap.prodSwap).curry
  let w (j : J) := l.comp (attach a j)
  have hz (j : J) (z : Boundary n) :
      w j z 0 = (f.comp (a.chart j)) (boundaryInclusion n z) :=
    start (attach a j z)
  choose d d0 dw using fun j => CyclicTowers.CWStage.disk_step (f.comp (a.chart j)) (w j) (hz j)
  have rim (j : J) (z : Disk n) (he : ‖z.val‖ = 1) :
      d j z = l ⟨a.chart j z,a.boundary j z he⟩ :=
    dw j ⟨z.val,by rw [mem_sphere,dist_zero_right]; exact he⟩
  obtain ⟨g,hl,hd⟩ := glue a l d rim
  refine ⟨g.uncurry.comp ContinuousMap.prodSwap,?_,fun t x => DFunLike.congr_fun (hl x) t⟩
  intro x
  obtain ⟨y|⟨j,z⟩,rfl⟩ := a.quotient.surjective x
  · exact (DFunLike.congr_fun (hl y) 0).trans (start y)
  · exact (DFunLike.congr_fun (hd j z) 0).trans (d0 j z)

/-- Two distinct points in one fibre must both lie in the lower skeleton. -/
theorem fiber_cases (a : Attachment X J n) (b : Attachment Y J n)
    (p : C(X, Y)) (e : C(a.lower, b.lower)) (low : ∀ x : a.lower, p x.val = (e x).val)
    (disk : ∀ j z, p (a.chart j z) = b.chart j z) {x y : X} (same : p x = p y) :
    x = y ∨ x ∈ a.lower ∧ y ∈ a.lower := by
  have off (u : X) (hu : u ∉ a.lower) :
      ∃ (j : J) (z : Disk n), ‖z.val‖ < 1 ∧ a.chart j z = u := by
    obtain ⟨v|⟨j,z⟩,rfl⟩ := a.quotient.surjective u
    · exact (hu v.property).elim
    · exact ⟨j,z,lt_of_le_of_ne (Attachment.disk_norm_le z)
        (fun h => hu (a.boundary j z h)),rfl⟩
  have mem (u : X) : p u ∈ b.lower ↔ u ∈ a.lower := by
    constructor
    · intro h
      by_contra hu
      obtain ⟨j,z,hz,rfl⟩ := off u hu
      rw [disk] at h
      exact b.interior j z hz h
    · intro h
      exact (low ⟨u,h⟩).symm ▸ (e ⟨u,h⟩).property
  have iffLower : x ∈ a.lower ↔ y ∈ a.lower := by rw [← mem,← mem,same]
  by_cases hx : x ∈ a.lower
  · exact .inr ⟨hx,iffLower.mp hx⟩
  have hy : y ∉ a.lower := mt iffLower.mpr hx
  obtain ⟨j,z,hz,rfl⟩ := off x hx
  obtain ⟨k,w,hw,rfl⟩ := off y hy
  rw [disk,disk] at same
  obtain ⟨rfl,rfl⟩ := b.disjoint j k z w hz hw same
  exact .inl rfl

end Cells

/-- A surjection that preserves each characteristic disk and contracts
its lower fibres by a continuous family of fibrewise homotopies is a
homotopy equivalence with the given forward map. -/
theorem fiberProjection [CompactSpace X] [T2Space Y]
    (a : Attachment X J n) (b : Attachment Y J n) (p : C(X, Y))
    (onto : Function.Surjective p) (e : C(a.lower, b.lower))
    (low : ∀ x : a.lower, p x.val = (e x).val)
    (disk : ∀ j z, p (a.chart j z) = b.chart j z)
    (H : C(I × a.lower,a.lower)) (start : ∀ x, H (0,x) = x)
    (over : ∀ t x, e (H (t,x)) = e x)
    (finish : ∀ x y, e x = e y → H (1,x) = H (1,y)) :
    ∃ E : ContinuousMap.HomotopyEquiv X Y, E.toFun = p := by
  obtain ⟨G,initial,lower⟩ := Cells.extendHomotopy a (ContinuousMap.id X)
    ((incl a.lower).comp H) (fun x => congrArg Subtype.val (start x))
  have side (t : I) (x : a.lower) : G (t,x.val) = (H (t,x)).val := lower t x
  have fixed (t : I) (x : a.lower) : p (G (t,x.val)) = p x.val := by
    rw [side,low,over,low]
  apply CyclicTowers.Pullback.descent p onto G initial
  · intro x y he
    rcases Cells.fiber_cases a b p e low disk he with rfl|⟨hx,hy⟩
    · rfl
    have eq : e ⟨x,hx⟩ = e ⟨y,hy⟩ :=
      Subtype.ext ((low ⟨x,hx⟩).symm.trans (he.trans (low ⟨y,hy⟩)))
    exact (side 1 ⟨x,hx⟩).trans ((congrArg Subtype.val (finish _ _ eq)).trans
      (side 1 ⟨y,hy⟩).symm)
  · intro t x y he
    rcases Cells.fiber_cases a b p e low disk he with rfl|⟨hx,hy⟩
    · rfl
    exact (fixed t ⟨x,hx⟩).trans (he.trans (fixed t ⟨y,hy⟩).symm)

end WhiteheadDirect
