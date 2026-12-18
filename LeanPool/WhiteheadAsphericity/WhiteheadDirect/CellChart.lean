/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.LiftedCW

/-! Characteristic maps of cells obtained from closed disks. -/
@[expose] public section

open Set Metric Topology
open OAI.EilenbergGanea.CWCover (Disk diskCenter)
noncomputable section
namespace WhiteheadDirect.CellChart

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- A chart continuous on the closed disk has continuous inverse on
the open image if every fibre through an interior point is a singleton. -/
theorem inverse [T2Space X] (p : PartialEquiv (Fin n → ℝ) X)
    (source : p.source = ball 0 1) (cont : ContinuousOn p (closedBall 0 1))
    (inj : ∀ {x y}, x ∈ ball 0 1 → y ∈ closedBall 0 1 → p x = p y → x = y) :
    ContinuousOn p.symm p.target := by
  have inside {x} (hx : x ∈ p.target) : p.symm x ∈ ball 0 1 := by
    rw [← source]
    exact p.map_target hx
  apply _root_.continuousOn_iff.mpr
  intro x hx t ht hxt
  let B : Set (Fin n → ℝ) := closedBall 0 1 \ t
  have hc : IsCompact B := (isCompact_closedBall _ _).diff ht
  have him := hc.image_of_continuousOn (cont.mono sdiff_subset)
  refine ⟨(p '' B)ᶜ,him.isClosed.isOpen_compl,?_,?_⟩
  · rintro ⟨z,hz,he⟩
    have eq := inj (inside hx) hz.1 ((p.right_inv hx).trans he.symm)
    exact hz.2 (eq ▸ hxt)
  · rintro y ⟨hy,hyt⟩
    by_contra hn
    exact hy ⟨p.symm y,⟨ball_subset_closedBall (inside hyt),hn⟩,p.right_inv hyt⟩

variable (f : C(Disk n, X))

open scoped Classical in
/-- The total coordinate map extending a characteristic disk map. -/
def total (z : Fin n → ℝ) : X :=
  if h : z ∈ closedBall 0 1 then f ⟨z,h⟩ else f (diskCenter n)

theorem total_apply (z : Fin n → ℝ) (hz : z ∈ closedBall 0 1) :
    total f z = f ⟨z,hz⟩ := by simp [total,hz]

theorem continuous : ContinuousOn (total f) (closedBall 0 1) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have eq : (closedBall 0 1).domRestrict (total f) = (f : Disk n → X) :=
    funext fun z => total_apply f _ z.property
  rw [eq]
  exact f.continuous

variable (inj : ∀ z w : Disk n, ‖z.val‖ < 1 → f z = f w → z = w)

include inj in
theorem unique {x y : Fin n → ℝ} (hx : x ∈ ball 0 1) (hy : y ∈ closedBall 0 1)
    (eq : total f x = total f y) : x = y := by
  rw [total_apply f _ (ball_subset_closedBall hx),total_apply f _ hy] at eq
  have lt : ‖x‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hx
  exact congrArg Subtype.val (inj ⟨x,ball_subset_closedBall hx⟩ ⟨y,hy⟩ lt eq)

/-- The partial equivalence between the coordinate cell and its image. -/
def ofDisk : PartialEquiv (Fin n → ℝ) X :=
  Set.InjOn.toPartialEquiv (total f) (ball 0 1)
    (fun _ hx _ hy he => unique f inj hx (ball_subset_closedBall hy) he)

theorem ofDisk_inverse [T2Space X] :
    ContinuousOn (ofDisk f inj).symm (ofDisk f inj).target :=
  inverse (ofDisk f inj) rfl (continuous f) (unique f inj)

end WhiteheadDirect.CellChart
