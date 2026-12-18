/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.AttachEquivCylinder

/-!
# Changing the attaching maps by homotopies

A homeomorphism of lower skeleta and a homotopy of each attaching map
determine a homotopy equivalence of the spaces obtained by attaching disks.
The tracks may move every point of the boundary, including the basepoint.
The forward map commutes strictly with maps preserving the disk parameters
and the prescribed boundary tracks.
-/

@[expose] public section

open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open CyclicTowers.DiskHEP (Boundary boundaryInclusion extend extend_side extend_zero)
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
variable {X Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- The tracks run from the old boundary parametrizations in the target
to the new boundary parametrizations transported by the homeomorphism. -/
structure AttachEquiv (a : Attachment X J n) (b : Attachment Y J n) where
  /-- The homeomorphism between the lower parts of the two attachments. -/
  e : a.lower ≃ₜ b.lower
  /-- The homotopies relating the attaching maps after transporting the lower part. -/
  slide : ∀ j, (Cells.attach b j).Homotopy
    ((⟨e, e.continuous⟩ : C(a.lower,b.lower)).comp (Cells.attach a j))

namespace AttachEquiv
variable {a : Attachment X J n} {b : Attachment Y J n} (E : AttachEquiv a b)

/-- Reverse each track and transport it back across the homeomorphism. -/
def symm : AttachEquiv b a where
  e := E.e.symm
  slide j := {
    toFun := fun p => E.e.symm ((E.slide j).symm p)
    continuous_toFun := E.e.symm.continuous.comp (E.slide j).symm.continuous
    map_zero_left := fun z => (congrArg E.e.symm ((E.slide j).symm.apply_zero z)).trans
      (E.e.symm_apply_apply _)
    map_one_left := fun z => congrArg E.e.symm ((E.slide j).symm.apply_one z) }

/-- The boundary homotopy as a map into the target attachment space. -/
def wall (j : J) : C(I × Boundary n,Y) :=
  (incl b.lower).comp (E.slide j).toContinuousMap

theorem compat (j : J) (z : Boundary n) :
    E.wall j (0,z) = b.chart j (boundaryInclusion n z) :=
  congrArg Subtype.val ((E.slide j).apply_zero z)

/-- Extend the wall homotopy across an attaching disk with its prescribed initial chart. -/
def cylinder (j : J) : C(I × Disk n,Y) :=
  extend (b.chart j) (E.wall j) (E.compat j)

theorem cylinder_zero (j : J) (z : Disk n) : E.cylinder j (0,z) = b.chart j z :=
  extend_zero _ _ _ z

theorem cylinder_side (j : J) (t : I) (z : Boundary n) :
    E.cylinder j (t,boundaryInclusion n z) = (E.slide j (t,z)).val :=
  extend_side _ _ _ t z

theorem glue : ∃ f : C(X,Y),
    (∀ x : a.lower, f x.val = (E.e x).val) ∧
    ∀ j z, f (a.chart j z) = E.cylinder j (1,z) := by
  let l : C(a.lower,Y) := ⟨fun x => (E.e x).val, continuous_subtype_val.comp E.e.continuous⟩
  let d (j : J) := (E.cylinder j).comp (AttachEquivCylinder.top n)
  apply Cells.glue a l d
  intro j z hz
  let w : Boundary n := ⟨z.val,by rw [mem_sphere,dist_zero_right]; exact hz⟩
  exact (E.cylinder_side j 1 w).trans (congrArg Subtype.val ((E.slide j).apply_one w))

/-- Each new disk maps by the top of the extended homotopy of its boundary. -/
def map : C(X,Y) := E.glue.choose

theorem map_lower (x : a.lower) : E.map x.val = (E.e x).val :=
  E.glue.choose_spec.1 x

theorem map_chart (j : J) (z : Disk n) : E.map (a.chart j z) = E.cylinder j (1,z) :=
  E.glue.choose_spec.2 j z

variable {U V K : Type*} [TopologicalSpace U] [TopologicalSpace V]
  {c : Attachment U K n} {d : Attachment V K n}

/-- Naturality for any function on the index sets. Multiple disks in the
source may project to the same disk in the target. -/
theorem natural (D : AttachEquiv c d) (f : C(X, U)) (g : C(Y, V)) (i : J → K)
    (diskF : ∀ j z, f (a.chart j z) = c.chart (i j) z)
    (diskG : ∀ j z, g (b.chart j z) = d.chart (i j) z)
    (low : ∀ x : a.lower, ∃ y : c.lower, f x.val = y.val ∧ g (E.e x).val = (D.e y).val)
    (side : ∀ j t z, g (E.slide j (t,z)).val = (D.slide (i j) (t,z)).val) :
    g.comp E.map = D.map.comp f := by
  ext x
  obtain ⟨p,rfl⟩ := a.quotient.surjective x
  rcases p with w | ⟨j,z⟩
  · obtain ⟨y,hf,hg⟩ := low w
    change g (E.map w.val) = D.map (f w.val)
    rw [E.map_lower,hf,D.map_lower,hg]
  · change g (E.map (a.chart j z)) = D.map (f (a.chart j z))
    rw [E.map_chart,diskF,D.map_chart]
    exact AttachEquivCylinder.extend_natural _ _ (E.compat j) _ _ (D.compat (i j))
      g (diskG j) (side j) (1,z)

/-- Run one extension forward and the other backward. They agree on the
bottom because the second map uses the same disk, and on the sides
because the tracks cancel. Their top faces are homotopic relative to the rim. -/
theorem disk_roundtrip (D : AttachEquiv b a)
    (side : ∀ j t z, D.e (E.slide j (t, z)) = D.slide j (σ t, z)) (j : J) :
    ((D.map.comp E.map).comp (a.chart j)).HomotopicRel (a.chart j) {z | ‖z.val‖ = 1} := by
  let L := D.map.comp (E.cylinder j)
  let rev : C(I × Disk n,I × Disk n) := ⟨fun p => (σ p.1,p.2), by fun_prop⟩
  let R := (D.cylinder j).comp rev
  have base (z : Disk n) : L (0,z) = R (0,z) := by
    change D.map (E.cylinder j (0,z)) = D.cylinder j (σ 0,z)
    rw [E.cylinder_zero,D.map_chart,unitInterval.symm_zero]
  have rim (t : I) (z : Boundary n) :
      L (t,boundaryInclusion n z) = R (t,boundaryInclusion n z) := by
    change D.map (E.cylinder j (t,boundaryInclusion n z)) =
      D.cylinder j (σ t,boundaryInclusion n z)
    rw [E.cylinder_side,D.map_lower,D.cylinder_side,side]
  have hl : L.comp (AttachEquivCylinder.top n) = (D.map.comp E.map).comp (a.chart j) :=
    ContinuousMap.ext fun z => congrArg D.map (E.map_chart j z).symm
  have hr : R.comp (AttachEquivCylinder.top n) = a.chart j := by
    apply ContinuousMap.ext
    intro z
    change D.cylinder j (σ 1,z) = a.chart j z
    rw [unitInterval.symm_one,D.cylinder_zero]
  have h := AttachEquivCylinder.tops L R base rim
  rw [hl,hr] at h
  exact h

/-- The composite is homotopic to the identity fixing the entire lower skeleton. -/
theorem roundtrip (D : AttachEquiv b a)
    (low : ∀ x, D.e (E.e x) = x)
    (side : ∀ j t z, D.e (E.slide j (t, z)) = D.slide j (σ t, z)) :
    (D.map.comp E.map).HomotopicRel (ContinuousMap.id X) a.lower := by
  have hlower (x : a.lower) : (D.map.comp E.map) x.val = x.val := by
    rw [ContinuousMap.comp_apply,E.map_lower,D.map_lower, low]
  let H (j : J) := (E.disk_roundtrip D side j).some
  let l := ((ContinuousMap.Homotopy.refl (incl a.lower)).toContinuousMap.comp
    ContinuousMap.prodSwap).curry
  let d (j : J) := ((H j).toHomotopy.toContinuousMap.comp ContinuousMap.prodSwap).curry
  have rim (j : J) (z : Disk n) (hz : ‖z.val‖ = 1) :
      d j z = l ⟨a.chart j z,a.boundary j z hz⟩ := by
    apply ContinuousMap.ext
    intro t
    exact ((H j).eq_fst t (show z ∈ {w : Disk n | ‖w.val‖ = 1} from hz)).trans
      (hlower ⟨a.chart j z,a.boundary j z hz⟩)
  obtain ⟨g,hl,hd⟩ := Cells.glue a l d rim
  let G := g.uncurry.comp ContinuousMap.prodSwap
  refine ⟨{ toFun := G
            continuous_toFun := G.continuous
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro x
    obtain ⟨p,rfl⟩ := a.quotient.surjective x
    rcases p with w | ⟨j,z⟩
    · exact (DFunLike.congr_fun (hl w) 0).trans (hlower w).symm
    · exact (DFunLike.congr_fun (hd j z) 0).trans ((H j).apply_zero z)
  · intro x
    obtain ⟨p,rfl⟩ := a.quotient.surjective x
    rcases p with w | ⟨j,z⟩
    · exact DFunLike.congr_fun (hl w) 1
    · exact (DFunLike.congr_fun (hd j z) 1).trans ((H j).apply_one z)
  · intro t x hx
    exact (DFunLike.congr_fun (hl ⟨x,hx⟩) t).trans (hlower ⟨x,hx⟩).symm

theorem left_inv : (E.symm.map.comp E.map).HomotopicRel (ContinuousMap.id X) a.lower := by
  apply E.roundtrip E.symm E.e.symm_apply_apply
  intro j t z
  change E.e.symm (E.slide j (t,z)) = E.e.symm (E.slide j (σ (σ t),z))
  rw [unitInterval.symm_symm]

theorem right_inv : (E.map.comp E.symm.map).HomotopicRel (ContinuousMap.id Y) b.lower := by
  apply E.symm.roundtrip E E.e.apply_symm_apply
  intro j t z
  exact E.e.apply_symm_apply (E.slide j (σ t,z))

/-- Homotopic changes of the attaching maps preserve homotopy type. -/
def equiv : ContinuousMap.HomotopyEquiv X Y where
  toFun := E.map
  invFun := E.symm.map
  left_inv := ⟨E.left_inv.some.toHomotopy⟩
  right_inv := ⟨E.right_inv.some.toHomotopy⟩

end AttachEquiv
end WhiteheadDirect
