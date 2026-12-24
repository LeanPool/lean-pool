/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NervePlan

/-!
# Descending a compatible map through the coloured triangle plan

The graph map is glued first, using that the two endpoint values on
every image edge agree. To check a target attaching circle, take any
one of its lifted triangles and use the graph comparison there.
-/

@[expose] public section

open Set Topology OAI.EilenbergGanea.CWCover
open scoped unitInterval
namespace WhiteheadDirect.Nerve.Coloring
universe u

variable {X Y Z : Type*} [TopologicalSpace Z] {A B : Type} [Finite A] [LinearOrder B]
    {V : A → Set X} {U : B → Set Y} {φ : A → B} (C : Coloring V U φ)

theorem descend (S : C.plan.Space.{u})
    (points : ∀ i, S.f (S.A.base (S.G.point i)).val = S.B.pt.val)
    (H : C(S.A.stage.carrier, Z)) (z : Z)
    (p : C.L → C(I, Z)) (d : C.J → C(Disk 2, Z))
    (Hp : ∀ i, H (S.A.base (S.G.point i)).val = z)
    (He : ∀ e t, H (S.A.base (S.G.path e t)).val = p (C.name e) t)
    (Hd : ∀ a t, H (S.A.disks.chart a t) = d (C.image a) t) :
    ∃ r : C(S.B.stage.carrier, Z), ∀ x, H x = r (S.f x) := by
  have ends (l : C.L) : p l 0 = z ∧ p l 1 = z := by
    obtain ⟨e, rfl⟩ := C.name_onto l
    rw [← He, ← He, S.G.zero, S.G.one, Hp, Hp]
    exact ⟨rfl, rfl⟩
  let paths (l : C.L) : Path z z := ⟨p l, (ends l).1, (ends l).2⟩
  obtain ⟨g, gz, ge⟩ := S.B.b.glue z paths
  have lower (x : S.A.disks.lower) :
      ∃ y : S.B.disks.lower, S.f x.val = y.val ∧ H x.val = g y := by
    obtain ⟨v, rfl⟩ := S.A.base.surjective x
    rcases S.G.cover v with ⟨i, rfl⟩|⟨e, t, rfl⟩
    · exact ⟨S.B.pt, points i, (Hp i).trans gz.symm⟩
    · exact ⟨S.B.b.edge (C.name e) t, S.edge (e, true) t, (He e t).trans (ge _ t).symm⟩
  have disk (a : Face V φ) (t : Disk 2) :
      S.f (S.A.disks.chart a t) = S.B.disks.chart (C.image a) t := by
    obtain ⟨⟨j, k⟩, rfl⟩ := C.plan.face.surjective a
    rw [S.disk, C.plan_face_image]
  have rim (j : C.J) (t : Disk 2) (ht : ‖t.val‖ = 1) :
      d j t = g ⟨S.B.disks.chart j t, S.B.disks.boundary j t ht⟩ := by
    obtain ⟨a, rfl⟩ := C.image_onto j
    obtain ⟨y, hy, hg⟩ := lower ⟨S.A.disks.chart a t, S.A.disks.boundary a t ht⟩
    exact (Hd a t).symm.trans (hg.trans
      (congrArg g (Subtype.ext (hy.symm.trans (disk a t)))))
  obtain ⟨r, rl, rd⟩ := Cells.glue S.B.disks g d rim
  refine ⟨r, fun x => ?_⟩
  obtain ⟨v|⟨a, t⟩, rfl⟩ := S.A.disks.quotient.surjective x
  · obtain ⟨y, hy, hg⟩ := lower v
    exact hg.trans ((rl y).symm.trans (congrArg r hy.symm))
  · exact (Hd a t).trans ((rd (C.image a) t).symm.trans (congrArg r (disk a t).symm))

end WhiteheadDirect.Nerve.Coloring
