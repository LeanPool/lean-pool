/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders

/-! Check the shape of rooted flags used in the gluing enumeration. -/

@[expose] public section
namespace EN.Certificate.ShapePage000325

/-- The two marked flag positions, shared template and relabeling witnesses for one gluing cell. -/
structure Entry (block : CertificateBlock) (root : TypeKey) where
  /-- The row position of the left flag. -/
  i : Fin block.flags.size
  /-- The column position of the right flag. -/
  j : Fin block.flags.size
  /-- The checked marked-edge data of the left flag. -/
  left : CheckedGluingMark root block.flags[i.val]
  /-- The checked marked-edge data of the right flag. -/
  right : CheckedGluingMark root block.flags[j.val]
  /-- The template for this pair of flag shapes. -/
  template : CheckedGluingTemplate root
  /-- The relabeling witnesses for the glued output patterns. -/
  ws : List (VerifiedReplayKey × CheckedMaskMove)

/-- Compare the two flag shapes to the template and check the recorded mask moves. -/
def test {block : CertificateBlock} {root : TypeKey} (x : Entry block root) : Bool :=
  let marks := x.left.data.combine x.right.data
  decide (x.left.cachedShape = x.template.left.shape ∧
    x.right.cachedShape = x.template.right.shape) &&
    PageWitness.moves (x.template.data.labels marks.1 marks.2) x.ws

theorem test_eq {block : CertificateBlock} {root : TypeKey} (x : Entry block root) :
    test x = checkedMarkGluingCellOK block root x.i x.j x.left x.right x.template x.ws
      (witnessKeys x.ws) := by
  apply Bool.eq_iff_iff.mpr
  simp only [test, checkedMarkGluingCellOK, Bool.and_eq_true, decide_eq_true_eq,
    PageWitness.moves_iff]

/-- Build the checked gluing-cell record from a flag-shape entry and its Boolean check. -/
def assemble (block : CertificateBlock) (root : TypeKey)
    [Nonempty (Fin root.size)] (tree : (statusForest root.graph root.status).IsTree)
    (present : ∀ i : Fin block.flags.size, (decodeFlag root block.flags[i.val]).isSome)
    (rows : List (Entry block root)) (h : rows.all test = true) :
    Array (VerifiedFlagAction.Representative block root present) :=
  (rows.pmap (P := fun r => test r = true)
    (fun r hr => checkedMarkRepresentative block root tree present r.i r.j
      r.left r.right r.template r.ws ((test_eq r) ▸ hr)) (List.all_eq_true.mp h)).toArray

end EN.Certificate.ShapePage000325
