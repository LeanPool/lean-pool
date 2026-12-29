/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module



/-! # BTree -/

@[expose] public section

namespace Sun273568.Quad

/-- Balanced binary tree for O(log N) kernel lookup with minimal import footprint. -/
inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)

/-- The btree.get data for the btree construction. -/
def BTree.get {α : Type} : Nat → Nat → BTree α → α
  | _, _, .leaf v => v
  | 0, _, .node l _ => l.get 0 0
  | d + 1, k, .node l r =>
    if k.testBit d then r.get d k else l.get d k

end Sun273568.Quad
