/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayCompactKeys

/-! Further divide a stabilizer check after fixing an initial part of the permutation. -/

@[expose] public section

namespace EN.Certificate

theorem compactStabilizerBranch_cons {n : Fin 6} (m : ActiveMask n)
    (initial : Equiv.Perm (Fin (n.val + 2))) (a : Fin (n.val + 2))
    (tail : List (Fin (n.val + 2))) :
    compactStabilizerBranch m initial (a :: tail) = compactStabilizerBranch m initial tail ++
      (tail.filter fun b => maskVertexColour m a == maskVertexColour m b).flatMap
        (fun b => compactStabilizerBranch m (initial * Equiv.swap a b) tail) := by
  simp only [compactStabilizerBranch, colourPerms, List.map_append, List.filter_append,
    List.map_flatMap, List.filter_flatMap, List.map_map, Function.comp_def, mul_assoc,
    Array.getElem_ofFn]

end EN.Certificate
