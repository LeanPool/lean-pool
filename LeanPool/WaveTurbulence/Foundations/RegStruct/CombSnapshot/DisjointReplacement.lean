/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import LeanPool.WaveTurbulence.Foundations.RegStruct.CombSnapshot.Replacement

/-! # Replacement at incomparable addresses (TARGET L846–L847) -/

public section

namespace WaveTurbulence.Comb
open TTree

/-- Replacing one subtree does not change a subtree at an incomparable address. -/
theorem subtree_replaceAt_disjoint : ∀ (t : TTree) (p q : Path),
    (¬ p <+: q) → (¬ q <+: p) → ∀ s, subtree (replaceAt t p s) q = subtree t q
  | t, [], q, h, _, s => (h List.nil_prefix).elim
  | t, p, [], _, h, s => (h List.nil_prefix).elim
  | .leaf, i :: p, j :: q, h, h', s => by simp [replaceAt, subtree]
  | .node l m r, i :: p, j :: q, h, h', s => by
    fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact subtree_replaceAt_disjoint _ p q
        (fun hp => h (List.cons_prefix_cons.mpr ⟨rfl, hp⟩))
        (fun hq => h' (List.cons_prefix_cons.mpr ⟨rfl, hq⟩)) s

end WaveTurbulence.Comb
