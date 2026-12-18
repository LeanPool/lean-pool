/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ReplaceCW
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Howie

/-!
# From a simplicial replacement to arbitrary CW pairs

The target is dominated by a subcomplex of a contractible simplicial
complex. Only a finite part of that complex meets the image.
-/
@[expose] public section

open Topology CyclicTowers.Topology
namespace WhiteheadDirect
universe u

theorem direct_of_coefficients_only (coef : Coefficients) : DirectTheorem.{u} := by
  intro B hB A hf hc a hz f
  obtain ⟨_, _, _, _, _, _, hcM, ⟨e⟩, u, v, h⟩ := simplicialTargetOfSubcomplexOfContractible B hB
  have hn := e.null (A := A) coef hf hc a hz (u.comp f)
  obtain ⟨z, hz'⟩ := hn.comp_right v
  exact ⟨z, (h.symm.comp (.refl f)).trans hz'⟩

theorem direct_of_howie (howie : Howie) : DirectTheorem.{u} :=
  direct_of_coefficients_only howie.coefficients

end WhiteheadDirect
