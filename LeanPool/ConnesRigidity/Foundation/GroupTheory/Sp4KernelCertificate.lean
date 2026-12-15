/-
Copyright (c) 2026 Utensil Song. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Utensil Song
-/
/-

Kernel-checked finite certificate for the Sp₄(F₂) normal-subgroup argument in
Zhou §6. The exhaustive Boolean matrix search is isolated here from the
conceptual action and transvection lemmas.
-/
module

public import LeanPool.ConnesRigidity.Foundation.GroupTheory.Sp4Basic
import LeanPool.ConnesRigidity.Foundation.GroupTheory.Sp4KernelReplay
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity.Finset

/-!
# Kernel-checked `Sp₄(𝔽₂)` normal-subgroup certificate

The row-by-row replay checks the 65,536 Boolean matrices in blocks.
The shard modules expose the individual block theorems.
-/

@[expose] public section

namespace Connes
namespace Sp4

private theorem kernelDetectorBlocks (block : Fin 32) (high : Fin 8)
    (middle low : Fin 16) :
    kernelDetectorCheck (BitVec.ofNat 16
      (2048 * block.val + 256 * high.val + 16 * middle.val + low.val)) = true :=
  kernelDetectorBlock block high middle low

private theorem kernelDetectorCheck_all (x : BitVec 16) :
    kernelDetectorCheck x = true := by
  have hxlt : x.toNat < 65536 := by
    simpa using x.toFin.isLt
  let block : Fin 32 := ⟨x.toNat / 2048, by omega⟩
  let high : Fin 8 := ⟨x.toNat % 2048 / 256, by omega⟩
  let middle : Fin 16 := ⟨x.toNat % 256 / 16, by omega⟩
  let low : Fin 16 := ⟨x.toNat % 16, Nat.mod_lt _ (by omega)⟩
  have hval :
      2048 * block.val + 256 * high.val + 16 * middle.val + low.val = x.toNat := by
    dsimp [block, high, middle, low]
    omega
  have hx : BitVec.ofNat 16
      (2048 * block.val + 256 * high.val + 16 * middle.val + low.val) = x := by
    apply BitVec.eq_of_toNat_eq
    have hxlt' : x.toNat < 2 ^ 16 := by
      norm_num at hxlt ⊢
      exact hxlt
    rw [BitVec.toNat_ofNat, hval, Nat.mod_eq_of_lt hxlt']
  rw [← hx]
  exact kernelDetectorBlocks block high middle low

/-- The finite symplectic factor has no nontrivial normal abelian subgroup.
This strengthens the elementary-abelian case used in Zhou §6. -/
theorem no_nontrivial_normal_abelian_subgroup
    (N : Subgroup Group) (hnormal : N.Normal)
    (hab : ∀ x y : N, x * y = y * x) : N = ⊥ := by
  exact no_nontrivial_normal_abelian_subgroup_of_kernelDetector
    kernelDetectorCheck_all N hnormal hab

end Sp4
end Connes
