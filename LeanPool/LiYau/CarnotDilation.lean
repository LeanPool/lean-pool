/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Algebra.Lie.OfAssociative
public import LeanPool.LiYau.CarnotLayers

/-! # Bracket preservation of the algebraic dilations -/

@[expose] public section

open Set
namespace LiYau.Horizontal
noncomputable section
variable {L ι : Type*} [LieRing L] [LieAlgebra ℝ L] {V : ι → L} {s : ℕ}

namespace Stratification
variable [FiniteDimensional ℝ L] (G : Stratification V s) {r : ℝ}


theorem dil_cancel {a b : ℝ} (e : a * b = 1) (x : L) : G.dil a (G.dil b x) = x := by
  have t : (G.dil a).comp (G.dil b) = LinearMap.id := by
    apply G.basis.ext
    intro i
    rw [LinearMap.comp_apply,G.dil_basis,map_smul,G.dil_basis,smul_smul,mul_comm,
      ← mul_pow,e,one_pow,one_smul,LinearMap.id_apply]
  exact DFunLike.congr_fun t x

/-- The linear automorphism of the stratified algebra at a nonzero dilation factor. -/
def linear (e : r ≠ 0) : L ≃ₗ[ℝ] L :=
  { G.dil r with
    invFun := G.dil r⁻¹
    left_inv := G.dil_cancel (inv_mul_cancel₀ e)
    right_inv := G.dil_cancel (mul_inv_cancel₀ e) }

theorem dil_first (r : ℝ) (i : ι) : G.dil r (V i) = r • V i := by
  simpa using G.dil_layer r (Nat.zero_le s) (G.horiz i)

theorem basic (r : ℝ) (i : ι) (y : L) :
    ⁅G.dil r (V i),G.dil r y⁆ = G.dil r ⁅V i,y⁆ := by
  have t : (LieAlgebra.ad ℝ L (G.dil r (V i))).comp (G.dil r) =
      (G.dil r).comp (LieAlgebra.ad ℝ L (V i)) := by
    apply G.basis.ext
    intro j
    have m : G.basis j ∈ G.layer j.1.val :=
      G.direct.collectedBasis_mem (fun i => Module.finBasis ℝ (G.layer i.val)) j
    have p : ⁅V i,G.basis j⁆ ∈ G.layer (j.1.val+1) := by
      rw [G.step _ j.1.isLt]
      exact Submodule.subset_span ⟨_,G.horiz i,_,m,rfl⟩
    change ⁅G.dil r (V i),G.dil r (G.basis j)⁆ = G.dil r ⁅V i,G.basis j⁆
    rw [G.dil_layer r j.1.isLt p,G.dil_first,G.dil_basis,smul_lie,lie_smul,smul_smul,
      pow_succ r (j.1.val+1),mul_comm]
  exact DFunLike.congr_fun t y

theorem preserves (r : ℝ) (x : L) : ∀ y, ⁅G.dil r x,G.dil r y⁆ = G.dil r ⁅x,y⁆ := by
  have h : x ∈ LieSubalgebra.lieSpan ℝ L (range V) := by rw [G.generate];trivial
  induction h using LieSubalgebra.lieSpan_induction with
  | mem x h => obtain ⟨i,rfl⟩ := h; exact G.basic r i
  | zero => simp
  | add x y _ _ u v => intro z; rw [map_add,add_lie,add_lie,map_add,u,v]
  | smul a x _ u => intro z; rw [map_smul,smul_lie,smul_lie,map_smul,u]
  | lie x y _ _ u v =>
    intro z
    rw [← u,lie_lie,lie_lie _ _ z,v z,u z,u,v,map_sub]

end Stratification
end
end LiYau.Horizontal
