/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Rotation.Jordan
public import LeanPool.LiYau.JordanDerivation

/-! # Jordan components respect derivations of a bilinear product -/

@[expose] public section

open Set Filter Topology NormedSpace
namespace LiYau
noncomputable section
namespace Rotation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Op" => E →L[ℝ] E
variable {A D S : E →L[ℝ] E} {U W : Submodule ℝ E}

/-- The Leibniz identity for an endomorphism acting on the bilinear bracket. -/
def Derivation (L : E →L[ℝ] E →L[ℝ] E) (A : E →L[ℝ] E) : Prop :=
  ∀ v w, A (L v w) = L (A v) w + L v (A w)

theorem Split.derivation (h : Split A S D) {L : E →L[ℝ] E →L[ℝ] E}
    (b : Derivation L A) : Derivation L S ∧ Derivation L D := by
  let M : E →ₗ[ℝ] Module.End ℝ E := {
    toFun := fun v => (L v).toLinearMap
    map_add' := fun x y => by rw [map_add];rfl
    map_smul' := fun r x => by rw [map_smul];rfl }
  have n : IsNilpotent D.toLinearMap :=
    h.nil.map (Module.End.toContinuousLinearMap E (𝕜:=ℝ)).symm
  have c : Commute S.toLinearMap D.toLinearMap := by
    change S.toLinearMap * D.toLinearMap = D.toLinearMap * S.toLinearMap
    ext x
    exact DFunLike.congr_fun h.commute.eq x
  rw [h.sum] at b
  have z : Derivation L S := Jordan.derivation h.semi n c M b
  refine ⟨z,fun v w => ?_⟩
  have e := b v w
  change S (L v w) + D (L v w) = L (S v + D v) w + L v (S w + D w) at e
  rw [z v w,map_add,map_add] at e
  change _ = L (S v) w + L (D v) w + (L v (S w) + L v (D w)) at e
  rw [add_add_add_comm] at e
  exact add_left_cancel e

omit [FiniteDimensional ℝ E] in
theorem Derivation.commutes {L : E →L[ℝ] E →L[ℝ] E} (h : Derivation L S) {v : E}
    (e : S v = 0) : Commute S (L v) := by
  change S * L v = L v * S
  ext w
  change S (L v w) = L v (S w)
  rw [h v w,e,map_zero]
  simp

theorem Split.kernel (h : Split A S D) {n : ℕ} (v : E) (e : (A ^ n) v = 0) : S v = 0 := by
  have b : IsNilpotent D.toLinearMap :=
    h.nil.map (Module.End.toContinuousLinearMap E (𝕜:=ℝ)).symm
  have c : Commute S.toLinearMap D.toLinearMap := by
    change S.toLinearMap * D.toLinearMap = D.toLinearMap * S.toLinearMap
    ext x
    exact DFunLike.congr_fun h.commute.eq x
  induction n generalizing v with
  | zero => change v = 0 at e;rw [e,map_zero]
  | succ n ih =>
    rw [pow_succ] at e
    have j := ih (A v) e
    have k : Commute S A := h.sum.symm ▸ (Commute.refl S).add_right h.commute
    have l : A (S v) = 0 := (DFunLike.congr_fun k.eq.symm v).trans j
    rw [h.sum] at l
    exact Jordan.kernel h.semi v (Jordan.kernel_add h.semi b c (v:=S v) l)

end Rotation
end
end LiYau
