/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.GroupTheory.PushoutI
public import LeanPool.LiYau.Weight.Basis

/-! # Anisotropic dilations and their normalized limits -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff
namespace LiYau.Horizontal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : ℕ → Submodule ℝ E}
variable [FiniteDimensional ℝ E]
namespace Weights
variable (W : Weights U) {r s : ℝ} {n : ℕ} {v : E}
local notation "κ" => Fin (Module.finrank ℝ E)

/-- The diagonal operator specified by its scalars on the adapted basis. -/
def diag (a : κ → ℝ) : E →L[ℝ] E :=
  ∑ i, (W.B.coord i).toContinuousLinearMap.smulRight (a i • W.B i)

theorem diag_apply (a : κ → ℝ) (v : E) :
    W.diag a v = ∑ i, W.B.repr v i • (a i • W.B i) := by
  simp [diag,Module.Basis.coord_apply]

theorem diag_basis (a : κ → ℝ) (i : κ) : W.diag a (W.B i) = a i • W.B i := by
  rw [diag_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Finsupp.single_eq_of_ne h]
  · simp

theorem diag_continuous : Continuous W.diag := by
  unfold diag
  apply continuous_finsetSum
  intro i _
  fun_prop

/-- The dilation with exponent one plus the level of each basis vector. -/
def scale (r : ℝ) := W.diag fun i => r^(W.level i + 1)

theorem scale_basis (r : ℝ) (i : κ) : W.scale r (W.B i) = r^(W.level i+1) • W.B i :=
  W.diag_basis _ i

theorem scale_continuous : Continuous W.scale :=
  W.diag_continuous.comp (continuous_pi fun _ => continuous_id.pow _)

theorem scale_zero : W.scale 0 = 0 := by
  ext v
  simp [scale,diag_apply]

theorem scale_mul (r s : ℝ) (v : E) :
    W.scale r (W.scale s v) = W.scale (r*s) v := by
  have e : (W.scale r).comp (W.scale s) = W.scale (r*s) := by
    apply ContinuousLinearMap.coe_injective
    apply W.B.ext
    intro i
    change W.scale r (W.scale s (W.B i)) = W.scale (r*s) (W.B i)
    rw [scale_basis,scale_basis,map_smul,scale_basis,smul_smul,mul_comm,mul_pow]
  exact DFunLike.congr_fun e v

theorem scale_one (v : E) : W.scale 1 v = v := by
  simp [scale,diag_apply,W.B.sum_repr]

theorem cancel (p : r ≠ 0) (v : E) : W.scale r (W.scale r⁻¹ v) = v := by
  rw [scale_mul,mul_inv_cancel₀ p,scale_one]

theorem cancel' (p : r ≠ 0) (v : E) : W.scale r⁻¹ (W.scale r v) = v := by
  rw [scale_mul,inv_mul_cancel₀ p,scale_one]

/-- The dilation rescaled by the selected common filtration exponent. -/
def normalized (n : ℕ) (r : ℝ) := W.diag fun i => r^(n-W.level i)

theorem normalized_continuous (n : ℕ) : Continuous (W.normalized n) :=
  W.diag_continuous.comp (continuous_pi fun _ => continuous_id.pow _)

theorem normalized_eq (h : v ∈ U n) (p : r ≠ 0) :
    W.normalized n r v = W.scale r⁻¹ (r^(n+1) • v) := by
  rw [map_smul]
  unfold normalized scale
  rw [diag_apply,diag_apply,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases k : n < W.level i
  · simp [W.vanishes n v h i k]
  rw [smul_comm (r^(n+1)) (W.B.repr v i),smul_smul (r^(n+1)),inv_pow,
    ← pow_sub₀ _ p (by omega : W.level i + 1 ≤ n+1),Nat.add_sub_add_right]

theorem normalized_basis (r : ℝ) (i : κ) :
    W.normalized (W.level i) r (W.B i) = W.B i := by
  rw [normalized,diag_basis,Nat.sub_self,pow_zero,one_smul]

theorem normalized_basic (v : E) (r : ℝ) : W.normalized 0 r v = v := by
  simp [normalized,diag_apply,W.B.sum_repr]

theorem scale_basic (h : v ∈ U 0) (r : ℝ) : W.scale r v = r • v := by
  by_cases p : r = 0
  · simp [p,W.scale_zero]
  have i := W.normalized_eq h p
  rw [W.normalized_basic v,pow_one] at i
  exact (congrArg (W.scale r) i).trans (W.cancel p _)

end Weights
end
end LiYau.Horizontal
