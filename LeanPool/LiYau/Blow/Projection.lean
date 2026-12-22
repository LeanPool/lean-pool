/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Blow.Limit

/-! # Scaling of the abelian quotient of an auxiliary bracket -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Horizontal
noncomputable section
namespace Blow
open LiYau.Rotation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {L R : E →L[ℝ] E →L[ℝ] E} {t r s : ℝ} {N : ℕ}
local notation "Op" => E →L[ℝ] E
local notation "κ" => Fin (Module.finrank ℝ E)

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {q : E →L[ℝ] D} {f : D →L[ℝ] E}
variable (W : Weights (layers L N))

theorem projected (d : ∀ x y, q (L x y) = 0) (t : ℝ) (v : E) :
    q (W.normalized N t v) = q v := by
  have k : tower L 1 ≤ LinearMap.ker q.toLinearMap := by
    rw [tower]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,y,_,rfl⟩
    exact d x y
  have e : q.comp (W.normalized N t) = q := by
    apply ContinuousLinearMap.coe_injective
    apply W.B.ext
    intro i
    change q (W.normalized N t (W.B i)) = q (W.B i)
    rcases (level_le W i).eq_or_lt with j|j
    · rw [Weights.normalized,W.diag_basis,j,Nat.sub_self,pow_zero,one_smul]
    have b : q (W.B i) = 0 :=
      k (tower_anti L (by omega : 1 ≤ N-W.level i) (W.mem i))
    rw [Weights.normalized,W.diag_basis,map_smul,b,smul_zero]
  exact DFunLike.congr_fun e v

theorem projected_scale (d : ∀ x y, q (L x y) = 0) (p : r ≠ 0) (v : E) :
    q (scale W r v) = r⁻¹ • q v := by
  have e := vector W p (scale W r v)
  have j := congrArg (scale W r⁻¹) e
  rw [cancel' W p,map_smul,cancel' W p] at j
  have k := congrArg q j
  rwa [projected W d,map_smul] at k

theorem down_central (nil : tower L (N + 1) = ⊥) (sk : ∀ v w, L v w = -L w v)
    {w : E} (k : L w = 0) (i : E) : down W i 0 (W.normalized N 0 w) = 0 := by
  cases N with
  | zero =>
    have e (x : E) : L i x = 0 := by
      have j := tower_step 0 i (show x ∈ tower L 0 by rw [tower];trivial)
      exact (show L i x ∈ (⊥ : Submodule ℝ E) from nil ▸ j)
    simp [down,e]
  | succ n =>
    have z : w ∈ layers L (n+1) (n+1) := by simp [layers,tower]
    rw [down_limit W nil i (Nat.lt_succ_self _) z,sk i w,k]
    simp

end Blow
end
end LiYau.Horizontal
