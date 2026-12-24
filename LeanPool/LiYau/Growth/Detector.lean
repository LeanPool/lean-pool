/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Monotonicity.Lemmas

/-! # Boundedness modulo a common kernel from pointwise tests -/

@[expose] public section

open Set Filter Topology Metric
namespace LiYau
noncomputable section
namespace Growth
variable {X E : Type*} [Group X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem modulo {ι : Type*} (N : Submodule ℝ E) (f : ι → E)
    (test : ∀ v, v ∉ N → ∃ g : E →L[ℝ] ℝ, g v ≠ 0 ∧ (∀ w ∈ N, g w = 0) ∧
      ∃ C, ∀ i, ‖g (f i)‖ ≤ C) :
    ∃ B, ∀ i, ‖N.mkQ (f i)‖ ≤ B := by
  let : IsClosed (N : Set E) := N.isClosed_of_finiteDimensional
  let : ProperSpace (E ⧸ N) := FiniteDimensional.proper ℝ _
  by_contra! h
  choose i k using fun n : ℕ => h (n:ℝ)
  let r := fun n => ‖N.mkQ (f (i n))‖
  have p (n) : 0 < r n := lt_of_le_of_lt (by positivity) (k n)
  let w := fun n => (r n)⁻¹ • N.mkQ (f (i n))
  have a (n) : w n ∈ sphere (0:E ⧸ N) 1 := by
    rw [mem_sphere,dist_zero_right]
    unfold w
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (p n))]
    exact inv_mul_cancel₀ (p n).ne'
  obtain ⟨u,j,φ,t,l⟩ := (isCompact_sphere _ _).tendsto_subseq a
  obtain ⟨v,rfl⟩ := N.mkQ_surjective u
  have hv : v ∉ N := by
    intro b
    rw [mem_sphere,dist_zero_right,Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero N).mpr b,norm_zero] at j
    exact zero_ne_one j
  obtain ⟨g,b,c,C,d⟩ := test v hv
  let L := N.liftQ g.toLinearMap (show N ≤ g.toLinearMap.ker from fun w hw => c w hw)
  have e := L.continuous_of_finiteDimensional.continuousAt.tendsto.comp l
  have q : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun n => (k n).le) tendsto_natCast_atTop_atTop
  have o : Tendsto (fun n => ‖L (w n)‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => norm_nonneg _) _ (show Tendsto (fun n => (r n)⁻¹*C) _ _ by
      simpa using q.inv_tendsto_atTop.mul_const C)
    intro n
    unfold w
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (p n))]
    exact mul_le_mul_of_nonneg_left (d _) (inv_pos.mpr (p n)).le
  exact b (norm_eq_zero.mp (tendsto_nhds_unique e.norm (o.comp t.tendsto_atTop)))

end Growth
end
end LiYau
