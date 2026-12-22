/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import LeanPool.LiYau.Growth.Ratio

/-! # A nonzero bounded orbit in every nonzero quotient -/

@[expose] public section

open Set Filter Topology Metric
namespace LiYau
noncomputable section
namespace Growth
variable {X E : Type*} [MetricSpace X] [Group X] [IsIsometricSMul X X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable (A : X →* (E →L[ℝ] E)) (U : Submodule ℝ E)

/-- The submodule is invariant under the action of every group element. -/
def Stable : Prop := ∀ x : X, ∀ v ∈ U, A x v ∈ U

/-- Vectors whose images in the quotient have a bounded orbit. -/
def step : Submodule ℝ E where
  carrier := {v | ∃ C : ℝ, ∀ x : X, ‖U.mkQ (A x v)‖ ≤ C}
  zero_mem' := ⟨0,fun _ => by simp⟩
  add_mem' := by
    rintro v w ⟨C,c⟩ ⟨D,d⟩
    refine ⟨C + D, fun x => ?_⟩
    rw [map_add, map_add]
    exact (norm_add_le _ _).trans (add_le_add (c x) (d x))
  smul_mem' := by
    rintro a v ⟨C,c⟩
    exact ⟨‖a‖*C,fun x => by rw [map_smul,map_smul,norm_smul]
                             exact mul_le_mul_of_nonneg_left (c x) (norm_nonneg _)⟩

omit [MetricSpace X] [IsIsometricSMul X X] [FiniteDimensional ℝ E] in
theorem step_stable : Stable A (step A U) := by
  rintro x v ⟨C,c⟩
  refine ⟨C,fun y => ?_⟩
  simpa only [map_mul] using! c (y*x)

omit [MetricSpace X] [IsIsometricSMul X X] [FiniteDimensional ℝ E] in
theorem step_le (h : Stable A U) : U ≤ step A U := by
  intro v hv
  refine ⟨0,fun x => ?_⟩
  rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero U).mpr (h x v hv),norm_zero]

theorem step_lt (h : Stable A U) (n : U ≠ ⊤) {C d : ℝ} (hd : 0 ≤ d)
    (b : ∀ x : X, ‖A x‖ ≤ C * (1 + dist x 1)^d) : U < step A U := by
  let : IsClosed (U : Set E) := U.isClosed_of_finiteDimensional
  let : ProperSpace (E ⧸ U) := FiniteDimensional.proper ℝ _
  obtain ⟨v, hv⟩ := SetLike.exists_notMem_of_ne_top U n
  let f := fun x => ‖U.mkQ (A x v)‖
  have p : 0 < f 1 := by
    unfold f
    rw [map_one,norm_pos_iff,Submodule.mkQ_apply]
    exact mt (Submodule.Quotient.mk_eq_zero U).mp hv
  have k (x) : f x ≤ C*‖v‖ * (1+dist x 1)^d := by
    refine (Submodule.Quotient.norm_mk_le U _).trans (((A x).le_opNorm _).trans ?_)
    rw [mul_right_comm C]
    exact mul_le_mul_of_nonneg_right (b x) (norm_nonneg _)
  choose x j l using fun m : ℕ => translate hd f p k (m+1) (by simp)
  let w := fun m => (f (x m))⁻¹ • U.mkQ (A (x m) v)
  have e (m) : w m ∈ sphere (0:E ⧸ U) 1 := by
    rw [mem_sphere,dist_zero_right]
    unfold w
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (j m))]
    exact inv_mul_cancel₀ (j m).ne'
  obtain ⟨u,i,φ,t,a⟩ := (isCompact_sphere _ _).tendsto_subseq e
  obtain ⟨z,rfl⟩ := U.mkQ_surjective u
  refine lt_of_le_not_ge (step_le A U h) ?_
  intro r
  have o : z ∈ step A U := by
    refine ⟨2 * 2^d,fun y => ?_⟩
    let B := U.mapQ U (A y).toLinearMap (show U ≤ U.comap (A y).toLinearMap from fun _ => h y _)
    have g := B.continuous_of_finiteDimensional.continuousAt.tendsto.comp a
    refine le_of_tendsto g.norm ?_
    have q := (tendsto_natCast_atTop_atTop.comp t.tendsto_atTop).eventually
      (eventually_ge_atTop (dist y 1))
    filter_upwards [q] with m hm
    change dist y 1 ≤ (φ m:ℝ) at hm
    change ‖B ((f (x (φ m)))⁻¹ • U.mkQ (A (x (φ m)) v))‖ ≤ _
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (j _)),
      inv_mul_le_iff₀ (j _),mul_comm]
    have z' := l (φ m) y (by linarith)
    unfold f at z'
    rw [map_mul] at z'
    exact z'
  rw [mem_sphere,dist_zero_right,Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero U).mpr (r o),norm_zero] at i
  exact zero_ne_one i

end Growth
end
end LiYau
