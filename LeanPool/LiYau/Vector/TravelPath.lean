/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Reachable

/-! # Realization of finite travel by a single piecewise differentiable path -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}


theorem Velocity.shift (h : Velocity V γ (t - r) a) :
    Velocity V (fun u => γ (u-r)) t a := by
  have b : HasDerivAt (fun s => s-r) 1 t := (hasDerivAt_id' t).sub_const r
  apply (HasMFDerivAt.comp (f:=fun s => s-r) t h b.hasFDerivAt.hasMFDerivAt).congr_mfderiv
  ext
  change ((1:ℝ) * 1) • (∑ i, a i • (V i).val (γ (t-r))) = (1:ℝ) • _
  rw [mul_one]

theorem Velocity.congr {δ : ℝ → X} (h : Velocity V γ t a) (e : δ =ᶠ[𝓝 t] γ) :
    Velocity V δ t a := by
  apply (HasMFDerivAt.congr_of_eventuallyEq h e).congr_mfderiv
  generalize he : δ t = y
  have m : y = γ t := he.symm.trans e.eq_of_nhds
  rw [m]
  rfl

theorem Travel.path (h : Travel V x y r) :
    ∃ (γ : ℝ → X) (S : Set ℝ), S.Finite ∧ γ 0 = x ∧ γ r = y ∧
      ContinuousOn γ (Icc 0 r) ∧ ∀ t ∈ Ioo 0 r, t ∉ S →
        ∃ a : ι → ℝ, (∑ i, a i ^ 2) ≤ 1 ∧ Velocity V γ t a := by
  induction h with
  | @arc r γ p c d => exact ⟨γ,∅,finite_empty,rfl,rfl,c,fun t i _ => d t i⟩
  | @join x y z r s h k l m =>
    obtain ⟨γ,S,f,g,a,c,b⟩ := l
    obtain ⟨δ,T,j,d,e,u,v⟩ := m
    let η := fun t => if t ≤ r then γ t else δ (t-r)
    have p := h.nonneg
    have q := k.nonneg
    have w : r ≤ r+s := le_add_of_nonneg_right q
    have A (t) (i : t ≤ r) : η t = γ t := ite_eq_left i
    have B (t) (i : r ≤ t) : η t = δ (t-r) := by
      rcases i.eq_or_lt with rfl|i
      · rw [A _ le_rfl,sub_self,d,a]
      exact ite_eq_right i.not_ge
    refine ⟨η,insert r (S ∪ ((fun t => t-r) ⁻¹' T)),
      (f.union (j.preimage (fun _ _ _ _ h => sub_left_injective h))).insert _,
      (A 0 p).trans g,by rw [B _ w,add_sub_cancel_left,e],?_,?_⟩
    · rw [← Icc_union_Icc_eq_Icc p w,continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
      refine ⟨c.congr (fun t i => A t i.2),?_⟩
      have u' : ContinuousOn (fun t => δ (t-r)) (Icc r (r+s)) :=
        u.comp (continuous_id.sub continuous_const).continuousOn
          fun t i => ⟨sub_nonneg.mpr i.1,by simpa using sub_le_sub_right i.2 r⟩
      exact u'.congr (fun t i => B t i.1)
    intro t i o
    rcases lt_or_gt_of_ne (show t ≠ r from fun e => o (Or.inl e)) with l|l
    · obtain ⟨α,j,D⟩ := b t ⟨i.1,l⟩ (fun w => o (Or.inr (Or.inl w)))
      exact ⟨α,j,D.congr ((gt_mem_nhds l).mono fun u hu => A u (le_of_lt hu))⟩
    obtain ⟨α,j,D⟩ := v (t-r) ⟨sub_pos.mpr l,by simpa using sub_lt_sub_right i.2 r⟩
      (fun w => o (Or.inr (Or.inr w)))
    exact ⟨α,j,D.shift.congr ((lt_mem_nhds l).mono fun u hu => B u (le_of_lt hu))⟩

end VectorForm
end
end LiYau
