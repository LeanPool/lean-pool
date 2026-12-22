/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.GraphLocal
public import LeanPool.LiYau.Tree.Envelope
public import LeanPool.LiYau.Tree.Markov

/-! # The regular strongly local arclength Dirichlet form -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}

namespace Atlas
variable {T : Atlas X} [MeasurableSpace X] [BorelSpace X]
  {f g : X → ℝ} {K L : ℝ≥0}
local notation "ℓ" => (μH[1] : Measure X)
variable [Nontrivial X] [ProperSpace X] [GeodesicSpace X]
  [IsLocallyFiniteMeasure (μH[1] : Measure X)]

omit [GeodesicSpace X] in
theorem dense_compact (T : Atlas X) (c : Continuous f) (k : HasCompactSupport f)
    (b : MemLp f 2 ℓ) : b.toLp f ∈ closure (range T.form.j) := by
  let χ := (tsupport f).indicator (fun _ => (1:ℝ))
  have m : MemLp χ 2 ℓ := memLp_indicator_const _ k.isCompact.measurableSet.nullMeasurableSet
    _ (.inr k.isCompact.measure_lt_top.ne)
  let w := m.toLp χ
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have p : 0 < ε / (‖w‖ + 1) := by positivity
  obtain ⟨g,K,l,s,j,q⟩ := lip_uniform c k p
  obtain ⟨a,i,_⟩ := T.lip_mem l s
  refine ⟨T.form.j a,⟨a,rfl⟩,?_⟩
  rw [dist_comm,dist_eq_norm]
  refine lt_of_le_of_lt (Lp.norm_le_mul_norm_of_ae_le_mul (c := ε / (‖w‖+1)) (g := w) ?_) ?_
  · filter_upwards [m.coeFn_toLp,i,b.coeFn_toLp,Lp.coeFn_sub (T.form.j a) (b.toLp f)]
      with x he hj hx hy
    change w x = χ x at he
    rw [hy,Pi.sub_apply,hj,hx,he,Real.norm_eq_abs,Real.norm_eq_abs]
    by_cases h : x ∈ tsupport f
    · simpa [χ,h] using (j x).le
    have e := image_eq_zero_of_notMem_tsupport h
    simp [χ,h,e,q x e]
  exact (mul_lt_mul_of_pos_left (lt_add_one _) p).trans_eq (div_mul_cancel₀ _ (by positivity))

omit [GeodesicSpace X] in
theorem dense (T : Atlas X) : DenseRange T.form.j := by
  intro f
  rw [← closure_closure]
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedEBall).mpr fun ε hε => ?_
  obtain ⟨g,k,l,c,b⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε.ne'
  refine ⟨b.toLp g,T.dense_compact c k b,?_⟩
  rwa [Metric.mem_closedEBall',← Lp.toLp_coeFn f (Lp.memLp f),Lp.edist_toLp_toLp]

theorem dirichlet (T : Atlas X) : T.form.IsDirichlet := by
  refine ⟨T.injective,T.dense,?_,?_,graph_norm,markov,?_,?_,
    fun _ o _ t _ r e => local_energy o t r e⟩
  · intro a b
    rw [energy,energy,real_inner_comm]
  · intro a
    rw [energy_self]
    exact sq_nonneg _
  · intro a
    obtain ⟨u,h,t⟩ := seq a
    apply mem_closure_of_tendsto t
    filter_upwards with n
    obtain ⟨f,⟨K,c⟩,k,j,_⟩ := h n
    exact ⟨f,c.continuous,k,j⟩
  intro f c k ε p
  obtain ⟨g,K,l,s,j,_⟩ := lip_uniform c k p
  obtain ⟨a,i,_⟩ := T.lip_mem l s
  exact ⟨a,g,l.continuous,s,i,j⟩

end Atlas
end Tree
end
end LiYau
