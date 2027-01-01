/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.PathHarnack
public import LeanPool.LiYau.Form.Weak

/-! # Strict pointwise positivity from almost-everywhere positivity -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] {V : ι → Field I X} {A : ι → X → ℝ}
  {t s R r b δ M α C : ℝ} {u w : ℝ → X → ℝ} {x y z : X} {D : Set (ℝ × X)}
  {γ : ℝ → X} {a : ι → ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [μ.IsOpenPosMeasure] [SFinite μ]

omit [BorelSpace X] [SecondCountableTopology X] [Fintype ι] [IsManifold I ∞ X] in
theorem hit_positive (a : FormData.Positive μ D u) (o : IsOpen D) {U : Set (ℝ × X)}
    (p : IsOpen U) (l : (D ∩ U).Nonempty) : ∃ z ∈ D ∩ U, 0 < u z.1 z.2 := by
  obtain ⟨z,i,j⟩ := (Measure.dense_of_ae a).inter_open_nonempty _ (o.inter p) l
  exact ⟨z,i,j i.1⟩

omit [BorelSpace X] [SecondCountableTopology X] in
theorem LocalComparison.positive (b : LocalComparison V A) (c : Caloric V A u D)
    (a : FormData.Positive μ D u) (o : IsOpen D) :
    ∀ z ∈ D, 0 < u z.1 z.2 := by
  have n (z) (i : z ∈ D) : 0 ≤ u z.1 z.2 := by
    by_contra! h
    obtain ⟨U,l,p,q⟩ := _root_.mem_nhds_iff.mp
      ((c.continuous.continuousAt (o.mem_nhds i)).eventually (gt_mem_nhds h))
    obtain ⟨w,j,k⟩ := hit_positive a o p ⟨z,i,q⟩
    exact k.not_ge (le_of_lt (l j.2))
  rintro ⟨t,x⟩ i
  obtain ⟨r,M,δ,p,_,_,h⟩ := b _ (isCompact_singleton (x:=x))
  obtain ⟨ε,j,g⟩ := Metric.isOpen_iff.mp o (t,x) i
  let R := min r (min (ε/12) (1/3))
  have k : 0 < R := by unfold R; positivity
  have m : R ≤ ε/12 := (min_le_right _ _).trans (min_le_left _ _)
  have f : R ≤ 1/3 := (min_le_right _ _).trans (min_le_right _ _)
  have l : cyl t x (3*R) ⊆ D := by
    intro z hz
    apply g
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,abs_lt]
    have w := hz.1
    rw [mem_Icc] at w
    exact ⟨⟨by nlinarith,by linarith⟩,by linarith [mem_closedBall.mp hz.2]⟩
  have v : (D ∩ (Ioo (t-R^2) t ×ˢ ball x R)).Nonempty := by
    obtain ⟨s,w,q⟩ := exists_between (sub_lt_self t (sq_pos_of_pos k))
    exact ⟨(s,x),l ⟨⟨by nlinarith,q.le⟩,mem_closedBall_self (by positivity)⟩,
      ⟨w,q⟩,mem_ball_self k⟩
  obtain ⟨⟨s,y⟩,⟨_,⟨w,q⟩,m⟩,e⟩ := hit_positive a o (isOpen_Ioo.prod isOpen_ball) v
  have z := h x (mem_singleton x) R k (min_le_left _ _) t s w.le q y
    ((dist_comm x y).trans_lt (mem_ball.mp m)) u (c.mono l) (fun z hz => n z (l hz))
  exact pos_of_mul_pos_left (e.trans_le z) (exp_pos _).le

end
end LiYau.VectorForm
