/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.PathBound
public import LeanPool.LiYau.Vector.LocalLY
public import LeanPool.LiYau.Vector.CaloricPatch

/-! # Local Harnack comparison with the squared distance cost for nonnegative solutions -/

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

theorem Caloric.log_bound (e : Caloric V A u D) (i : (t, x) ∈ D)
    (j : 0 < u t x) (q : PointLY V u t x R δ M) :
    DifferentialBound V (fun s => log ∘ u s) δ (M/R^2) t x := by
  refine ⟨?_,q⟩
  have b := e.joint i
  filter_upwards [b,b.self_of_nhds.continuousAt.eventually (lt_mem_nhds j)] with z k l
  exact (Real.contDiffAt_log.mpr l.ne').contMDiffAt.comp z k

theorem ControlDistance.harnack (d : ControlDistance V) (j : 0 < δ)
    (e : dist x y < r) (g : s < t)
    (h : ∀ l ∈ Icc s t, ∀ z ∈ closedBall x r, (l, z) ∈ D)
    (c : Caloric V A u D) (p : ∀ z ∈ D, 0 ≤ u z.1 z.2)
    (b : ∀ ε > 0, ∀ l ∈ Icc s t, ∀ z ∈ closedBall x r,
      PointLY V (fun s x => u s x + ε) l z R δ M) :
    u s x ≤ u t y * exp ((t-s)*(M/R^2)/δ + δ*r^2/(4*(t-s))) := by
  have a := dist_nonneg.trans_lt e
  have f (ε : ℝ) (i : 0 < ε) :=
    d.compare j e g (w:=fun s => log ∘ (fun x => u s x + ε))
      (C:=M/R^2) (fun l k z m => (c.plus ε).log_bound (h l k z m)
        (add_pos_of_nonneg_of_pos (p _ (h l k z m)) i) (b ε i l k z m))
  have L := h s (left_mem_Icc.mpr g.le) x (mem_closedBall_self a.le)
  have H := h t (right_mem_Icc.mpr g.le) y (mem_closedBall.mpr ((dist_comm y x).trans_le e.le))
  have q : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      u s x + ε ≤ (u t y + ε) * exp ((t-s)*(M/R^2)/δ + δ*r^2/(4*(t-s))) := by
    filter_upwards [self_mem_nhdsWithin] with ε i
    have z := exp_le_exp.mpr (f ε i)
    simp only [Function.comp_apply,exp_add,
      exp_log (add_pos_of_nonneg_of_pos (show 0 ≤ u s x from p _ L) (show 0 < ε from i)),
      exp_log (add_pos_of_nonneg_of_pos (show 0 ≤ u t y from p _ H) (show 0 < ε from i))] at z
    simpa only [exp_add] using z
  have i : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa using le_of_tendsto_of_tendsto
    (tendsto_const_nhds.add i)
    ((tendsto_const_nhds.add i).mul
      tendsto_const_nhds) q


/-- A local comparison for nonnegative caloric functions, with uniform constants on compact
sets. -/
def LocalComparison (V : ι → Field I X) (A : ι → X → ℝ) :=
  ∀ K : Set X, IsCompact K → ∃ r M δ : ℝ, 0 < r ∧ 0 < M ∧ 1 ≤ δ ∧
    ∀ x ∈ K, ∀ R, 0 < R → R ≤ r → ∀ t s, t-R^2 ≤ s → s < t →
      ∀ y, dist x y < R → ∀ u, Caloric V A u (cyl t x (3*R)) →
        (∀ z ∈ cyl t x (3*R), 0 ≤ u z.1 z.2) →
        u s y ≤ u t x * exp ((t-s)*(M/R^2)/δ + δ*R^2/(4*(t-s)))

variable [LocallyCompactSpace X]
theorem LocalEstimate.comparison (d : ControlDistance V) (b : LocalEstimate V A) :
    LocalComparison V A := by
  intro K k
  obtain ⟨ε,i,m⟩ := k.exists_isCompact_cthickening
  obtain ⟨r,M,δ,l,p,q,a⟩ := b _ m
  refine ⟨min r (ε/2),M,δ,lt_min l (half_pos i),p,q,?_⟩
  intro x hx R j e t s f g y v u c n
  have B (z) (w : z ∈ closedBall y R) : dist z x ≤ 2*R := by
    linarith [mem_closedBall.mp w,dist_triangle z y x,dist_comm y x]
  have F (z) (w : z ∈ closedBall y R) (τ) (h : τ ∈ Icc s t) :
      cyl τ z R ⊆ cyl t x (3*R) := by
    intro l hl
    have h₀ := hl.1
    rw [mem_Icc] at h₀ h
    exact ⟨⟨by nlinarith,by linarith⟩,mem_closedBall.mpr
      (by linarith [dist_triangle l.2 z x,B z w,mem_closedBall.mp hl.2])⟩
  refine d.harnack (zero_lt_one.trans_le q) ((dist_comm y x).trans_lt v) g
    (R:=R) (M:=M) (fun τ h z w => F z w τ h (mem_cyl_self j.le)) c n ?_
  intro η ηp τ h z w
  have ballMembership : z ∈ closedBall x ε :=
    mem_closedBall.mpr (by linarith [B z w, (le_min_iff.mp e).2])
  have zK : z ∈ Metric.cthickening ε K :=
    Metric.closedBall_subset_cthickening hx ε ballMembership
  exact (a z zK τ R j (le_min_iff.mp e).1).2 _ ((c.plus η).mono (F z w τ h))
    fun v b => add_pos_of_nonneg_of_pos (n _ (F z w τ h b)) ηp

end
end LiYau.VectorForm
