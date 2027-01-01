/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Dini
public import LeanPool.LiYau.Form.PositiveMoll
public import LeanPool.LiYau.Form.TimeSubsequence

/-! # Smooth local solutions and comparison on finite time windows -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {a b c d t ε : ℝ} {U : Set X} {u : Lp ℝ 2 μ} {f : ℝ → F}

open scoped ContDiff
open IsDirichlet

/-- A differentiable form-domain path satisfying the heat equation on the patch. -/
def SmoothPatch (D : FormData μ F) (J : Set ℝ) (U : Set X) (f : ℝ → F) : Prop :=
  Differentiable ℝ f ∧ ∀ t ∈ J,
    (∀ᵐ x ∂μ, x ∈ U → 0 ≤ D.j (f t) x) ∧
    ∀ w, D.Test U w → D.mass w (deriv f t) + D.energy (f t) w = 0

theorem SmoothPatch.compare [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
    [μ.Regular] {J : Set ℝ} (q : D.SmoothPatch J U f) (h : D.IsDirichlet)
    (o : IsOpen U) (ab : a < b) (i : Icc a b ⊆ J) (p : 0 ≤ ε)
    (test : ∀ s ∈ Ioc 0 (b - a), ∃ w, D.j w = excess p (h.heat s u) ∧ D.Test U w) :
    inner ℝ (D.j (f a)) (excess p (h.heat (b-a) u)) ≤ inner ℝ (D.j (f b)) (excess p u) := by
  have j (s : ℝ) (hs : s ∈ Ioo 0 (b-a)) : b-s ∈ J :=
    i ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have E := h.compare_excess (f := fun s => f (b-s)) p o (sub_pos.mpr ab) test
    (q.1.continuous.comp (continuous_const.sub continuous_id)).continuousOn
    (fun s hs => (q.2 _ (j s hs)).1) (by
      intro s hs
      refine ⟨-deriv f (b-s),?_,?_⟩
      · simpa [Function.comp_def] using (q.1 (b-s)).hasDerivAt.scomp s
          ((hasDerivAt_id' s).const_sub b)
      · intro w hw
        rw [map_neg]
        linarith [(q.2 _ (j s hs)).2 w hw])
  simpa using E

variable [SecondCountableTopology X] [BorelSpace X] [ProperSpace X] [IsLocallyFiniteMeasure μ]
    {v : ℝ → X → ℝ} {R : ℝ} {z : X}

theorem Lift.smooth_patch (hf : D.Lift v (Icc c d) (ball z R) f)
    (e : D.Equation (Icc c d) (ball z R) f)
    (p : ∀ᵐ q ∂(volume : Measure ℝ).prod μ, q ∈ Icc c d ×ˢ ball z R → 0 ≤ v q.1 q.2)
    (ha : c < a) (hb : b < d) :
    ∀ᶠ n in atTop, D.SmoothPatch (Icc a b) (ball z R) (smoothTime f (kernel n)) := by
  filter_upwards [radius_limit.eventually (gt_mem_nhds (sub_pos.mpr ha)),
    radius_limit.eventually (gt_mem_nhds (sub_pos.mpr hb))] with n i j
  have hk : HasCompactSupport (kernel n) := (bump n).hasCompactSupport_normed
  have hη : ContDiff ℝ ∞ (kernel n) := (bump n).contDiff_normed
  refine ⟨(smoothTime_smooth hf.1 hk hη).differentiable (by simp),?_⟩
  intro t ht
  change (bump n).rOut < a-c at i
  change (bump n).rOut < d-b at j
  have r : t ∈ trimmed c d n := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact ⟨hf.nonneg_smoothTime p r,fun _ hw => e.slice hf.1 hk hη (trimmed_sub c d n r) hw⟩
end
end LiYau.FormData
