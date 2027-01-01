/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.CD.Evolution
public import LeanPool.LiYau.CD.Weights
public import LeanPool.LiYau.Interval.Maximum

/-! # Compact parabolic comparison with a time-dependent drift and scalar loss -/

@[expose] public section

open Set Filter Topology Real
open scoped Manifold ContDiff
namespace LiYau.Curvature
noncomputable section
variable {X : Type*} [MetricSpace X]
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H X]
  [IsManifold I ∞ X]
local notation "Fn" => X → ℝ
variable {J : Set ℝ} {u g : ℝ → X → ℝ} {s t a b N R c κ ρ : ℝ} {x : X}

namespace Calculus
variable {D : Calculus I X}


omit [IsManifold I ∞ X] in
theorem maximum_bound [CompactSpace X] {F : ℝ → X → ℝ}
    (l : ContinuousOn F.uncurry (Icc a t ×ˢ univ))
    (hf : ∀ s ∈ Ioc a t, CMDiff ∞ (F s)) (hg : ∀ s ∈ Ioc a t, CMDiff ∞ (g s))
    (z : ∀ x, F a x = 0)
    (e : ∀ s ∈ Ioc a t, ∀ x, ∃ d, HasDerivAt (fun r => F r x) d s ∧
      d ≤ D.drift (g s) (F s) x + N / 2 * (b + R * (s - a)) ^ 2)
    (i : a < t) (x : X) : F t x ≤ loss b N R (t-a) := by
  by_contra! h
  let ε := (F t x - loss b N R (t-a))/(2*(t-a))
  have p : 0 < ε := div_pos (sub_pos.mpr h) (by linarith)
  have w : 0 < F t x - loss b N R (t-a) - ε * (t-a) := by
    have q : ε * (2*(t-a)) = F t x - loss b N R (t-a) := div_mul_cancel₀ _ (by linarith)
    linarith only [q,h]
  let Y : ℝ × X → ℝ := fun y => F y.1 y.2 - loss b N R (y.1-a) - ε * (y.1-a)
  have cc : Continuous (fun y : ℝ × X => ε*(y.1-a)) := by fun_prop
  have c : ContinuousOn Y (Icc a t ×ˢ univ) :=
    (l.sub (show Continuous (fun y : ℝ × X => loss b N R (y.1-a)) by
      unfold loss;fun_prop).continuousOn).sub cc.continuousOn
  have k := (isCompact_Icc (a:=a) (b:=t)).prod (isCompact_univ (X:=X))
  have j : (t,x) ∈ Icc a t ×ˢ (univ : Set X) := ⟨right_mem_Icc.mpr i.le,trivial⟩
  have emax := k.exists_isMaxOn ⟨(t,x),j⟩ c
  obtain ⟨⟨s,y⟩,m₁,q⟩ := emax
  have m := m₁.1
  change s ∈ Icc a t at m
  have Q (r : ℝ) (w : X) (hr : r ∈ Icc a t) :
      F r w - loss b N R (r-a) - ε * (r-a) ≤ F s y - loss b N R (s-a) - ε*(s-a) :=
    @q (r,w) ⟨hr,trivial⟩
  have v : a < s := by
    refine m.1.lt_of_ne ?_
    intro e
    subst s
    have r := w.trans_le (Q t x j.1)
    simp [z,loss] at r
  have u : s ∈ Ioc a t := ⟨v,m.2⟩
  have r := D.maximum (hf s u) (hg s u) y (by
    intro w
    have j := Q s w m
    simp only [sub_le_sub_iff_right] at j
    exact j)
  obtain ⟨d,f,h⟩ := e s u y
  have a₁ := (hasDerivAt_id' s).sub_const a
  have l₁ := (loss_deriv b N R (s-a)).comp s a₁
  have b₁ := (f.sub l₁).sub (a₁.const_mul ε)
  have b₂ := Interval.time_max v m.2 b₁
    (fun z hz => Q z y hz)
  rw [drift,r.2] at h
  simp only [mul_one] at b₂
  linarith only [r.1,h,b₂,p]

end Calculus
end
end LiYau.Curvature
