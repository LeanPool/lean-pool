/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.Maximum

/-! # Parabolic comparison on a compact spatial set -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold Distributions
namespace LiYau.VectorForm.Parabolic
noncomputable section
open Subelliptic
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "J" => 𝓘(ℝ,X)
local notation "S" => 𝓘(ℝ,ℝ)
local notation "Q" => ModelWithCorners.prod S J
variable {Y : ι → Field 𝓘(ℝ, X) X} {K : TopologicalSpace.Compacts (ℝ × X)}
  [FiniteDimensional ℝ X] [Fintype ι]
local notation "δ" => Subelliptic.diff
variable {O : Set (ℝ × X)} {w : ℝ → X → ℝ}
variable {A : ι → X → ℝ} {a t M : ℝ} {U : Set X} {x : X}

theorem compare_max (k : IsCompact U) (l : a < t)
    (c : ContinuousOn w.uncurry (Icc a t ×ˢ U))
    (h : Caloric Y (euclideanCorrection Y) w (Ioc a t ×ˢ _root_.interior U))
    (z : ∀ y ∈ U, w a y ≤ M) (m : 0 ≤ M)
    (r : ∀ s ∈ Ioc a t, ∀ y ∈ U, y ∉ _root_.interior U → w s y ≤ M) (j : x ∈ U) :
    w t x ≤ M := by
  by_contra! p
  let ε := (w t x - M)/(2*(t-a))
  have g : 0 < ε := div_pos (sub_pos.mpr p) (by linarith)
  have f : M < w t x - ε*(t-a) := by
    have d : ε * (2*(t-a)) = w t x - M := div_mul_cancel₀ _ (by linarith)
    linarith only [d,p]
  let F₁ : ℝ × X → ℝ := fun q => w q.1 q.2 - ε*(q.1-a)
  have d : ContinuousOn F₁ (Icc a t ×ˢ U) :=
    c.sub (show Continuous (fun q : ℝ × X => ε*(q.1-a)) by fun_prop).continuousOn
  obtain ⟨⟨s,y⟩,⟨i,u⟩,b⟩ := (isCompact_Icc.prod k).exists_isMaxOn
    ⟨(t,x),right_mem_Icc.mpr l.le,j⟩ d
  change s ∈ Icc a t at i
  have B (v : ℝ) (q : X) (v' : v ∈ Icc a t) (q' : q ∈ U) :
      w v q - ε*(v-a) ≤ w s y - ε*(s-a) := @b (v,q) ⟨v',q'⟩
  have e : M < w s y := (f.trans_le (B _ _ (right_mem_Icc.mpr l.le) j)).trans_le
    (sub_le_self _ (mul_nonneg g.le (sub_nonneg.mpr i.1)))
  have o : a < s := i.1.lt_of_ne (fun v => e.not_ge (v ▸ z y u))
  have n : y ∈ _root_.interior U := by_contra fun q => e.not_ge (r s ⟨o,i.2⟩ y u q)
  have H := h.joint (t:=s) (x:=y) ⟨⟨o,i.2⟩,n⟩
  have L : IsLocalMax (w s) y := by
    filter_upwards [mem_interior_iff_mem_nhds.mp n] with q hq
    exact (sub_le_sub_iff_right _).mp (B s q i hq)
  have D₁ := local_maximum Y (x:=y) (f:=w s)
    (Filter.Eventually.mono (isOpen_interior.mem_nhds n)
      (fun q v => (h.joint (t:=s) (x:=q) ⟨⟨o,i.2⟩,v⟩).space)) L (m.trans e.le)
  have A := Interval.time_max o i.2
    (H.time.sub (((hasDerivAt_id' s).sub_const a).const_mul ε)) (fun v j => B v y j u)
  have R := (h (s,y) ⟨⟨o,i.2⟩,n⟩).self_of_nhds.2
  change dt w s y = _ at R
  rw [R] at A
  linarith

end
end LiYau.VectorForm.Parabolic
