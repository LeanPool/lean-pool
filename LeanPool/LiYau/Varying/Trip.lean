/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Flow

/-! # Uniform short trips along a generator -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff Manifold
namespace LiYau.Varying
noncomputable section
open VectorForm VectorForm.Parabolic
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Y : P → ι → LiYau.VectorForm.Field 𝓘(ℝ, X) X} {A : Set P}


local notation "J" => 𝓘(ℝ,X)
variable [Fintype ι] {x : X} {U : Set X} {r a t : ℝ}
variable [FiniteDimensional ℝ P] {α : P} {u : X} {Q : Submodule ℝ X}
local notation "T" => 𝓘(ℝ,ℝ)
local notation "K" => ModelWithCorners.prod T J
open VectorField
variable (c : ∀ i, ContDiff ℝ ∞ (fun z : P × X => ((Y z.1 i).val z.2 : X)))

include c

theorem trip (i : ι) (α : P) (x : X) (p : 0 < r) :
    ∃ F : ℝ × (P × X) → X, (∀ y, F (0,y) = y.2) ∧
      ContMDiffAt K J ∞ (fun z => F (z.1,α,z.2)) (0,x) ∧
      HasMFDerivAt T J (fun t => F (t,α,x)) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((Y α i).val (F (0,α,x)))) ∧
      ∀ᶠ z in 𝓝 ((0:ℝ),α,x), ContDiffAt ℝ ∞ F z ∧
        ∃ s < r, Travel (Y z.2.1) z.2.2 (F z) s := by
  obtain ⟨F,e,d⟩ := flow c i α x
  have b := d.self_of_nhds
  refine ⟨F,e,?_,b.2.hasFDerivAt.hasMFDerivAt,?_⟩
  · have g : ContMDiffAt K 𝓘(ℝ,ℝ × (P × X)) ∞
        (fun z : ℝ × X => (z.1,α,z.2)) (0,x) :=
      contMDiffAt_fst.prodMk_space (contMDiffAt_const.prodMk_space contMDiffAt_snd)
    exact (contMDiffAt_iff_contDiffAt.mpr b.1).comp (f:=fun z : ℝ × X => (z.1,α,z.2)) (0,x) g
  obtain ⟨δ,j,l⟩ := Metric.mem_nhds_iff.mp d
  filter_upwards [ball_mem_nhds ((0:ℝ),α,x) j,ball_mem_nhds ((0:ℝ),α,x) p] with z h m
  refine ⟨(l h).1,|z.1|,?_,?_⟩
  · rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero] at m
    exact m.1
  have w (s) (a : |s| ≤ |z.1|) : (s,z.2) ∈ ball ((0:ℝ),α,x) δ := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero] at h ⊢
    exact ⟨a.trans_lt h.1,h.2⟩
  simpa only [e] using flow_travel (V:=Y z.2.1) (γ:=fun s => F (s,z.2)) (t:=z.1) i
    (fun s a => (l (w s a)).2.hasFDerivAt.hasMFDerivAt)
end
end LiYau.Varying
