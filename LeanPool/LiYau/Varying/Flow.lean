/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Harnack

/-! # Smooth dependence of short controlled paths on the parameter -/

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

omit [Fintype ι] in
theorem flow (i : ι) (α : P) (x : X) :
    ∃ F : ℝ × (P × X) → X, (∀ y, F (0,y) = y.2) ∧
      ∀ᶠ z in 𝓝 ((0:ℝ),α,x), ContDiffAt ℝ ∞ F z ∧
        HasDerivAt (fun t => F (t,z.2)) ((Y z.2.1 i).val (F z) : X) z.1 := by
  let _ := FiniteDimensional.completeSpace ℝ (P × X)
  let v (z : P × X) : P × X := (0,(Y z.1 i).val z.2)
  obtain ⟨G,d,g⟩ := SmoothODE.flow v (contDiff_const.prodMk (c i)) (α,x)
  refine ⟨fun z => (G z).2,fun y => by simp [d],?_⟩
  obtain ⟨δ,p,m⟩ := Metric.mem_nhds_iff.mp g
  filter_upwards [ball_mem_nhds ((0:ℝ),α,x) p] with z j
  have b := m j
  have e (s : ℝ) (h : s ∈ ball (0:ℝ) δ) :
      HasDerivAt (fun t => (G (t,z.2)).1) 0 s := by
    have l : (s,z.2) ∈ ball ((0:ℝ),α,x) δ := by
      rw [mem_ball,Prod.dist_eq,max_lt_iff] at j ⊢
      exact ⟨h,j.2⟩
    exact (m l).2.fst
  rw [mem_ball,Prod.dist_eq,max_lt_iff] at j
  have f := isOpen_ball.is_const_of_deriv_eq_zero (f:=fun t => (G (t,z.2)).1)
    (convex_ball (0:ℝ) δ).isPreconnected
    (fun s h => (e s h).differentiableAt.differentiableWithinAt)
    (fun s h => (e s h).deriv) j.1 (mem_ball_self p)
  rw [d] at f
  refine ⟨b.1.snd,?_⟩
  have a : HasDerivAt (fun t => (G (t,z.2)).2)
      ((Y (G z).1 i).val (G z).2 : X) z.1 := b.2.snd
  rwa [show (G z).1 = z.2.1 from f] at a
end
end LiYau.Varying
