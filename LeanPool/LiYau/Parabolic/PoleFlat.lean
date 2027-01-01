/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.PoleBound

/-! # Uniform off-diagonal flatness at time zero -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold Distributions
namespace LiYau.VectorForm.Parabolic
noncomputable section
open Subelliptic
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "D" => ℝ × X
local notation "J" => 𝓘(ℝ,X)
local notation "S" => 𝓘(ℝ,ℝ)
local notation "Q" => ModelWithCorners.prod S J
variable {Y : ι → Field 𝓘(ℝ, X) X} {K : TopologicalSpace.Compacts (ℝ × X)}
  [FiniteDimensional ℝ X] [Fintype ι]
local notation "F" => 𝓓_{K}(ℝ × X, ℝ)
local notation "δ" => Subelliptic.diff
variable {O : Set (ℝ × X)} {w : ℝ → X → ℝ}
variable [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [ν.IsAddHaarMeasure]
local notation "Λ" => Measure.prod (volume : Measure ℝ) ν
variable {p : ℝ → X → X → ℝ}
variable (b : ∀ x, BracketRank Y x) (m : SlabMass ν p) (e : Pole ν Y p) (h : SmoothKernel 𝓘(ℝ, X) p)
include b m e h

theorem off_smooth {x y : X} (d : y ≠ x) (t : ℝ) :
    ContDiffAt ℝ ∞ (causal p x) (t,y) :=
  off_pole b m e h x (isOpen_univ.prod (isClosed_singleton (x:=x)).isOpen_compl)
    (fun j => j.2 rfl) _ ⟨trivial,d⟩

theorem pole_zero {x y : X} (d : y ≠ x) (n : ℕ) :
    iteratedFDeriv ℝ n (causal p x) (0,y) = 0 := by
  have a : ContinuousAt (iteratedFDeriv ℝ n (causal p x)) (0,y) :=
    (off_smooth b m e h d 0).continuousAt_iteratedFDeriv (by simp)
  have w : Tendsto (fun u : ℝ => (u,y)) (𝓝[<] 0) (𝓝 (0,y)) :=
    (continuous_id.prodMk continuous_const).continuousWithinAt
  apply tendsto_nhds_unique (a.tendsto.comp w)
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with s i
  have g : causal p x =ᶠ[𝓝 (s,y)] fun _ => 0 := by
    filter_upwards [(continuous_fst.tendsto (s,y)).eventually (gt_mem_nhds (show s < 0 from i))]
      with u hu
    exact ite_eq_right (not_lt.mpr (le_of_lt hu))
  rw [Function.comp_apply,(g.iteratedFDeriv ℝ n).self_of_nhds]
  by_cases j : n = 0
  · subst n
    simp
  rw [iteratedFDeriv_const_of_ne j]
  rfl

theorem pole_flat {A U : Set X} (a : IsClosed A) (u : IsCompact U) (l : Disjoint U A)
    (n k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ A, ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ U,
      ‖iteratedFDeriv ℝ n (causal p x) (t,y)‖ ≤ C * t^k := by
  induction k generalizing n with
  | zero => simpa using pole_bound b m e h a u l n
  | succ k ih =>
    obtain ⟨C,c,r⟩ := ih (n+1)
    refine ⟨C,c,fun x i t j y v => ?_⟩
    have d : y ≠ x := fun z => disjoint_left.mp l v (z.symm ▸ i)
    let L := Icc (0:ℝ) t ×ˢ ({y} : Set X)
    have g : Convex ℝ L := (convex_Icc _ _).prod (convex_singleton _)
    have f : ∀ z ∈ L, DifferentiableAt ℝ (iteratedFDeriv ℝ n (causal p x)) z := by
      rintro ⟨s,w⟩ ⟨_,(rfl : w = y)⟩
      exact (off_smooth b m e h d s).differentiableAt_iteratedFDeriv
        (by exact_mod_cast WithTop.coe_lt_top n)
    have q : ∀ z ∈ L, ‖fderiv ℝ (iteratedFDeriv ℝ n (causal p x)) z‖ ≤ C * t^k := by
      rintro ⟨s,w⟩ ⟨p,(rfl : w = y)⟩
      rw [norm_fderiv_iteratedFDeriv]
      exact (r x i s ⟨p.1,p.2.trans j.2⟩ w v).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.1 p.2 _) c.le)
    have z := g.norm_image_sub_le_of_norm_fderiv_le f q (x:=(0,y)) (y:=(t,y))
      ⟨left_mem_Icc.mpr j.1,rfl⟩ ⟨right_mem_Icc.mpr j.1,rfl⟩
    simpa [pole_zero b m e h d,Prod.norm_def,abs_of_nonneg j.1,j.1,pow_succ,mul_assoc] using z

end
end LiYau.VectorForm.Parabolic
