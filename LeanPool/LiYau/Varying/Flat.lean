/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Pole

/-! # Uniform flatness of arbitrary order away from the pole -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff Manifold
namespace LiYau.Varying
noncomputable section
open VectorForm VectorForm.Parabolic
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Y : P → ι → LiYau.VectorForm.Field 𝓘(ℝ, X) X} {A : Set P}
local notation "D" => ℝ × X

local notation "J" => 𝓘(ℝ,X)
variable [Fintype ι] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure X} [ν.IsAddHaarMeasure] {x : X} {U B : Set X} {r a t : ℝ}
  {p : P → ℝ → X → X → ℝ}
local notation "Λ" => Measure.prod (volume : Measure ℝ) ν
variable (k : IsCompact A) (c : ∀ i, ContDiff ℝ ∞ (fun z : P × X => ((Y z.1 i).val z.2 : X)))
  (b : ∀ l ∈ A, ∀ x, BracketRank (Y l) x)
  (e : ∀ l ∈ A, Evolution ν (Y l) (p l))
include k c b e

theorem flat {F U : Set X} (a : IsClosed F) (u : IsCompact U) (l : Disjoint U F)
    (n m₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i ∈ A, ∀ x ∈ F, ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ U,
      ‖iteratedFDeriv ℝ n (causal (p i) x) (t,y)‖ ≤ C * t^m₀ := by
  induction m₀ generalizing n with
  | zero => simpa using off_bound k c b e a u l n
  | succ m₀ ih =>
    obtain ⟨C,c₁,r⟩ := ih (n+1)
    refine ⟨C,c₁,fun i₁ j₁ x i t j y v => ?_⟩
    have d : y ≠ x := fun z => disjoint_left.mp l v (z.symm ▸ i)
    let L := Icc (0:ℝ) t ×ˢ ({y} : Set X)
    have g : Convex ℝ L := (convex_Icc _ _).prod (convex_singleton _)
    have f : ∀ z ∈ L, DifferentiableAt ℝ (iteratedFDeriv ℝ n (causal (p i₁) x)) z := by
      rintro ⟨s,w⟩ ⟨_,(rfl : w = y)⟩
      have smoothOffPole := off_smooth (b i₁ j₁) (e i₁ j₁).mass (e i₁ j₁).pole
        (e i₁ j₁).smooth d s
      exact smoothOffPole.differentiableAt_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top n)
    have q : ∀ z ∈ L, ‖fderiv ℝ (iteratedFDeriv ℝ n (causal (p i₁) x)) z‖ ≤ C * t^m₀ := by
      rintro ⟨s,w⟩ ⟨p,(rfl : w = y)⟩
      rw [norm_fderiv_iteratedFDeriv]
      exact (r i₁ j₁ x i s ⟨p.1,p.2.trans j.2⟩ w v).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.1 p.2 _) c₁.le)
    have z := g.norm_image_sub_le_of_norm_fderiv_le f q (x:=(0,y)) (y:=(t,y))
      ⟨left_mem_Icc.mpr j.1,rfl⟩ ⟨right_mem_Icc.mpr j.1,rfl⟩
    simpa [pole_zero (b i₁ j₁) (e i₁ j₁).mass (e i₁ j₁).pole
      (e i₁ j₁).smooth d,Prod.norm_def,abs_of_nonneg j.1,j.1,pow_succ,mul_assoc] using z

end
end LiYau.Varying
