/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Parabolic
public import LeanPool.LiYau.Parabolic.MassGradient

/-! # Uniform control of horizontal gradients by local mass -/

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

include k c

theorem gradient (μ : Measure (ℝ × X)) [μ.IsAddHaarMeasure] {O U : Set (ℝ × X)}
    (o : IsOpen O) (b : ∀ l ∈ A, ∀ z ∈ O, BracketRank (Y l) z.2)
    (u : IsCompact U) (i : U ⊆ O) :
    ∃ C : ℝ, 0 < C ∧ ∀ α ∈ A, ∀ w, Caloric (Y α) (euclideanCorrection (Y α)) w O →
      IntegrableOn w.uncurry O μ →
      ∀ z ∈ U, |w z.1 z.2| + (∑ j, |VectorForm.horizontal (Y α j) (w z.1) z.2|) ≤
        C * ∫ y in O, ‖w.uncurry y‖ ∂μ := by
  obtain ⟨C,p,h⟩ := parabolic μ o u i k c b 0
  obtain ⟨B,q,l⟩ := parabolic μ o u i k c b 1
  have H (j : ι) : Continuous (fun z : P × (ℝ × X) => Parabolic.space (Y z.1 j) z.2) :=
    continuous_const.prodMk ((c j).continuous.comp
      (continuous_fst.prodMk (continuous_snd.snd)))
  choose M m using fun j => (k.prod u).exists_bound_of_continuousOn (H j).continuousOn
  refine ⟨C + ∑ j, B * |M j|,by positivity,?_⟩
  intro α hα u c v z a
  rw [add_mul,Finset.sum_mul]
  apply add_le_add
  · simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Function.uncurry] using h α hα u c v z a
  apply Finset.sum_le_sum
  intro j _
  rw [(caloric_along c (i a) j).1,Parabolic.along,← Real.norm_eq_abs]
  have r := l α hα u c v z a
  rw [norm_iteratedFDeriv_one] at r
  refine ((fderiv ℝ u.uncurry z).le_opNorm _).trans ?_
  rw [mul_right_comm B]
  exact mul_le_mul r ((m j (α,z) ⟨hα,a⟩).trans (le_abs_self _)) (norm_nonneg _)
    ((norm_nonneg _).trans r)

end
end LiYau.Varying
