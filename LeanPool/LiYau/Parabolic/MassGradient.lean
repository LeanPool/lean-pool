/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.LocalMass

/-! # A fixed-domain L¹ bound for the horizontal gradient and time derivative -/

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
variable [MeasurableSpace X] [BorelSpace X] (μ : Measure (ℝ × X)) [μ.IsAddHaarMeasure]

omit [MeasurableSpace X] [BorelSpace X] in
theorem caloric_along (c : Caloric Y (euclideanCorrection Y) w O) {z : D} (h : z ∈ O) (i : ι) :
    horizontal (Y i) (w z.1) z.2 = along (space (Y i)) w.uncurry z ∧
    dt w z.1 z.2 = along time w.uncurry z := by
  have r : ContMDiffAt 𝓘(ℝ,ℝ × X) Q ∞ id z :=
    contDiffAt_fst.contMDiffAt.prodMk contDiffAt_snd.contMDiffAt
  have a : ContDiffAt ℝ ∞ w.uncurry z :=
    contMDiffAt_iff_contDiffAt.mp (((c _ h).self_of_nhds.1).comp z r)
  have d := (a.differentiableAt (by simp)).hasFDerivAt
  constructor
  · have l := d.comp z.2 ((hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) z.2))
    unfold horizontal
    rw [mvfderiv_eq_fderiv]
    change fderiv ℝ (w.uncurry ∘ fun x => (z.1,id x)) z.2 _ = _
    rw [l.fderiv]
    rfl
  · exact (d.comp_hasDerivAt z.1 ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv

theorem interior_gradient (o : IsOpen O) (b : ∀ z ∈ O, BracketRank Y z.2)
    {U : Set (ℝ × X)} (k : IsCompact U) (i : U ⊆ O) :
    ∃ C : ℝ, 0 < C ∧ ∀ w, Caloric Y (euclideanCorrection Y) w O →
      IntegrableOn w.uncurry O μ →
      ∀ z ∈ U, |w z.1 z.2| + (∑ j, |horizontal (Y j) (w z.1) z.2|) ≤
        C * ∫ y in O, ‖w.uncurry y‖ ∂μ := by
  obtain ⟨C,p,h⟩ := interior_mass μ o b k i 0
  obtain ⟨B,q,l⟩ := interior_mass μ o b k i 1
  choose M m using fun j =>
    k.exists_bound_of_continuousOn (space_smooth (Y j)).continuous.continuousOn
  refine ⟨C + ∑ j, B * |M j|,by positivity,?_⟩
  intro u c v z a
  rw [add_mul,Finset.sum_mul]
  apply add_le_add
  · simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Function.uncurry] using h u c v z a
  apply Finset.sum_le_sum
  intro j _
  rw [(caloric_along c (i a) j).1,along,← Real.norm_eq_abs]
  have r := l u c v z a
  rw [norm_iteratedFDeriv_one] at r
  refine ((fderiv ℝ u.uncurry z).le_opNorm _).trans ?_
  rw [mul_right_comm B]
  exact mul_le_mul r ((m j z a).trans (le_abs_self _)) (norm_nonneg _)
    ((norm_nonneg _).trans r)

end
end LiYau.VectorForm.Parabolic
