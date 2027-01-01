/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Bump

/-! # Uniform off-diagonal estimates and positive-time derivative bounds -/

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

theorem pole_estimate {O G : Set (ℝ × X)} (o : IsOpen O) (u : IsCompact G) (v : G ⊆ O)
    {α β : ℝ} (h : α ≤ β) (m : O ⊆ Icc α β ×ˢ univ)
    {F : Set X} (d : ∀ x ∈ F, ((0 : ℝ), x) ∉ O) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ l ∈ A, ∀ x ∈ F, ∀ z ∈ G,
      ‖iteratedFDeriv ℝ n (causal (p l) x) z‖ ≤ C := by
  have x (i : ι) : ContDiff ℝ ∞ (fun z : P × (ℝ × X) => (spatial (Y z.1) i).val z.2) :=
    contDiff_const.prodMk ((c i).comp (f:=fun z : P × (ℝ × X) => (z.1,z.2.2)) (by fun_prop))
  have a (i : ι) : ContDiff ℝ ∞ (fun z : P × (ℝ × X) => (correction (Y z.1) i).val z.2) :=
    (correction_smooth c i).comp (f:=fun z : P × (ℝ × X) => (z.1,z.2.2)) (by fun_prop)
  obtain ⟨C,j,D₀⟩ := compact_estimate Λ (T:=fun _ => Parabolic.temporal) (X:=fun p => spatial (Y p))
    (q:=fun p => correction (Y p)) o u v k contDiff_const x a
    (fun p l _ _ => rank fun _ _ => b p l _) n
  refine ⟨C*(β-α) + 1,by have := sub_nonneg.mpr h; positivity,fun l hl x hx z hz => ?_⟩
  have E₀ := e l hl
  have M := E₀.mass x α β h
  have q : ContinuousOn (causal (p l) x) O := fun y hy =>
    (off_pole (b l hl) E₀.mass E₀.pole E₀.smooth x o (d x hx) y hy).continuousAt.continuousWithinAt
  have R := D₀ l hl _ (M.1.mono_set m) q (fun L i => E₀.pole.weak (mt (@i _) (d x hx))) z hz
  simp only [← Real.norm_eq_abs] at R
  exact R.trans ((mul_le_mul_of_nonneg_left ((setIntegral_mono_set M.1.norm
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ i => m i)).trans M.2)
    j).trans (le_add_of_nonneg_right one_pos.le))

theorem off_bound {F : Set X} (a : IsClosed F) (u : IsCompact U) (l : Disjoint U F)
    (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i ∈ A, ∀ x ∈ F, ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ U,
      ‖iteratedFDeriv ℝ n (causal (p i) x) (t,y)‖ ≤ C := by
  obtain ⟨C,q,h⟩ := pole_estimate k c b e
    (isOpen_Ioo.prod a.isOpen_compl) (isCompact_Icc.prod u)
    (Set.prod_mono (Icc_subset_Ioo (by norm_num : (-1:ℝ)<0) (by norm_num : (1:ℝ)<2))
      (show U ⊆ Fᶜ from disjoint_left.mp l))
    (by norm_num : (-1:ℝ) ≤ 2) (Set.prod_mono Ioo_subset_Icc_self (subset_univ _))
    (F:=F) (fun _ hx v => v.2 hx) n
  exact ⟨C,q,fun i j x hx t ht y hy => h i j x hx (t,y) ⟨ht,hy⟩⟩

end
end LiYau.Varying
