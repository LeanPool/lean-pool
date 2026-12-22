/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.SobolevGlue
public import LeanPool.LiYau.Vector.ChartEquation

/-! # Reduction of the Euclidean Hörmander input to a local Sobolev gain

The gain may shrink with the neighborhood and is required only for
solutions of the homogeneous equation. Its independence of the Sobolev
order is what allows iteration.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric LiYau.Regularity
open scoped ContDiff Manifold
namespace LiYau.VectorForm
noncomputable section
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  {ν : Measure X} [ν.IsAddHaarMeasure] [Fintype ι]
local notation "τ" => (volume : Measure ℝ)
local notation "Λ" => (Measure.prod τ ν)
local notation "S" => 𝓘(ℝ,ℝ)
local notation "J" => 𝓘(ℝ,X)
local notation "Q" => ModelWithCorners.prod S J
variable {Y : ι → Field J X} {U : Set X} {T : ℝ} {w : ℝ → X → ℝ}

/-- A Euclidean coordinate model for the finite-dimensional time-space product. -/
abbrev SpaceTime (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ (ℝ × X)))

/-- The continuous linear equivalence from the Euclidean model to time-space. -/
def spaceTimeEquiv (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] : SpaceTime X ≃L[ℝ] (ℝ × X) :=
  (EuclideanSpace.equiv _ ℝ).trans (Module.finBasis ℝ (ℝ × X)).equivFun.toContinuousLinearEquiv.symm

/-- A fixed local Sobolev regularity gain at every nonnegative starting order. -/
def GainsOn (V : Set (ℝ × X)) (w : ℝ → X → ℝ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ s ≥ 0, LocalOrder (spaceTimeEquiv X) s V w.uncurry →
    LocalOrder (spaceTimeEquiv X) (s + δ) V w.uncurry

theorem hormander_of_gain
    (gain : ∀ Y : ι → Field J X, ∀ U : Set X, IsOpen U → (∀ x ∈ U, BracketRank Y x) →
      ∀ T > 0, ∀ w, ChartEquation ν Y T U w →
      ∀ z ∈ Ioo 0 T ×ˢ U, ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ Ioo 0 T ×ˢ U ∧ GainsOn V w) :
    HormanderInput ν ι := by
  intro Y U o b T t w p
  have gain := gain Y U o b T t w p
  have O : IsOpen (Ioo 0 T ×ˢ U) := isOpen_Ioo.prod o
  have m : ∀ z ∈ Ioo 0 T ×ˢ U, ∃ V : Set (ℝ × X), IsOpen V ∧ z ∈ V ∧
      ∃ g : ℝ × X → ℝ, ContDiff ℝ ∞ g ∧ w.uncurry =ᵐ[(Λ).restrict V] g := by
    intro z i
    obtain ⟨V,l,j,b,δ,r,h⟩ := gain z i
    have a := order_zero (ν := Λ) (u := w.uncurry) (U := V) (spaceTimeEquiv X)
      (fun K c t => p.1 K c (t.trans b))
    exact local_rep Λ l (bootstrap r a h) j
  obtain ⟨g,b,c⟩ := glue O m
  refine ⟨Function.curry g,(ae_restrict_iff' O.measurableSet).mp b.symm,?_⟩
  intro z i
  have d : ContMDiffAt Q 𝓘(ℝ,ℝ × X) ∞ id z :=
    (contMDiffAt_prod_module_iff _).mpr ⟨contMDiffAt_fst,contMDiffAt_snd⟩
  exact (contMDiffAt_iff_contDiffAt.mpr (c z i)).comp z d


end
end LiYau.VectorForm
