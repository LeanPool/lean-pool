/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.Weak

/-! # The parabolic regularity input from the bracket condition -/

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
  [FiniteDimensional ℝ X]
variable [Fintype ι] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure X} [ν.IsAddHaarMeasure] {w : ℝ → X → ℝ} {T : ℝ} {U : Set X}
local notation "Λ" => (Measure.prod (volume : Measure ℝ) ν)

theorem interior (p : ChartEquation ν Y T U w) (o : IsOpen U)
    (s : ∀ x ∈ U, BracketRank Y x) :
    ∃ g : (D) → ℝ, w.uncurry =ᵐ[(Λ).restrict (Ioo 0 T ×ˢ U)] g ∧
      ∀ z ∈ Ioo 0 T ×ˢ U, ContDiffAt ℝ ∞ g z := by
  apply Localizer.regularity (T := temporal) (X := spatial Y) (q := correction Y)
    (isOpen_Ioo.prod o)
  intro L j
  have : IsFiniteMeasure ((Λ).restrict L) :=
    isFiniteMeasure_restrict.mpr L.isCompact.measure_lt_top.ne
  exact ⟨(p.1 L L.isCompact j).integrable (by norm_num),weak p j,
    rank fun z i => s _ (j i).2⟩

end
end LiYau.VectorForm.Parabolic

namespace LiYau.VectorForm

/-- Smooth representatives for locally square-integrable distributional solutions
of the homogeneous chart equation with smooth bracket-generating spatial fields. -/
theorem hormander {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [ν.IsAddHaarMeasure] (ι : Type*) [Fintype ι] : HormanderInput ν ι := by
  intro Y U o s T _ w p
  obtain ⟨g,b,c⟩ := Parabolic.interior p o s
  refine ⟨Function.curry g,(ae_restrict_iff' (isOpen_Ioo.prod o).measurableSet).mp b.symm,?_⟩
  intro z i
  have d : ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,X)) 𝓘(ℝ,ℝ × X) ∞ id z :=
    (contMDiffAt_prod_module_iff _).mpr ⟨contMDiffAt_fst,contMDiffAt_snd⟩
  exact (contMDiffAt_iff_contDiffAt.mpr (c z i)).comp z d

end LiYau.VectorForm
