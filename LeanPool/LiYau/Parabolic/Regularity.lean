/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.Fourier
public import LeanPool.LiYau.Vector.SobolevGain

/-! # Parabolic regularity on the full-rank locus

The coefficients can vary. Neither uniform ellipticity on the whole
strip nor a priori derivatives of the solution are assumed.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
namespace LiYau.VectorForm.Parabolic
noncomputable section
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "D" => ℝ × X
local notation "J" => 𝓘(ℝ,X)
local notation "S" => 𝓘(ℝ,ℝ)
local notation "Q" => ModelWithCorners.prod S J
variable {Y : ι → Field 𝓘(ℝ, X) X}
local notation "P" => ℝ × (X →L[ℝ] ℝ)
variable {f g : (ℝ × X) → ℂ} {p : ℝ × (X →L[ℝ] ℝ)} {r : ℝ}
variable {K : Set (ℝ × X)} {A B : (ℝ × (X →L[ℝ] ℝ)) → (ℝ × X) → ℂ}
variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure X} [ν.IsAddHaarMeasure] {w : ℝ → X → ℝ} {T : ℝ} {U : Set X}
local notation "Λ" => (Measure.prod (volume : Measure ℝ) ν)

open Regularity
variable [Fintype ι]

theorem cutoff (q : ChartEquation ν Y T U w) (s : ∀ x ∈ U, Spanning Y x)
    {φ : D → ℝ} (c : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ)
    (j : tsupport φ ⊆ Ioo 0 T ×ˢ U) :
    ∃ g : D → ℝ, ContDiff ℝ ∞ g ∧ (φ * w.uncurry) =ᵐ[Λ] g := by
  let f := Complex.ofRealCLM ∘ φ
  have a : Family (tsupport φ) (fun _ => f) := by
    refine ⟨(Complex.ofRealCLM.contDiff.comp c).comp contDiff_snd,fun _ => closure_mono ?_⟩
    exact fun z l h => l (by simp [f,h])
  let e := spaceTimeEquiv X
  obtain ⟨g,d,h⟩ := smooth_of_rapid (data_integrable e q a k j)
    (fourier_rapid e q a k j (fun z i => s _ (j i).2))
  have := e.symm.isAddHaarMeasure_map Λ
  have r : QuasiMeasurePreserving e.symm Λ volume := by
    refine ⟨e.symm.continuous.aemeasurable,?_⟩
    rw [Measure.isAddLeftInvariant_eq_smul ((Λ).map e.symm) volume]
    intro t ht
    simp [ht]
  refine ⟨fun z => (g (e.symm z)).re,Complex.reCLM.contDiff.comp (d.comp e.symm.contDiff),?_⟩
  filter_upwards [r.ae h] with z i
  simpa [data,f] using congrArg Complex.re i

theorem regularity (q : ChartEquation ν Y T U w) (o : IsOpen U) (s : ∀ x ∈ U, Spanning Y x) :
    ∃ v : ℝ → X → ℝ,
      (∀ᵐ z ∂Λ, z ∈ Ioo 0 T ×ˢ U → v z.1 z.2 = w z.1 z.2) ∧
      ∀ z ∈ Ioo 0 T ×ˢ U, ContMDiffAt Q S ∞ v.uncurry z := by
  have O : IsOpen (Ioo 0 T ×ˢ U) := isOpen_Ioo.prod o
  have l : ∀ z ∈ Ioo 0 T ×ˢ U, ∃ V : Set (ℝ × X), IsOpen V ∧ z ∈ V ∧
      ∃ g : ℝ × X → ℝ, ContDiff ℝ ∞ g ∧ w.uncurry =ᵐ[(Λ).restrict V] g := by
    intro z i
    obtain ⟨φ,c,k,j,_,m⟩ := bump 𝓘(ℝ,ℝ × X) (isCompact_singleton (x := z)) O
      (singleton_subset_iff.mpr i)
    obtain ⟨g,d,b⟩ := cutoff q s c.contDiff k j
    obtain ⟨V,u,p,t⟩ := _root_.mem_nhds_iff.mp (m z rfl)
    refine ⟨V,p,t,g,d,?_⟩
    filter_upwards [ae_restrict_mem p.measurableSet,ae_restrict_of_ae b] with y j' a
    simpa [show φ y = 1 from u j'] using a
  obtain ⟨g,b,c⟩ := glue O l
  refine ⟨Function.curry g,(ae_restrict_iff' O.measurableSet).mp b.symm,?_⟩
  intro z i
  have d : ContMDiffAt Q 𝓘(ℝ,ℝ × X) ∞ id z :=
    (contMDiffAt_prod_module_iff _).mpr ⟨contMDiffAt_fst,contMDiffAt_snd⟩
  exact (contMDiffAt_iff_contDiffAt.mpr (c z i)).comp z d

end
end LiYau.VectorForm.Parabolic
