/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import LeanPool.DynamicalPhi43.RegularityStructures.Statements.Defs.IsContinuousRandomModelWithFieldsOn
public import LeanPool.DynamicalPhi43.RegularityStructures.Probability.ModelKolmogorovGlobalSourceMoments
public import LeanPool.DynamicalPhi43.RegularityStructures.Probability.ModelKolmogorovPiGammaAssembly

/-!
# Assembly of the two sector estimates of the Kolmogorov criterion

This module contains the algebraic implication used after the `Pi` and `Gamma` half-theorems, which
take the source bounds as hypotheses. The half-theorems are passed as ordinary theorem arguments; no
model-norm, pathwise random constant, or conclusion-shaped stochastic premise is introduced. The
source moment order in the final statement is the maximum of the two half-theorem orders, and is
lowered to each half by Lyapunov monotonicity.

This is the final step of the Kolmogorov criterion for models [Hai14, Theorem 10.7].
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace RegularityStructures

universe u

private theorem lower_source_moment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {p q : ℕ}
    (hf : AEMeasurable f P) (hp : 1 ≤ p) (hpq : p ≤ q)
    {b : ℝ} (h : ∫⁻ ω, ‖f ω‖ₑ ^ q ∂P ≤
      ENNReal.ofReal b ^ q) :
    ∫⁻ ω, ‖f ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal b ^ p := by
  exact probability_natMoment_le_of_higher hf hp hpq _ h

private theorem ennreal_component_moment_sum {p : ℕ} {A B a : ℝ}
    (hp : 1 ≤ p) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 0 ≤ a) :
    (2 : ℝ≥0∞) ^ ((p : ℝ) - 1) * (ENNReal.ofReal (A * a ^ p) + ENNReal.ofReal (B * a ^ p)) =
      ENNReal.ofReal ((2 : ℝ) ^ ((p : ℝ) - 1) * (A + B) * a ^ p) := by
  have hpR : 0 ≤ (p : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hp)
  have htwo : (2 : ℝ≥0∞) ^ ((p : ℝ) - 1) =
      ENNReal.ofReal ((2 : ℝ) ^ ((p : ℝ) - 1)) := by
    simpa using
      (ENNReal.ofReal_rpow_of_nonneg (x := (2 : ℝ)) (p := (p : ℝ) - 1) (by norm_num) hpR)
  rw [← ENNReal.ofReal_add (mul_nonneg hA (pow_nonneg ha _)) (mul_nonneg hB (pow_nonneg ha _)),
    htwo, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ ((p : ℝ) - 1))]
  congr 1
  ring

private theorem lower_source_moment_on_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : Type*} {Z₁ Z₂ : α} {f : α → Ω → ℝ} {p q : ℕ}
    {A : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (h₁ : AEMeasurable (f Z₁) P) (h₂ : AEMeasurable (f Z₂) P)
    (h : ∀ Z ∈ ({Z₁, Z₂} : Set α), ∫⁻ ω, ‖f Z ω‖ₑ ^ q ∂P ≤ ENNReal.ofReal A ^ q)
    (Z : α) (hZ : Z ∈ ({Z₁, Z₂} : Set α)) :
    ∫⁻ ω, ‖f Z ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal A ^ p := by
  have hm : AEMeasurable (f Z) P := by
    rcases Set.mem_insert_iff.mp hZ with rfl | hZ
    · exact h₁
    · obtain rfl := Set.mem_singleton_iff.mp hZ
      exact h₂
  exact lower_source_moment hm hp hpq (h Z hZ)

private theorem modelNorm_moments_of_pi_gamma
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {𝒯 : RegularityStructure ι} {P : Measure Ω} {S : Set ParabolicSpace}
    {Z₁ Z₂ : Ω → Model 𝒯 parabolicSemigroup} {γ A B a b : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hZ₁ : IsContinuousRandomModelWithFieldsOn Z₁ S)
    (hZ₂ : IsContinuousRandomModelWithFieldsOn Z₂ S)
    (hPi : ∀ Z ∈ ({Z₁, Z₂} : Set (Ω → Model 𝒯 parabolicSemigroup)),
      ∫⁻ ω, (Z ω).piNormOn γ S ^ p ∂P ≤ ENNReal.ofReal (A * a ^ p))
    (hGamma : ∀ Z ∈ ({Z₁, Z₂} : Set (Ω → Model 𝒯 parabolicSemigroup)),
      ∫⁻ ω, (Z ω).gammaNormOn γ S ^ p ∂P ≤ ENNReal.ofReal (B * a ^ p))
    (hPiDiff : ∫⁻ ω, (Z₁ ω).piDiffNormOn (Z₂ ω) γ S ^ p ∂P ≤ ENNReal.ofReal (A * b ^ p))
    (hGammaDiff : ∫⁻ ω, (Z₁ ω).gammaDiffNormOn (Z₂ ω) γ S ^ p ∂P ≤ ENNReal.ofReal (B * b ^ p)) :
    (∀ Z ∈ ({Z₁, Z₂} : Set (Ω → Model 𝒯 parabolicSemigroup)),
      AEMeasurable (fun ω => (Z ω).normOn γ S) P ∧
        ∫⁻ ω, (Z ω).normOn γ S ^ p ∂P ≤
          ENNReal.ofReal ((2 : ℝ) ^ ((p : ℝ) - 1) * (A + B) * a ^ p)) ∧
    AEMeasurable (fun ω => (Z₁ ω).diffNormOn (Z₂ ω) γ S) P ∧
      ∫⁻ ω, (Z₁ ω).diffNormOn (Z₂ ω) γ S ^ p ∂P ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((p : ℝ) - 1) * (A + B) * b ^ p) := by
  have h := randomModel_normOn_moment_le_of_component_moments
    𝒯 Z₁ Z₂ S γ p hp hZ₁ hZ₂ hPi hGamma hPiDiff hGammaDiff
  exact ⟨fun Z hZ => ⟨(h.1 Z hZ).1,
    (h.1 Z hZ).2.trans_eq (ennreal_component_moment_sum hp hA hB ha)⟩,
    h.2.1, h.2.2.trans_eq (ennreal_component_moment_sum hp hA hB hb)⟩

theorem kolmogorov_modelNorm_of_halves
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (𝒯 : RegularityStructure ι) (γ κbar θ : ℝ)
    (hκbar : 0 < κbar) (hθ : 0 ≤ θ) (Dπ : Set ι)
    (DΓ : Set (ι × ι)) (S : Set ParabolicSpace) (hS : IsCompact S)
    (p qPi qGamma : ℕ) (KPi KGamma : ℝ → ℝ) (hp : 1 ≤ p)
    (hpPi : p ≤ qPi) (hpGamma : p ≤ qGamma)
    (hKPi : ∀ Cbar, 0 ≤ KPi Cbar)
    (hKGamma : ∀ Cbar, 0 ≤ KGamma Cbar)
    (hPiHalf : ∀ (Cbar : ℝ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P]
        (Z₁ Z₂ : Ω → Model 𝒯 parabolicSemigroup) (C ε : ℝ),
        0 ≤ C → C ≤ Cbar → 0 ≤ ε →
        IsContinuousRandomModelWithFieldsOn Z₁ S →
        IsContinuousRandomModelWithFieldsOn Z₂ S →
        (∀ Z ∈ ({Z₁, Z₂} : Set (Ω → Model 𝒯 parabolicSemigroup)),
          ∀ i ∈ Dπ, 𝒯.deg i < γ → ∀ ω, ∀ t ∈ Ioc (0 : ℝ) 1,
            ∀ x : ParabolicSpace,
            |(Z ω).regPi x (Pi.single i 1) t x| ≤
              C * t ^ (𝒯.deg i / parabolicSemigroup.order)) →
        (∀ i ∈ Dπ, 𝒯.deg i < γ → ∀ ω, ∀ t ∈ Ioc (0 : ℝ) 1,
          ∀ x : ParabolicSpace,
          |(Z₁ ω).regPi x (Pi.single i 1) t x -
              (Z₂ ω).regPi x (Pi.single i 1) t x| ≤
            C * ε ^ θ * t ^ (𝒯.deg i / parabolicSemigroup.order)) →
        (∀ Z ∈ ({Z₁, Z₂} : Set (Ω → Model 𝒯 parabolicSemigroup)),
          ∀ i j, (i, j) ∈ DΓ → 𝒯.deg i < γ → 𝒯.deg j < 𝒯.deg i → ∀ ω,
            ∀ x y : ParabolicSpace,
            |(Z ω).gammaMap y x (Pi.single i 1) j| ≤
              C * parabolicSemigroup.scaleDist y x ^
                (𝒯.deg i - 𝒯.deg j)) →
        (∀ i j, (i, j) ∈ DΓ → 𝒯.deg i < γ → 𝒯.deg j < 𝒯.deg i → ∀ ω,
          ∀ x y : ParabolicSpace,
          |(Z₁ ω).gammaMap y x (Pi.single i 1) j -
              (Z₂ ω).gammaMap y x (Pi.single i 1) j| ≤
            C * ε ^ θ * parabolicSemigroup.scaleDist y x ^
              (𝒯.deg i - 𝒯.deg j)) →
        (∀ Z ∈ ({Z₁, Z₂} : Set (Ω → Model 𝒯 parabolicSemigroup)),
          ∀ i, i ∉ Dπ → 𝒯.deg i < γ → ∀ t ∈ Ioc (0 : ℝ) 1,
          ∀ x : ParabolicSpace,
          ∫⁻ ω, ‖(Z ω).regPi x (Pi.single i 1) t x‖ₑ ^ qPi ∂P ≤
            ENNReal.ofReal
              (C * t ^ ((𝒯.deg i + κbar) /
                parabolicSemigroup.order)) ^ qPi) →
        (∀ i, i ∉ Dπ → 𝒯.deg i < γ → ∀ t ∈ Ioc (0 : ℝ) 1,
          ∀ x : ParabolicSpace,
          ∫⁻ ω, ‖(Z₁ ω).regPi x (Pi.single i 1) t x -
              (Z₂ ω).regPi x (Pi.single i 1) t x‖ₑ ^ qPi ∂P ≤
            ENNReal.ofReal (C * ε ^ θ *
              t ^ ((𝒯.deg i + κbar) / parabolicSemigroup.order)) ^ qPi) →
        (∀ Z ∈ ({Z₁, Z₂} : Set (Ω → Model 𝒯 parabolicSemigroup)),
          ∀ i j, (i, j) ∉ DΓ → 𝒯.deg i < γ → 𝒯.deg j < 𝒯.deg i →
            ∀ x y : ParabolicSpace,
            ∫⁻ ω, ‖(Z ω).gammaMap y x (Pi.single i 1) j‖ₑ ^ qPi ∂P ≤
              ENNReal.ofReal (C * parabolicSemigroup.scaleDist y x ^
                (𝒯.deg i - 𝒯.deg j + κbar)) ^ qPi) →
        (∀ i j, (i, j) ∉ DΓ → 𝒯.deg i < γ → 𝒯.deg j < 𝒯.deg i →
          ∀ x y : ParabolicSpace,
          ∫⁻ ω, ‖(Z₁ ω).gammaMap y x (Pi.single i 1) j -
              (Z₂ ω).gammaMap y x (Pi.single i 1) j‖ₑ ^ qPi ∂P ≤
            ENNReal.ofReal (C * ε ^ θ * parabolicSemigroup.scaleDist y x ^
              (𝒯.deg i - 𝒯.deg j + κbar)) ^ qPi) →
        (∀ Z ∈ ({Z₁, Z₂} : Set (Ω → Model 𝒯 parabolicSemigroup)),
          AEMeasurable (fun ω => (Z ω).piNormOn γ S) P ∧
            ∫⁻ ω, (Z ω).piNormOn γ S ^ p ∂P ≤
            ENNReal.ofReal (KPi Cbar * C ^ p)) ∧
        AEMeasurable (fun ω => (Z₁ ω).piDiffNormOn (Z₂ ω) γ S) P ∧
        ∫⁻ ω, (Z₁ ω).piDiffNormOn (Z₂ ω) γ S ^ p ∂P ≤
          ENNReal.ofReal (KPi Cbar * (C * ε ^ θ) ^ p))
    (hGammaHalf : ∀ (Cbar : ℝ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P]
        (Z₁ Z₂ : Ω → Model 𝒯 parabolicSemigroup) (C ε : ℝ),
        0 ≤ C → C ≤ Cbar → 0 ≤ ε →
        IsContinuousRandomModelWithFieldsOn Z₁ S →
        IsContinuousRandomModelWithFieldsOn Z₂ S →
        (∀ Z ∈ ({Z₁, Z₂} : Set (Ω → Model 𝒯 parabolicSemigroup)),
          ∀ i j, (i, j) ∈ DΓ → 𝒯.deg i < γ → 𝒯.deg j < 𝒯.deg i → ∀ ω,
            ∀ x y : ParabolicSpace,
            |(Z ω).gammaMap y x (Pi.single i 1) j| ≤
              C * parabolicSemigroup.scaleDist y x ^
                (𝒯.deg i - 𝒯.deg j)) →
        (∀ i j, (i, j) ∈ DΓ → 𝒯.deg i < γ → 𝒯.deg j < 𝒯.deg i → ∀ ω,
          ∀ x y : ParabolicSpace,
          |(Z₁ ω).gammaMap y x (Pi.single i 1) j -
              (Z₂ ω).gammaMap y x (Pi.single i 1) j| ≤
            C * ε ^ θ * parabolicSemigroup.scaleDist y x ^
              (𝒯.deg i - 𝒯.deg j)) →
        (∀ Z ∈ ({Z₁, Z₂} : Set (Ω → Model 𝒯 parabolicSemigroup)),
          ∀ i j, (i, j) ∉ DΓ → 𝒯.deg i < γ → 𝒯.deg j < 𝒯.deg i →
            ∀ x y : ParabolicSpace,
            ∫⁻ ω, ‖(Z ω).gammaMap y x (Pi.single i 1) j‖ₑ ^ qGamma ∂P ≤
              ENNReal.ofReal (C * parabolicSemigroup.scaleDist y x ^
                (𝒯.deg i - 𝒯.deg j + κbar)) ^ qGamma) →
        (∀ i j, (i, j) ∉ DΓ → 𝒯.deg i < γ → 𝒯.deg j < 𝒯.deg i →
          ∀ x y : ParabolicSpace,
          ∫⁻ ω, ‖(Z₁ ω).gammaMap y x (Pi.single i 1) j -
              (Z₂ ω).gammaMap y x (Pi.single i 1) j‖ₑ ^ qGamma ∂P ≤
            ENNReal.ofReal (C * ε ^ θ * parabolicSemigroup.scaleDist y x ^
              (𝒯.deg i - 𝒯.deg j + κbar)) ^ qGamma) →
        (∀ Z ∈ ({Z₁, Z₂} : Set (Ω → Model 𝒯 parabolicSemigroup)),
          AEMeasurable (fun ω => (Z ω).gammaNormOn γ S) P ∧
            ∫⁻ ω, (Z ω).gammaNormOn γ S ^ p ∂P ≤
              ENNReal.ofReal (KGamma Cbar * C ^ p)) ∧
        AEMeasurable (fun ω => (Z₁ ω).gammaDiffNormOn (Z₂ ω) γ S) P ∧
        ∫⁻ ω, (Z₁ ω).gammaDiffNormOn (Z₂ ω) γ S ^ p ∂P ≤
          ENNReal.ofReal (KGamma Cbar * (C * ε ^ θ) ^ p)) :
    ∃ q : ℕ, p ≤ q ∧ ∀ Cbar : ℝ, ∃ K : ℝ, 0 ≤ K ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (Z₁ Z₂ : Ω → Model 𝒯 parabolicSemigroup) (C ε : ℝ),
      0 ≤ C → C ≤ Cbar → 0 ≤ ε →
      IsContinuousRandomModelWithFieldsOn Z₁ S →
      IsContinuousRandomModelWithFieldsOn Z₂ S →
      (∀ Z ∈ ({Z₁, Z₂} : Set (Ω → Model 𝒯 parabolicSemigroup)),
        ∀ i ∈ Dπ, 𝒯.deg i < γ → ∀ ω, ∀ t ∈ Ioc (0 : ℝ) 1,
          ∀ x : ParabolicSpace,
          |(Z ω).regPi x (Pi.single i 1) t x| ≤
            C * t ^ (𝒯.deg i / parabolicSemigroup.order)) →
      (∀ i ∈ Dπ, 𝒯.deg i < γ → ∀ ω, ∀ t ∈ Ioc (0 : ℝ) 1,
        ∀ x : ParabolicSpace,
        |(Z₁ ω).regPi x (Pi.single i 1) t x -
            (Z₂ ω).regPi x (Pi.single i 1) t x| ≤
          C * ε ^ θ * t ^ (𝒯.deg i / parabolicSemigroup.order)) →
      (∀ Z ∈ ({Z₁, Z₂} : Set (Ω → Model 𝒯 parabolicSemigroup)),
        ∀ i j, (i, j) ∈ DΓ → 𝒯.deg i < γ → 𝒯.deg j < 𝒯.deg i → ∀ ω,
          ∀ x y : ParabolicSpace,
          |(Z ω).gammaMap y x (Pi.single i 1) j| ≤
            C * parabolicSemigroup.scaleDist y x ^ (𝒯.deg i - 𝒯.deg j)) →
      (∀ i j, (i, j) ∈ DΓ → 𝒯.deg i < γ → 𝒯.deg j < 𝒯.deg i → ∀ ω,
        ∀ x y : ParabolicSpace,
        |(Z₁ ω).gammaMap y x (Pi.single i 1) j -
            (Z₂ ω).gammaMap y x (Pi.single i 1) j| ≤
          C * ε ^ θ * parabolicSemigroup.scaleDist y x ^
            (𝒯.deg i - 𝒯.deg j)) →
      (∀ Z ∈ ({Z₁, Z₂} : Set (Ω → Model 𝒯 parabolicSemigroup)),
        ∀ i, i ∉ Dπ → 𝒯.deg i < γ → ∀ t ∈ Ioc (0 : ℝ) 1,
        ∀ x : ParabolicSpace,
        ∫⁻ ω, ‖(Z ω).regPi x (Pi.single i 1) t x‖ₑ ^ q ∂P ≤
          ENNReal.ofReal (C * t ^ ((𝒯.deg i + κbar) /
            parabolicSemigroup.order)) ^ q) →
      (∀ i, i ∉ Dπ → 𝒯.deg i < γ → ∀ t ∈ Ioc (0 : ℝ) 1,
        ∀ x : ParabolicSpace,
        ∫⁻ ω, ‖(Z₁ ω).regPi x (Pi.single i 1) t x -
            (Z₂ ω).regPi x (Pi.single i 1) t x‖ₑ ^ q ∂P ≤
          ENNReal.ofReal (C * ε ^ θ * t ^ ((𝒯.deg i + κbar) /
            parabolicSemigroup.order)) ^ q) →
      (∀ Z ∈ ({Z₁, Z₂} : Set (Ω → Model 𝒯 parabolicSemigroup)),
        ∀ i j, (i, j) ∉ DΓ → 𝒯.deg i < γ → 𝒯.deg j < 𝒯.deg i →
          ∀ x y : ParabolicSpace,
          ∫⁻ ω, ‖(Z ω).gammaMap y x (Pi.single i 1) j‖ₑ ^ q ∂P ≤
            ENNReal.ofReal (C * parabolicSemigroup.scaleDist y x ^
              (𝒯.deg i - 𝒯.deg j + κbar)) ^ q) →
      (∀ i j, (i, j) ∉ DΓ → 𝒯.deg i < γ → 𝒯.deg j < 𝒯.deg i →
        ∀ x y : ParabolicSpace,
        ∫⁻ ω, ‖(Z₁ ω).gammaMap y x (Pi.single i 1) j -
            (Z₂ ω).gammaMap y x (Pi.single i 1) j‖ₑ ^ q ∂P ≤
          ENNReal.ofReal (C * ε ^ θ * parabolicSemigroup.scaleDist y x ^
            (𝒯.deg i - 𝒯.deg j + κbar)) ^ q) →
      (∀ Z ∈ ({Z₁, Z₂} : Set (Ω → Model 𝒯 parabolicSemigroup)),
        AEMeasurable (fun ω => (Z ω).normOn γ S) P ∧
          ∫⁻ ω, (Z ω).normOn γ S ^ p ∂P ≤
            ENNReal.ofReal (K * C ^ p)) ∧
      AEMeasurable (fun ω => (Z₁ ω).diffNormOn (Z₂ ω) γ S) P ∧
      ∫⁻ ω, (Z₁ ω).diffNormOn (Z₂ ω) γ S ^ p ∂P ≤
        ENNReal.ofReal (K * (C * ε ^ θ) ^ p) := by
  have _ := And.intro hκbar (And.intro hθ hS)
  refine ⟨max qPi qGamma, hpPi.trans (Nat.le_max_left _ _), fun Cbar => ⟨
    (2 : ℝ) ^ ((p : ℝ) - 1) * (KPi Cbar + KGamma Cbar),
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (add_nonneg (hKPi Cbar) (hKGamma Cbar)), ?_⟩⟩
  intro Ω _ P _ Z₁ Z₂ C ε hC hCbar hε hZ₁ hZ₂ hPiDet hPiDiffDet hGammaDet
    hGammaDiffDet hPiAnn hPiDiffAnn hGammaAnn hGammaDiffAnn
  have hPi := hPiHalf Cbar P Z₁ Z₂ C ε hC hCbar hε hZ₁ hZ₂ hPiDet hPiDiffDet hGammaDet
    hGammaDiffDet (fun Z hZ i hi hdi t ht x => lower_source_moment_on_pair
      (f := fun Z ω => (Z ω).regPi x (Pi.single i 1) t x) (hp.trans hpPi) (Nat.le_max_left _ _)
      (hZ₁.1.1 i x t ht.1).aemeasurable (hZ₂.1.1 i x t ht.1).aemeasurable
      (fun Z hZ => hPiAnn Z hZ i hi hdi t ht x) Z hZ)
    (fun i hi hdi t ht x => lower_source_moment
      ((hZ₁.1.1 i x t ht.1).sub (hZ₂.1.1 i x t ht.1)).aemeasurable (hp.trans hpPi)
      (Nat.le_max_left _ _) (hPiDiffAnn i hi hdi t ht x))
    (fun Z hZ i j hij hi hj x y => lower_source_moment_on_pair
      (f := fun Z ω => (Z ω).gammaMap y x (Pi.single i 1) j) (hp.trans hpPi) (Nat.le_max_left _ _)
      (hZ₁.1.2.1 i j x y).aemeasurable (hZ₂.1.2.1 i j x y).aemeasurable
      (fun Z hZ => hGammaAnn Z hZ i j hij hi hj x y) Z hZ)
    (fun i j hij hi hj x y => lower_source_moment
      ((hZ₁.1.2.1 i j x y).sub (hZ₂.1.2.1 i j x y)).aemeasurable (hp.trans hpPi)
      (Nat.le_max_left _ _) (hGammaDiffAnn i j hij hi hj x y))
  have hGamma := hGammaHalf Cbar P Z₁ Z₂ C ε hC hCbar hε hZ₁ hZ₂ hGammaDet hGammaDiffDet
    (fun Z hZ i j hij hi hj x y => lower_source_moment_on_pair
      (f := fun Z ω => (Z ω).gammaMap y x (Pi.single i 1) j) (hp.trans hpGamma)
      (Nat.le_max_right _ _) (hZ₁.1.2.1 i j x y).aemeasurable (hZ₂.1.2.1 i j x y).aemeasurable
      (fun Z hZ => hGammaAnn Z hZ i j hij hi hj x y) Z hZ)
    (fun i j hij hi hj x y => lower_source_moment
      ((hZ₁.1.2.1 i j x y).sub (hZ₂.1.2.1 i j x y)).aemeasurable (hp.trans hpGamma)
      (Nat.le_max_right _ _) (hGammaDiffAnn i j hij hi hj x y))
  exact modelNorm_moments_of_pi_gamma hp (hKPi Cbar) (hKGamma Cbar) hC
    (mul_nonneg hC (Real.rpow_nonneg hε θ)) hZ₁ hZ₂
    (fun Z hZ => (hPi.1 Z hZ).2) (fun Z hZ => (hGamma.1 Z hZ).2) hPi.2.2 hGamma.2.2

end RegularityStructures

end
