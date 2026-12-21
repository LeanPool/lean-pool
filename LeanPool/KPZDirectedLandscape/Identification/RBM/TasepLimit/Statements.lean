/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Defs
public import LeanPool.KPZDirectedLandscape.Fredholm.Core.Defs
public import LeanPool.KPZDirectedLandscape.TASEP.Law.Defs
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import Mathlib.Probability.Independence.Basic

/-!
# The statements M2a, M2b, M2 (NQR (1.2), Thm 5.1, Thm 2.1)

Exact target statements of the finite-`N` RBM formula, as `Prop`s (the PK4 memo's designs,
`identification/ledger/NQR-FORMULA-ROUTE.md` §3, with the kernels of `TasepLimit.Defs`).
The environment is a family `W : ℤ → Ω → C(ℝ, ℝ)` of independent two-sided standard Brownian
motions (DOV's `IsTwoSidedBrownianReal`); only the rows `1, …, n` enter `rbmPosition`.

* **M2a** (route T, NQR (1.2), [GS15]): `κ`-TASEP from `y_κ(ℓ) = ⌊√κ X₀(ℓ+1)⌋ − ℓ` at time `κt`,
  centred by `κt` and scaled by `√κ`, has gap probabilities converging to those of RBM. TASEP
  label `ℓ` is RBM particle `ℓ + 1`. In law, `κ^{−1/2}(P(κs) − κs)` becomes a Brownian motion
  `B`, and the TASEP min-plus formula becomes `min_ℓ (X₀(ℓ) + min_paths Σ B-increments)`, which
  is `rbmPosition` for the rows `W = −B`.
* **M2b** (NQR Thm 5.1): `P(X_t(n_j) > a_j ∀ j) = det(I − bar(χ)_a K bar(χ)_a)` with the
biorthogonal
  kernel; the admissibility certificate is part of the statement.
* **M2** (NQR Thm 2.1): the same with `≥` and the hitting kernel (2.2).

All three are stated for nonincreasing data `X₀(1) ≥ X₀(2) ≥ ⋯` (NQR allow ties: their RBM is
defined by (1.1)).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace KPZIdentification.RBM.TasepLimit

open KPZDirectedLandscape

universe u

/-- **M2a** (NQR (1.2)): the low-density limit of TASEP gap probabilities is RBM's. -/
def TasepGapTendstoRbm : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℤ → Ω → C(ℝ, ℝ)), (∀ j, PathLaws.IsTwoSidedBrownianReal (W j) μ) →
    iIndepFun W μ →
    ∀ (X0 : ℕ → ℝ) (hX0 : ∀ i j, 1 ≤ i → i ≤ j → X0 j ≤ X0 i) {t : ℝ} (ht : 0 < t)
      {N m : ℕ} (n : Fin m → Fin N), StrictMono n → ∀ a : Fin m → ℝ,
    Tendsto (fun κ : ℕ => (TASEP.law ⟨(κ : ℝ) * t, by positivity⟩
        (tasepLowDensityConfig X0 hX0 N κ)).real
          {x | ∀ i, (κ : ℝ) * t + Real.sqrt κ * a i < (x.val (n i) : ℝ)}) atTop
      (𝓝 (μ.real {ω | ∀ i, a i < rbmPosition (fun j => W j ω) X0 ht.le ((n i : ℕ) + 1)}))

/-- **M2b** (NQR Thm 5.1): the RBM gap probability is the Fredholm determinant of the
biorthogonal kernel. -/
def RbmGapBiorthogonal : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℤ → Ω → C(ℝ, ℝ)), (∀ j, PathLaws.IsTwoSidedBrownianReal (W j) μ) →
    iIndepFun W μ →
    ∀ (X0 : ℕ → ℝ), (∀ i j, 1 ≤ i → i ≤ j → X0 j ≤ X0 i) → ∀ {t : ℝ} (ht : 0 < t)
      {m : ℕ} (n : Fin m → ℕ), StrictMono n → (∀ i, 1 ≤ n i) → ∀ a : Fin m → ℝ,
    ∃ h : Fredholm.IsAdmissible (rbmGapMeasure a) (rbmBiorthogonalKernel X0 t n),
      μ.real {ω | ∀ i, a i < rbmPosition (fun j => W j ω) X0 ht.le (n i)} =
        Fredholm.detOneSub (⟨_, h⟩ : Fredholm.Kernel ℝ (rbmGapMeasure a))

/-- **M2** (NQR Thm 2.1): the RBM gap probability (non-strict thresholds) is the Fredholm
determinant of the hitting kernel (2.2). -/
def RbmGapHitting : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℤ → Ω → C(ℝ, ℝ)), (∀ j, PathLaws.IsTwoSidedBrownianReal (W j) μ) →
    iIndepFun W μ →
    ∀ (X0 : ℕ → ℝ), (∀ i j, 1 ≤ i → i ≤ j → X0 j ≤ X0 i) → ∀ {t : ℝ} (ht : 0 < t)
      {m : ℕ} (n : Fin m → ℕ), StrictMono n → (∀ i, 1 ≤ n i) → ∀ a : Fin m → ℝ,
    ∃ h : Fredholm.IsAdmissible (rbmGapMeasure a) (rbmHitKernel X0 t n),
      μ.real {ω | ∀ i, a i ≤ rbmPosition (fun j => W j ω) X0 ht.le (n i)} =
        Fredholm.detOneSub (⟨_, h⟩ : Fredholm.Kernel ℝ (rbmGapMeasure a))

end KPZIdentification.RBM.TasepLimit

end
