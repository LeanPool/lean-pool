/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.CutoffDomain

/-! # Cutoff notation -/

@[expose] public section

/-!
# Guarded cutoff notation for the multilevel Burke calculation

The absolute terminal cutoff in pinned ZH-E6 §4 is applied to the
mollified model. Starts remain in the specified compact interval.
The logarithm uses the positive partition constructed in `CutoffDomain`,
and the covariance and first-jump integrals use its probability law.
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOCY.BF

/-- The positive mollified partition with absolute terminal cutoff;
pinned ZH-E6 §4, Z, `eq:mollified-polymer`. -/
noncomputable def Z_L {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A)
    (k : Fin (n + 1)) : PositiveReal :=
  cutoffPartition (smoothedModel M φ ε) A χ hχ L u k

/-- The cutoff free energy on its proved positive integral domain;
pinned ZH-E6 §4, Z, `eq:mollified-polymer`. -/
noncomputable def F_L {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A)
    (k : Fin (n + 1)) : ℝ := β.val⁻¹ * Real.log (Z_L M φ ε A χ hχ L u k).val

/-- The cutoff quenched law on its proved integral domain;
pinned ZH-E6 §4, Z, `eq:mollified-polymer`. -/
noncomputable def Q_L {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A)
    (k : Fin (n + 1)) : Measure (JumpTimes (n - k.val)) :=
  cutoffQ (smoothedModel M φ ε) A χ hχ L u k

/-- The cutoff marked vector with guarded starts;
pinned ZH-E6 §4, Z, `lem:mollified-ibp`. -/
noncomputable def Fvec_L {β : PositiveReal} {n m : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (y : Fin m → Icc (-(A : ℝ)) A)
    (k : Fin m → Fin (n + 1)) : Fin m → ℝ :=
  fun j => F_L M φ ε A χ hχ L (y j) (k j)

/-- The cutoff quenched law is a probability measure;
pinned ZH-E6 §4, normalization of the cutoff law. -/
theorem Q_L_probability {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A)
    (k : Fin (n + 1)) : IsProbabilityMeasure (Q_L M φ ε A χ hχ L u k) :=
  (cutoff_probability (smoothedModel M φ ε) A χ hχ L u k).2.2

/-- The covariance kernel with a bounded measurable primitive and both
replicas cut off; pinned ZH-E6 §4, Z, `eq:covariance-kernel`. -/
noncomputable def cutoffKernel {β : PositiveReal} {n : ℕ}
    (M : Model β n) (ψ : Primitive)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (k : Fin (n + 1))
    (x y : Icc (-(A : ℝ)) A) : ℝ :=
  ∫ z, pairingIntegrand ψ.val k x.val y.val z
    ∂(cutoffQ M A χ hχ L y k).prod (cutoffQ M A χ hχ L x 0)

/-- The literal cutoff covariance formula has no downstream integrability
premise; pinned ZH-E6 §4, Z, `eq:covariance-kernel`. -/
theorem cutoff_kernel_spec {β : PositiveReal} {n : ℕ}
    (M : Model β n) (ψ : Primitive)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (k : Fin (n + 1))
    (x y : Icc (-(A : ℝ)) A) :
    Integrable (pairingIntegrand ψ.val k x.val y.val)
      ((cutoffQ M A χ hχ L y k).prod (cutoffQ M A χ hχ L x 0)) ∧
    cutoffKernel M ψ A χ hχ L k x y =
      ∫ z, pairingIntegrand ψ.val k x.val y.val z
        ∂(cutoffQ M A χ hχ L y k).prod (cutoffQ M A χ hχ L x 0) := by
  exact ⟨@pairing_integrable n ψ k x.val y.val
    (cutoffQ M A χ hχ L y k) (cutoffQ M A χ hχ L x 0)
    (cutoff_probability M A χ hχ L y k).2.2
    (cutoff_probability M A χ hχ L x 0).2.2, rfl⟩

/-- The cutoff mollified covariance kernel;
pinned ZH-E6 §4, Z, `eq:covariance-kernel`. -/
noncomputable def K_L {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (k : Fin (n + 1))
    (x y : Icc (-(A : ℝ)) A) : ℝ :=
  cutoffKernel (smoothedModel M φ ε) (primitiveε φ ε) A χ hχ L k x y

/-- The mollified cutoff covariance kernel is its integrable literal formula;
pinned ZH-E6 §4, Z, `eq:covariance-kernel`. -/
theorem kernel_L_spec {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (k : Fin (n + 1))
    (x y : Icc (-(A : ℝ)) A) :
    Integrable (pairingIntegrand (primitiveε φ ε).val k x.val y.val)
      ((Q_L M φ ε A χ hχ L y k).prod (Q_L M φ ε A χ hχ L x 0)) ∧
    K_L M φ ε A χ hχ L k x y =
      ∫ z, pairingIntegrand (primitiveε φ ε).val k x.val y.val z
        ∂(Q_L M φ ε A χ hχ L y k).prod (Q_L M φ ε A χ hχ L x 0) :=
  cutoff_kernel_spec (smoothedModel M φ ε) (primitiveε φ ε) A χ hχ L k x y

/-- The first-jump noise contraction under the cutoff law;
pinned ZH-E6 §4, Z, `eq:white-noise-kernel`. -/
noncomputable def cutoffNoiseKernel {β : PositiveReal} {n : ℕ+}
    (M : Model β n.val) (ψ : Primitive)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (x y : Icc (-(A : ℝ)) A) : ℝ :=
  ∫ γ, noiseIntegrand ψ.val x.val y.val γ ∂cutoffQ M A χ hχ L y 0

/-- The cutoff first-jump kernel has an integrable literal formula;
pinned ZH-E6 §4, Z, `eq:white-noise-kernel`. -/
theorem cutoff_noise_kernel_spec {β : PositiveReal} {n : ℕ+}
    (M : Model β n.val) (ψ : Primitive)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (x y : Icc (-(A : ℝ)) A) :
    Integrable (noiseIntegrand ψ.val x.val y.val) (cutoffQ M A χ hχ L y 0) ∧
    cutoffNoiseKernel M ψ A χ hχ L x y =
      ∫ γ, noiseIntegrand ψ.val x.val y.val γ ∂cutoffQ M A χ hχ L y 0 := by
  exact ⟨@noise_integrable n ψ x.val y.val (cutoffQ M A χ hχ L y 0)
    (cutoff_probability M A χ hχ L y 0).2.2, rfl⟩

/-- The mollified first-jump kernel under the cutoff quenched law;
pinned ZH-E6 §4, Z, `eq:white-noise-kernel`. -/
noncomputable def J_L {β : PositiveReal} {n : ℕ+}
    (M : PolyModel β n.val) (φ : RealMollifier) (ε : Scale)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (x y : Icc (-(A : ℝ)) A) : ℝ :=
  cutoffNoiseKernel (smoothedModel M φ ε) (primitiveε φ ε) A χ hχ L x y

/-- The mollified cutoff first-jump kernel is integrable;
pinned ZH-E6 §4, Z, `eq:white-noise-kernel`. -/
theorem noise_kernel_L_spec {β : PositiveReal} {n : ℕ+}
    (M : PolyModel β n.val) (φ : RealMollifier) (ε : Scale)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (x y : Icc (-(A : ℝ)) A) :
    Integrable (noiseIntegrand (primitiveε φ ε).val x.val y.val)
      (Q_L M φ ε A χ hχ L y 0) ∧
    J_L M φ ε A χ hχ L x y =
      ∫ γ, noiseIntegrand (primitiveε φ ε).val x.val y.val γ
        ∂Q_L M φ ε A χ hχ L y 0 :=
  cutoff_noise_kernel_spec (smoothedModel M φ ε) (primitiveε φ ε) A χ hχ L x y

/-- Terminal cutoff free energies equal the uncut mollified free energies;
pinned ZH-E6 §4, Z, `eq:top`. -/
theorem F_L_terminal {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A) :
    F_L M φ ε A χ hχ L u (Fin.last n) = Fε M φ ε u.val (Fin.last n) := by
  unfold F_L Z_L
  rw [cutoff_partition_terminal (smoothedModel M φ ε) A χ hχ L u]
  rfl

/-- Terminal cutoff quenched laws equal the uncut mollified laws;
pinned ZH-E6 §4, Z, `eq:top`. -/
theorem Q_L_terminal {β : PositiveReal} {n : ℕ}
    (M : PolyModel β n) (φ : RealMollifier) (ε : Scale)
    (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A) :
    Q_L M φ ε A χ hχ L u (Fin.last n) = Qε M φ ε u.val (Fin.last n) :=
  cutoff_Q_terminal (smoothedModel M φ ε) A χ hχ L u

end PathLaws.StationaryOCY.BF
