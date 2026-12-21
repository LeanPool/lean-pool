/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.SpatialDerivative
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.SpatialMoments
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.LocalizedIBP
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.MixedSign
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.ExpectedDerivative
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.MollifiedIBP
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.PairingMoments

/-! # Wiring01 -/

@[expose] public section

/-!
# Unconditional mollified and pairing identities

Direct assembly of the accepted cores for Z, `lem:mollified-ibp`
and `lem:covariance-kernel-limit`.
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY.BF

/-- The spatial integration by parts identity after cutoff removal;
Z, `lem:mollified-ibp`. -/
theorem mollified_ibp :
    ∀ {β : PositiveReal} {n : ℕ+}
    (P : Measure (PolyModel β n.val)) [IsProbabilityMeasure P]
    (_hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val.val i) P)
    (_hind : iIndepFun (fun i M => M.val.val i) P)
    (φ : RealMollifier) (ε : Scale)
    {m : ℕ} (_hm : 0 < m)
    (y : Fin m → ℝ) (k : Fin m → Fin (n.val + 1))
    (f : BoundedGradientTest m) (x : ℝ),
    let T := fun M => f.val (Fvecε M φ ε y k)
    (∀ u, Integrable (fun M => T M * Fε M φ ε u 0) P) ∧
    Integrable (fun M => T M *
      deriv (fun u => Fε M φ ε u 0) x) P ∧
    (∀ j, Integrable (fun M =>
      testPartial f j (Fvecε M φ ε y k) *
        Kε M φ ε (k j) x (y j)) P) ∧
    HasDerivAt
      (fun u => ∫ M, T M * Fε M φ ε u 0 ∂P)
      (∑ j, ∫ M, testPartial f j (Fvecε M φ ε y k) *
        Kε M φ ε (k j) x (y j) ∂P) x ∧
    (∫ M, T M * deriv (fun u => Fε M φ ε u 0) x ∂P) =
      ∑ j, ∫ M, testPartial f j (Fvecε M φ ε y k) *
        Kε M φ ε (k j) x (y j) ∂P := by
  exact mollified_ibp_of_deps
    mollified_spatial_derivative cutoff_moment_majorant localized_ibp

/-- The level-zero noise identity after cutoff removal;
Z, `eq:white-noise-kernel` and `lem:mollified-ibp`. -/
theorem noise_ibp :
    ∀ {β : PositiveReal} {n : ℕ+}
    (P : Measure (PolyModel β n.val)) [IsProbabilityMeasure P]
    (_hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val.val i) P)
    (_hind : iIndepFun (fun i M => M.val.val i) P)
    (φ : RealMollifier) (ε : Scale)
    {m : ℕ} (_hm : 0 < m)
    (y : Fin m → ℝ) (k : Fin m → Fin (n.val + 1))
    (f : BoundedGradientTest m) (x : ℝ),
    Integrable (fun M => noiseε M φ ε 0 x *
      f.val (Fvecε M φ ε y k)) P ∧
    (∀ j, Integrable (fun M =>
      testPartial f j (Fvecε M φ ε y k) *
        (if k j = 0 then Jε M φ ε x (y j) else 0)) P) ∧
    (∫ M, noiseε M φ ε 0 x * f.val (Fvecε M φ ε y k) ∂P) =
      ∑ j, ∫ M, testPartial f j (Fvecε M φ ε y k) *
        (if k j = 0 then Jε M φ ε x (y j) else 0) ∂P := by
  exact noise_ibp_of_deps
    mollified_spatial_derivative cutoff_moment_majorant localized_noise_ibp

/-- The covariance kernels converge off the marked point and on the diagonal;
Z, `lem:covariance-kernel-limit`. -/
theorem pairing_kernel_limits :
    ∀ {β : PositiveReal} {n : ℕ+}
    (P : Measure (PolyModel β n.val)) [IsProbabilityMeasure P]
    (φ : RealMollifier) (k : Fin (n.val + 1))
    (p : ℝ) (_hp : 0 < p),
    (∀ (y : ℝ) (J : Set ℝ), IsCompact J → y ∉ J →
      (∀ M : PolyModel β n.val, TendstoUniformlyOn
        (fun ε x => Kε M φ ε k x y)
        (fun x => κ M.val k x y) smoothingLimit J) ∧
      (∀ ε, AEMeasurable (fun M => offError M φ ε k y J ^ p) P ∧
        (∫⁻ M, offError M φ ε k y J ^ p ∂P) < ∞) ∧
      Filter.Tendsto
        (fun ε => ∫⁻ M, offError M φ ε k y J ^ p ∂P)
        smoothingLimit (𝓝 0)) ∧
    (∀ J : Set ℝ, IsCompact J →
      (∀ M : PolyModel β n.val, TendstoUniformlyOn
        (fun ε x => Kε M φ ε k x x)
        (fun x => κ M.val k x x) smoothingLimit J) ∧
      (∀ ε, AEMeasurable (fun M => diagonalError M φ ε k J ^ p) P ∧
        (∫⁻ M, diagonalError M φ ε k J ^ p ∂P) < ∞) ∧
      Filter.Tendsto
        (fun ε => ∫⁻ M, diagonalError M φ ε k J ^ p ∂P)
        smoothingLimit (𝓝 0)) := by
  exact pairing_kernel_limits_of_deps
    sign_pairing_identity

end PathLaws.StationaryOCY.BF

end
