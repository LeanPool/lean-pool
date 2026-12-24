/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.Wiring01
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.FreeEnergyIdentity
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.CornerGaussian
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.CornerGamma
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.CornerProduct

/-! # Wiring02 -/

@[expose] public section

/-!
# Unconditional multilevel and corner identities

Direct assembly of the accepted cores for Z, `thm:multilevel-identity`
and `eq:one-corner-product-law`.
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY.BF

/-- The multilevel free-energy identity, including its integrability clauses;
Z, `thm:multilevel-identity`. -/
theorem multilevel_free_energy_identity :
    ∀ {β : PositiveReal} {n : ℕ+}
    (P : Measure (PolyModel β n.val)) [IsProbabilityMeasure P]
    (_hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val.val i) P)
    (_hind : iIndepFun (fun i M => M.val.val i) P)
    (φ : RealMollifier)
    {m : ℕ} (_hm : 0 < m)
    (y : Fin m → ℝ) (k : Fin m → Fin (n.val + 1))
    (f : BoundedGradientTest m),
    (∀ x, Integrable
      (fun M => f.val (Fvec M y k) * F M.val x 0) P) ∧
    Continuous (fun x => ∫ M,
      f.val (Fvec M y k) * F M.val x 0 ∂P) ∧
    (∀ x, (∀ j, k j = 0 → x ≠ y j) →
      (∀ j, Integrable (fun M =>
        testPartial f j (Fvec M y k) * κ M.val (k j) x (y j)) P) ∧
      HasDerivAt
        (fun u => ∫ M, f.val (Fvec M y k) * F M.val u 0 ∂P)
        (∑ j, ∫ M,
          testPartial f j (Fvec M y k) * κ M.val (k j) x (y j) ∂P) x) ∧
    (∀ x,
      (∀ ε : Scale, Integrable (fun M =>
        f.val (Fvecε M φ ε y k) *
          deriv (fun u => Fε M φ ε u 0) x) P) ∧
      (∀ j, Integrable (fun M =>
        testPartial f j (Fvec M y k) * κ M.val (k j) x (y j)) P) ∧
      Filter.Tendsto
        (fun ε => ∫ M,
          f.val (Fvecε M φ ε y k) *
            deriv (fun u => Fε M φ ε u 0) x ∂P)
        smoothingLimit
        (𝓝 (∑ j, ∫ M,
          testPartial f j (Fvec M y k) * κ M.val (k j) x (y j) ∂P))) := by
  exact multilevel_free_energy_identity_of_deps
    mollified_ibp pairing_kernel_limits

/-- The horizontal Gaussian Stein identity for the full corner test;
Z, `eq:global-Gaussian-Stein`. -/
theorem corner_gaussian_stein :
    ∀ {β : PositiveReal} {n : ℕ+}
    (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
    (_hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (_hind : iIndepFun (fun i M => M.val i) P)
    (x : DownRightPath n) {p q m : ℕ}
    (k : Fin p → Fin (n.val + 1)) (_hk : ∀ r, 0 < (k r).val)
    (s t : (r : Fin p) → horizontalInterval x (k r))
    (_hst : ∀ r, (s r).val < (t r).val)
    (ℓ : Fin q → Fin n.val) (_hℓ : Function.Injective ℓ)
    (_hℓ0 : ∀ r, 0 < (ℓ r).val)
    (a : Fin (m + 1) → ℝ) (_ha : StrictMono a)
    (_ha0 : a 0 = x.val 0) (f : FullCornerTest p q m) (j : Fin m),
    Integrable (fun M => X M a j * f.val (C M x k s t ℓ a)) P ∧
    Integrable (fun M => horizontalPartial f j (C M x k s t ℓ a)) P ∧
    (∫ M, X M a j * f.val (C M x k s t ℓ a) ∂P) =
      (a j.succ - a j.castSucc) *
        ∫ M, horizontalPartial f j (C M x k s t ℓ a) ∂P := by
  exact corner_gaussian_stein_of_deps
    multilevel_free_energy_identity

/-- The combined vertical Gamma Stein identity for the full corner test;
Z, `eq:corner-diagonal-identity` through `eq:first-jump-derivative`. -/
theorem corner_gamma_stein :
    ∀ {β : PositiveReal} {n : ℕ+}
    (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
    (_hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (_hind : iIndepFun (fun i M => M.val i) P)
    (x : DownRightPath n) {p q m : ℕ}
    (k : Fin p → Fin (n.val + 1)) (_hk : ∀ r, 0 < (k r).val)
    (s t : (r : Fin p) → horizontalInterval x (k r))
    (_hst : ∀ r, (s r).val < (t r).val)
    (ℓ : Fin q → Fin n.val) (_hℓ : Function.Injective ℓ)
    (_hℓ0 : ∀ r, 0 < (ℓ r).val)
    (a : Fin (m + 1) → ℝ) (_ha : StrictMono a)
    (_ha0 : a 0 = x.val 0) (f : FullCornerTest p q m),
    Integrable (fun M =>
      G M (x.val 0) 0 * verticalPartial f (C M x k s t ℓ a) +
        (β.val⁻¹ - G M (x.val 0) 0 / β.val ^ 2) *
          f.val (C M x k s t ℓ a)) P ∧
    (∫ M,
      G M (x.val 0) 0 * verticalPartial f (C M x k s t ℓ a) +
        (β.val⁻¹ - G M (x.val 0) 0 / β.val ^ 2) *
          f.val (C M x k s t ℓ a) ∂P) = 0 := by
  exact corner_gamma_stein_of_deps
    multilevel_free_energy_identity noise_ibp

/-- The upper variables, horizontal Gaussian mesh, and vertical Gamma ratio
have the corner product law; Z, `eq:one-corner-product-law`. -/
theorem corner_product_law :
    ∀ {β : PositiveReal} {n : ℕ+}
    (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
    (_hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (_hind : iIndepFun (fun i M => M.val i) P)
    (x : DownRightPath n) {p q m : ℕ}
    (k : Fin p → Fin (n.val + 1)) (_hk : ∀ r, 0 < (k r).val)
    (s t : (r : Fin p) → horizontalInterval x (k r))
    (_hst : ∀ r, (s r).val < (t r).val)
    (ℓ : Fin q → Fin n.val) (_hℓ : Function.Injective ℓ)
    (_hℓ0 : ∀ r, 0 < (ℓ r).val)
    (a : Fin (m + 1) → ℝ) (_ha : StrictMono a)
    (_ha0 : a 0 = x.val 0),
    HasLaw
      (fun M => (U M x k s t ℓ, (X M a, G M (x.val 0) 0)))
      ((P.map (fun M => U M x k s t ℓ)).prod
        ((Measure.pi (fun j : Fin m =>
          gaussianReal 0
            ⟨a j.succ - a j.castSucc,
              (sub_pos.mpr (_ha j.castSucc_lt_succ)).le⟩)).prod
          (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹))) P := by
  exact corner_product_law_of_deps
    corner_gaussian_stein corner_gamma_stein

end PathLaws.StationaryOCY.BF

end
