/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
public import LeanPool.SolaUnique.Library.Sobolev.Product.Local
public import LeanPool.SolaUnique.Library.Sobolev.Product.CompactSupport
public import LeanPool.SolaUnique.Library.Sobolev.Product.Multiplier
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import LeanPool.SolaUnique.Library.Common.Mollification
public import LeanPool.SolaUnique.Library.Common.Potential.LevelEnergy

/-!
# The upper-level Caccioppoli inequality

`upperLevel_energy_le`: for `2 < p < n` and `κ ≥ 1`, the constant
`A = 2 p κ (2 p κ)^(p - 1) = (2 p κ)^p` works: for every open `Q`, every field `b` with
`StructureOn Q p ν (κ ν) b`, every weak subsolution `(v, G)` in `Q`, every level `k` and every
nonnegative smooth `η` with compact support in `Q`,
`∫_Q η^p |1_{v > k} G|^p ≤ A ∫_Q (v - k)₊^p |Dη|^p`.

Route.
1. `(v - k)₊` is a local `W^{1,p}` jet with gradient `1_{v > k} G` (`PLaplace.posPart_locJet`: the
Lipschitz chain rule `lipschitz_comp_locJet`; the derivative of `t ↦ (t - k)₊` vanishes at `k`,
   `PLaplace.deriv_shifted_posPart`).
2. `θ = η^p` is `C¹` with compact support in `Q` (`p > 1`). The weak-gradient identity extends from
   smooth to `C¹` tests by mollifying the test (`PLaplace.integral_mul_fderiv_of_contDiff_one`, with
   dominated convergence `U2_tendsto_setIntegral_mul_mollify`), which gives the product rule
   `D(θ (v - k)₊) = θ 1_{v > k} G + (v - k)₊ Dθ` (`PLaplace.hasWeakGradient_contDiffOne_mul`).
3. The weak sign extends to nonnegative tests `ψ` vanishing off a compact subset of `Q` with weak
   gradient in `Lᵖ` (`PLaplace.integral_dot_nonpos_of_jet`, stated for any flux `B` with the weak
   sign
   and `B ∈ L^{p'}` on compact sets; the supersolution sign is
   `PLaplace.integral_dot_nonneg_of_jet`,
   by `B ↦ -B`): mollify `ψ` with
   nonnegative kernels; the gradients of the mollifications are the mollifications of the gradient
   (`U2_fderiv_mollify`) and converge in `Lᵖ` (`U2_tendsto_mollify`), and Hölder
   (`PLaplace.eLpNorm_dot_le`) passes to the limit. The flux `b(x, G)` is a.e. strongly measurable
   (`PLaplace.aestronglyMeasurable_flux_of_aeContinuous`, Carathéodory) and in `L^{p'}` on compact
   sets by growth.
4. Coercivity, growth, Cauchy–Schwarz (`PLaplace.abs_dot_le`) and the Young-type bound
   `a^(p-1) y ≤ a^p / M + M^(p-1) y^p` with `M = 2 p κ` (`PLaplace.young_div`) give, a.e. in `Q`,
   `ν η^p |1_{v>k} G|^p ≤ 2 b(x, G) · D(θ (v - k)₊) + ν A (v - k)₊^p |Dη|^p`; both sides are
   integrable, and integrating and dividing by `ν > 0` gives the claim.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Positive

section U2Helpers

open Metric
open scoped Convolution ENNReal NNReal

/-! ### Mollification -/

/-- A sequence of bump functions with outer radii below `δ` tending to `0`. -/
theorem U2_exists_bumps {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℕ → ContDiffBump (0 : Fin n → ℝ),
      Tendsto (fun j => (ρ j).rOut) atTop (𝓝 0) ∧ ∀ j, (ρ j).rOut < δ := by
  have hε : ∀ j : ℕ, 0 < δ / ((j : ℝ) + 2) := fun j => by positivity
  refine ⟨fun j => ⟨δ / ((j : ℝ) + 2) / 2, δ / ((j : ℝ) + 2), half_pos (hε j),
    half_lt_self (hε j)⟩, ?_, fun j => ?_⟩
  · exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  · change δ / ((j : ℝ) + 2) < δ
    rw [div_lt_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith

end U2Helpers

/-- The upper-level Caccioppoli inequality: for `2 < p < n` and `κ ≥ 1` there is `A > 0` such
that for every structural field, weak subsolution `(v, G)` in `Q`, level `k` and nonnegative
smooth `η` with compact support in `Q`,
`∫_Q η^p |1_{v > k} G|^p ≤ A ∫_Q (v - k)₊^p |Dη|^p`. -/
theorem upperLevel_energy_le (n : ℕ) (p κ : ℝ) (hp : 2 < p ∧ p < (n : ℝ)) (hκ : 1 ≤ κ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ), 0 < ν →
      StructureOn Q p ν (κ * ν) b →
      ∀ (v : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)), IsSubsolution Q p b v G →
      ∀ (k : ℝ) (η : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ (Q : Set (Fin n → ℝ)) → (∀ x, 0 ≤ η x) →
        (∫ x in (Q : Set (Fin n → ℝ)), η x ^ p * len (if k < v x then G x else 0) ^ p) ≤
          A * ∫ x in (Q : Set (Fin n → ℝ)),
            max (v x - k) 0 ^ p * len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p :=
  PLaplace.upperLevel_energy_le n p κ hp hκ

end PLaplace.Positive

end
