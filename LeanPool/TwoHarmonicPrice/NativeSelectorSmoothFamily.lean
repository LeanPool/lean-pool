/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorThinPatches
public import LeanPool.TwoHarmonicPrice.NativeSelectorIntegrals

/-! One smooth family for the path construction and the coefficient estimates. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped NNReal BoundedContinuousFunction Topology

namespace C201.AppendixB.Selector
open SpeedChange.OneSided

open scoped ContDiff
open Patches

/-- Positive weight chart, and the individual densities before any selector is added. -/
structure Cells (ι T : Type*) [Fintype ι] [TopologicalSpace T] where
  /-- The bounded continuous density assigned to each cell. -/
  d : ι → T →ᵇ ℝ
  /-- The nonnegative cell weights as a function of the planar parameter. -/
  w : Plane → ι → ℝ≥0
  hw : Continuous w
  mw : ∀ p, ∑ i, (w p i : ℝ) = 1
  /-- A common positive lower bound for the cell densities. -/
  lo : ℝ
  hl : 0 < lo
  hd : ∀ i y, lo ≤ d i y
  /-- A common positive lower bound for the cell mixture weights. -/
  floor : ℝ
  hp : 0 < floor
  hwlo : ∀ p i, floor ≤ w p i

namespace Cells
variable {ι κ n T : Type*} [Fintype ι] [Nonempty ι] [TopologicalSpace T] (D : Cells ι T)

/-- Builds the stationary blend using the normalized patch rates at scale k. -/
def blend (k : ℕ) : Blend ι T where
  d := D.d
  w := D.w
  hw := D.hw
  mw := D.mw
  lo := D.lo
  hl := D.hl
  hd := D.hd
  floor := D.floor
  hp := D.hp
  a := rate k
  ha := rate_nonneg k
  ma := rate_mass k
  cover p
    s := by
    calc
      _ = D.floor * ∑ i : ι, patch k i s := by rw [patch_sum, mul_one]
      _ ≤ _ := by
        rw [Finset.mul_sum]
        exact
          Finset.sum_le_sum fun i _ =>
            mul_le_mul (D.hwlo p i) (rate_ge k i s) (patch_nonneg k i s) (D.w p i).coe_nonneg

variable [Fintype n] [Fintype κ] [AddCommGroup T] [IsTopologicalAddGroup T] (J : ι → n → ℝ)
  (σ : ι → κ → n → ℝ) (q : (n → ℝ) →+ T) (smooth : ∀ i, ContDiff ℝ ∞ (fun y => D.d i (q y)))

/-- Covariance convention of the actual clocked noise blocks. -/
def blockA (i : ι) : Matrix n n ℝ :=
  Matrix.of fun r s => (∑ j, σ i j r * σ i j s) / 2

variable (ell : ∀ i, (blockA σ i).PosDef)

/-- Packages the periodic cell data, Brownian matrices, and selector diffusivity. -/
def coefficients (k : ℕ) (p : Plane) {γ : ℝ} (hγ : 0 < γ) : SelectorData ι n
    where
  weight i := (D.w p i : ℝ)
  patch i s := patch k i (s : SelectorCircle)
  rho i y := D.d i (q y)
  A := blockA σ
  J := J
  gamma := γ
  weight_pos i := D.hp.trans_le (D.hwlo p i)
  weight_sum := D.mw p
  patch_nonneg i s := patch_nonneg k i _
  patch_sum s := patch_sum k _
  patch_periodic i
    s := by
    dsimp only
    rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  patch_smooth := patch_smooth k
  patch_mean_pos i := (weight_pos k i).trans_eq (interval_weight k i).symm
  rho_pos i y := D.hl.trans_le (D.hd i (q y))
  rho_smooth := smooth
  A_posDef := ell
  gamma_pos := hγ

omit [IsTopologicalAddGroup T] in
theorem coefficient_rate (k : ℕ) (p : Plane) {γ : ℝ} (hγ : 0 < γ) (i : ι) (s : ℝ) :
    (D.coefficients J σ q smooth ell k p hγ).c i s =
      (D.w p i : ℝ) * (D.blend k).a i (s : SelectorCircle) := by
  change
    ((D.w p i : ℝ) / (∫ x in (0 : ℝ)..1, patch k i (x : SelectorCircle))) *
        patch k i (s : SelectorCircle) =
      (D.w p i : ℝ) * (patch k i (s : SelectorCircle) / weight k i)
  rw [interval_weight]
  ring

omit [IsTopologicalAddGroup T] in
theorem literal_density (k : ℕ) (p : Plane) {γ : ℝ} (hγ : 0 < γ) (y : n → ℝ) (s : ℝ)
    (b : ScalarBrownianPath) (B : BlockNoise ι κ) :
    (D.coefficients J σ q smooth ell k p hγ).density (y, s) =
      (D.blend k).density κ ((γ, p), q y, ((s : SelectorCircle), b), B) := by
  unfold SelectorData.density
  simp_rw [D.coefficient_rate J σ q smooth ell k p hγ]
  rfl

end Cells
end C201.AppendixB.Selector
