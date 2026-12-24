/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200EnergyDrop

/-! # Lazy Dissipation -/

@[expose] public section
noncomputable section
open scoped ENNReal NNReal
namespace C200.Physical.Jump
variable {X : Type*}

/-- Give each genuine jump attempt an independent half chance of being a
dummy tick. Doubling the attempt clock recovers the same physical rates. -/
def lazyK (K : X → PMF X) (x : X) : PMF X :=
  ⟨fun y => (2 : ℝ≥0∞)⁻¹ * PMF.pure x y + 2⁻¹ * K x y,
    by
    apply CompleteLattice.summable.hasSum_iff.mpr
    rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    simp only [PMF.tsum_coe, mul_one]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩

/-- Exact expectation of a lazy tick. -/
theorem lazy_test (K : X → PMF X) (h : X → ℝ≥0∞) (x : X) :
    2 * eavg (lazyK K x) h = h x + eavg (K x) h := by
  classical
  change 2 * (∑' y, ((2 : ℝ≥0∞)⁻¹ * PMF.pure x y + 2⁻¹ * K x y) * h y) = _
  simp only [add_mul, tsum_add, mul_assoc, ENNReal.tsum_mul_left, PMF.pure_apply, ite_mul,
    one_mul, zero_mul, tsum_ite_eq, eavg]
  rw [← mul_add, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- Laziness retains the exact invariant measure. -/
theorem lazy_stationary (p : PMF X) (K : X → PMF X) (sta : ∀ y, (∑' x, p x * K x y) = p y)
    (y : X) : (∑' x, p x * lazyK K x y) = p y := by
  classical
  change (∑' x, p x * ((2 : ℝ≥0∞)⁻¹ * PMF.pure x y + 2⁻¹ * K x y)) = _
  simp only [mul_add, mul_left_comm (p _) (2⁻¹ : ℝ≥0∞), tsum_add, ENNReal.tsum_mul_left,
    PMF.pure_apply, mul_ite, mul_one, mul_zero, tsum_ite_eq', sta]
  rw [mul_comm (p y) (2⁻¹ : ℝ≥0∞), ← add_mul, ← two_mul,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- Native one-tick dissipation: four times the equilibrium second moment after
one lazy tick plus the *non-lazy* jump energy is at most its initial value
times four. This is a consequence of Jensen and stationarity, not an assumed
Dirichlet-flow identity. -/
theorem lazy_dissipate (p : PMF X) (K : X → PMF X) (sta : ∀ y, (∑' x, p x * K x y) = p y)
    (h : X → ℝ≥0∞) (hb : ∀ x, h x ≤ 1) :
    4 * eavg p (fun x => eavg (lazyK K x) h ^ 2) + jumpEnergy p K (fun x => (h x).toReal) ≤
      4 * eavg p (fun x => h x ^ 2) :=
  by
  let M := eavg p (fun x => h x ^ 2)
  let A := eavg p (fun x => h x * eavg (K x) h)
  let E := jumpEnergy p K (fun x => (h x).toReal)
  have local' (x : X) :
    4 * eavg (lazyK K x) h ^ 2 ≤
      (h x ^ 2 + 2 * (h x * eavg (K x) h)) + eavg (K x) (fun y => h y ^ 2) :=
    by
    calc
      _ = (2 * eavg (lazyK K x) h) ^ 2 := by ring
      _ = (h x ^ 2 + 2 * (h x * eavg (K x) h)) + eavg (K x) h ^ 2 := by rw [lazy_test]; ring
      _ ≤ _ := add_le_add_right (eavg_square _ _ (K x).tsum_coe hb) _
  have h1 : 4 * eavg p (fun x => eavg (lazyK K x) h ^ 2) ≤ (M + 2 * A) + M :=
    by
    rw [← E_smul]
    calc
      _ ≤ eavg p _ := tsum_le_tsum fun x => mul_le_mul_right (local' x) _
      _ = _ := by rw [E_add, E_add, E_smul, E_stationary p K sta]
  have h2 : E + 2 * A = 2 * M := jump_lag p K sta h hb
  calc
    _ ≤ ((M + 2 * A) + M) + E := add_le_add_left h1 _
    _ = (E + 2 * A) + 2 * M := by ring
    _ = _ := by rw [h2]; ring

end C200.Physical.Jump
