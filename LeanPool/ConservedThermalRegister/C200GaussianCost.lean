/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200TerminalCost
public import LeanPool.ConservedThermalRegister.GaussianLaw

/-! # Linear raw first moments for the manuscript's correlated thermal rows -/

@[expose] public section

namespace C200.Coding
open Real Filter Set Finset C200.Physical C200.Entropy.Pulse
open scoped Topology ENNReal
noncomputable section

/-- Norm-plus-one of an integer thermal coordinate. -/
def zsize (z : ℤ) :=
  ENNReal.ofReal (|(z : ℝ)| + 1)

/-- The same offset discrete Gaussian occurs in the physical and analytic modules,
and its full signed first absolute moment is finite at positive temperature. -/
theorem thermal_abs_first (u : ℝ) {T : ℝ} (hT : 0 < T) :
    (∑' z, thermalSite u T z * zsize z) ≠ ∞ :=
  by
  let α := 1 / (2 * T)
  have ha : 0 < α := by dsimp [α]; positivity
  have w : boltzmann u T = gWeight α u := by
    funext z; unfold boltzmann gWeight; congr 1
    dsimp [α]; ring
  have s := gaussian_first ha u
  have pos (z) : 0 ≤ gLaw α u z :=
    div_nonneg (Real.exp_pos _).le (gaussian_partition_pos ha u).le
  have e (z) : thermalSite u T z * zsize z = ENNReal.ofReal (gLaw α u z * (|(z : ℝ)| + 1)) :=
    by unfold thermalSite zsize; rw [w, ENNReal.ofReal_mul (pos z)]; rfl
  simp_rw [e];
  rw [←
    ENNReal.ofReal_tsum_of_nonneg (f := fun z => gLaw α u z * (|(z : ℝ)| + 1))
      (fun z => mul_nonneg (pos z) (by positivity)) s]
  exact ENNReal.ofReal_ne_top

/-- Independent raw coordinates may have different offsets or temperatures. The
actual expectation of a tested coordinate is its own one-site expectation. -/
theorem hetero_coordinate {X : Type*} (R : ℕ) (w : Fin R → X → ℝ≥0∞)
    (wn : ∀ j, ∑' x, w j x = 1) (i : Fin R) (g : X → ℝ≥0∞) :
    (∑' x : Fin R → X, (∏ j, w j (x j)) * g (x i)) = ∑' z, w i z * g z := by
  classical
  let Q (j : Fin R) (z : X) := if j = i then w j z * g z else w j z
  have pt (x : Fin R → X) : (∏ j, Q j (x j)) = (∏ j, w j (x j)) * g (x i) :=
    by
    have e (j) : Q j (x j) = w j (x j) * (if j = i then g (x j) else 1) := by
      by_cases c : j = i <;> simp [Q, c]
    simp_rw [e]; rw [prod_mul_distrib]; simp
  rw [← tsum_congr pt, raw_grid_factor R Q]
  have k (j) : (∑' z, Q j z) = (if j = i then ∑' z, w i z * g z else 1) := by
    by_cases e : j = i <;> simp [Q, e, wn]
  simp_rw [k]; simp

/-- Signed difference profile for each row. Selecting the same blank coordinate
in many pairs produces the shared-write experiment, not independent rows. -/
def signedRow {R q : ℕ} (left right : Fin q → Fin R) (j : Fin q) (x : Fin R → ℤ) : ℤ :=
  x (left j) - x (right j)

/-- The full Gaussian raw column has finite expected total signed cost jointly
for every chosen pair profile (including repeated shared coordinates). -/
theorem thermal_signed_moment (R q : ℕ) (u T : Fin R → ℝ) (hT : ∀ j, 0 < T j)
    (l r : Fin q → Fin R) :
    (∑' x : Fin R → ℤ,
        (∏ i, thermalSite (u i) (T i) (x i)) * ENNReal.ofReal (rawCost q (signedRow l r) x)) ≠
      ∞ :=
  by
  let w := fun i => thermalSite (u i) (T i)
  let W := fun x : Fin R → ℤ => ∏ i, w i (x i)
  have point (x : Fin R → ℤ) :
    ENNReal.ofReal (rawCost q (signedRow l r) x) ≤ ∑ j, (zsize (x (l j)) + zsize (x (r j))) :=
    by
    unfold rawCost
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    apply sum_le_sum; intro j _
    unfold zsize signedRow; rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Int.cast_sub]; linarith [abs_sub (x (l j) : ℝ) (x (r j) : ℝ)]
  have f (i : Fin R) : (∑' x : Fin R → ℤ, W x * zsize (x i)) ≠ ∞ :=
    by
    change (∑' x : Fin R → ℤ, (∏ j, w j (x j)) * zsize (x i)) ≠ ∞
    rw [hetero_coordinate R w (fun j => thermalSite_norm (u j) (hT j)) i]
    exact thermal_abs_first (u i) (hT i)
  have sw (x : Fin R → ℤ) :
    W x * ∑ j, (zsize (x (l j)) + zsize (x (r j))) =
      ∑ j, (W x * zsize (x (l j)) + W x * zsize (x (r j))) :=
    by rw [mul_sum]; simp only [mul_add]
  have k : (∑' x : Fin R → ℤ, W x * ∑ j, (zsize (x (l j)) + zsize (x (r j)))) ≠ ∞ :=
    by
    simp_rw [sw]
    rw [Summable.tsum_finsetSum (fun (_ : Fin q) _ => CompleteLattice.summable)]
    apply ENNReal.sum_ne_top.mpr; intro j _
    rw [tsum_add]; exact ENNReal.add_ne_top.mpr ⟨f (l j), f (r j)⟩
  exact ne_top_of_le_ne_top k (tsum_le_tsum (fun x => mul_le_mul_right (point x) (W x)))

end
end C200.Coding
