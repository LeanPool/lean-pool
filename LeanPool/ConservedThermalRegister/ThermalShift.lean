/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.ThermalOrigin

/-! # Thermal Shift -/

@[expose] public section
namespace C200.Physical
open Finset U3
open scoped ENNReal Topology
noncomputable section

/-- Real-valued normalized, untruncated Gibbs site mass. -/
def siteP (u T : ℝ) (n : ℤ) : ℝ :=
  boltzmann u T n / ∑' m, boltzmann u T m

/-- The actual real Gibbs mass agrees with the nonnegative model used for the ideal channel.
-/
theorem siteP_real (u : ℝ) {T : ℝ} (hT : 0 < T) (n : ℤ) :
    (thermalSite u T n).toReal = siteP u T n :=
  ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (partition_pos u hT).le)

/-- Moving a single binary-written site by one yields an exact two-step
likelihood-energy identity, independent of the offset. -/
theorem write_site_identity (u : ℝ) {T : ℝ} (hT : 0 < T) (n : ℤ) :
    (siteP u T (n - 1)) ^ 2 / siteP u T n = Real.exp (1 / T) * siteP u T (n - 2) :=
  by
  let Z := ∑' m, boltzmann u T m
  have z : Z ≠ 0 := (partition_pos u hT).ne'
  have b : boltzmann u T n ≠ 0 := (Real.exp_pos _).ne'
  change
    (boltzmann u T (n - 1) / Z) ^ 2 / (boltzmann u T n / Z) = _ * (boltzmann u T (n - 2) / Z)
  field_simp [z, b]
  unfold boltzmann
  push_cast
  simp only [sq, ← Real.exp_add]
  congr 1
  field_simp; ring

/-- Nonnegative version of the exact one-site identity, including a zero write. -/
theorem write_site_ratio (u : ℝ) {T : ℝ} (hT : 0 < T) (b : Bool) (n : ℤ) :
    (thermalSite u T (n - bit b)) ^ 2 / thermalSite u T n =
      ENNReal.ofReal (Real.exp ((bit b : ℝ) / T)) * thermalSite u T (n - 2 * bit b) :=
  by
  have pn (z) : 0 < thermalSite u T z := thermalSite_pos u hT z
  have fin (z) : thermalSite u T z ≠ ∞ := ENNReal.ofReal_ne_top
  apply
    (ENNReal.toReal_eq_toReal_iff'
        (ENNReal.div_ne_top (ENNReal.pow_ne_top (fin _)) (pn _).ne')
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fin _))).mp
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_mul, siteP_real u hT,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]
  cases b
  · have pos : 0 < siteP u T n := div_pos (Real.exp_pos _) (partition_pos u hT)
    simp [bit, sq, pos.ne']
  · simpa [bit] using write_site_identity u hT n

/-- Full-lattice product mass before a write, on the actual site configurations. -/
def gibbsProduct {m : ℕ} (u T : ℝ) (x : Fin m → ℤ) : ℝ≥0∞ :=
  ∏ i, thermalSite u T (x i)

/-- Exact chi-square factor of an arbitrary binary write before any hold.
For k written ones it is exp(k/T), i.e. exp(k/(2T)) for the L² density norm. -/
theorem write_density_factor (u : ℝ) {T : ℝ} (hT : 0 < T) {m : ℕ} (b : Fin m → Bool) :
    (∑' x : Fin m → ℤ,
        ((gibbsProduct u T (fun i => x i - bit (b i))) ^ 2 / gibbsProduct u T x)) =
      ∏ i, ENNReal.ofReal (Real.exp ((bit (b i) : ℝ) / T)) :=
  by
  classical
  have each (x : Fin m → ℤ) :
    ((gibbsProduct u T (fun i => x i - bit (b i))) ^ 2 / gibbsProduct u T x) =
      ∏ i, ((thermalSite u T (x i - bit (b i))) ^ 2 / thermalSite u T (x i)) :=
    by
    unfold gibbsProduct; rw [← prod_pow]
    exact
      (ENNReal.prod_div_distrib_of_ne_top (f := fun i =>
          thermalSite u T (x i - bit (b i)) ^ 2) (g := fun i => thermalSite u T (x i)) (s :=
          univ) (fun _ _ => ENNReal.ofReal_ne_top)).symm
  simp_rw [each]
  rw [product_tsum m (fun i n => (thermalSite u T (n - bit (b i))) ^ 2 / thermalSite u T n)]
  apply prod_congr rfl; intro i _
  simp only [write_site_ratio u hT, ENNReal.tsum_mul_left]
  have move : (∑' n : ℤ, thermalSite u T (n - 2 * bit (b i))) = 1 :=
    ((Equiv.subRight (2 * bit (b i))).tsum_eq (thermalSite u T)).trans (thermalSite_norm u hT)
  rw [move, mul_one]

end
end C200.Physical
