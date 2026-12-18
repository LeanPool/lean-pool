/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed LeanDarkMatterDerivation. -/
module

public import LeanPool.C19ClockBias.StaticProjection

/-! # Exact forward energy on the weak family -/

@[expose] public section

noncomputable section
namespace Dent.Transient
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Filter
open Dent.Dynamic (inside inc outer)

open Stage2 (nativeEnergy)

/-- Full forward site energy for two consecutive native layers. -/
def energy (x y : Slice) (i : Site) := nativeEnergy (native x) (native y) i

theorem energy_split (x y : Slice) (i : Site) : energy x y i =
    (wt (y.p i - x.p i) + wt (y.c i - x.c i))/(2*(1/19 : ℝ)^2) +
    ((wt (x.c i)-361)^6/(4*19^8) + wt (x.c i)*wt (x.p i)/2 + wt (x.p i)^2/4) +
    ∑ d, (c19Weight d/722 * wt (area x i - area x (nb i d)) +
      c19Weight d/2 * wt (x.c (nb i d) - x.c i)) := by
  have pd (u v : ℂ) : density (difference (px u) (px v)) = wt (v-u) := by
    simp [density, difference, px, Fin.sum_univ_succ, wt]
  have cd (u v : ℂ) : density (difference (cz u) (cz v)) = wt (v-u) := by
    simp [density, difference, cz, Fin.sum_univ_succ, wt]
  have wd (u v r s : ℂ) :
      density (difference (wedge (cz u) (px v)) (wedge (cz r) (px s))) = wt (u*v-r*s) := by
    simp [density, difference, cz, px, wedge, Fin.sum_univ_succ, wt, sub_eq_add_neg, add_comm]
  norm_num [energy, nativeEnergy, native, Stage1.onsite, Stage1.bond, pd, cd, wd,
    V37Substrate.chi0, V37Substrate.radialWell, area, nb]
  simp [density, px, wt, Fin.sum_univ_succ]

/-- Energy divided by the squared launch amplitude, extended continuously
at zero. The forward kinetic term uses both live fields. -/
def cost (t : ℝ) (x y : Slice) (i : Site) : ℝ :=
  (wt (y.p i - x.p i) + t^2 * wt (y.c i - x.c i))/(2*(1/19 : ℝ)^2) +
    (t^10 * (delta t (x.c i))^6/(4*19^8) +
     wt (radius t (x.c i))*wt (x.p i)/2 + t^2*wt (x.p i)^2/4) +
    ∑ d, (c19Weight d/722 * wt (product t x i - product t x (nb i d)) +
      c19Weight d/2 * t^2 * wt (x.c (nb i d) - x.c i))

theorem cost_eq (t : ℝ) (x y : Slice) (i : Site) :
    energy (encode t x) (encode t y) i = t^2 * cost t x y i := by
  have a (j) : area (encode t x) j = (t : ℂ) * product t x j := by
    simp only [area, encode, product]; ring
  have b (u v : ℂ) : radius t u - radius t v = ((t^2 : ℝ) : ℂ) * (u-v) := by
    simp only [radius]; push_cast; ring
  rw [energy_split, cost, mul_add, mul_add, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · simp only [encode, b, ← mul_sub, wt_scale, density_scale]
    ring
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [a, a]
    simp only [encode, b, ← mul_sub, wt_scale]
    ring

/-- Sum of the scaled forward energy over the nineteen sites. -/
def ledger (n : ℕ) (t : ℝ) :=
  ∑ i ∈ ball, cost t (series n t) (series (n + 1) t) i

theorem ledger_eq (t n) : measuredEnergy t n = t^2 * ledger n t := by
  rw [(observer t n).2, ledger, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => cost_eq t _ _ i

theorem ledger_cont (n : ℕ) : Continuous (ledger n) := by
  have p (i) := (newms n i).1
  have c (i) := (newms n i).2
  have q (i) := (newms (n + 1) i).1
  have u (i) := (newms (n + 1) i).2
  refine continuous_finsetSum _ fun i _ => ?_
  simp only [cost, product, radius, delta]
  fun_prop

/-- At a quiet leading coefficient the material velocity and cross-boundary
area still contribute. No component is set to zero at nonzero amplitude. -/
theorem cost_zero (x y : Slice) (i : Site) (e : x.p i = 0) :
    722 * cost 0 x y i = 361^2 * wt (y.p i) +
      361 * ∑ d, c19Weight d * wt (x.p (nb i d)) := by
  have f (z : ℂ) : wt (19*z) = 361 * wt z := by
    convert wt_scale 19 z using 1
    norm_num
  simp only [cost, e, product, radius, Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0),
    zero_mul, add_zero, sub_zero, mul_zero, zero_sub, wt, Complex.normSq_neg, Complex.normSq_zero]
  unfold wt at f
  simp only [f, Finset.mul_sum]
  rw [mul_add]
  apply congrArg₂ (· + ·)
  · ring
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring

end Dent.Transient
