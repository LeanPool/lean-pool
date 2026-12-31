/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/C19Core at exact verified owner main commit
c76565ae71bdac0f54e02fed66b2f9adaeb013f0. Exact additive RestoringEnergySelection module.
Signed proof checkpoint: 1813c3461ae5f813148e667315b37fdc6b89c46e.
Upstream MIT notice follows.

MIT License

Copyright (c) 2026 Greg Partin

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import LeanPool.C19Core.SubstrateAction
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Tactic
/-!
# Restoring energy selection
Finite-volume energy bounds and counterprofiles for the radial restoring potential.
These theorems justify the minimum sixth even power under a finite-energy
continuity criterion; they do not change the action or assert physical validation.
See research/RESTORING_ENERGY_SELECTION.md for exact scope.
-/
@[expose] public section
namespace C19Core
open scoped BigOperators
namespace SixthOrder
noncomputable section

/-- Ratio of successive dyadic shell contributions for power q in three dimensions. -/
def shellRatio (q : ℕ) : ℝ := 8 * (1 / 2 : ℝ)^q

/-- Geometric shell contribution at index n with initial amplitude a. -/
def shellMass (a : ℝ) (q n : ℕ) : ℝ := a * shellRatio q ^ n

lemma half_pow_le_one (n : ℕ) : (1 / 2 : ℝ)^n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    nlinarith [show 0 ≤ (1 / 2 : ℝ)^n by positivity]

lemma ratio_large (q : ℕ) (hq : q ≤ 3) : 1 ≤ shellRatio q := by
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  rcases h with h|h|h|h <;> subst q <;> norm_num [shellRatio]

lemma ratio_small (q : ℕ) (hq : 5 ≤ q) : shellRatio q ≤ 1 / 4 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hq
  unfold shellRatio
  rw [pow_add]
  norm_num
  nlinarith [half_pow_le_one k]

lemma shell_mass_lower (a : ℝ) (ha : 0 ≤ a) (q n : ℕ) (hq : q ≤ 3) :
    a ≤ shellMass a q n := by
  unfold shellMass
  have h : 1 ≤ shellRatio q ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      nlinarith [ratio_large q hq,
        mul_nonneg (sub_nonneg.mpr ih) (sub_nonneg.mpr (ratio_large q hq))]
  nlinarith [mul_nonneg ha (sub_nonneg.mpr h)]

lemma blocks_unbounded (a : ℝ) (ha : 0 < a) (mass : ℕ → ℝ)
    (h : ∀ n, a ≤ mass n) : ¬ ∃ B : ℝ, ∀ N : ℕ, (∑ n ∈ Finset.range N, mass n) ≤ B := by
  rintro ⟨B, hB⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (B / a)
  have hh : (N : ℝ) * a ≤ ∑ n ∈ Finset.range N, mass n := by
    simpa using (Finset.sum_le_sum (s := Finset.range N) (fun n _ => h n))
  have hmul : B < (N : ℝ) * a := (div_lt_iff₀ ha).mp hN
  linarith [hB N]

lemma lower_power_no_bounded_shells (a : ℝ) (ha : 0 < a) (q : ℕ) (hq : q ≤ 3)
    (mass : ℕ → ℝ) (h : ∀ n, shellMass a q n ≤ mass n) :
    ¬ ∃ B : ℝ, ∀ N : ℕ, (∑ n ∈ Finset.range N, mass n) ≤ B := by
  apply blocks_unbounded a ha mass
  intro n
  exact (shell_mass_lower a ha.le q n hq).trans (h n)

lemma quarter_geometric_bound (N : ℕ) :
    (∑ n ∈ Finset.range N, (1 / 4 : ℝ)^n) + (4 / 3 : ℝ) * (1 / 4 : ℝ)^N = 4 / 3 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

lemma upper_power_bounded_shells (a : ℝ) (ha : 0 ≤ a) (q : ℕ) (hq : 5 ≤ q)
    (mass : ℕ → ℝ) (h : ∀ n, mass n ≤ shellMass a q n) :
    ∀ N : ℕ, (∑ n ∈ Finset.range N, mass n) ≤ (4 / 3) * a := by
  intro N
  have hr : 0 ≤ shellRatio q := by unfold shellRatio; positivity
  have hpow : ∀ n : ℕ, shellRatio q ^ n ≤ (1 / 4 : ℝ)^n := by
    intro n
    exact pow_le_pow_left₀ hr (ratio_small q hq) n
  have hs : (∑ n ∈ Finset.range N, mass n) ≤ ∑ n ∈ Finset.range N, a * (1 / 4 : ℝ)^n := by
    apply Finset.sum_le_sum
    intro n hn
    exact (h n).trans (mul_le_mul_of_nonneg_left (hpow n) ha)
  rw [← Finset.mul_sum] at hs
  have hgeom := quarter_geometric_bound N
  have hn : 0 ≤ (4 / 3 : ℝ) * (1 / 4 : ℝ)^N := by positivity
  have hb : (∑ n ∈ Finset.range N, (1 / 4 : ℝ)^n) ≤ 4 / 3 := by linarith
  exact hs.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hb ha)

lemma minimum_even_power (p : ℕ) (hp : 2 ≤ p) (he : Even p)
    (a : ℝ) (ha : 0 < a) (mass : ℕ → ℝ)
    (h : ∀ n, shellMass a (p - 1) n ≤ mass n)
    (hbounded : ∃ B : ℝ, ∀ N : ℕ, (∑ n ∈ Finset.range N, mass n) ≤ B) : 6 ≤ p := by
  by_contra hn
  have hp4 : p ≤ 4 := by obtain ⟨k, hk⟩ := he; omega
  exact lower_power_no_bounded_shells a ha (p - 1) (by omega) mass h hbounded

/-- Sum over a cube of side R translated by R in its first coordinate. -/
def blockSum (R : ℕ) (f : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range R, ∑ j ∈ Finset.range R, ∑ k ∈ Finset.range R, f (R + i) j k

lemma cubical_block_lower (R : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (v : ℝ)
    (h : ∀ i j k : ℕ, i < R → j < R → k < R → v ≤ f (R + i) j k) :
    (R : ℝ)^3 * v ≤ blockSum R f := by
  unfold blockSum
  have hs : (∑ i ∈ Finset.range R, ∑ j ∈ Finset.range R, ∑ k ∈ Finset.range R, v) ≤
      ∑ i ∈ Finset.range R, ∑ j ∈ Finset.range R, ∑ k ∈ Finset.range R, f (R + i) j k := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    apply Finset.sum_le_sum
    intro k hk
    exact h i j k (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) (Finset.mem_range.mp hk)
  have hcount : (∑ i ∈ Finset.range R, ∑ j ∈ Finset.range R, ∑ k ∈ Finset.range R, v) =
      (R : ℝ)^3 * v := by
    simp
    ring
  rw [hcount] at hs
  exact hs

/-- Squared-density deficit of a scalar amplitude 19 minus u from vacuum density 361. -/
def deficit (u : ℝ) : ℝ := 361 - (19 - u)^2

/-- Radial restoring expression for a member of the normalized power-well family. -/
def restoring (p : ℕ) (u : ℝ) : ℝ :=
  ((p : ℝ) * 361 / 2) * (deficit u / 361)^(p - 1) * (19 - u)

lemma deficit_bounds (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    37 * u ≤ deficit u ∧ deficit u ≤ 38 * u := by
  unfold deficit
  constructor <;> nlinarith [mul_nonneg hu (sub_nonneg.mpr hu1), sq_nonneg u]

lemma native_sixth_force (u : ℝ) :
    restoring 6 u = 3 * (361 - (19 - u)^2)^5 * (19 - u) / (19 : ℝ)^8 := by
  norm_num [restoring, deficit]; ring

lemma restoring_bounds (p : ℕ) (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    ((p : ℝ) * 361 / 2) * (37 * u / 361)^(p - 1) * 18 ≤ restoring p u ∧
      restoring p u ≤ ((p : ℝ) * 361 / 2) * (38 * u / 361)^(p - 1) * 19 := by
  have hd := deficit_bounds u hu hu1
  have hdn : 0 ≤ deficit u := by nlinarith [hd.1]
  have hl : (37 * u / 361)^(p - 1) ≤ (deficit u / 361)^(p - 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith [hd.1]) _
  have hh : (deficit u / 361)^(p - 1) ≤ (38 * u / 361)^(p - 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith [hd.2]) _
  have hcoef : 0 ≤ (p : ℝ) * 361 / 2 := by positivity
  unfold restoring
  constructor
  · calc
      _ = ((p : ℝ) * 361 / 2) * ((37 * u / 361)^(p - 1) * 18) := by ring
      _ ≤ ((p : ℝ) * 361 / 2) * ((deficit u / 361)^(p - 1) * (19 - u)) := by
        apply mul_le_mul_of_nonneg_left _ hcoef
        exact mul_le_mul hl (by linarith) (by norm_num) (by positivity)
      _ = _ := by ring
  · calc
      _ = ((p : ℝ) * 361 / 2) * ((deficit u / 361)^(p - 1) * (19 - u)) := by ring
      _ ≤ ((p : ℝ) * 361 / 2) * ((38 * u / 361)^(p - 1) * 19) := by
        apply mul_le_mul_of_nonneg_left _ hcoef
        exact mul_le_mul hh (by linarith) (by linarith) (by positivity)
      _ = _ := by ring

lemma restoring_flat_tangent (p : ℕ) (hp : 3 ≤ p) :
    HasDerivAt (restoring p) 0 0 := by
  let g : ℝ → ℝ := fun u => ((p : ℝ) * 361 / 2) * ((38 - u) / 361)^(p - 1) * (19 - u) * u^(p - 3)
  have hd : DifferentiableAt ℝ g 0 := by
    dsimp [g]
    fun_prop
  have hfactor : restoring p = fun u => u^2 * g u := by
    funext u
    have hdef : deficit u / 361 = u * ((38 - u) / 361) := by unfold deficit; ring
    simp only [restoring, hdef, mul_pow]
    have hpow : u^(p - 1) = u^2 * u^(p - 3) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    dsimp [g]
    ring
  rw [hfactor]
  have h := ((hasDerivAt_id (0 : ℝ)).pow 2).mul hd.hasDerivAt
  convert h using 1 <;> first | rfl | simp [Pi.pow_apply]

lemma even_four_six_eight_all_flat :
    HasDerivAt (restoring 4) 0 0 ∧ HasDerivAt (restoring 6) 0 0 ∧
    HasDerivAt (restoring 8) 0 0 := by
  exact ⟨restoring_flat_tangent 4 (by decide), restoring_flat_tangent 6 (by decide),
    restoring_flat_tangent 8 (by decide)⟩

end
end SixthOrder

open scoped BigOperators
namespace SixthOrderCutoff
noncomputable section

/-- Forward average of a sequence over R consecutive indices. -/
def avg (R : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range R, f (n + i)) / (R : ℝ)

lemma sum_shift (f : ℕ → ℝ) (R : ℕ) :
    (∑ i ∈ Finset.range R, f (i + 1)) - (∑ i ∈ Finset.range R, f i) =
      f R - f 0 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

lemma avg_diff (f : ℕ → ℝ) (R n : ℕ) :
    avg R f (n + 1) - avg R f n = (f (n + R) - f n) / (R : ℝ) := by
  unfold avg
  rw [← sub_div]
  have hshift : (∑ i ∈ Finset.range R, f (n + 1 + i)) =
      ∑ i ∈ Finset.range R, f (n + (i + 1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    omega
  rw [hshift]
  have h := sum_shift (fun i => f (n + i)) R
  simpa using congrArg (fun z : ℝ => z / (R : ℝ)) h

lemma avg_twice_second_diff (f : ℕ → ℝ) (R n : ℕ) (hR : 0 < R) :
    avg R (avg R f) (n + 2) - 2 * avg R (avg R f) (n + 1) + avg R (avg R f) n =
      (f (n + 2 * R) - 2 * f (n + R) + f n) / (R : ℝ)^2 := by
  have h1 := avg_diff (avg R f) R (n + 1)
  have h2 := avg_diff (avg R f) R n
  have h3 := avg_diff f R (n + R)
  have h4 := avg_diff f R n
  rw [show n + 1 + 1 = n + 2 by omega, show n + 1 + R = n + R + 1 by omega] at h1
  rw [show n + R + R = n + 2 * R by omega] at h3
  have he : avg R (avg R f) (n + 2) - 2 * avg R (avg R f) (n + 1) +
      avg R (avg R f) n =
      ((avg R f (n + R + 1) - avg R f (n + R)) - (avg R f (n + 1) - avg R f n)) / (R : ℝ) := by
    calc
      _ = (avg R (avg R f) (n + 2) - avg R (avg R f) (n + 1)) -
          (avg R (avg R f) (n + 1) - avg R (avg R f) n) := by ring
      _ = _ := by rw [h1, h2]; ring
  rw [he, h3, h4]
  have hr : (R : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hR)
  field_simp
  ring

lemma avg_twice_second_diff_bound (f : ℕ → ℝ) (R n : ℕ) (hR : 0 < R)
    (hf : ∀ k, 0 ≤ f k ∧ f k ≤ 1) :
    |avg R (avg R f) (n + 2) - 2 * avg R (avg R f) (n + 1) + avg R (avg R f) n| ≤
      2 / (R : ℝ)^2 := by
  rw [avg_twice_second_diff f R n hR, abs_div, abs_of_nonneg (by positivity : 0 ≤ (R : ℝ)^2)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact abs_le.mpr ⟨by linarith [(hf (n + 2 * R)).1, (hf (n + R)).2, (hf n).1],
    by linarith [(hf (n + 2 * R)).2, (hf (n + R)).1, (hf n).2]⟩

end
end SixthOrderCutoff

namespace SixthOrderCutoff
noncomputable section
variable {G : Type*} [AddCommGroup G]

/-- Forward average along R multiples of a direction in an additive group. -/
def avgG (R : ℕ) (e : G) (f : G → ℝ) (x : G) : ℝ :=
  (∑ i ∈ Finset.range R, f (x + i • e)) / (R : ℝ)

lemma avgG_comm (R : ℕ) (d e : G) (f : G → ℝ) :
    avgG R d (avgG R e f) = avgG R e (avgG R d f) := by
  funext x
  simp only [avgG, Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hx : x + j • d + i • e = x + i • e + j • d := by abel
  rw [hx]

lemma avgG_ray (R : ℕ) (e : G) (f : G → ℝ) (x : G) (n : ℕ) :
    avgG R e f (x + n • e) = avg R (fun m : ℕ => f (x + m • e)) n := by
  unfold avgG avg
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  change f (x + n • e + i • e) = f (x + (n + i) • e)
  rw [add_nsmul, add_assoc]

lemma avgG_twice_second_diff_bound (R : ℕ) (e : G) (f : G → ℝ) (x : G) (hR : 0 < R)
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) :
    |avgG R e (avgG R e f) (x + (2 : ℕ) • e) -
      2 * avgG R e (avgG R e f) (x + 1 • e) + avgG R e (avgG R e f) (x + 0 • e)| ≤
        2 / (R : ℝ)^2 := by
  have hfun : (fun m : ℕ => avgG R e f (x + m • e)) =
      avg R (fun m : ℕ => f (x + m • e)) := by
    funext m
    exact avgG_ray R e f x m
  rw [avgG_ray R e (avgG R e f) x 2,
      avgG_ray R e (avgG R e f) x 1,
      avgG_ray R e (avgG R e f) x 0, hfun]
  simpa using avg_twice_second_diff_bound (fun m : ℕ => f (x + m • e)) R 0 hR
    (fun m => hf _)

lemma avgG_constant (R : ℕ) (e : G) (f : G → ℝ) (x : G) (hR : 0 < R)
    (c : ℝ) (h : ∀ i : ℕ, i < R → f (x + i • e) = c) :
    avgG R e f x = c := by
  unfold avgG
  have hsum : (∑ i ∈ Finset.range R, f (x + i • e)) =
      ∑ i ∈ Finset.range R, c := by
    apply Finset.sum_congr rfl
    intro i hi
    exact h i (Finset.mem_range.mp hi)
  rw [hsum]
  simp
  have hr : (R : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hR)
  field_simp

lemma avgG_between (R : ℕ) (e : G) (f : G → ℝ) (x : G) (hR : 0 < R)
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) : 0 ≤ avgG R e f x ∧ avgG R e f x ≤ 1 := by
  have hr : 0 < (R : ℝ) := by exact_mod_cast hR
  unfold avgG
  constructor
  · exact div_nonneg (Finset.sum_nonneg (fun i hi => (hf _).1)) hr.le
  · apply (div_le_iff₀ hr).2
    have hh : (∑ i ∈ Finset.range R, f (x + i • e)) ≤ ∑ i ∈ Finset.range R, (1 : ℝ) :=
      Finset.sum_le_sum (fun i hi => (hf _).2)
    simpa using hh

lemma avgG_plateau (R : ℕ) (e : G) (r : G → ℝ) (f : G → ℝ) (x : G)
    (hR : 0 < R) (B D : ℝ)
    (hdisp : ∀ i < R, r (x + i • e) ≤ r x + D)
    (hf : ∀ z, r z ≤ B → f z = 1) (hx : r x ≤ B - D) :
    avgG R e f x = 1 := by
  apply avgG_constant R e f x hR
  intro i hi
  exact hf _ (by linarith [hdisp i hi])

lemma avgG_support (R : ℕ) (e : G) (r : G → ℝ) (f : G → ℝ) (x : G)
    (hR : 0 < R) (B D : ℝ)
    (hdisp : ∀ i < R, r x - D ≤ r (x + i • e))
    (hf : ∀ z, B < r z → f z = 0) (hx : B + D < r x) :
    avgG R e f x = 0 := by
  apply avgG_constant R e f x hR
  intro i hi
  exact hf _ (by linarith [hdisp i hi])

end
end SixthOrderCutoff

namespace SixthOrderCutoff
noncomputable section
variable {G : Type*} [AddCommGroup G]

/-- Repeated directional averaging over the supplied finite list of directions. -/
def smooth (R : ℕ) (ds : List G) (f : G → ℝ) : G → ℝ :=
  match ds with
  | [] => f
  | e::es => avgG R e (avgG R e (smooth R es f))

lemma avgG_comm_twice (R : ℕ) (d e : G) (f : G → ℝ) :
    avgG R d (avgG R d (avgG R e f)) =
      avgG R e (avgG R d (avgG R d f)) := by
  rw [avgG_comm R d e f, avgG_comm R d e (avgG R d f)]

lemma twice_avgG_comm (R : ℕ) (d e : G) (f : G → ℝ) :
    avgG R d (avgG R d (avgG R e (avgG R e f))) =
      avgG R e (avgG R e (avgG R d (avgG R d f))) := by
  rw [avgG_comm_twice R d e (avgG R e f), avgG_comm_twice R d e f]

lemma smooth_between (R : ℕ) (ds : List G) (f : G → ℝ) (hR : 0 < R)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ∀ x, 0 ≤ smooth R ds f x ∧ smooth R ds f x ≤ 1 := by
  induction ds with
  | nil => exact hf
  | cons e es ih =>
    intro x
    simp only [smooth]
    exact avgG_between R e (avgG R e (smooth R es f)) x hR
      (fun z => avgG_between R e (smooth R es f) z hR ih)

lemma smooth_extract (R : ℕ) (ds : List G) (f : G → ℝ) (hR : 0 < R)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (e : G) (he : e ∈ ds) :
    ∃ g : G → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      smooth R ds f = avgG R e (avgG R e g) := by
  induction ds with
  | nil => simp at he
  | cons d ds ih =>
    rcases List.mem_cons.mp he with h|h
    · subst d
      exact ⟨smooth R ds f, smooth_between R ds f hR hf, rfl⟩
    · obtain ⟨g, hg, heq⟩ := ih h
      refine ⟨avgG R d (avgG R d g), ?_, ?_⟩
      · intro x
        exact avgG_between R d (avgG R d g) x hR
          (fun z => avgG_between R d g z hR hg)
      · simp only [smooth, heq]
        exact twice_avgG_comm R d e g

lemma smooth_all_direction_bound (R : ℕ) (ds : List G) (f : G → ℝ) (hR : 0 < R)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (e : G) (he : e ∈ ds) (x : G) :
    |smooth R ds f (x + e) - 2 * smooth R ds f x + smooth R ds f (x - e)| ≤
      2 / (R : ℝ)^2 := by
  obtain ⟨g, hg, heq⟩ := smooth_extract R ds f hR hf e he
  rw [heq]
  have h := avgG_twice_second_diff_bound R e g (x - e) hR hg
  have h2 : x - e + (2 : ℕ) • e = x + e := by simp [two_nsmul]
  have h1 : x - e + (1 : ℕ) • e = x := by simp
  have h0 : x - e + (0 : ℕ) • e = x - e := by simp
  rw [h2, h1, h0] at h
  exact h

end
end SixthOrderCutoff

open scoped BigOperators
namespace SixthOrderFlux
noncomputable section
variable {X K : Type*} [Fintype X] [Fintype K]

lemma sum_transport (e : X ≃ X) (h u : X → ℝ) :
    (∑ x, h x * u (e x)) = ∑ x, u x * h (e.symm x) := by
  classical
  simpa [mul_comm] using (Equiv.sum_comp e (fun x => u x * h (e.symm x)))

/-- Centered symmetric second difference with the positive Laplacian sign convention. -/
def pairLap (e : X ≃ X) (u : X → ℝ) (x : X) : ℝ :=
    2 * u x - u (e x) - u (e.symm x)

lemma pair_adjoint (e : X ≃ X) (h u : X → ℝ) :
    (∑ x, h x * pairLap e u x) = ∑ x, u x * pairLap e h x := by
  classical
  have h0 : (∑ x, h x * (2 * u x)) = ∑ x, u x * (2 * h x) := by
    apply Finset.sum_congr rfl
    intro x hx
    ring
  simp only [pairLap, mul_sub, Finset.sum_sub_distrib]
  rw [h0, sum_transport e h u, sum_transport e.symm h u]
  simp only [Equiv.symm_symm]
  ring

/-- Weighted sum of centered symmetric second differences over a finite direction family. -/
def lap (e : K → X ≃ X) (w : K → ℝ) (u : X → ℝ) (x : X) : ℝ :=
    ∑ k, w k * pairLap (e k) u x

lemma pull_weights (h : X → ℝ) (F : K → X → ℝ) (w : K → ℝ) :
    (∑ x, h x * (∑ k, w k * F k x)) = ∑ k, w k * (∑ x, h x * F k x) := by
  classical
  calc
    _ = ∑ x, ∑ k, w k * (h x * F k x) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = ∑ k, ∑ x, w k * (h x * F k x) := Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum]

lemma lap_adjoint (e : K → X ≃ X) (w : K → ℝ) (h u : X → ℝ) :
    (∑ x, h x * lap e w u x) = ∑ x, u x * lap e w h x := by
  classical
  unfold lap
  rw [pull_weights h (fun k => pairLap (e k) u) w,
      pull_weights u (fun k => pairLap (e k) h) w]
  apply Finset.sum_congr rfl
  intro k hk
  rw [pair_adjoint]

omit [Fintype X] in
lemma shell_flux_bound (S : Finset X) (u v : X → ℝ)
    (C A D R : ℝ) (hR : 0 < R) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hcard : (S.card : ℝ) ≤ C * R ^ 3)
    (hu : ∀ x ∈ S, |u x| ≤ A / R)
    (hv : ∀ x ∈ S, |v x| ≤ D / R ^ 2) :
    |∑ x ∈ S, u x * v x| ≤ C * A * D := by
  calc
    _ ≤ ∑ x ∈ S, |u x * v x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ S, (A / R) * (D / R^2) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [abs_mul]
      exact mul_le_mul (hu x hx) (hv x hx) (abs_nonneg _) (by positivity)
    _ = (S.card : ℝ) * ((A / R) * (D / R^2)) := by simp
    _ ≤ (C * R^3) * ((A / R) * (D / R^2)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by field_simp

lemma cutoff_equilibrium (e : K → X ≃ X) (w : K → ℝ) (h u g s : X → ℝ)
    (heq : ∀ x, 2 * lap e w u x + g x = s x) :
    (∑ x, h x * g x) = (∑ x, h x * s x) - 2 * (∑ x, u x * lap e w h x) := by
  classical
  have hg : ∀ x, g x = s x - 2 * lap e w u x := by
    intro x
    linarith [heq x]
  calc
    _ = ∑ x, h x * (s x - 2 * lap e w u x) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [hg]
    _ = (∑ x, h x * s x) - (∑ x, 2 * (h x * lap e w u x)) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = _ := by rw [← Finset.mul_sum, lap_adjoint]

end
end SixthOrderFlux

namespace SixthOrder
noncomputable section

/-- Explicit common lower-bound coefficient used for the block restoring estimates. -/
def commonBlockBound (c : ℝ) : ℝ :=
  361 * 18 * (37 * c / 361)^3

lemma low_power_common_bound (p : ℕ) (hp : p = 2 ∨ p = 4) (u : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    commonBlockBound u ≤ restoring p u := by
  let t : ℝ := 37 * u / 361
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have ht3 : t^3 ≤ t := by
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht1),
      mul_nonneg ht (sub_nonneg.mpr ht1)]
  have hl := (restoring_bounds p u hu hu1).1
  change ((p : ℝ) * 361 / 2) * t^(p - 1) * 18 ≤ restoring p u at hl
  change 361 * 18 * t^3 ≤ restoring p u
  rcases hp with rfl|rfl
  · norm_num at hl
    linarith
  · norm_num at hl
    linarith [show 0 ≤ t^3 by positivity]

lemma low_power_block_lower (p : ℕ) (hp : p = 2 ∨ p = 4) (R : ℕ) (hR : 0 < R)
    (c : ℝ) (hc : 0 < c) (u : ℕ → ℕ → ℕ → ℝ)
    (htail : ∀ i j k : ℕ, i < R → j < R → k < R →
      c / (R : ℝ) ≤ u (R + i) j k ∧ u (R + i) j k ≤ 1) :
    commonBlockBound c ≤ blockSum R (fun i j k => restoring p (u i j k)) := by
  have hr : 0 < (R : ℝ) := by exact_mod_cast hR
  have hpoint : ∀ i j k : ℕ, i < R → j < R → k < R →
      commonBlockBound c / (R : ℝ)^3 ≤ restoring p (u (R + i) j k) := by
    intro i j k hi hj hk
    have hb := htail i j k hi hj hk
    have hu : 0 ≤ u (R + i) j k := (by positivity : 0 ≤ c / (R : ℝ)).trans hb.1
    have h0 := low_power_common_bound p hp (u (R + i) j k) hu hb.2
    have hpow : (37 * (c / (R : ℝ)) / 361)^3 ≤ (37 * u (R + i) j k / 361)^3 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith [hb.1]
    calc
      _ = commonBlockBound (c / (R : ℝ)) := by unfold commonBlockBound; field_simp
      _ ≤ commonBlockBound (u (R + i) j k) := by unfold commonBlockBound; linarith
      _ ≤ _ := h0
  have hblock := cubical_block_lower R (fun i j k => restoring p (u i j k))
    (commonBlockBound c / (R : ℝ)^3) hpoint
  have hcancel : (R : ℝ)^3 * (commonBlockBound c / (R : ℝ)^3) = commonBlockBound c := by
    field_simp
  rwa [hcancel] at hblock

lemma low_power_block_sums_unbounded (p : ℕ) (hp : p = 2 ∨ p = 4)
    (R : ℕ → ℕ) (hR : ∀ n, 0 < R n)
    (c : ℝ) (hc : 0 < c) (u : ℕ → ℕ → ℕ → ℝ)
    (htail : ∀ n i j k : ℕ, i < R n → j < R n → k < R n →
      c / (R n : ℝ) ≤ u (R n + i) j k ∧ u (R n + i) j k ≤ 1) :
    ¬ ∃ B : ℝ, ∀ N : ℕ,
      (∑ n ∈ Finset.range N, blockSum (R n) (fun i j k => restoring p (u i j k))) ≤ B := by
  apply blocks_unbounded (commonBlockBound c) (by unfold commonBlockBound; positivity)
  intro n
  exact low_power_block_lower p hp (R n) (hR n) c hc u (htail n)

end
end SixthOrder

namespace SixthOrder
open scoped BigOperators
/-- Injective translation by R in the first coordinate of a natural-number triple. -/
def blockEmbedding (R : ℕ) : (ℕ × ℕ × ℕ) ↪ (ℕ × ℕ × ℕ) where
  toFun p := (R + p.1, p.2)
  inj' := by
    intro a b h
    change (R + a.1, a.2) = (R + b.1, b.2) at h
    have hs := Prod.mk.inj h
    exact Prod.ext (Nat.add_left_cancel hs.1) hs.2

/-- Finite cube of side R translated by R in its first coordinate. -/
def blockSet (R : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range R ×ˢ (Finset.range R ×ˢ Finset.range R)).map (blockEmbedding R)

/-- Maximum of the three nonnegative coordinates, used as a discrete radial index. -/
def maxRad (x : ℕ × ℕ × ℕ) : ℕ := max x.1 (max x.2.1 x.2.2)

lemma blockSet_card (R : ℕ) : (blockSet R).card = R^3 := by
  simp [blockSet, pow_succ, Nat.mul_assoc]

lemma blockSet_radius {R : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ blockSet R) :
    R ≤ maxRad x ∧ maxRad x < 2 * R := by
  classical
  rcases Finset.mem_map.mp hx with ⟨p, hp, rfl⟩
  simp only [Finset.mem_product, Finset.mem_range] at hp
  change R ≤ max (R + p.1) (max p.2.1 p.2.2) ∧
    max (R + p.1) (max p.2.1 p.2.2) < 2 * R
  constructor
  · exact le_trans (by omega : R ≤ R + p.1) (le_max_left _ _)
  · exact max_lt_iff.mpr ⟨by omega, max_lt_iff.mpr ⟨by omega, by omega⟩⟩

lemma dyadic_block_disjoint {n m : ℕ} (hm : n < m) :
    Disjoint (blockSet (2^n)) (blockSet (2^m)) := by
  classical
  have hpow : (2 : ℕ)^(n + 1) ≤ 2^m := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show n + 1 ≤ m by omega)
    have hp : 1 ≤ (2 : ℕ)^k := by
      have hpos : 0 < (2 : ℕ)^k := by positivity
      omega
    calc
      (2 : ℕ)^(n + 1) ≤ 2^(n + 1) * 2^k := by
        simpa only [mul_one] using Nat.mul_le_mul_left ((2 : ℕ)^(n + 1)) hp
      _ = 2^m := by rw [hk, pow_add (2 : ℕ) (n + 1) k]
  rw [pow_succ] at hpow
  apply Finset.disjoint_left.mpr
  intro x hn hm
  have hnr := blockSet_radius hn
  have hmr := blockSet_radius hm
  omega

lemma blockSum_eq_finset (R : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    blockSum R f = ∑ x ∈ blockSet R, f x.1 x.2.1 x.2.2 := by
  classical
  simp [blockSet, blockEmbedding, blockSum, Finset.sum_product]

end SixthOrder

open scoped BigOperators
namespace SixthOrderCritical
noncomputable section

/-- Gradient-energy scaling expression for the selected three-dimensional rescaling. -/
def springScale (m : ℝ) : ℝ := m^6 * (1 / m^3)^2
/-- Power-well scaling expression under volume factor m⁶ and amplitude factor 1/m. -/
def wellScale (p : ℕ) (m : ℝ) : ℝ := m^6 * (1 / m)^p

lemma springScale_one (m : ℝ) (hm : m ≠ 0) : springScale m = 1 := by
  unfold springScale
  field_simp

lemma unique_neutral_well (p : ℕ) (m : ℝ) (hm : 1 < m) :
    wellScale p m = 1 ↔ p = 6 := by
  constructor
  · intro h
    have hs : m^6 / m^p = 1 := by simpa [wellScale, div_pow, div_eq_mul_inv] using h
    have hm0 : m ≠ 0 := by linarith
    have he : m^6 = m^p := by
      field_simp [hm0] at hs
      simpa using hs
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt|hgt
    · have hp := pow_lt_pow_right₀ hm hlt
      linarith
    · have hp := pow_lt_pow_right₀ hm hgt
      linarith
  · rintro rfl
    unfold wellScale
    have hm0 : m ≠ 0 := by linarith
    field_simp

lemma sum_squares_six (R : ℕ) :
    6 * (∑ j ∈ Finset.range R, (j : ℝ)^2) = (R : ℝ) * ((R : ℝ) - 1) * (2 * (R : ℝ) - 1) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    ring_nf at ih ⊢
    linarith

/-- Closed finite-sum expression for the squared values of a one-dimensional tent. -/
def tentSquareSum (R : ℕ) : ℝ :=
    1 + 2 * (∑ j ∈ Finset.range R, (j : ℝ)^2) / (R : ℝ)^2

/-- Sum of squared consecutive differences on the two sides of a tent. -/
def tentDiffSquares (R : ℕ) : ℝ :=
    ∑ _j ∈ Finset.range (2 * R), (1 / (R : ℝ))^2

lemma tentSquare_closed (R : ℕ) (hR : 0 < R) :
    tentSquareSum R = (2 * (R : ℝ)^2 + 1) / (3 * (R : ℝ)) := by
  unfold tentSquareSum
  have hr : (R : ℝ) ≠0 := by exact_mod_cast (Nat.ne_of_gt hR)
  have hs : (∑ j ∈ Finset.range R, (j : ℝ)^2) =
      (R : ℝ) * ((R : ℝ) - 1) * (2 * (R : ℝ) - 1) / 6 := by linarith [sum_squares_six R]
  rw [hs]
  field_simp
  ring

lemma tentDiff_closed (R : ℕ) (hR : 0 < R) :
    tentDiffSquares R = 2 / (R : ℝ) := by
  unfold tentDiffSquares
  have hr : (R : ℝ) ≠0 := by exact_mod_cast (Nat.ne_of_gt hR)
  simp
  field_simp

/-- Adjacent-value cross moment expressed using the square and difference sums. -/
def tentCrossSum (R : ℕ) : ℝ :=
    tentSquareSum R - tentDiffSquares R / 2

/-- Weighted three-dimensional product-tent spring-energy expression. -/
def tentSpring (R : ℕ) : ℝ :=
    6 / (R : ℝ) * (tentDiffSquares R * (tentSquareSum R)^2 +
      2 * tentSquareSum R * ((tentSquareSum R)^2 - (tentCrossSum R)^2))

lemma tentSpring_exact (R : ℕ) (hR : 0 < R) :
    tentSpring R = 16 + 8 / (R : ℝ)^2 := by
  unfold tentSpring tentCrossSum
  rw [tentSquare_closed R hR, tentDiff_closed R hR]
  have hr : (R : ℝ) ≠0 := by exact_mod_cast (Nat.ne_of_gt hR)
  field_simp
  ring

lemma radial_sixth_tent_limit_constant :
    ((19 : ℝ)^4 / 4) * (2 / 19)^6 * (2 / 7)^3 = 128 / (361 * 343) := by norm_num

end
end SixthOrderCritical

open scoped BigOperators
namespace SixthOrderSeparable
noncomputable section
variable {A : Type*} [Fintype A]

/-- Iterated sum of a real function over three copies of a finite site type. -/
def sum3 (F : A → A → A → ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ z, F x y z

lemma sum3_add (F G : A → A → A → ℝ) :
    sum3 (fun x y z => F x y z + G x y z) = sum3 F + sum3 G := by
  simp [sum3, Finset.sum_add_distrib]

lemma sum3_sub (F G : A → A → A → ℝ) :
    sum3 (fun x y z => F x y z - G x y z) = sum3 F - sum3 G := by
  simp [sum3, Finset.sum_sub_distrib]

lemma sum3_mul (c : ℝ) (F : A → A → A → ℝ) :
    sum3 (fun x y z => c * F x y z) = c * sum3 F := by
  simp only [sum3, Finset.mul_sum]

lemma sum3_sep (f g h : A → ℝ) :
    sum3 (fun x y z => f x * g y * h z) =
      (∑ x, f x) * (∑ y, g y) * (∑ z, h z) := by
  unfold sum3
  calc
    _ = ∑ x, ∑ y, (f x * g y) * (∑ z, h z) := by simp only [Finset.mul_sum]
    _ = ∑ x, f x * ((∑ y, g y) * (∑ z, h z)) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    _ = _ := by rw [← Finset.sum_mul]; ring

lemma bond_sep_identity (f g h F G H : A → ℝ) :
    sum3 (fun x y z => (f x * g y * h z - F x * G y * H z)^2) =
      (∑ x, f x^2) * (∑ y, g y^2) * (∑ z, h z^2) +
      (∑ x, F x^2) * (∑ y, G y^2) * (∑ z, H z^2) -
      2 * ((∑ x, f x * F x) * (∑ y, g y * G y) * (∑ z, h z * H z)) := by
  have heq : (fun x y z => (f x * g y * h z - F x * G y * H z)^2) =
      (fun x y z => (f x)^2 * (g y)^2 * (h z)^2 +
        (F x)^2 * (G y)^2 * (H z)^2 - 2 * ((f x * F x) * (g y * G y) * (h z * H z))) := by
    funext x y z
    ring
  rw [heq, sum3_sub, sum3_add, sum3_mul, sum3_sep, sum3_sep, sum3_sep]

/-- Square moment of a finite scalar profile. -/
def S (f : A → ℝ) : ℝ := ∑ x, f x^2
/-- Cross moment of a finite scalar profile and its permuted profile. -/
def C (e : A ≃ A) (f : A → ℝ) : ℝ := ∑ x, f x * f (e x)
/-- Squared difference moment between a profile and its permuted profile. -/
def D (e : A ≃ A) (f : A → ℝ) : ℝ := ∑ x, (f x - f (e x))^2

lemma perm_square_sum (e : A ≃ A) (f : A → ℝ) :
    (∑ x, f (e x)^2) = S f := by
  unfold S
  simpa using Equiv.sum_comp e (fun x => f x^2)

lemma correlation_reverse (e : A ≃ A) (f : A → ℝ) : C e.symm f = C e f := by
  unfold C
  simpa [mul_comm] using (Equiv.sum_comp e (fun x => f x * f (e.symm x))).symm

lemma D_eq (e : A ≃ A) (f : A → ℝ) : D e f = 2 * (S f - C e f) := by
  unfold D
  have heq : (∑ x, (f x - f (e x))^2) =
      ∑ x, (f x^2 + f (e x)^2 - 2 * (f x * f (e x))) := by
    apply Finset.sum_congr rfl
    intro x hx
    ring
  rw [heq]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,← Finset.mul_sum, perm_square_sum]
  unfold S C
  ring

lemma face_sep (e : A ≃ A) (f : A → ℝ) :
    sum3 (fun x y z => (f x * f y * f z - f (e x) * f y * f z)^2) = D e f * (S f)^2 := by
  rw [bond_sep_identity f f f (fun x => f (e x)) f f]
  simp only [perm_square_sum]
  rw [D_eq]
  unfold S C
  simp only [pow_two]
  ring

lemma edge_sep (d e : A ≃ A) (f : A → ℝ) :
    sum3 (fun x y z => (f x * f y * f z - f (d x) * f (e y) * f z)^2) =
      2 * S f * ((S f)^2 - C d f * C e f) := by
  rw [bond_sep_identity f f f (fun x => f (d x)) (fun x => f (e x)) f]
  simp only [perm_square_sum]
  unfold S C
  simp only [pow_two]
  ring

end
end SixthOrderSeparable

namespace SixthOrderCritical
open scoped BigOperators
noncomputable section

/-- Normalized finite tent moment for the indicated power and radius. -/
def tentMomentRatio (p R : ℕ) : ℝ :=
    (1 + 2 * (∑ j ∈ Finset.range R, (j : ℝ)^p) / (R : ℝ)^p) / (R : ℝ)

lemma sum_sixth_powers (R : ℕ) :
    (∑ j ∈ Finset.range R, (j : ℝ)^6) =
      (R : ℝ)^7 / 7 - (R : ℝ)^6 / 2 + (R : ℝ)^5 / 2 - (R : ℝ)^3 / 6 + (R : ℝ) / 42 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, ih]
    ring

lemma tentSixRatio_exact (R : ℕ) (hR : 0 < R) :
    tentMomentRatio 6 R =
      2 / 7 + 1 / (R : ℝ)^2 - 1 / (3 * (R : ℝ)^4) + 1 / (21 * (R : ℝ)^6) := by
  unfold tentMomentRatio
  rw [sum_sixth_powers]
  have hr : (R : ℝ) ≠0 := by exact_mod_cast (Nat.ne_of_gt hR)
  field_simp
  ring

lemma tentSixRatio_limit (R : ℕ) :
    -- quantitative algebraic error certificate, no filters necessary:
    0 < R →
    |tentMomentRatio 6 R - 2 / 7| ≤ (1 : (ℝ)) / (R : ℝ)^2 + 1 / (3 * (R : ℝ)^4) +
      1 / (21 * (R : ℝ)^6) := by
  intro hR
  rw [tentSixRatio_exact R hR]
  have h1 : 0 ≤ 1 / (R : ℝ)^2 := by positivity
  have h2 : 0 ≤ 1 / (3 * (R : ℝ)^4) := by positivity
  have h3 : 0 ≤ 1 / (21 * (R : ℝ)^6) := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end
end SixthOrderCritical


namespace SixthOrderCutoff
noncomputable section
variable {G : Type*} [AddCommGroup G]

lemma smooth_plateau (R : ℕ) (ds : List G) (f : G → ℝ) (r : G → ℝ)
    (hR : 0 < R) (B D : ℝ)
    (hs : ∀ e ∈ ds, ∀ x : G, ∀ i : ℕ, i < R → r (x + i • e) ≤ r x + D)
    (hf : ∀ x, r x ≤ B → f x = 1) :
    ∀ x, r x ≤ B - 2 * (ds.length : ℝ) * D → smooth R ds f x = 1 := by
  induction ds with
  | nil => simpa [smooth] using hf
  | cons e es ih =>
    have he : ∀ x : G, ∀ i : ℕ, i < R → r (x + i • e) ≤ r x + D :=
      hs e (by simp)
    have hs' : ∀ d ∈ es, ∀ x : G, ∀ i : ℕ, i < R →
        r (x + i • d) ≤ r x + D := by
      intro d hd
      exact hs d (List.mem_cons_of_mem _ hd)
    let B' := B - 2 * (es.length : ℝ) * D
    have h0 : ∀ x, r x ≤ B' → smooth R es f x = 1 := ih hs'
    have h1 : ∀ x, r x ≤ B'-D → avgG R e (smooth R es f) x = 1 := by
      intro x hx
      exact avgG_plateau R e r (smooth R es f) x hR B' D (he x) h0 hx
    intro x hx
    simp only [smooth]
    apply avgG_plateau R e r (avgG R e (smooth R es f)) x hR (B'-D) D (he x) h1
    simp only [List.length_cons, Nat.cast_succ] at hx
    dsimp [B']
    linarith

lemma smooth_support (R : ℕ) (ds : List G) (f : G → ℝ) (r : G → ℝ)
    (hR : 0 < R) (B D : ℝ)
    (hs : ∀ e ∈ ds, ∀ x : G, ∀ i : ℕ, i < R → r x - D ≤ r (x + i • e))
    (hf : ∀ x, B < r x → f x = 0) :
    ∀ x, B + 2 * (ds.length : ℝ) * D < r x → smooth R ds f x = 0 := by
  induction ds with
  | nil => simpa [smooth] using hf
  | cons e es ih =>
    have he : ∀ x : G, ∀ i : ℕ, i < R → r x - D ≤ r (x + i • e) :=
      hs e (by simp)
    have hs' : ∀ d ∈ es, ∀ x : G, ∀ i : ℕ, i < R →
        r x - D ≤ r (x + i • d) := by
      intro d hd
      exact hs d (List.mem_cons_of_mem _ hd)
    let B' := B + 2 * (es.length : ℝ) * D
    have h0 : ∀ x, B'<r x → smooth R es f x = 0 := ih hs'
    have h1 : ∀ x, B'+D < r x → avgG R e (smooth R es f) x = 0 := by
      intro x hx
      exact avgG_support R e r (smooth R es f) x hR B' D (he x) h0 hx
    intro x hx
    simp only [smooth]
    apply avgG_support R e r (avgG R e (smooth R es f)) x hR (B'+D) D (he x) h1
    simp only [List.length_cons, Nat.cast_succ] at hx
    dsimp [B']
    linarith

end
end SixthOrderCutoff

namespace SixthOrderCritical
open scoped BigOperators
noncomputable section

/-- Piecewise-linear tent value with peak one at index R for positive radius. -/
def tentValue (R i : ℕ) : ℝ :=
  if i ≤ R then (i : ℝ) / (R : ℝ) else ((2 * R - i : ℕ) : ℝ) / (R : ℝ)

/-- Tent value restricted to the finite cyclic index type of length 2R+1. -/
def tentProfile (R : ℕ) (i : Fin (2 * R + 1)) : ℝ := tentValue R i.val

/-- Forward cyclic step on tent indices, wrapping from the last index to zero. -/
def nextTent (R : ℕ) (i : Fin (2 * R + 1)) : Fin (2 * R + 1) :=
  if h : i.val < 2 * R then ⟨i.val + 1, by omega⟩ else ⟨0, by omega⟩

/-- Backward cyclic step on tent indices, wrapping zero to the last index. -/
def prevTent (R : ℕ) (i : Fin (2 * R + 1)) : Fin (2 * R + 1) :=
  if i.val = 0 then ⟨2 * R, by omega⟩ else ⟨i.val - 1, by have := i.isLt; omega⟩

/-- Cyclic permutation of tent indices given by the forward and backward steps. -/
def tentShift (R : ℕ) : Fin (2 * R + 1) ≃ Fin (2 * R + 1) where
  toFun := nextTent R
  invFun := prevTent R
  left_inv := by
    intro i
    apply Fin.ext
    unfold nextTent prevTent
    split <;> simp_all
    omega
  right_inv := by
    intro i
    apply Fin.ext
    have hi := i.isLt
    by_cases h : i.val = 0
    · simp [prevTent, nextTent, h]
    · have hlt : i.val - 1 < 2 * R := by omega
      simp [prevTent, nextTent, h, hlt]; omega

lemma tentValue_reverse (R j : ℕ) (hj : j < R + 1) :
    tentValue R (R + j) = ((R - j : ℕ) : ℝ) / (R : ℝ) := by
  unfold tentValue
  by_cases h : j = 0
  · subst j
    simp
  · have hgt : ¬ R + j ≤ R := by omega
    rw [ite_eq_right hgt]
    congr 2; omega

lemma reverse_range_squares (R : ℕ) :
    (∑ j ∈ Finset.range (R + 1), ((R - j : ℕ) : ℝ)^2) =
      ∑ j ∈ Finset.range (R + 1), (j : ℝ)^2 := by
  classical
  apply Finset.sum_bij (fun j hj => R - j)
  · intro j hj
    exact Finset.mem_range.mpr (by omega)
  · intro i hi j hj he
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    omega
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    refine ⟨R - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rfl

-- General power reflection (same argument as squares; use if needed for p6).
lemma reverse_range_powers (R p : ℕ) :
    (∑ j ∈ Finset.range (R + 1), ((R - j : ℕ) : ℝ)^p) =
      ∑ j ∈ Finset.range (R + 1), (j : ℝ)^p := by
  classical
  apply Finset.sum_bij (fun j hj => R - j)
  · intro j hj
    exact Finset.mem_range.mpr (by omega)
  · intro i hi j hj he
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    omega
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    refine ⟨R - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rfl

lemma tent_total_power (p R : ℕ) (hR : 0 < R) :
    (∑ i : Fin (2 * R + 1), tentProfile R i ^ p) =
      1 + 2 * (∑ j ∈ Finset.range R, (j : ℝ)^p) / (R : ℝ)^p := by
  classical
  change (∑ i : Fin (2 * R + 1), tentValue R i.val ^ p) = _
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => tentValue R i ^ p) (2 * R + 1)]
  rw [show 2 * R + 1 = R + (R + 1) by omega, Finset.sum_range_add]
  have ha : (∑ i ∈ Finset.range R, tentValue R i ^ p)=
      ∑ i ∈ Finset.range R, ((i : ℝ) / (R : ℝ))^p := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [tentValue, (Finset.mem_range.mp hi).le]
  have hb : (∑ i ∈ Finset.range (R + 1), tentValue R (R + i) ^ p)=
      ∑ i ∈ Finset.range (R + 1), (((R - i : ℕ) : ℝ) / (R : ℝ))^p := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [tentValue_reverse R i (Finset.mem_range.mp hi)]
  rw [ha, hb]
  simp_rw [div_pow]
  rw [← Finset.sum_div, ← Finset.sum_div, reverse_range_powers, Finset.sum_range_succ]
  have hRn : (R : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hR)
  have hrp : (R : ℝ)^p ≠0 := pow_ne_zero _ hRn
  field_simp
  ring

lemma tent_step_sq (R : ℕ) (hR : 0 < R) (i : Fin (2 * R + 1)) :
    (tentProfile R i - tentProfile R (nextTent R i))^2 =
      if i.val < 2 * R then (1 / (R : ℝ))^2 else 0 := by
  have hRn : (R : ℝ) ≠0 := by exact_mod_cast (Nat.ne_of_gt hR)
  have hi := i.isLt
  unfold tentProfile nextTent
  by_cases h : i.val < 2 * R
  · simp only [h, dite_true, ite_true]
    unfold tentValue
    by_cases ha : i.val < R
    · have h1 : i.val ≤ R := by omega
      have h2 : i.val + 1 ≤ R := by omega
      simp only [h1, h2, ite_true, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    · have h2 : ¬ i.val + 1 ≤ R := by omega
      rw [ite_eq_right h2]
      by_cases he : i.val = R
      · rw [ite_eq_left (by omega : i.val ≤ R)]
        rw [he, show 2 * R - (R + 1) = R - 1 by omega]
        rw [Nat.cast_sub (by omega : 1 ≤ R)]
        field_simp
        ring
      · rw [ite_eq_right (by omega : ¬ i.val ≤ R)]
        rw [Nat.cast_sub (by omega : i.val ≤ 2 * R), Nat.cast_sub (by omega : i.val + 1 ≤ 2 * R)]
        push_cast
        field_simp
        ring
  · simp only [h, dite_false, ite_false]
    have he : i.val = 2 * R := by omega
    unfold tentValue
    rw [he, ite_eq_right (by omega : ¬ 2 * R ≤ R)]
    simp

lemma tent_total_diff (R : ℕ) (hR : 0 < R) :
    (∑ i : Fin (2 * R + 1), (tentProfile R i - tentProfile R (tentShift R i))^2)=
      tentDiffSquares R := by
  classical
  simp_rw [tentShift, Equiv.coe_fn_mk, tent_step_sq R hR]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < 2 * R then (1 / (R : ℝ))^2 else 0)
    (2 * R + 1), Finset.sum_range_succ]
  simp only [one_div, inv_pow, lt_self_iff_false, ↓reduceIte, add_zero]
  have hsum : (∑ i ∈ Finset.range (2 * R), if i < 2 * R then (1 / (R : ℝ))^2 else 0)=
      ∑ i ∈ Finset.range (2 * R), (1 / (R : ℝ))^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [Finset.mem_range.mp hi]
  simpa [tentDiffSquares] using hsum

end
end SixthOrderCritical

namespace SixthOrderSeparable
open scoped BigOperators
noncomputable section
variable {A : Type*} [Fintype A]

lemma shifted_bond_three (e₁ e₂ e₃ : A ≃ A) (f : A → ℝ) :
    sum3 (fun x y z =>
      (f x * f y * f z - f (e₁ x) * f (e₂ y) * f (e₃ z))^2) =
      2 * ((S f)^3 - C e₁ f * C e₂ f * C e₃ f) := by
  rw [bond_sep_identity f f f (fun x => f (e₁ x)) (fun x => f (e₂ x)) (fun x => f (e₃ x))]
  simp only [perm_square_sum]
  unfold S C
  ring

lemma C_refl (f : A → ℝ) : C (Equiv.refl A) f = S f := by
  simp [C, S, pow_two]

/-- Shift, inverse shift, or identity selected by integer offset 1, -1, or otherwise. -/
def signedShift (e : A ≃ A) (d : ℤ) : A ≃ A :=
  if d = 1 then e else if d = -1 then e.symm else Equiv.refl A

lemma C_signed_pos (e : A ≃ A) (f : A → ℝ) : C (signedShift e 1) f = C e f := by
  simp [signedShift]

lemma C_signed_neg (e : A ≃ A) (f : A → ℝ) : C (signedShift e (-1)) f = C e f := by
  simp [signedShift, correlation_reverse]

lemma C_signed_zero (e : A ≃ A) (f : A → ℝ) : C (signedShift e 0) f = S f := by
  norm_num [signedShift, C_refl]

end
end SixthOrderSeparable

-- Also import compiled SixthOrderSeparable or append this after its checked definitions.
open scoped BigOperators
namespace SixthOrderNative
noncomputable section

/-- Zero matter field with one real substrate component of amplitude 19 minus u. -/
def alignedState {X : Type} (u : X → ℝ) : LeanDirac.State X where
  psi := fun _ => 0
  chi := fun x a => if a = 0 then ((19 - u x : ℝ) : ℂ) else 0

lemma aligned_density {X : Type} (u : X → ℝ) (x : X) :
    LeanDirac.density ((alignedState u).chi x) = (19 - u x)^2 := by
  simp [LeanDirac.density, alignedState, Fin.sum_univ_three, Complex.normSq]; ring

lemma aligned_spring {X : Type} (u : X → ℝ) (b : LeanDirac.Bond X) :
    LeanDirac.substrateChiSpringBond (alignedState u) b =
      b.weight / 2 * (u b.source - u b.target)^2 := by
  simp [LeanDirac.substrateChiSpringBond, LeanDirac.density, LeanDirac.difference,
    alignedState, Fin.sum_univ_three, Complex.normSq]; ring_nf; simp

lemma aligned_native_well {X : Type} (u : X → ℝ) (x : X) :
    LeanDirac.substrateRadialWell 19 (LeanDirac.density ((alignedState u).chi x)) =
      ((19 : ℝ)^4 / 4) * ((361 - (19 - u x)^2) / 361)^6 := by
  rw [aligned_density]
  unfold LeanDirac.substrateRadialWell
  ring

-- Directly enumerate all actual C19 positive/negative axis counts and weights.
/-- Number of nonzero coordinate components of a native neighbor offset. -/
def offsetCount (n : LeanDirac.C19Neighbor) : ℕ :=
  (Finset.univ.filter (fun a : Fin 3 => LeanDirac.c19Coord a n ≠ 0)).card

lemma face_weight_sum :
    (∑ n : LeanDirac.C19Neighbor,
      if offsetCount n = 1 then LeanDirac.c19Weight n else 0) = 12 := by
  have hc : ∀ n : LeanDirac.C19Neighbor, offsetCount n = if n.val < 6 then 1 else 2 := by decide
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, LeanDirac.c19Weight]

lemma edge_weight_sum :
    (∑ n : LeanDirac.C19Neighbor,
      if offsetCount n = 2 then LeanDirac.c19Weight n else 0) = 12 := by
  have hc : ∀ n : LeanDirac.C19Neighbor, offsetCount n = if n.val < 6 then 1 else 2 := by decide
  simp_rw [hc]
  norm_num [Fin.sum_univ_succ, LeanDirac.c19Weight]

end
end SixthOrderNative

namespace SixthOrderNative
open SixthOrderSeparable
open scoped BigOperators
noncomputable section
variable {A : Type*} [Fintype A]

/-- Sum of squared differences of separable product values for one native offset. -/
def nativeBondSum (e : A ≃ A) (f : A → ℝ) (n : LeanDirac.C19Neighbor) : ℝ :=
    sum3 (fun x y z => (f x * f y * f z -
      f ((signedShift e (LeanDirac.c19Coord 0 n)) x) *
      f ((signedShift e (LeanDirac.c19Coord 1 n)) y) *
      f ((signedShift e (LeanDirac.c19Coord 2 n)) z))^2)

lemma native_bond_case (e : A ≃ A) (f : A → ℝ) (n : LeanDirac.C19Neighbor) :
    nativeBondSum e f n = if n.val < 6 then D e f * (S f)^2
      else 2 * S f * ((S f)^2 - (C e f)^2) := by
  unfold nativeBondSum
  rw [shifted_bond_three]
  fin_cases n <;>
    simp [LeanDirac.c19Coord, signedShift, C_refl, correlation_reverse, D_eq] <;> ring

lemma native_weighted_three_bonds (e : A ≃ A) (f : A → ℝ) :
    (∑ n : LeanDirac.C19Neighbor, LeanDirac.c19Weight n / 2 * nativeBondSum e f n) =
      6 * (D e f * (S f)^2 + 2 * S f * ((S f)^2 - (C e f)^2)) := by
  simp_rw [native_bond_case]
  norm_num [Fin.sum_univ_succ, LeanDirac.c19Weight]; ring

end
end SixthOrderNative


namespace SixthOrderNative
open SixthOrderCritical SixthOrderSeparable
open scoped BigOperators
noncomputable section

/-- Normalized radial power-well family anchored at vacuum density 361. -/
def wellFamily (p : ℕ) (ρ : ℝ) : ℝ :=
  (19 : ℝ)^4 / 4 * ((ρ - 361) / 361)^p

lemma wellFamily_six (ρ : ℝ) : wellFamily 6 ρ = LeanDirac.substrateRadialWell 19 ρ := by
  unfold wellFamily LeanDirac.substrateRadialWell
  norm_num; ring

/-- A transverse perturbation of the real-axis vacuum, with empty matter. -/
def transverseState {X : Type} (u : X → ℝ) : LeanDirac.State X where
  psi := fun _ => 0
  chi := fun x a => if a = 0 then 19 else if a = 1 then (u x : ℂ) else 0

lemma transverse_density {X : Type} (u : X → ℝ) (x : X) :
    LeanDirac.density ((transverseState u).chi x) = 361 + (u x)^2 := by
  norm_num [LeanDirac.density, transverseState, Fin.sum_univ_three, Complex.normSq]; ring

lemma transverse_spring {X : Type} (u : X → ℝ) (b : LeanDirac.Bond X) :
    LeanDirac.substrateChiSpringBond (transverseState u) b =
      b.weight / 2 * (u b.source - u b.target)^2 := by
  simp [LeanDirac.substrateChiSpringBond, LeanDirac.density, LeanDirac.difference,
     transverseState, Fin.sum_univ_three, Complex.normSq]; ring_nf; simp

lemma transverse_p2_exact {X : Type} (u : X → ℝ) (x : X) (t : ℝ) :
    wellFamily 2 (LeanDirac.density ((transverseState (fun x => t * u x)).chi x)) =
      t^4 * (u x)^4 / 4 := by
  rw [transverse_density]
  unfold wellFamily
  norm_num; ring

lemma aligned_p4_exact {X : Type} (u : X → ℝ) (x : X) (t : ℝ) :
    wellFamily 4 (LeanDirac.density ((alignedState (fun x => t * u x)).chi x)) =
      (t * u x)^4 * (38 - t * u x)^4 / (4 * (19 : ℝ)^4) := by
  rw [aligned_density]
  unfold wellFamily
  norm_num; ring

lemma aligned_p2_quadratic {X : Type} (u : X → ℝ) (x : X) (t : ℝ) :
    wellFamily 2 (LeanDirac.density ((alignedState (fun x => t * u x)).chi x)) =
      361 * (t * u x)^2 - 19 * (t * u x)^3 + (t * u x)^4 / 4 := by
  rw [aligned_density]
  unfold wellFamily
  norm_num; ring

/-- Explicit second derivative at vacuum in transverse direction for p=2. -/
lemma transverse_p2_zero_hessian (c : ℝ) :
    deriv (deriv (fun t : ℝ => wellFamily 2 (361 + (t * c)^2))) 0 = 0 := by
  have hf : (fun t : ℝ => wellFamily 2 (361 + (t * c)^2)) =
      fun t => c^4 / 4 * t^4 := by
    funext t
    unfold wellFamily
    norm_num; ring
  rw [hf]
  have hd : (deriv (fun t : ℝ => c^4 / 4 * t^4)) = fun t => c^4 * t^3 := by
    funext t
    have h := ((hasDerivAt_id t).pow 4).const_mul (c^4 / 4)
    convert h.deriv using 1 <;> simp [Pi.pow_apply]
    ring
  rw [hd]
  have h := ((hasDerivAt_id (0 : ℝ)).pow 3).const_mul (c^4)
  convert h.deriv using 1 <;> norm_num [Pi.pow_apply]

lemma p4_aligned_lower (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (37 : ℝ)^4 / (4 * 19^4) * t^4 ≤ wellFamily 4 ((19 - t)^2) := by
  have hp : 37^4 ≤ (38 - t)^4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 37) (by linarith) 4
  have heq : wellFamily 4 ((19 - t)^2) = t^4 * (38 - t)^4 / (4 * (19 : ℝ)^4) := by
    unfold wellFamily
    norm_num; ring
  rw [heq]
  have hmul := mul_le_mul_of_nonneg_left hp (pow_nonneg ht 4)
  linarith

lemma tentS_eq (R : ℕ) (hR : 0 < R) :
    S (tentProfile R) = tentSquareSum R := by
  unfold S tentSquareSum
  exact tent_total_power 2 R hR

lemma tentD_eq (R : ℕ) (hR : 0 < R) :
    D (tentShift R) (tentProfile R) = tentDiffSquares R := by
  unfold D
  exact tent_total_diff R hR

lemma tentC_eq (R : ℕ) (hR : 0 < R) :
    C (tentShift R) (tentProfile R) = tentCrossSum R := by
  have h := D_eq (tentShift R) (tentProfile R)
  rw [tentD_eq R hR, tentS_eq R hR] at h
  unfold tentCrossSum
  linarith

/-- Native weighted spring expression of a product tent with amplitude a. -/
def scaledProductSpring (R : ℕ) (a : ℝ) : ℝ :=
  a^2 * (∑ n : LeanDirac.C19Neighbor, LeanDirac.c19Weight n / 2 *
    nativeBondSum (tentShift R) (tentProfile R) n)

lemma scaledProductSpring_exact (R : ℕ) (a : ℝ) (hR : 0 < R) :
    scaledProductSpring R a = a^2 * (R : ℝ) * (16 + 8 / (R : ℝ)^2) := by
  unfold scaledProductSpring
  rw [native_weighted_three_bonds, tentD_eq R hR, tentS_eq R hR, tentC_eq R hR]
  have hRn : (R : ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hR)
  calc
    _ = a^2 * (R : ℝ) * tentSpring R := by unfold tentSpring; field_simp
    _ = _ := by rw [tentSpring_exact R hR]

end
end SixthOrderNative


namespace SixthOrderNative
open SixthOrderCritical SixthOrderSeparable
open scoped BigOperators
noncomputable section

/-- Native neighbor geometry formed by signed cyclic shifts on three coordinates. -/
def productGeometry {A : Type} (e : A ≃ A) : LeanDirac.C19Lattice (A × A × A) where
  neighbor := fun x n =>
    (signedShift e (LeanDirac.c19Coord 0 n) x.1,
     signedShift e (LeanDirac.c19Coord 1 n) x.2.1,
     signedShift e (LeanDirac.c19Coord 2 n) x.2.2)
  neighbor_reverse := by
    intro site n
    rcases site with ⟨x, y, z⟩
    fin_cases n <;> simp [signedShift, LeanDirac.c19Coord, LeanDirac.c19Reverse]

/-- Scalar product profile of three one-dimensional factors scaled by amplitude a. -/
def productProfile {A : Type} (f : A → ℝ) (a : ℝ) (x : A × A × A) : ℝ :=
  a * (f x.1 * f x.2.1 * f x.2.2)

lemma product_spring_sum {A : Type} [Fintype A] (e : A ≃ A) (f : A → ℝ) (a : ℝ) :
    (∑ edge : LeanDirac.C19Edge (A × A × A),
      (LeanDirac.c19Bond (productGeometry e) edge).weight / 2 *
      (productProfile f a (LeanDirac.c19Bond (productGeometry e) edge).source -
       productProfile f a (LeanDirac.c19Bond (productGeometry e) edge).target)^2) =
      a^2 * (∑ n : LeanDirac.C19Neighbor, LeanDirac.c19Weight n / 2 * nativeBondSum e f n) := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  unfold nativeBondSum sum3
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro z hz
  simp [LeanDirac.c19Bond, productGeometry, productProfile]
  ring

/-- Three-dimensional finite cyclic site type for radius-R tent profiles. -/
abbrev TentSite (R : ℕ) := Fin (2 * R + 1) × Fin (2 * R + 1) × Fin (2 * R + 1)

/-- Native neighbor geometry on the finite product-tent site type. -/
def tentGeometry (R : ℕ) : LeanDirac.C19Lattice (TentSite R) :=
  productGeometry (tentShift R)
/-- Separable three-dimensional tent perturbation at radius R and amplitude a. -/
def tentPerturbation (R : ℕ) (a : ℝ) : TentSite R → ℝ :=
  productProfile (tentProfile R) a

lemma actual_transverse_tent_spring (R : ℕ) (a : ℝ) (hR : 0 < R) :
    (∑ edge : LeanDirac.C19Edge (TentSite R),
      LeanDirac.substrateChiSpringBond (transverseState (tentPerturbation R a))
        (LeanDirac.c19Bond (tentGeometry R) edge)) =
      a^2 * (R : ℝ) * (16 + 8 / (R : ℝ)^2) := by
  simp_rw [transverse_spring]
  exact (product_spring_sum (tentShift R) (tentProfile R) a).trans
    (scaledProductSpring_exact R a hR)

lemma actual_aligned_tent_spring (R : ℕ) (a : ℝ) (hR : 0 < R) :
    (∑ edge : LeanDirac.C19Edge (TentSite R),
      LeanDirac.substrateChiSpringBond (alignedState (tentPerturbation R a))
        (LeanDirac.c19Bond (tentGeometry R) edge)) =
      a^2 * (R : ℝ) * (16 + 8 / (R : ℝ)^2) := by
  simp_rw [aligned_spring]
  exact (product_spring_sum (tentShift R) (tentProfile R) a).trans
    (scaledProductSpring_exact R a hR)

lemma sum_fourth_powers (R : ℕ) :
    (∑ j ∈ Finset.range R, (j : ℝ)^4) =
      (R : ℝ)^5 / 5 - (R : ℝ)^4 / 2 + (R : ℝ)^3 / 3 - (R : ℝ) / 30 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, ih]
    ring

lemma tent_fourth_exact (R : ℕ) (hR : 0 < R) :
    (∑ i : Fin (2 * R + 1), tentProfile R i^4) =
      2 * (R : ℝ) / 5 + 2 / (3 * (R : ℝ)) - 1 / (15 * (R : ℝ)^3) := by
  rw [tent_total_power 4 R hR, sum_fourth_powers]
  have hr : (R : ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hR)
  field_simp
  ring

lemma tent_fourth_lower (R : ℕ) (hR : 0 < R) :
    2 * (R : ℝ) / 5 ≤ ∑ i : Fin (2 * R + 1), tentProfile R i^4 := by
  rw [tent_fourth_exact R hR]
  have hr : 0 < (R : ℝ) := by exact_mod_cast hR
  have hr1 : 1 ≤ (R : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hR)
  have hterm : 1 / (15 * (R : ℝ)^3) ≤ 2 / (3 * (R : ℝ)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_nonneg (show 0 ≤ (R : ℝ) - 1 by linarith) (sq_nonneg (R : ℝ))]
  linarith

/-- Sum of fourth powers of the product-tent perturbation over its sites. -/
def productFourth (R : ℕ) (a : ℝ) : ℝ :=
  ∑ x : TentSite R, (tentPerturbation R a x)^4

lemma structured_fourth_sum (R : ℕ) (a : ℝ) :
    productFourth R a = a^4 * (∑ x : Fin (2 * R + 1), (tentProfile R x)^4)^3 := by
  unfold productFourth tentPerturbation productProfile
  simp only [Fintype.sum_prod_type, mul_pow]
  change sum3 (fun x y z => a^4 * (tentProfile R x^4 * tentProfile R y^4 * tentProfile R z^4)) = _
  rw [sum3_mul, sum3_sep]
  ring

lemma productFourth_lower (R : ℕ) (a : ℝ) (hR : 0 < R) :
    a^4 * (2 * (R : ℝ) / 5)^3 ≤ productFourth R a := by
  rw [structured_fourth_sum]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (tent_fourth_lower R hR) 3)
    (by positivity)

lemma actual_transverse_p2_energy (R : ℕ) (a : ℝ) :
    (∑ x : TentSite R,
      wellFamily 2 (LeanDirac.density ((transverseState (tentPerturbation R a)).chi x))) =
      productFourth R a / 4 := by
  unfold productFourth
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x hx
  rw [transverse_density]
  unfold wellFamily
  norm_num; ring

end
end SixthOrderNative


namespace SixthOrderNative
open SixthOrderCritical SixthOrderSeparable
open scoped BigOperators
noncomputable section

/-- Radius m⁸ in the explicit sequence of finite counterprofiles. -/
def scaleRadius (m : ℕ) : ℕ := m^8
/-- Amplitude 1/m⁵ in the explicit sequence of finite counterprofiles. -/
def scaleAmplitude (m : ℕ) : ℝ := 1 / (m : ℝ)^5

lemma scaleRadius_pos (m : ℕ) (hm : 0 < m) : 0 < scaleRadius m := by
  unfold scaleRadius
  positivity

lemma scaleAmplitude_between (m : ℕ) (hm : 0 < m) :
    0 ≤ scaleAmplitude m ∧ scaleAmplitude m ≤ 1 := by
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hm)
  have hp : 1 ≤ (m : ℝ)^5 := by
    simpa using pow_le_pow_left₀ (by norm_num : 0 ≤ (1 : ℝ)) hm1 5
  unfold scaleAmplitude
  exact ⟨by positivity,(div_le_one (by positivity)).2 hp⟩

lemma tentProfile_between (R : ℕ) (hR : 0 < R) (i : Fin (2 * R + 1)) :
    0 ≤ tentProfile R i ∧ tentProfile R i ≤ 1 := by
  have hr : 0 < (R : ℝ) := by exact_mod_cast hR
  unfold tentProfile tentValue
  split
  · rename_i h
    exact ⟨by positivity,(div_le_one hr).2 (by exact_mod_cast h)⟩
  · rename_i h
    have hsub : 2 * R - i.val ≤ R := by omega
    exact ⟨by positivity,(div_le_one hr).2 (by exact_mod_cast hsub)⟩

lemma scaled_profile_between (m : ℕ) (hm : 0 < m) (x : TentSite (scaleRadius m)) :
    0 ≤ tentPerturbation (scaleRadius m) (scaleAmplitude m) x ∧
      tentPerturbation (scaleRadius m) (scaleAmplitude m) x ≤ 1 := by
  have ha := scaleAmplitude_between m hm
  have hR := scaleRadius_pos m hm
  have h1 := tentProfile_between (scaleRadius m) hR x.1
  have h2 := tentProfile_between (scaleRadius m) hR x.2.1
  have h3 := tentProfile_between (scaleRadius m) hR x.2.2
  unfold tentPerturbation productProfile
  exact ⟨mul_nonneg ha.1 (mul_nonneg (mul_nonneg h1.1 h2.1) h3.1), by
    calc
      _ ≤ 1 * ((1 * 1) * 1) :=
        mul_le_mul ha.2 (mul_le_mul (mul_le_mul h1.2 h2.2 h2.1 (by norm_num))
          h3.2 h3.1 (by norm_num))
          (mul_nonneg (mul_nonneg h1.1 h2.1) h3.1) (by norm_num)
      _ = 1 := by norm_num⟩

lemma obstruction_fourth_grows (m : ℕ) (hm : 0 < m) :
    (8 / 125 : ℝ) * (m : ℝ)^4 ≤ productFourth (scaleRadius m) (scaleAmplitude m) := by
  have hmr : (m : ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hm)
  calc
    _ = (scaleAmplitude m)^4 * (2 * (scaleRadius m : ℝ) / 5)^3 := by
      unfold scaleAmplitude scaleRadius
      push_cast
      field_simp
      ring
    _ ≤ _ := productFourth_lower _ _ (scaleRadius_pos m hm)

lemma obstruction_scaled_spring_small (m : ℕ) (hm : 0 < m) :
    (scaleAmplitude m)^2 * (scaleRadius m : ℝ) * (16 + 8 / (scaleRadius m : ℝ)^2) ≤
      24 / (m : ℝ)^2 := by
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hm)
  have hp : 1 ≤ (m : ℝ)^16 := by
    simpa using pow_le_pow_left₀ (by norm_num : 0 ≤ (1 : ℝ)) hm1 16
  have hb : 8 / (m : ℝ)^16 ≤ 8 := (div_le_iff₀ (by positivity)).2 (by linarith)
  unfold scaleAmplitude scaleRadius
  push_cast
  rw [show ((m : ℝ)^8)^2 = (m : ℝ)^16 by ring]
  rw [show (1 / (m : ℝ)^5)^2 * (m : ℝ)^8 = 1 / (m : ℝ)^2 by field_simp]
  calc
    _ ≤ (1 / (m : ℝ)^2) * 24 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

lemma actual_aligned_p4_energy_lower (R : ℕ) (a : ℝ)
    (hu : ∀ x : TentSite R, 0 ≤ tentPerturbation R a x ∧ tentPerturbation R a x ≤ 1) :
    (37 : ℝ)^4 / (4 * 19^4) * productFourth R a ≤
      ∑ x : TentSite R,
        wellFamily 4 (LeanDirac.density ((alignedState (tentPerturbation R a)).chi x)) := by
  unfold productFourth
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  rw [aligned_density]
  exact p4_aligned_lower (tentPerturbation R a x) (hu x).1 (hu x).2

/-- Quantitative finite-cube low-power obstruction: actual directed spring energies
    vanish with m, whereas the two radial-energy totals grow at least quartically. -/
theorem full_tent_obstruction (m : ℕ) (hm : 0 < m) :
    let R := scaleRadius m
    let a := scaleAmplitude m
    (∑ edge : LeanDirac.C19Edge (TentSite R),
      LeanDirac.substrateChiSpringBond (transverseState (tentPerturbation R a))
        (LeanDirac.c19Bond (tentGeometry R) edge)) ≤ 24 / (m : ℝ)^2 ∧
    (∑ edge : LeanDirac.C19Edge (TentSite R),
      LeanDirac.substrateChiSpringBond (alignedState (tentPerturbation R a))
        (LeanDirac.c19Bond (tentGeometry R) edge)) ≤ 24 / (m : ℝ)^2 ∧
    (2 / 125 : ℝ) * (m : ℝ)^4 ≤
      (∑ x : TentSite R,
        wellFamily 2 (LeanDirac.density ((transverseState (tentPerturbation R a)).chi x))) ∧
    ((37 : ℝ)^4 / (4 * 19^4)) * (8 / 125) * (m : ℝ)^4 ≤
      (∑ x : TentSite R,
        wellFamily 4 (LeanDirac.density ((alignedState (tentPerturbation R a)).chi x))) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [actual_transverse_tent_spring _ _ (scaleRadius_pos m hm)]
    exact obstruction_scaled_spring_small m hm
  · rw [actual_aligned_tent_spring _ _ (scaleRadius_pos m hm)]
    exact obstruction_scaled_spring_small m hm
  · rw [actual_transverse_p2_energy]
    linarith [obstruction_fourth_grows m hm]
  · calc
      _ = ((37 : ℝ)^4 / (4 * 19^4)) * ((8 / 125) * (m : ℝ)^4) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (obstruction_fourth_grows m hm) (by positivity)).trans
        (actual_aligned_p4_energy_lower _ _ (scaled_profile_between m hm))

end
end SixthOrderNative

open scoped BigOperators
namespace SixthOrderSobolev
noncomputable section

lemma line_telescope (f : ℕ → ℝ) (hf : f 0 = 0) (k : ℕ) :
    |f k| ≤ ∑ i ∈ Finset.range k, |f (i + 1) - f i| := by
  induction k with
  | zero => simp [hf]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    calc
      |f (k + 1)| = |(f (k + 1) - f k) + f k| := by congr 1; ring
      _ ≤ |f (k + 1) - f k| + |f k| := abs_add_le _ _
      _ ≤ _ := by linarith

lemma line_bound (f : ℕ → ℝ) (hf : f 0 = 0) (k n : ℕ) (hkn : k ≤ n) :
    |f k| ≤ ∑ i ∈ Finset.range n, |f (i + 1) - f i| := by
  exact (line_telescope f hf k).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hkn)
      (fun i hi hn => abs_nonneg _))

variable {I A B C : Type*} [Fintype I] [Fintype A] [Fintype B] [Fintype C]

lemma sqrt_cross_bound (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (∑ i, Real.sqrt (a i) * Real.sqrt (b i)) ≤ Real.sqrt (∑ i, a i) * Real.sqrt (∑ i, b i) := by
  classical
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (s := (Finset.univ : Finset I)) (fun i => Real.sqrt (a i)) (fun i => Real.sqrt (b i))
  simp_rw [Real.sq_sqrt (ha _), Real.sq_sqrt (hb _)] at hcs
  have ha' : 0≤∑ i, a i := Finset.sum_nonneg (fun i hi => ha i)
  have hb' : 0≤∑ i, b i := Finset.sum_nonneg (fun i hi => hb i)
  have hR : (Real.sqrt (∑ i, a i) * Real.sqrt (∑ i, b i))^2 =
      (∑ i, a i) * (∑ i, b i) := by rw [mul_pow, Real.sq_sqrt ha', Real.sq_sqrt hb']
  have hL0 : 0≤∑ i, Real.sqrt (a i) * Real.sqrt (b i) := by positivity
  have hR0 : 0 ≤ Real.sqrt (∑ i, a i) * Real.sqrt (∑ i, b i) := by positivity
  rw [← hR] at hcs
  exact (sq_le_sq₀ hL0 hR0).mp hcs

/-- Sum of products of square roots of three coordinate-plane functions. -/
def LWmass (a : B → C → ℝ) (b : A → C → ℝ) (c : A → B → ℝ) : ℝ :=
    ∑ x, ∑ y, ∑ z, Real.sqrt (a y z) * Real.sqrt (b x z) * Real.sqrt (c x y)

lemma LW_squared (a : B → C → ℝ) (b : A → C → ℝ) (c : A → B → ℝ)
    (ha : ∀ y z, 0 ≤ a y z) (hb : ∀ x z, 0 ≤ b x z) (hc : ∀ x y, 0 ≤ c x y) :
    LWmass a b c ^ 2 ≤ (∑ y, ∑ z, a y z) * (∑ x, ∑ z, b x z) * (∑ x, ∑ y, c x y) := by
  classical
  let aa : B → ℝ := fun y => ∑ z, a y z
  let bb : A → ℝ := fun x => ∑ z, b x z
  have haa : ∀ y, 0 ≤ aa y := fun y => Finset.sum_nonneg (fun z hz => ha y z)
  have hbb : ∀ x, 0 ≤ bb x := fun x => Finset.sum_nonneg (fun z hz => hb x z)
  have hfirst : LWmass a b c ≤
      ∑ x, ∑ y, Real.sqrt (aa y) * Real.sqrt (bb x) * Real.sqrt (c x y) := by
    unfold LWmass
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro y hy
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sqrt_cross_bound (a y) (b x) (ha y) (hb x))
      (Real.sqrt_nonneg _)
  let w : A × B → ℝ := fun p => aa p.2 * bb p.1
  let cc : A × B → ℝ := fun p => c p.1 p.2
  have hsecond := sqrt_cross_bound w cc
    (fun p => mul_nonneg (haa p.2) (hbb p.1)) (fun p => hc p.1 p.2)
  have heq : (∑ x, ∑ y, Real.sqrt (aa y) * Real.sqrt (bb x) * Real.sqrt (c x y)) =
      ∑ p : A × B, Real.sqrt (w p) * Real.sqrt (cc p) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    dsimp [w, cc]
    rw [Real.sqrt_mul (haa y)]
  have hw : (∑ p : A × B, w p) = (∑ y, aa y) * (∑ x, bb x) := by
    rw [Fintype.sum_prod_type]
    dsimp [w]
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
  have hc' : (∑ p : A × B, cc p) = ∑ x, ∑ y, c x y := by
    rw [Fintype.sum_prod_type]
  rw [← heq, hw, hc'] at hsecond
  have hmass : LWmass a b c ≤ Real.sqrt ((∑ y, aa y) * (∑ x, bb x))*
      Real.sqrt (∑ x, ∑ y, c x y) := hfirst.trans hsecond
  have hmass0 : 0 ≤ LWmass a b c := by unfold LWmass; positivity
  have hh := pow_le_pow_left₀ hmass0 hmass 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (Finset.sum_nonneg (fun y hy => haa y))
    (Finset.sum_nonneg (fun x hx => hbb x))), Real.sq_sqrt (Finset.sum_nonneg
    (fun x hx => Finset.sum_nonneg (fun y hy => hc x y)))] at hh
  exact hh

lemma fourth_power_variation (a b : ℝ) :
    abs (|a|^4 - |b|^4) ≤ 2 * |a - b| *(|a|^3 + |b|^3) := by
  let x := |a|
  let y := |b|
  have hx : 0 ≤ x := abs_nonneg _
  have hy : 0 ≤ y := abs_nonneg _
  have hf : x^4 - y^4 = (x - y) * ((x + y) * (x^2 + y^2)) := by ring
  have hprod : (x + y) * (x^2 + y^2) ≤ 2 * (x^3 + y^3) := by
    nlinarith [mul_nonneg (sq_nonneg (x - y)) (add_nonneg hx hy)]
  have hxy : |x - y| ≤|a - b| := abs_abs_sub_abs_le_abs_sub _ _
  change |x^4 - y^4| ≤2 * |a - b| *(x^3 + y^3)
  rw [hf, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (x + y) * (x^2 + y^2))]
  calc
    _ ≤ |a - b| *((x + y) * (x^2 + y^2)) := mul_le_mul_of_nonneg_right hxy (by positivity)
    _ ≤ |a - b| *(2 * (x^3 + y^3)) := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
    _ = _ := by ring

-- TV²≤16 D S (sharper than the analytic constant 64)
lemma quartic_tv_squared (e : I ≃ I) (u : I → ℝ) :
    (∑ i, abs (|u (e i)|^4 - |u i|^4))^2 ≤
      16 * (∑ i, (u (e i) - u i)^2) * (∑ i, |u i|^6) := by
  classical
  let d : I → ℝ := fun i => |u (e i) - u i|
  let w : I → ℝ := fun i => |u (e i)|^3 + |u i|^3
  have hd : ∀ i, 0 ≤ d i := fun i => abs_nonneg _
  have hw : ∀ i, 0 ≤ w i := by intro i; dsimp [w]; positivity
  have htv : (∑ i, abs (|u (e i)|^4 - |u i|^4)) ≤ 2 * (∑ i, d i * w i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    simpa [d, w, mul_assoc] using fourth_power_variation (u (e i)) (u i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset I)) d w
  have hd2 : (∑ i, d i^2) = ∑ i, (u (e i) - u i)^2 := by simp [d, sq_abs]
  have hp : (∑ i, |u (e i)|^6) = ∑ i, |u i|^6 :=
    Equiv.sum_comp e (fun i => |u i|^6)
  have hw2 : (∑ i, w i^2) ≤ 4 * (∑ i, |u i|^6) := by
    calc
      _ ≤ ∑ i, 2 * (|u (e i)|^6 + |u i|^6) := by
        apply Finset.sum_le_sum
        intro i hi
        dsimp [w]
        nlinarith [sq_nonneg (|u (e i)|^3 - |u i|^3)]
      _ = _ := by simp only [Finset.sum_add_distrib,← Finset.mul_sum, hp]; ring
  have hs := pow_le_pow_left₀ (by positivity : 0≤∑ i, abs (|u (e i)|^4 - |u i|^4)) htv 2
  rw [hd2] at hcs
  calc
    _ ≤ (2 * (∑ i, d i * w i))^2 := hs
    _ = 4 * (∑ i, d i * w i)^2 := by ring
    _ ≤ 4 * ((∑ i,(u (e i) - u i)^2) * (∑ i, w i^2)) := mul_le_mul_of_nonneg_left hcs (by norm_num)
    _ ≤ 4 * ((∑ i,(u (e i) - u i)^2) * (4 * (∑ i, |u i|^6))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw2 (by positivity)) (by norm_num)
    _ = _ := by ring

-- Combine the already explicit inequalities: S²≤A B C from LW and a pointwise
-- line bound; A²≤16 Dx S etc from quartic TV estimates.
lemma sobolev_energy_algebra (S A B C Dx Dy Dz : ℝ)
    (hS : 0 ≤ S) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hx : 0 ≤ Dx) (hy : 0 ≤ Dy) (hz : 0 ≤ Dz)
    (hLW : S ^ 2 ≤ A * B * C)
    (hAx : A ^ 2 ≤ 16 * Dx * S) (hBy : B ^ 2 ≤ 16 * Dy * S) (hCz : C ^ 2 ≤ 16 * Dz * S) :
    S ≤ 16^3 * Dx * Dy * Dz := by
  rcases eq_or_lt_of_le hS with hzero|hpos
  · rw [← hzero]
    positivity
  have h1 := (sq_le_sq₀ (sq_nonneg S) (mul_nonneg (mul_nonneg hA hB) hC)).mpr hLW
  have h2 := mul_le_mul hAx hBy (by positivity : 0 ≤ B^2) (by positivity : 0 ≤ 16 * Dx * S)
  have h3 := mul_le_mul h2 hCz (by positivity : 0 ≤ C^2)
    (by positivity : 0 ≤ (16 * Dx * S) * (16 * Dy * S))
  have h4 : S * S^3 ≤ (16^3 * Dx * Dy * Dz) * S^3 := by
    calc
      _ = (S^2)^2 := by ring
      _ ≤ (A * B * C)^2 := h1
      _ = A^2 * B^2 * C^2 := by ring
      _ ≤ (16 * Dx * S) * (16 * Dy * S) * (16 * Dz * S) := h3
      _ = _ := by ring
  exact le_of_mul_le_mul_right h4 (by positivity)

end
end SixthOrderSobolev

namespace SixthOrderSobolev
open scoped BigOperators
noncomputable section
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
lemma finite_line_to_LW (u : A → B → C → ℝ) (a : B → C → ℝ) (b : A → C → ℝ) (c : A → B → ℝ)
    (ha : ∀ y z, 0 ≤ a y z) (hb : ∀ x z, 0 ≤ b x z) (hc : ∀ x y, 0 ≤ c x y)
    (hline : ∀ x y z, |u x y z| ^ 4 ≤ a y z ∧ |u x y z| ^ 4 ≤ b x z ∧ |u x y z| ^ 4 ≤ c x y) :
    (∑ x, ∑ y, ∑ z, |u x y z|^6)^2 ≤ (∑ y, ∑ z, a y z) * (∑ x, ∑ z, b x z) * (∑ x, ∑ y, c x y) := by
  classical
  have hm : (∑ x, ∑ y, ∑ z, |u x y z|^6) ≤ LWmass a b c := by
    unfold LWmass
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro y hy
    apply Finset.sum_le_sum
    intro z hz
    have hA : |u x y z|^2 ≤ Real.sqrt (a y z) :=
      (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
        (by rw [Real.sq_sqrt (ha y z)]; nlinarith [(hline x y z).1])
    have hB : |u x y z|^2 ≤ Real.sqrt (b x z) :=
      (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
        (by rw [Real.sq_sqrt (hb x z)]; nlinarith [(hline x y z).2.1])
    have hC : |u x y z|^2 ≤ Real.sqrt (c x y) :=
      (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
        (by rw [Real.sq_sqrt (hc x y)]; nlinarith [(hline x y z).2.2])
    calc
      _ = |u x y z|^2 * |u x y z|^2 * |u x y z|^2 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul hA hB (by positivity) (Real.sqrt_nonneg _)) hC
        (by positivity) (by positivity)
  exact (pow_le_pow_left₀ (by positivity) hm 2).trans (LW_squared a b c ha hb hc)
end
end SixthOrderSobolev


namespace SixthOrderSobolev
open scoped BigOperators
noncomputable section

/-- Forward cyclic successor on a finite cycle of length N+1. -/
def cycleNext (N : ℕ) (i : Fin (N + 1)) : Fin (N + 1) :=
  if h : i.val < N then ⟨i.val + 1, by omega⟩ else ⟨0, by omega⟩

/-- Backward cyclic predecessor on a finite cycle of length N+1. -/
def cyclePrev (N : ℕ) (i : Fin (N + 1)) : Fin (N + 1) :=
  if i.val = 0 then ⟨N, by omega⟩ else ⟨i.val - 1, by have := i.isLt; omega⟩

/-- Finite cyclic permutation built from the successor and predecessor maps. -/
def cycleShift (N : ℕ) : Fin (N + 1) ≃ Fin (N + 1) where
  toFun := cycleNext N
  invFun := cyclePrev N
  left_inv := by
    intro i
    apply Fin.ext
    unfold cycleNext cyclePrev
    split <;> simp_all
    omega
  right_inv := by
    intro i
    apply Fin.ext
    have hi := i.isLt
    by_cases h : i.val = 0
    · simp [cyclePrev, cycleNext, h]
    · have hlt : i.val - 1 < N := by omega
      simp [cyclePrev, cycleNext, h, hlt]; omega

lemma line_bound_cycle (N : ℕ) (f : Fin (N + 1) → ℝ) (hf : f 0 = 0)
    (i : Fin (N + 1)) :
    |f i| ≤ ∑ j, |f (cycleShift N j) - f j| := by
  classical
  let g : ℕ → ℝ := fun j => if h : j < N + 1 then f ⟨j, h⟩ else f 0
  have hg0 : g 0 = 0 := by simpa [g] using hf
  have hgi : g i.val = f i := by simp only [g, dite_eq_left i.isLt]
  have hsum : (∑ j : Fin (N + 1), |f (cycleShift N j) - f j|) =
      ∑ j ∈ Finset.range (N + 1), |g (j + 1) - g j| := by
    rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => |g (j + 1) - g j|) (N + 1)]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := j.isLt
    have hgj : g j.val = f j := by simp only [g, dite_eq_left hj']
    rw [hgj]
    by_cases h : j.val < N
    · have hlt : j.val + 1 < N + 1 := by omega
      simp [g, cycleShift, cycleNext, h]
    · have hlt : ¬ j.val + 1 < N + 1 := by omega
      simp [g, cycleShift, cycleNext, h]
  have hb := line_bound g hg0 i.val N (by have := i.isLt; omega)
  rw [hgi] at hb
  rw [hsum, Finset.sum_range_succ]
  linarith [abs_nonneg (g (N + 1) - g N)]

/-- Product of three cycles of length N+1, used as the finite cubic site type. -/
abbrev Cube (N : ℕ) := Fin (N + 1) × Fin (N + 1) × Fin (N + 1)

/-- Cyclic shift in the first cube coordinate, leaving the others unchanged. -/
def shiftX (N : ℕ) : Cube N ≃ Cube N :=
  (cycleShift N).prodCongr (Equiv.refl _)
/-- Cyclic shift in the second cube coordinate, leaving the others unchanged. -/
def shiftY (N : ℕ) : Cube N ≃ Cube N :=
  (Equiv.refl _).prodCongr ((cycleShift N).prodCongr (Equiv.refl _))
/-- Cyclic shift in the third cube coordinate, leaving the others unchanged. -/
def shiftZ (N : ℕ) : Cube N ≃ Cube N :=
  (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (cycleShift N))

/-- Quartic total variation along a cyclic line parallel to the first coordinate. -/
def lineX {N : ℕ} (u : Cube N → ℝ) (y z : Fin (N + 1)) : ℝ :=
  ∑ x, abs (|u (cycleShift N x, y, z)|^4 - |u (x, y, z)|^4)
/-- Quartic total variation along a cyclic line parallel to the second coordinate. -/
def lineY {N : ℕ} (u : Cube N → ℝ) (x z : Fin (N + 1)) : ℝ :=
  ∑ y, abs (|u (x, cycleShift N y, z)|^4 - |u (x, y, z)|^4)
/-- Quartic total variation along a cyclic line parallel to the third coordinate. -/
def lineZ {N : ℕ} (u : Cube N → ℝ) (x y : Fin (N + 1)) : ℝ :=
  ∑ z, abs (|u (x, y, cycleShift N z)|^4 - |u (x, y, z)|^4)

lemma lineX_nonneg {N : ℕ} (u : Cube N → ℝ) (y z : Fin (N + 1)) :
    0 ≤ lineX u y z := by unfold lineX; positivity
lemma lineY_nonneg {N : ℕ} (u : Cube N → ℝ) (x z : Fin (N + 1)) :
    0 ≤ lineY u x z := by unfold lineY; positivity
lemma lineZ_nonneg {N : ℕ} (u : Cube N → ℝ) (x y : Fin (N + 1)) :
    0 ≤ lineZ u x y := by unfold lineZ; positivity

lemma axis_line_bounds {N : ℕ} (u : Cube N → ℝ)
    (hx : ∀ y z, u (0, y, z) = 0) (hy : ∀ x z, u (x, 0, z) = 0) (hz : ∀ x y, u (x, y, 0) = 0) :
    ∀ x y z, |u (x, y, z)|^4 ≤ lineX u y z ∧
      |u (x, y, z)|^4 ≤ lineY u x z ∧ |u (x, y, z)|^4 ≤ lineZ u x y := by
  intro x y z
  refine ⟨?_, ?_, ?_⟩
  · have h := line_bound_cycle N (fun j => |u (j, y, z)|^4) (by simp [hx]) x
    simpa [lineX, abs_pow] using h
  · have h := line_bound_cycle N (fun j => |u (x, j, z)|^4) (by simp [hy]) y
    simpa [lineY, abs_pow] using h
  · have h := line_bound_cycle N (fun j => |u (x, y, j)|^4) (by simp [hz]) z
    simpa [lineZ, abs_pow] using h

/-- Total variation of the fourth absolute power over all sites in a given direction. -/
def tv {N : ℕ} (u : Cube N → ℝ) (e : Cube N ≃ Cube N) : ℝ :=
  ∑ i, abs (|u (e i)|^4 - |u i|^4)
/-- Squared scalar forward-difference sum over all sites in one direction. -/
def grad {N : ℕ} (u : Cube N → ℝ) (e : Cube N ≃ Cube N) : ℝ :=
  ∑ i, (u (e i) - u i)^2
/-- Sum of sixth absolute powers of the scalar field over the finite cube. -/
def mass6 {N : ℕ} (u : Cube N → ℝ) : ℝ := ∑ i, |u i|^6

lemma tvX_eq {N : ℕ} (u : Cube N → ℝ) :
    tv u (shiftX N) = ∑ y, ∑ z, lineX u y z := by
  unfold tv lineX
  simp only [Fintype.sum_prod_type, shiftX, Equiv.prodCongr_apply]
  calc
    _ = ∑ y, ∑ x, ∑ z, abs (|u (cycleShift N x, y, z)|^4 - |u (x, y, z)|^4) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y hy
      exact Finset.sum_comm

lemma tvY_eq {N : ℕ} (u : Cube N → ℝ) :
    tv u (shiftY N) = ∑ x, ∑ z, lineY u x z := by
  unfold tv lineY
  simp only [Fintype.sum_prod_type, shiftY, Equiv.prodCongr_apply]
  apply Finset.sum_congr rfl
  intro x hx
  exact Finset.sum_comm

lemma tvZ_eq {N : ℕ} (u : Cube N → ℝ) :
    tv u (shiftZ N) = ∑ x, ∑ y, lineZ u x y := by
  unfold tv lineZ
  simp only [Fintype.sum_prod_type, shiftZ, Equiv.prodCongr_apply]; rfl

theorem finite_cube_sobolev {N : ℕ} (u : Cube N → ℝ)
    (hx : ∀ y z, u (0, y, z) = 0) (hy : ∀ x z, u (x, 0, z) = 0) (hz : ∀ x y, u (x, y, 0) = 0) :
    mass6 u ≤ 16^3 * grad u (shiftX N) * grad u (shiftY N) * grad u (shiftZ N) := by
  have hLW := finite_line_to_LW (fun x y z => u (x, y, z)) (lineX u) (lineY u) (lineZ u)
    (lineX_nonneg u) (lineY_nonneg u) (lineZ_nonneg u) (axis_line_bounds u hx hy hz)
  have hmass : mass6 u = ∑ x, ∑ y, ∑ z, |u (x, y, z)|^6 := by
    simp only [mass6, Fintype.sum_prod_type]
  rw [← hmass,← tvX_eq,← tvY_eq,← tvZ_eq] at hLW
  apply sobolev_energy_algebra (mass6 u) (tv u (shiftX N)) (tv u (shiftY N)) (tv u (shiftZ N))
    (grad u (shiftX N)) (grad u (shiftY N)) (grad u (shiftZ N))
  · unfold mass6; positivity
  · unfold tv; positivity
  · unfold tv; positivity
  · unfold tv; positivity
  · unfold grad; positivity
  · unfold grad; positivity
  · unfold grad; positivity
  · exact hLW
  · exact quartic_tv_squared (shiftX N) u
  · exact quartic_tv_squared (shiftY N) u
  · exact quartic_tv_squared (shiftZ N) u

end
end SixthOrderSobolev


namespace SixthOrderNative
open SixthOrderSobolev SixthOrderSeparable
open scoped BigOperators
noncomputable section

/-- Weighted scalar spring-energy sum for one native directed neighbor offset. -/
def dirSpring (N : ℕ) (u : Cube N → ℝ) (n : LeanDirac.C19Neighbor) : ℝ :=
  ∑ s, LeanDirac.c19Weight n / 2 *
    (u s - u ((productGeometry (cycleShift N)).neighbor s n))^2

lemma dirSpring_nonneg (N : ℕ) (u : Cube N → ℝ) (n : LeanDirac.C19Neighbor) :
    0 ≤ dirSpring N u n := by
  unfold dirSpring
  apply Finset.sum_nonneg
  intro s hs
  have hw := LeanDirac.c19_weight_positive n
  positivity

lemma reverseGrad {N : ℕ} (u : Cube N → ℝ) (e : Cube N ≃ Cube N) :
    (∑ s, (u s - u (e.symm s))^2) = grad u e := by
  unfold grad
  simpa using (Equiv.sum_comp e (fun s => (u s - u (e.symm s))^2)).symm

lemma dir0_grad (N : ℕ) (u : Cube N → ℝ) : dirSpring N u 0 = grad u (shiftX N) := by
  unfold dirSpring grad
  apply Finset.sum_congr rfl
  intro s hs
  rcases s with ⟨x, y, z⟩
  simp [LeanDirac.c19Weight, productGeometry, LeanDirac.c19Coord, signedShift, shiftX]; ring

lemma dir1_grad (N : ℕ) (u : Cube N → ℝ) : dirSpring N u 1 = grad u (shiftX N) := by
  rw [← reverseGrad u (shiftX N)]
  unfold dirSpring
  apply Finset.sum_congr rfl
  intro s hs
  rcases s with ⟨x, y, z⟩
  simp [LeanDirac.c19Weight, productGeometry, LeanDirac.c19Coord, signedShift, shiftX]

lemma dir2_grad (N : ℕ) (u : Cube N → ℝ) : dirSpring N u 2 = grad u (shiftY N) := by
  unfold dirSpring grad
  apply Finset.sum_congr rfl
  intro s hs
  rcases s with ⟨x, y, z⟩
  simp [LeanDirac.c19Weight, productGeometry, LeanDirac.c19Coord, signedShift, shiftY]; ring

lemma dir3_grad (N : ℕ) (u : Cube N → ℝ) : dirSpring N u 3 = grad u (shiftY N) := by
  rw [← reverseGrad u (shiftY N)]
  unfold dirSpring
  apply Finset.sum_congr rfl
  intro s hs
  rcases s with ⟨x, y, z⟩
  simp [LeanDirac.c19Weight, productGeometry, LeanDirac.c19Coord, signedShift, shiftY]

lemma dir4_grad (N : ℕ) (u : Cube N → ℝ) : dirSpring N u 4 = grad u (shiftZ N) := by
  unfold dirSpring grad
  apply Finset.sum_congr rfl
  intro s hs
  rcases s with ⟨x, y, z⟩
  simp [LeanDirac.c19Weight, productGeometry, LeanDirac.c19Coord, signedShift, shiftZ]; ring

lemma dir5_grad (N : ℕ) (u : Cube N → ℝ) : dirSpring N u 5 = grad u (shiftZ N) := by
  rw [← reverseGrad u (shiftZ N)]
  unfold dirSpring
  apply Finset.sum_congr rfl
  intro s hs
  rcases s with ⟨x, y, z⟩
  simp [LeanDirac.c19Weight, productGeometry, LeanDirac.c19Coord, signedShift, shiftZ]

/-- Total native substrate spring energy of the aligned scalar cube state. -/
def cubeNativeSpring (N : ℕ) (u : Cube N → ℝ) : ℝ :=
  ∑ edge : LeanDirac.C19Edge (Cube N),
    LeanDirac.substrateChiSpringBond (alignedState u)
      (LeanDirac.c19Bond (productGeometry (cycleShift N)) edge)

lemma cubeNativeSpring_dirs (N : ℕ) (u : Cube N → ℝ) :
    cubeNativeSpring N u = ∑ n : LeanDirac.C19Neighbor, dirSpring N u n := by
  unfold cubeNativeSpring
  simp_rw [aligned_spring]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rfl

lemma cubeNativeSpring_lower (N : ℕ) (u : Cube N → ℝ) :
    2 * (grad u (shiftX N) + grad u (shiftY N) + grad u (shiftZ N)) ≤ cubeNativeSpring N u := by
  rw [cubeNativeSpring_dirs]
  have hface : (∑ n : LeanDirac.C19Neighbor, if n.val < 6 then dirSpring N u n else 0) =
      2 * (grad u (shiftX N) + grad u (shiftY N) + grad u (shiftZ N)) := by
    norm_num [Fin.sum_univ_succ]
    rw [dir0_grad, dir1_grad, dir2_grad, dir3_grad, dir4_grad, dir5_grad]
    ring
  rw [← hface]
  apply Finset.sum_le_sum
  intro n hn
  split
  · rfl
  · exact dirSpring_nonneg N u n

/-- Actual C19 weighted directed spring controls scalar 6th moment on every finite
cyclic cube with a zero plane in each coordinate. No assumed shell or
Sobolev inequalities. -/
theorem native_spring_sobolev (N : ℕ) (u : Cube N → ℝ)
    (hx : ∀ y z, u (0, y, z) = 0) (hy : ∀ x z, u (x, 0, z) = 0) (hz : ∀ x y, u (x, y, 0) = 0) :
    mass6 u ≤ 512 * (cubeNativeSpring N u)^3 := by
  have hh := cubeNativeSpring_lower N u
  have hX : 0 ≤ grad u (shiftX N) := by unfold grad; positivity
  have hY : 0 ≤ grad u (shiftY N) := by unfold grad; positivity
  have hZ : 0 ≤ grad u (shiftZ N) := by unfold grad; positivity
  have he : 0 ≤ cubeNativeSpring N u / 2 := by linarith
  have hboundX : grad u (shiftX N) ≤ cubeNativeSpring N u / 2 := by linarith
  have hboundY : grad u (shiftY N) ≤ cubeNativeSpring N u / 2 := by linarith
  have hboundZ : grad u (shiftZ N) ≤ cubeNativeSpring N u / 2 := by linarith
  calc
    _ ≤ 16^3 * grad u (shiftX N) * grad u (shiftY N) * grad u (shiftZ N) :=
      finite_cube_sobolev u hx hy hz
    _ ≤ 16^3 * (cubeNativeSpring N u / 2) * (cubeNativeSpring N u / 2) *
        (cubeNativeSpring N u / 2) := by
      gcongr
    _ = _ := by ring

end
end SixthOrderNative


namespace SixthOrderNative
open SixthOrderSobolev
open scoped BigOperators
noncomputable section

lemma native_radial6_point_bound (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    LeanDirac.substrateRadialWell 19 ((19 - t)^2) ≤ (16 / 361 : ℝ) * t^6 := by
  have hpow : (38 - t)^6 ≤ (38 : ℝ)^6 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 6
  calc
    _ = t^6 * (38 - t)^6 / (4 * (19 : ℝ)^8) := by
      unfold LeanDirac.substrateRadialWell
      norm_num; ring
    _ ≤ t^6 * (38 : ℝ)^6 / (4 * (19 : ℝ)^8) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
    _ = _ := by norm_num; ring

/-- Actual native sixth-power radial energy uniformly controlled by its native spring
    on every finite zero-plane cube and aligned scalar near-vacuum deficit. -/
theorem native_radial6_spring_bound (N : ℕ) (u : Cube N → ℝ)
    (hx : ∀ y z, u (0, y, z) = 0) (hy : ∀ x z, u (x, 0, z) = 0) (hz : ∀ x y, u (x, y, 0) = 0)
    (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) :
    (∑ x : Cube N, LeanDirac.substrateRadialWell 19 (LeanDirac.density ((alignedState u).chi x))) ≤
      (8192 / 361 : ℝ) * (cubeNativeSpring N u)^3 := by
  have hrad : (∑ x : Cube N,
      LeanDirac.substrateRadialWell 19 (LeanDirac.density ((alignedState u).chi x))) ≤
      (16 / 361 : ℝ) * mass6 u := by
    unfold mass6
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    rw [aligned_density, abs_of_nonneg (hu x).1]
    exact native_radial6_point_bound (u x) (hu x).1 (hu x).2
  calc
    _ ≤ (16 / 361 : ℝ) * mass6 u := hrad
    _ ≤ (16 / 361 : ℝ) * (512 * (cubeNativeSpring N u)^3) :=
      mul_le_mul_of_nonneg_left (native_spring_sobolev N u hx hy hz) (by norm_num)
    _ = _ := by ring

end
end SixthOrderNative

end C19Core
