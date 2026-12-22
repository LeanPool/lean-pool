/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.Bridges
public import LeanPool.Kepler.Text.Packing.Gamma4.Gamma4Deriv4

/-!
# Cert Sound Analytic56

Kepler.Text.Local.PentHexDirect.CertSoundAnalytic56

  64-Corner Concavity/Convexity Checkers & Analytic Bridges for `JEJTVGB_std5_concl`!
  Contents:
  1. 64-corner integer checkers (`deltaX > c`, `deltaX4 < B`, `-deltaX4 < B`),
     plus 3-line `upsX > 0` and `twoEulerAY > 0` on 5-gon ear, middle, and 1B quad boxes.
  2. Exact weighted dihedral `y4`-derivative (`num1` polynomial identity), `taum` `S_3` symmetries,
     `taum` monotonicity in `y4/y5/y6`, and the **Exact Parabolic `y4`-Unimodality Collapse**
     (`lagrangeF_ge_of_y4_lo`) upgraded to `y6 ≤ 301/100` (for `1B_Q_cut` and `1B_Q_std`).

  Trust: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `LocalAuto*` imports.
-/

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Engines.LpCompact


/-! ## 1. 64-Corner Concavity / Convexity Checkers & Elementary Box Preconditions -/

/-- Tetrahedral discriminant evaluated on squared-edge integer inputs. -/
def deltaXZ5 (x1 x2 x3 x4 x5 x6 : ℤ) : ℤ :=
  x1 * x4 * (-x1 + x2 + x3 - x4 + x5 + x6) +
    x2 * x5 * (x1 - x2 + x3 + x4 - x5 + x6) +
    x3 * x6 * (x1 + x2 - x3 + x4 + x5 - x6) -
    x2 * x3 * x4 - x1 * x3 * x5 - x1 * x2 * x6 - x4 * x5 * x6

/-- The fourth discriminant partial derivative on squared-edge integer inputs. -/
def deltaX4Z5 (x1 x2 x3 x4 x5 x6 : ℤ) : ℤ :=
  -x2 * x3 - x1 * x4 + x2 * x5 + x3 * x6 - x5 * x6 +
    x1 * (-x1 + x2 + x3 - x4 + x5 + x6)

/-- Tangent upper bound for `deltaX4` replacing `-x1^2` by `-2*m*x1 + m^2` (affine in all 6 coords).
-/
def d4TanZ5 (m x1 x2 x3 x4 x5 x6 : ℤ) : ℤ :=
  (-2 * m * x1 + m * m) + x1 * (x2 + x3 - 2 * x4 + x5 + x6) + (x5 - x3) * (x2 - x6)

/-- Check the integer polynomial guard on every corner of the six-coordinate box. -/
def allCorners6At5 (p : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool) (l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 : ℤ) :
  Bool :=
  [false, true].all fun b1 => [false, true].all fun b2 => [false, true].all fun b3 =>
  [false, true].all fun b4 => [false, true].all fun b5 => [false, true].all fun b6 =>
    p (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6
      l6)

private theorem all_bool_true_5 {p : Bool → Bool} (h : [false, true].all p = true) (b : Bool) : p b
  = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h; cases b <;> [exact
    h.1; exact h.2]

private theorem allCorners6_5_spec {p : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool} {l1 h1 l2 h2 l3 h3 l4 h4 l5 h5
  l6 h6 : ℤ}
    (h : allCorners6At5 p l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 = true) (b1 b2 b3 b4 b5 b6 : Bool) :
    p (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6
      l6) = true :=
  all_bool_true_5 (all_bool_true_5 (all_bool_true_5 (all_bool_true_5 (all_bool_true_5
    (all_bool_true_5 h b1) b2) b3) b4) b5) b6

/-- Concave quadratic (`a ≤ 0`) exceeds `bound` on `[u, v]` if it does at both endpoints. -/
theorem quad_concave_gt_of_endpoints5 {a b c bound u v t : ℝ} (ha : a ≤ 0)
    (hut : u ≤ t) (htv : t ≤ v) (hu : bound < a * u ^ 2 + b * u + c) (hv : bound < a * v ^ 2 + b * v
      + c) :
    bound < a * t ^ 2 + b * t + c := by
  rcases eq_or_lt_of_le (le_trans hut htv) with huv | huv
  · rw [show t = u by linarith]; exact hu
  · have hid : (v - u) * (a * t ^ 2 + b * t + c - bound) =
        (v - t) * (a * u ^ 2 + b * u + c - bound) + (t - u) * (a * v ^ 2 + b * v + c - bound) +
        (-a) * (v - u) * ((t - u) * (v - t)) := by ring
    have hconc : 0 ≤ (-a) * (v - u) * ((t - u) * (v - t)) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
    rcases eq_or_lt_of_le hut with rfl | hlt
    · exact hu
    · have h1 := mul_pos (sub_pos.mpr hlt) (by linarith : 0 < a * v ^ 2 + b * v + c - bound)
      have h2 := mul_nonneg (by linarith : 0 ≤ v - t) (by linarith : 0 ≤ a * u ^ 2 + b * u + c -
        bound)
      nlinarith only [hid, hconc, h1, h2, huv]

/-- Convex quadratic (`0 ≤ a`) is strictly below `bound` on `[u, v]` if it is at both endpoints. -/
theorem quad_convex_lt_of_endpoints5 {a b c bound u v t : ℝ} (ha : 0 ≤ a)
    (hut : u ≤ t) (htv : t ≤ v) (hu : a * u ^ 2 + b * u + c < bound) (hv : a * v ^ 2 + b * v + c <
      bound) :
    a * t ^ 2 + b * t + c < bound := by
  have := quad_concave_gt_of_endpoints5 (a := -a) (b := -b) (c := -c) (bound := -bound) (by
    linarith) hut htv (by linarith) (by linarith); linarith

/-- Affine function (`a = 0`) is strictly below `bound` on `[u, v]` if at both endpoints. -/
theorem affine_lt_of_endpoints5 {b c bound u v t : ℝ} (hut : u ≤ t) (htv : t ≤ v) (hu : b * u + c <
  bound) (hv : b * v + c < bound) :
    b * t + c < bound := by
  simpa using quad_convex_lt_of_endpoints5 (a := 0) (b := b) (c := c) (bound := bound) le_rfl hut
    htv (by simpa using hu) (by simpa using hv)

private theorem quad_concave_gt_fn5 {φ : ℝ → ℝ} {a bound u v t : ℝ} (ha : a ≤ 0)
    (hφ : ∀ s, φ s = a * s ^ 2 + (φ 1 - φ 0 - a) * s + φ 0) (hut : u ≤ t) (htv : t ≤ v) (hu : bound
      < φ u) (hv : bound < φ v) : bound < φ t := by
  rw [hφ] at *; exact quad_concave_gt_of_endpoints5 ha hut htv hu hv

private theorem quad_convex_lt_fn5 {φ : ℝ → ℝ} {a bound u v t : ℝ} (ha : 0 ≤ a)
    (hφ : ∀ s, φ s = a * s ^ 2 + (φ 1 - φ 0 - a) * s + φ 0) (hut : u ≤ t) (htv : t ≤ v) (hu : φ u <
      bound) (hv : φ v < bound) : φ t < bound := by
  rw [hφ] at *; exact quad_convex_lt_of_endpoints5 ha hut htv hu hv

private theorem affine_lt_fn5 {φ : ℝ → ℝ} {bound u v t : ℝ}
    (hφ : ∀ s, φ s = (φ 1 - φ 0) * s + φ 0) (hut : u ≤ t) (htv : t ≤ v) (hu : φ u < bound) (hv : φ v
      < bound) : φ t < bound := by
  rw [hφ] at *; exact affine_lt_of_endpoints5 hut htv hu hv

private theorem peel6_5 {R : ℝ → Prop} {f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    {l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 x1 x2 x3 x4 x5 x6 : ℝ}
    (hc : ∀ b1 b2 b3 b4 b5 b6 : Bool,
      R (f (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) (cond b4 h4 l4) (cond b5 h5 l5) (cond b6
        h6 l6)))
    (p6 : ∀ b1 b2 b3 b4 b5 : Bool,
      R (f (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) (cond b4 h4 l4) (cond b5 h5 l5) l6) →
      R (f (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) (cond b4 h4 l4) (cond b5 h5 l5) h6) →
      R (f (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) (cond b4 h4 l4) (cond b5 h5 l5) x6))
    (p5 : ∀ b1 b2 b3 b4 : Bool,
      R (f (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) (cond b4 h4 l4) l5 x6) →
      R (f (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) (cond b4 h4 l4) h5 x6) →
      R (f (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) (cond b4 h4 l4) x5 x6))
    (p4 : ∀ b1 b2 b3 : Bool,
      R (f (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) l4 x5 x6) →
      R (f (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) h4 x5 x6) →
      R (f (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) x4 x5 x6))
    (p3 : ∀ b1 b2 : Bool,
      R (f (cond b1 h1 l1) (cond b2 h2 l2) l3 x4 x5 x6) →
      R (f (cond b1 h1 l1) (cond b2 h2 l2) h3 x4 x5 x6) →
      R (f (cond b1 h1 l1) (cond b2 h2 l2) x3 x4 x5 x6))
    (p2 : ∀ b1 : Bool, R (f (cond b1 h1 l1) l2 x3 x4 x5 x6) → R (f (cond b1 h1 l1) h2 x3 x4 x5 x6) →
      R (f (cond b1 h1 l1) x2 x3 x4 x5 x6))
    (p1 : R (f l1 x2 x3 x4 x5 x6) → R (f h1 x2 x3 x4 x5 x6) → R (f x1 x2 x3 x4 x5 x6)) :
    R (f x1 x2 x3 x4 x5 x6) :=
  p1 (p2 false (p3 false false (p4 false false false (p5 false false false false (p6 false false
    false false false (hc false false false false false false) (hc false false false false false
    true)) (p6 false false false false true (hc false false false false true false) (hc false false
    false false true true))) (p5 false false false true (p6 false false false true false (hc false
    false false true false false) (hc false false false true false true)) (p6 false false false true
    true (hc false false false true true false) (hc false false false true true true)))) (p4 false
    false true (p5 false false true false (p6 false false true false false (hc false false true
    false false false) (hc false false true false false true)) (p6 false false true false true (hc
    false false true false true false) (hc false false true false true true))) (p5 false false true
    true (p6 false false true true false (hc false false true true false false) (hc false false true
    true false true)) (p6 false false true true true (hc false false true true true false) (hc false
    false true true true true))))) (p3 false true (p4 false true false (p5 false true false false
    (p6 false true false false false (hc false true false false false false) (hc false true false
    false false true)) (p6 false true false false true (hc false true false false true false) (hc
    false true false false true true))) (p5 false true false true (p6 false true false true false
    (hc false true false true false false) (hc false true false true false true)) (p6 false true
    false true true (hc false true false true true false) (hc false true false true true true))))
    (p4 false true true (p5 false true true false (p6 false true true false false (hc false true
    true false false false) (hc false true true false false true)) (p6 false true true false true
    (hc false true true false true false) (hc false true true false true true))) (p5 false true true
    true (p6 false true true true false (hc false true true true false false) (hc false true true
    true false true)) (p6 false true true true true (hc false true true true true false) (hc false
    true true true true true))))))
     (p2 true (p3 true false (p4 true false false (p5 true false false false (p6 true false false
       false false (hc true false false false false false) (hc true false false false false true))
       (p6 true false false false true (hc true false false false true false) (hc true false false
       false true true))) (p5 true false false true (p6 true false false true false (hc true false
       false true false false) (hc true false false true false true)) (p6 true false false true true
       (hc true false false true true false) (hc true false false true true true)))) (p4 true false
       true (p5 true false true false (p6 true false true false false (hc true false true false
       false false) (hc true false true false false true)) (p6 true false true false true (hc true
       false true false true false) (hc true false true false true true))) (p5 true false true true
       (p6 true false true true false (hc true false true true false false) (hc true false true true
       false true)) (p6 true false true true true (hc true false true true true false) (hc true
       false true true true true))))) (p3 true true (p4 true true false (p5 true true false false
       (p6 true true false false false (hc true true false false false false) (hc true true false
       false false true)) (p6 true true false false true (hc true true false false true false) (hc
       true true false false true true))) (p5 true true false true (p6 true true false true false
       (hc true true false true false false) (hc true true false true false true)) (p6 true true
       false true true (hc true true false true true false) (hc true true false true true true))))
       (p4 true true true (p5 true true true false (p6 true true true false false (hc true true true
       false false false) (hc true true true false false true)) (p6 true true true false true (hc
       true true true false true false) (hc true true true false true true))) (p5 true true true
       true (p6 true true true true false (hc true true true true false false) (hc true true true
       true false true)) (p6 true true true true true (hc true true true true true false) (hc true
       true true true true true))))))

/-- 64-corner lower bound `bound < deltaX` on any nonnegative real box. -/
theorem deltaX_gt_of_corners6_5 {bound l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 x1 x2 x3 x4 x5 x6 : ℝ}
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3) (hl4 : 0 ≤ l4) (hl5 : 0 ≤ l5) (hl6 : 0 ≤ l6)
    (hx1 : l1 ≤ x1 ∧ x1 ≤ h1) (hx2 : l2 ≤ x2 ∧ x2 ≤ h2) (hx3 : l3 ≤ x3 ∧ x3 ≤ h3)
    (hx4 : l4 ≤ x4 ∧ x4 ≤ h4) (hx5 : l5 ≤ x5 ∧ x5 ≤ h5) (hx6 : l6 ≤ x6 ∧ x6 ≤ h6)
    (hcorners : ∀ b1 b2 b3 b4 b5 b6 : Bool,
      bound < deltaX (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) (cond b4 h4 l4) (cond b5 h5 l5)
        (cond b6 h6 l6)) :
    bound < deltaX x1 x2 x3 x4 x5 x6 := by
  have hc : ∀ {l h : ℝ}, 0 ≤ l → l ≤ h → ∀ b : Bool, 0 ≤ cond b h l := fun hl hx b => by cases b <;>
    simp <;> linarith
  refine peel6_5 (R := fun y => bound < y) (f := deltaX) hcorners
    (fun b1 b2 b3 b4 b5 hL hR => quad_concave_gt_fn5 (φ := fun s => deltaX (cond b1 h1 l1) (cond b2
      h2 l2) (cond b3 h3 l3) (cond b4 h4 l4) (cond b5 h5 l5) s)
      (a := -(cond b3 h3 l3)) (by linarith [hc hl3 (le_trans hx3.1 hx3.2) b3])
      (fun _ => by unfold deltaX; ring) hx6.1 hx6.2 hL hR)
    (fun b1 b2 b3 b4 hL hR => quad_concave_gt_fn5 (φ := fun s => deltaX (cond b1 h1 l1) (cond b2 h2
      l2) (cond b3 h3 l3) (cond b4 h4 l4) s x6)
      (a := -(cond b2 h2 l2)) (by linarith [hc hl2 (le_trans hx2.1 hx2.2) b2])
      (fun _ => by unfold deltaX; ring) hx5.1 hx5.2 hL hR)
    (fun b1 b2 b3 hL hR => quad_concave_gt_fn5 (φ := fun s => deltaX (cond b1 h1 l1) (cond b2 h2 l2)
      (cond b3 h3 l3) s x5 x6)
      (a := -(cond b1 h1 l1)) (by linarith [hc hl1 (le_trans hx1.1 hx1.2) b1])
      (fun _ => by unfold deltaX; ring) hx4.1 hx4.2 hL hR)
    (fun b1 b2 hL hR => quad_concave_gt_fn5 (φ := fun s => deltaX (cond b1 h1 l1) (cond b2 h2 l2) s
      x4 x5 x6)
      (a := -x6) (by linarith) (fun _ => by unfold deltaX; ring) hx3.1 hx3.2 hL hR)
    (fun b1 hL hR => quad_concave_gt_fn5 (φ := fun s => deltaX (cond b1 h1 l1) s x3 x4 x5 x6)
      (a := -x5) (by linarith) (fun _ => by unfold deltaX; ring) hx2.1 hx2.2 hL hR)
    (fun hL hR => quad_concave_gt_fn5 (φ := fun s => deltaX s x2 x3 x4 x5 x6)
      (a := -x4) (by linarith) (fun _ => by unfold deltaX; ring) hx1.1 hx1.2 hL hR)

private theorem allCorners6_5_real_lt (D B : ℤ) (k : ℕ) (l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 : ℤ)
    {gZ : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ} {gR : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (hk : 0 < (D : ℝ) ^ k)
    (hchk : ∀ b1 b2 b3 b4 b5 b6 : Bool, gZ (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) (cond b4
      h4 l4) (cond b5 h5 l5) (cond b6 h6 l6) < B * D ^ k)
    (hhom : ∀ a1 a2 a3 a4 a5 a6 : ℤ, gR ((a1 : ℝ) / D) ((a2 : ℝ) / D) ((a3 : ℝ) / D) ((a4 : ℝ) / D)
      ((a5 : ℝ) / D) ((a6 : ℝ) / D) = (gZ a1 a2 a3 a4 a5 a6 : ℝ) / (D : ℝ) ^ k)
    (b1 b2 b3 b4 b5 b6 : Bool) :
    gR (cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D)) (cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D)) (cond b3 ((h3
      : ℝ) / D) ((l3 : ℝ) / D))
       (cond b4 ((h4 : ℝ) / D) ((l4 : ℝ) / D)) (cond b5 ((h5 : ℝ) / D) ((l5 : ℝ) / D)) (cond b6 ((h6
         : ℝ) / D) ((l6 : ℝ) / D)) < (B : ℝ) := by
  have hR : (gZ (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) (cond b4 h4 l4) (cond b5 h5 l5)
    (cond b6 h6 l6) : ℝ) < ((B * D ^ k : ℤ) : ℝ) := by exact_mod_cast hchk b1 b2 b3 b4 b5 b6
  have hcond : ∀ (b : Bool) (h l : ℤ), cond b ((h : ℝ) / D) ((l : ℝ) / D) = ((cond b h l : ℤ) : ℝ) /
    D := fun b h l => by cases b <;> rfl
  simp only [hcond]; rw [hhom, div_lt_iff₀ hk]; push_cast at hR ⊢; linarith

/-- Integer-scaled 64-corner lower bound `(c : ℝ) < deltaX x1..x6`. -/
theorem deltaX_gt_of_allCorners5 (D c l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 : ℤ) (hD : 0 < D)
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3) (hl4 : 0 ≤ l4) (hl5 : 0 ≤ l5) (hl6 : 0 ≤ l6)
    (hchk : allCorners6At5 (fun a1 a2 a3 a4 a5 a6 => decide (c * D * D * D < deltaXZ5 a1 a2 a3 a4 a5
      a6)) l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 = true)
    {x1 x2 x3 x4 x5 x6 : ℝ} (hx1 : (l1 : ℝ) / D ≤ x1 ∧ x1 ≤ (h1 : ℝ) / D) (hx2 : (l2 : ℝ) / D ≤ x2 ∧
      x2 ≤ (h2 : ℝ) / D)
    (hx3 : (l3 : ℝ) / D ≤ x3 ∧ x3 ≤ (h3 : ℝ) / D) (hx4 : (l4 : ℝ) / D ≤ x4 ∧ x4 ≤ (h4 : ℝ) / D)
    (hx5 : (l5 : ℝ) / D ≤ x5 ∧ x5 ≤ (h5 : ℝ) / D) (hx6 : (l6 : ℝ) / D ≤ x6 ∧ x6 ≤ (h6 : ℝ) / D) :
    (c : ℝ) < deltaX x1 x2 x3 x4 x5 x6 := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  refine deltaX_gt_of_corners6_5 (div_nonneg (by exact_mod_cast hl1) hDr.le) (div_nonneg (by
    exact_mod_cast hl2) hDr.le)
    (div_nonneg (by exact_mod_cast hl3) hDr.le) (div_nonneg (by exact_mod_cast hl4) hDr.le)
    (div_nonneg (by exact_mod_cast hl5) hDr.le) (div_nonneg (by exact_mod_cast hl6) hDr.le) hx1 hx2
      hx3 hx4 hx5 hx6 fun b1 b2 b3 b4 b5 b6 => ?_
  have h := allCorners6_5_real_lt D (-c) 3 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 (gZ := fun a1 a2 a3
    a4 a5 a6 => -deltaXZ5 a1 a2 a3 a4 a5 a6)
    (gR := fun a1 a2 a3 a4 a5 a6 => -deltaX a1 a2 a3 a4 a5 a6) (by positivity)
    (fun b1 b2 b3 b4 b5 b6 => by
      have hz := of_decide_eq_true (allCorners6_5_spec hchk b1 b2 b3 b4 b5 b6)
      linarith [show (-c) * D ^ 3 = -(c * D * D * D) by ring])
    (fun a1 a2 a3 a4 a5 a6 => by unfold deltaX deltaXZ5; push_cast; field_simp [hDr.ne']) b1 b2 b3
      b4 b5 b6
  push_cast at h; linarith

private theorem allCorners6_5_affine1_lt {D B l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 : ℤ}
    {gZ : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ} {G : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (hD : 0 < D)
    (hchk : allCorners6At5 (fun a1 a2 a3 a4 a5 a6 =>
      decide (gZ a1 a2 a3 a4 a5 a6 < B * D * D)) l1 h1
      l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 = true)
    (hhom : ∀ a1 a2 a3 a4 a5 a6 : ℤ, G ((a1 : ℝ) / D) ((a2 : ℝ) / D) ((a3 : ℝ) / D) ((a4 : ℝ) / D)
      ((a5 : ℝ) / D) ((a6 : ℝ) / D) = (gZ a1 a2 a3 a4 a5 a6 : ℝ) / (D : ℝ) ^ 2)
    {x1 x2 x3 x4 x5 x6 : ℝ} (hx2 : (l2 : ℝ) / D ≤ x2 ∧ x2 ≤ (h2 : ℝ) / D) (hx3 : (l3 : ℝ) / D ≤ x3 ∧
      x3 ≤ (h3 : ℝ) / D)
    (hx4 : (l4 : ℝ) / D ≤ x4 ∧ x4 ≤ (h4 : ℝ) / D) (hx5 : (l5 : ℝ) / D ≤ x5 ∧ x5 ≤ (h5 : ℝ) / D) (hx6
      : (l6 : ℝ) / D ≤ x6 ∧ x6 ≤ (h6 : ℝ) / D)
    (ha6 : ∀ a1 a2 a3 a4 a5 s : ℝ, G a1 a2 a3 a4 a5 s = (G a1 a2 a3 a4 a5 1 - G a1 a2 a3 a4 a5 0) *
      s + G a1 a2 a3 a4 a5 0)
    (ha5 : ∀ a1 a2 a3 a4 a6 s : ℝ, G a1 a2 a3 a4 s a6 = (G a1 a2 a3 a4 1 a6 - G a1 a2 a3 a4 0 a6) *
      s + G a1 a2 a3 a4 0 a6)
    (ha4 : ∀ a1 a2 a3 a5 a6 s : ℝ, G a1 a2 a3 s a5 a6 = (G a1 a2 a3 1 a5 a6 - G a1 a2 a3 0 a5 a6) *
      s + G a1 a2 a3 0 a5 a6)
    (ha3 : ∀ a1 a2 a4 a5 a6 s : ℝ, G a1 a2 s a4 a5 a6 = (G a1 a2 1 a4 a5 a6 - G a1 a2 0 a4 a5 a6) *
      s + G a1 a2 0 a4 a5 a6)
    (ha2 : ∀ a1 a3 a4 a5 a6 s : ℝ, G a1 s a3 a4 a5 a6 = (G a1 1 a3 a4 a5 a6 - G a1 0 a3 a4 a5 a6) *
      s + G a1 0 a3 a4 a5 a6)
    (p1 : G ((l1 : ℝ) / D) x2 x3 x4 x5 x6 < (B : ℝ) → G ((h1 : ℝ) / D) x2 x3 x4 x5 x6 < (B : ℝ) → G
      x1 x2 x3 x4 x5 x6 < (B : ℝ)) :
    G x1 x2 x3 x4 x5 x6 < (B : ℝ) := by
  have hcor := allCorners6_5_real_lt D B 2 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6
    (by exact_mod_cast (pow_pos hD 2))
    (fun b1 b2 b3 b4 b5 b6 => by
      have hz := of_decide_eq_true (allCorners6_5_spec hchk b1 b2 b3 b4 b5 b6)
      linarith [show B * D ^ 2 = B * D * D by ring]) hhom
  exact peel6_5 (R := fun y => y < (B : ℝ)) (f := G) hcor
    (fun b1 b2 b3 b4 b5 => affine_lt_fn5 (ha6 _ _ _ _ _) hx6.1 hx6.2) (fun b1 b2 b3 b4 =>
      affine_lt_fn5 (ha5 _ _ _ _ x6) hx5.1 hx5.2)
    (fun b1 b2 b3 => affine_lt_fn5 (ha4 _ _ _ x5 x6) hx4.1 hx4.2) (fun b1 b2 => affine_lt_fn5 (ha3 _
      _ x4 x5 x6) hx3.1 hx3.2)
    (fun b1 => affine_lt_fn5 (ha2 _ x3 x4 x5 x6) hx2.1 hx2.2) p1

theorem deltaX4_lt_of_allCorners5 (D m B l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 : ℤ) (hD : 0 < D)
    (hchk : allCorners6At5 (fun a1 a2 a3 a4 a5 a6 => decide (d4TanZ5 m a1 a2 a3 a4 a5 a6 < B * D *
      D)) l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 = true)
    {x1 x2 x3 x4 x5 x6 : ℝ} (hx1 : (l1 : ℝ) / D ≤ x1 ∧ x1 ≤ (h1 : ℝ) / D) (hx2 : (l2 : ℝ) / D ≤ x2 ∧
      x2 ≤ (h2 : ℝ) / D)
    (hx3 : (l3 : ℝ) / D ≤ x3 ∧ x3 ≤ (h3 : ℝ) / D) (hx4 : (l4 : ℝ) / D ≤ x4 ∧ x4 ≤ (h4 : ℝ) / D)
    (hx5 : (l5 : ℝ) / D ≤ x5 ∧ x5 ≤ (h5 : ℝ) / D) (hx6 : (l6 : ℝ) / D ≤ x6 ∧ x6 ≤ (h6 : ℝ) / D) :
    deltaX4 x1 x2 x3 x4 x5 x6 < (B : ℝ) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  set mr : ℝ := (m : ℝ) / D
  let F (a1 a2 a3 a4 a5 a6 : ℝ) : ℝ := (-2 * mr * a1 + mr * mr) + a1 * (a2 + a3 - 2 * a4 + a5 + a6)
    + (a5 - a3) * (a2 - a6)
  have hle : F x1 x2 x3 x4 x5 x6 - deltaX4 x1 x2 x3 x4 x5 x6 = (x1 - mr) ^ 2 := by
    dsimp only [F]
    unfold deltaX4
    ring
  have hF : F x1 x2 x3 x4 x5 x6 < (B : ℝ) := allCorners6_5_affine1_lt (gZ := d4TanZ5 m) (G := F) hD
    hchk
    (fun a1 a2 a3 a4 a5 a6 => by dsimp only [F, mr]; unfold d4TanZ5; push_cast; field_simp
      [hDr.ne'])
    hx2 hx3 hx4 hx5 hx6
    (fun _ _ _ _ _ s => by dsimp only [F]; ring)
    (fun _ _ _ _ _ s => by dsimp only [F]; ring)
    (fun _ _ _ _ _ s => by dsimp only [F]; ring) (fun _ _ _ _ _ s => by dsimp only [F]; ring) (fun _
      _ _ _ _ s => by dsimp only [F]; ring)
    (fun hL hR => affine_lt_fn5 (φ := fun s => F s x2 x3 x4 x5 x6)
      (fun s => by dsimp only [F]; ring) hx1.1 hx1.2 hL hR)
  linarith [sq_nonneg (x1 - mr)]

/-- Integer-scaled 64-corner upper bound `-deltaX4 x1..x6 < (B : ℝ)` (convex in `x1`, affine in
`x2..x6`). -/
theorem negDeltaX4_lt_of_allCorners5 (D B l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 : ℤ) (hD : 0 < D)
    (hchk : allCorners6At5 (fun a1 a2 a3 a4 a5 a6 => decide (-deltaX4Z5 a1 a2 a3 a4 a5 a6 < B * D *
      D)) l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 = true)
    {x1 x2 x3 x4 x5 x6 : ℝ} (hx1 : (l1 : ℝ) / D ≤ x1 ∧ x1 ≤ (h1 : ℝ) / D) (hx2 : (l2 : ℝ) / D ≤ x2 ∧
      x2 ≤ (h2 : ℝ) / D)
    (hx3 : (l3 : ℝ) / D ≤ x3 ∧ x3 ≤ (h3 : ℝ) / D) (hx4 : (l4 : ℝ) / D ≤ x4 ∧ x4 ≤ (h4 : ℝ) / D)
    (hx5 : (l5 : ℝ) / D ≤ x5 ∧ x5 ≤ (h5 : ℝ) / D) (hx6 : (l6 : ℝ) / D ≤ x6 ∧ x6 ≤ (h6 : ℝ) / D) :
    -deltaX4 x1 x2 x3 x4 x5 x6 < (B : ℝ) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  let G (a1 a2 a3 a4 a5 a6 : ℝ) : ℝ := -deltaX4 a1 a2 a3 a4 a5 a6
  exact allCorners6_5_affine1_lt (gZ := fun a1 a2 a3 a4 a5 a6 => -deltaX4Z5 a1 a2 a3 a4 a5 a6) (G :=
    G) hD hchk
    (fun a1 a2 a3 a4 a5 a6 => by dsimp only [G]; unfold deltaX4 deltaX4Z5; push_cast; field_simp
      [hDr.ne'])
    hx2 hx3 hx4 hx5 hx6
    (fun _ _ _ _ _ s => by dsimp only [G]; unfold deltaX4; ring)
    (fun _ _ _ _ _ s => by dsimp only [G]; unfold deltaX4; ring)
    (fun _ _ _ _ _ s => by dsimp only [G]; unfold deltaX4; ring)
    (fun _ _ _ _ _ s => by dsimp only [G]; unfold deltaX4; ring)
    (fun _ _ _ _ _ s => by dsimp only [G]; unfold deltaX4; ring)
    (fun hL hR => quad_convex_lt_fn5 (φ := fun s => G s x2 x3 x4 x5 x6) (a := 1) (by norm_num) (fun
      s => by dsimp only [G]; unfold deltaX4; ring) hx1.1 hx1.2 hL hR)

/-- 3-line strict positivity of `upsX (a*a) (b*b) (c*c)` on any 5-gon face (`a,b ∈ [2, 63/25], c ∈
[2, 3237/1000]`). -/
theorem upsX_pos_of_pent_face {a b c : ℝ}
    (ha : 2 ≤ a ∧ a ≤ 63 / 25) (hb : 2 ≤ b ∧ b ≤ 63 / 25) (hc : 2 ≤ c ∧ c ≤ 3237 / 1000) :
    0 < upsX (a * a) (b * b) (c * c) := by
  rw [show upsX (a * a) (b * b) (c * c) = (a + b + c) * (a + b - c) * (a + c - b) * (b + c - a) by
    unfold upsX; ring]
  have h1 : 0 < a + b + c := by linarith
  have h2 : 0 < a + b - c := by linarith
  have h3 : 0 < a + c - b := by linarith
  have h4 : 0 < b + c - a := by linarith
  positivity

private theorem twoEulerAY_pos_of_pent_box {y1 y2 y3 y4 y5 y6 u4 u5 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 0 ≤ y4 ∧ y4 ≤ u4) (hy5 : 0 ≤ y5 ∧ y5 ≤ u5) (hy6 : 0 ≤ y6 ∧ y6 ≤ u5) (_hu5 : 8 ≤ u5 ^ 2)
    (hsum : 0 < 2 * (4 ^ 2 - u4 ^ 2) + (63 / 25 : ℝ) * (8 - u5 ^ 2) + (63 / 25 : ℝ) * (8 - u5 ^ 2))
      :
    0 < twoEulerAY y1 y2 y3 y4 y5 y6 := by
  rw [show twoEulerAY y1 y2 y3 y4 y5 y6 = y1 * ((y2 + y3) ^ 2 - y4 ^ 2) + y2 * (y1 ^ 2 + y3 ^ 2 - y5
    ^ 2) + y3 * (y1 ^ 2 + y2 ^ 2 - y6 ^ 2) by unfold twoEulerAY; ring]
  have h1 : 4 ^ 2 - u4 ^ 2 ≤ (y2 + y3) ^ 2 - y4 ^ 2 := by nlinarith only [hy2.1, hy3.1, hy4.1,
    hy4.2]
  have h2 : 8 - u5 ^ 2 ≤ y1 ^ 2 + y3 ^ 2 - y5 ^ 2 := by nlinarith only [hy1.1, hy3.1, hy5.1, hy5.2]
  have h3 : 8 - u5 ^ 2 ≤ y1 ^ 2 + y2 ^ 2 - y6 ^ 2 := by nlinarith only [hy1.1, hy2.1, hy6.1, hy6.2]
  have hm1 : 2 * (4 ^ 2 - u4 ^ 2) ≤ y1 * ((y2 + y3) ^ 2 - y4 ^ 2) := by
    have : 0 ≤ 4 ^ 2 - u4 ^ 2 := by nlinarith only [hsum, _hu5]
    nlinarith only [h1, hy1.1, this]
  have hm2 : (63 / 25 : ℝ) * (8 - u5 ^ 2) ≤ y2 * (y1 ^ 2 + y3 ^ 2 - y5 ^ 2) := by
    have : 8 - u5 ^ 2 ≤ 0 := by linarith only [_hu5]
    nlinarith only [h2, hy2.1, hy2.2, this]
  have hm3 : (63 / 25 : ℝ) * (8 - u5 ^ 2) ≤ y3 * (y1 ^ 2 + y2 ^ 2 - y6 ^ 2) := by
    have : 8 - u5 ^ 2 ≤ 0 := by linarith only [_hu5]
    nlinarith only [h3, hy3.1, hy3.2, this]
  linarith only [hsum, hm1, hm2, hm3]

/-- Strict positivity of `twoEulerAY` on any 5/6-gon ear or 1B quad box (`y4 ≤ 3237/1000, y5, y6 ≤
301/100`). -/
theorem twoEulerAY_pos_of_pent_ear {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 0 ≤ y4 ∧ y4 ≤ 3237 / 1000) (hy5 : 0 ≤ y5 ∧ y5 ≤ 301 / 100) (hy6 : 0 ≤ y6 ∧ y6 ≤ 301 /
      100) :
    0 < twoEulerAY y1 y2 y3 y4 y5 y6 :=
  twoEulerAY_pos_of_pent_box hy1 hy2 hy3 hy4 hy5 hy6 (by norm_num) (by norm_num)

/-- Strict positivity of `twoEulerAY` on any 5-gon middle triangle box (`y4 ≤ 63/25, y5, y6 ≤
3237/1000`). -/
theorem twoEulerAY_pos_of_pent_mid {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 0 ≤ y4 ∧ y4 ≤ 63 / 25) (hy5 : 0 ≤ y5 ∧ y5 ≤ 3237 / 1000) (hy6 : 0 ≤ y6 ∧ y6 ≤ 3237 /
      1000) :
    0 < twoEulerAY y1 y2 y3 y4 y5 y6 :=
  twoEulerAY_pos_of_pent_box hy1 hy2 hy3 hy4 hy5 hy6 (by norm_num) (by norm_num)

theorem sqrt_4_mul_sq_mul_5 {y d : ℝ} (hy : 0 < y) :
    Real.sqrt (4 * (y * y) * d) = 2 * y * Real.sqrt d := by
  rw [show 4 * (y * y) * d = (2 * y) ^ 2 * d by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by
    linarith)]

/-- 4-triangle Lagrange functional `0.5*taum + cDih*(dih1 - dih2 - dih3) + r1*(2*y1 - y2 - y3)`. -/
noncomputable def lagrangeFGen5 (cDih r1 : ℝ) (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  (1 / 2 : ℝ) * taum y1 y2 y3 y4 y5 y6 +
  cDih * (dihY y1 y2 y3 y4 y5 y6 - dihY y2 y3 y1 y5 y6 y4 - dihY y3 y1 y2 y6 y4 y5) +
  r1 * (2 * y1 - y2 - y3)

/-- Concrete unified `1B` Lagrange functional (`cDih = 33/200`, `r1 = -11/100`). -/
noncomputable def lagrangeF56 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  lagrangeFGen5 (33 / 200) (-11 / 100) y1 y2 y3 y4 y5 y6

/-! ## 2. `taum` Symmetries, Exact Weighted `y4`-Derivative & Parabolic Unimodality Collapse -/

theorem taum_eq_rho_dihY (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y2 y3 y4 y5 y6 =
      rho y1 * dihY y1 y2 y3 y4 y5 y6 + rho y2 * dihY y2 y3 y1 y5 y6 y4 +
      rho y3 * dihY y3 y1 y2 y6 y4 y5 - (Real.pi + sol0) :=
  taum_eq_rhoDih y1 y2 y3 y4 y5 y6

theorem dihY_swap23_5 (y1 y2 y3 y4 y5 y6 : ℝ) :
    dihY y1 y3 y2 y4 y6 y5 = dihY y1 y2 y3 y4 y5 y6 := by
  unfold dihY dihXf deltaX deltaX4; congr 3 <;> ring

theorem taum_swap23_5 (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y3 y2 y4 y6 y5 = taum y1 y2 y3 y4 y5 y6 := by
  rw [taum_eq_rho_dihY, taum_eq_rho_dihY,
      dihY_swap23_5 y1 y2 y3 y4 y5 y6, dihY_swap23_5 y3 y1 y2 y6 y4 y5, dihY_swap23_5 y2 y3 y1 y5 y6
        y4]; ring

theorem taum_cyc_5 (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y2 y3 y1 y5 y6 y4 = taum y1 y2 y3 y4 y5 y6 := by
  rw [taum_eq_rho_dihY, taum_eq_rho_dihY]; ring

theorem lagrangeF56_swap23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    lagrangeF56 y1 y3 y2 y4 y6 y5 = lagrangeF56 y1 y2 y3 y4 y5 y6 := by
  unfold lagrangeF56 lagrangeFGen5
  rw [taum_swap23_5, dihY_swap23_5 y1 y2 y3 y4 y5 y6, dihY_swap23_5 y3 y1 y2 y6 y4 y5, dihY_swap23_5
    y2 y3 y1 y5 y6 y4]; ring

/-- Exact `y4`-derivative of `e1*dih1 + e2*dih2 + e3*dih3` expressed via `num1`. -/
theorem weightedDih_hasDerivAt_y4_5 (e1 e2 e3 y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) (hu : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4)) :
    HasDerivAt
      (fun t => e1 * dihY y1 y2 y3 t y5 y6 + e2 * dihY y2 y3 y1 y5 y6 t + e3 * dihY y3 y1 y2 y6 t
        y5)
      (2 * y4 * (y1 * y2 ^ 2 * y3 ^ 2 / 64) *
        num1 e1 e2 e3 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) /
        (Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * upsX (y2 * y2) (y3 * y3) (y4 * y4)))
      y4 := by
  have hd2 : 0 < deltaY y2 y3 y1 y5 y6 y4 := by
    unfold deltaY at hd ⊢
    rw [g4d_deltaX_p231564]
    exact hd
  have hd3 : 0 < deltaY y3 y1 y2 y6 y4 y5 := by
    unfold deltaY at hd ⊢
    rw [g4d_deltaX_p312645]
    exact hd
  refine (((dihY_hasDerivAt_y4 y1 y2 y3 y4 y5 y6 hy1 hd).const_mul e1 |>.add
    ((dihY_hasDerivAt_y6 y2 y3 y1 y5 y6 y4 hy2 hd2).const_mul e2)).add ((dihY_hasDerivAt_y5 y3 y1 y2
      y6 y4 y5 hy3 hd3).const_mul e3)).congr_deriv ?_
  set D := deltaY y1 y2 y3 y4 y5 y6; set U := upsX (y2 * y2) (y3 * y3) (y4 * y4)
  have hD2 := g4d_deltaX_p231564 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
  have hD3 := g4d_deltaX_p312645 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
  have hu3 : upsX (y3 * y3) (y2 * y2) (y4 * y4) = U := by unfold U upsX; ring
  have hmul : Real.sqrt D * U ≠ 0 := mul_ne_zero (Real.sqrt_pos.mpr hd).ne' hu.ne'
  simp only [g4dDDihY4, g4dDDihY5, g4dDDihY6, g4dDihX4, g4dDihX5, g4dDihX6, hD2, hD3, hu3]
  change e1 * (2 * y4 * (2 * (y1 * y1) / Real.sqrt (4 * (y1 * y1) * D))) +
      e2 * (2 * y4 * (-2 * (y2 * y2) * deltaX5 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4
        * y4) / (Real.sqrt (4 * (y2 * y2) * D) * U))) +
      e3 * (2 * y4 * (-2 * (y3 * y3) * g4dDX6 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5
        * y5) / (Real.sqrt (4 * (y3 * y3) * D) * U))) =
      2 * y4 * (y1 * y2 ^ 2 * y3 ^ 2 / 64) * num1 e1 e2 e3 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2
        y6) / (Real.sqrt D * U)
  rw [sqrt_4_mul_sq_mul_5 hy1, sqrt_4_mul_sq_mul_5 hy2, sqrt_4_mul_sq_mul_5 hy3]
  apply mul_right_cancel₀ hmul; rw [div_mul_cancel₀ _ hmul]
  field_simp [(Real.sqrt_pos.mpr hd).ne', hu.ne', hy1.ne', hy2.ne', hy3.ne']
  unfold U num1 xrr g4dDX6 deltaX5 upsX; field_simp [hy1.ne', hy2.ne', hy3.ne']; ring

/-- `taum` monotonicity in `y4` from `0 < num1 (rho y1) (rho y2) (rho y3) u v w`. -/
theorem taum_mono_y4_5 (y1 y2 y3 p q y5 y6 : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hp : 0
  < p) (hpq : p ≤ q)
    (hd : ∀ t ∈ Set.Icc p q, 0 < deltaY y1 y2 y3 t y5 y6) (hu : ∀ t ∈ Set.Icc p q, 0 < upsX (y2 *
      y2) (y3 * y3) (t * t))
    (hnum : ∀ t ∈ Set.Icc p q, 0 < num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 t) (xrr y1 y3 y5) (xrr
      y1 y2 y6)) :
    taum y1 y2 y3 p y5 y6 ≤ taum y1 y2 y3 q y5 y6 := by
  have hderiv : ∀ t ∈ Set.Icc p q, HasDerivAt (fun s => taum y1 y2 y3 s y5 y6)
      (2 * t * (y1 * y2 ^ 2 * y3 ^ 2 / 64) * num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 t) (xrr y1
        y3 y5) (xrr y1 y2 y6) /
        (Real.sqrt (deltaY y1 y2 y3 t y5 y6) * upsX (y2 * y2) (y3 * y3) (t * t))) t := fun t ht =>
          by
    have h := (weightedDih_hasDerivAt_y4_5 (rho y1) (rho y2) (rho y3) y1 y2 y3 t y5 y6 hy1 hy2 hy3
      (hd t ht) (hu t ht)).sub_const (Real.pi + sol0)
    rwa [show (fun x => rho y1 * dihY y1 y2 y3 x y5 y6 + rho y2 * dihY y2 y3 y1 y5 y6 x + rho y3 *
      dihY y3 y1 y2 y6 x y5 - (Real.pi + sol0)) =
      fun s => taum y1 y2 y3 s y5 y6 from funext fun s => (taum_eq_rho_dihY y1 y2 y3 s y5 y6).symm]
        at h
  exact monotoneOn_of_deriv_nonneg (convex_Icc p q) (fun t ht => (hderiv t
    ht).continuousAt.continuousWithinAt)
    (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt) (fun t ht
      => by
      have htc := interior_subset ht; rw [(hderiv t htc).deriv]
      have : 0 < t := lt_of_lt_of_le hp htc.1; have : 0 < Real.sqrt (deltaY y1 y2 y3 t y5 y6) :=
        Real.sqrt_pos.mpr (hd t htc)
      have := hu t htc; have := hnum t htc; positivity) ⟨le_rfl, hpq⟩ ⟨hpq, le_rfl⟩ hpq

theorem taum_mono_y5_5 (y1 y2 y3 y4 p q y6 : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hp : 0
  < p) (hpq : p ≤ q)
    (hd : ∀ t ∈ Set.Icc p q, 0 < deltaY y1 y2 y3 y4 t y6) (hu : ∀ t ∈ Set.Icc p q, 0 < upsX (y3 *
      y3) (y1 * y1) (t * t))
    (hnum : ∀ t ∈ Set.Icc p q, 0 < num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 t) (xrr y1 y2 y6) (xrr
      y2 y3 y4)) :
    taum y1 y2 y3 y4 p y6 ≤ taum y1 y2 y3 y4 q y6 := by
  rw [← taum_cyc_5 y1 y2 y3 y4 p y6, ← taum_cyc_5 y1 y2 y3 y4 q y6]
  exact taum_mono_y4_5 y2 y3 y1 p q y6 y4 hy2 hy3 hy1 hp hpq
    (fun t ht => by
      unfold deltaY
      rw [g4d_deltaX_p231564]
      exact hd t ht) hu
    fun t ht => by rw [show xrr y3 y1 t = xrr y1 y3 t by unfold xrr; ring, show xrr y2 y1 y6 = xrr
      y1 y2 y6 by unfold xrr; ring]; exact hnum t ht

theorem taum_mono_y6_5 (y1 y2 y3 y4 y5 p q : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hp : 0
  < p) (hpq : p ≤ q)
    (hd : ∀ t ∈ Set.Icc p q, 0 < deltaY y1 y2 y3 y4 y5 t) (hu : ∀ t ∈ Set.Icc p q, 0 < upsX (y1 *
      y1) (y2 * y2) (t * t))
    (hnum : ∀ t ∈ Set.Icc p q, 0 < num1 (rho y3) (rho y1) (rho y2) (xrr y1 y2 t) (xrr y2 y3 y4) (xrr
      y1 y3 y5)) :
    taum y1 y2 y3 y4 y5 p ≤ taum y1 y2 y3 y4 y5 q := by
  rw [← taum_cyc_5 y1 y2 y3 y4 y5 p, ← taum_cyc_5 y2 y3 y1 y5 p y4, ← taum_cyc_5 y1 y2 y3 y4 y5 q, ←
    taum_cyc_5 y2 y3 y1 y5 q y4]
  exact taum_mono_y4_5 y3 y1 y2 p q y4 y5 hy3 hy1 hy2 hp hpq
    (fun t ht => by
      unfold deltaY
      rw [g4d_deltaX_p312645]
      exact hd t ht) hu
    fun t ht => by rw [show xrr y3 y2 y4 = xrr y2 y3 y4 by unfold xrr; ring, show xrr y3 y1 y5 = xrr
      y1 y3 y5 by unfold xrr; ring]; exact hnum t ht

/-! ### Exact Parabolic `y4`-Unimodality Collapse (`6D → 5D`, up to `y6 ≤ 301/100`) -/

theorem dihY_nonneg_5 (y1 y2 y3 y4 y5 y6 : ℝ) : 0 ≤ dihY y1 y2 y3 y4 y5 y6 := by
  unfold dihY dihXf atn2
  set x := Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 *
    y6))
  set y := -deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
  split_ifs with h1 h2 h3
  · linarith [Real.neg_pi_div_two_lt_arctan (y / x)]
  · linarith [Real.arctan_lt_pi_div_two (x / y), Real.pi_pos]
  · have hle0 : Real.arctan (x / y) ≤ Real.arctan 0 :=
      Real.arctan_mono (div_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h3.le)
    rw [Real.arctan_zero] at hle0; linarith [Real.pi_pos]
  · linarith [Real.pi_pos]

private theorem arctan_le_self_of_nonneg5 {t : ℝ} (ht : 0 ≤ t) : Real.arctan t ≤ t := by
  let g : ℝ → ℝ := fun s => s - Real.arctan s
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (1 - 1 / (1 + s ^ 2)) s := fun s _ =>
    (hasDerivAt_id s).sub (Real.hasDerivAt_arctan s)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    fun s hs => by
      rw [(hderiv s (interior_subset hs)).deriv]
      exact sub_nonneg.mpr (div_le_one_of_le₀ (by nlinarith only [sq_nonneg s]) (by positivity))
  have h0 := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [g, Real.arctan_zero, sub_zero] at h0; linarith

private theorem dihY_ge_pi_sub_of_neg_d4_5 {y1 y2 y3 y4 y5 y6 eps : ℝ}
    (hneg : 0 < -deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (_heps : 0 ≤ eps) (heps1 : eps < 1)
    (hsmall : Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) ≤
      eps * (-deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))) :
    Real.pi - eps ≤ dihY y1 y2 y3 y4 y5 y6 := by
  unfold dihY dihXf atn2
  set x := Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 *
    y6))
  set y := -deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
  unfold deltaY at hsmall
  have hxy : x < |y| := by rw [abs_of_pos hneg]; nlinarith only [hneg, heps1, hsmall]
  simp only [not_lt.mpr hxy.le, ↓reduceIte, hneg]
  linarith [le_trans (arctan_le_self_of_nonneg5 (div_nonneg (Real.sqrt_nonneg _) hneg.le))
    ((div_le_iff₀ hneg).mpr hsmall)]

theorem four_delta_add_d4_sq_5 (x1 x2 x3 x4 x5 x6 : ℝ) :
    4 * x1 * deltaX x1 x2 x3 x4 x5 x6 + (deltaX4 x1 x2 x3 x4 x5 x6) ^ 2 =
      upsX x1 x2 x6 * upsX x1 x3 x5 := by unfold deltaX deltaX4 upsX; ring

theorem upsX_pos_of_deltaY_pos_5 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy2 : 0 < y2) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6)) :
    0 < upsX (y2 * y2) (y3 * y3) (y4 * y4) := by
  have hid := four_delta_add_d4_sq_5 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4)
  rw [show deltaX (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) = deltaY y1 y2 y3 y4
    y5 y6 from
      g4d_deltaX_p231564 _ _ _ _ _ _,
    show upsX (y2 * y2) (y1 * y1) (y6 * y6) = upsX (y1 * y1) (y2 * y2) (y6 * y6) by
      unfold upsX
      ring] at hid
  have hy2sq : 0 < y2 * y2 := mul_pos hy2 hy2
  have hsq : 0 ≤ (deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4)) ^ 2 :=
    sq_nonneg _
  have hdelta : 0 < deltaY y1 y2 y3 y4 y5 y6 := hd
  have hprod := mul_pos (mul_pos hy2sq hdelta) (by norm_num : (0 : ℝ) < 4)
  exact pos_of_mul_pos_left (by linarith only [hid, hprod, hsq]) hu126.le

private theorem lagrangeF56_ge_flat_floor {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hd1 : Real.pi - 1 / 1000 ≤ dihY y1 y2 y3 y4 y5 y6) :
    (155 / 1000 : ℝ) ≤ lagrangeF56 y1 y2 y3 y4 y5 y6 := by
  have hpi_lo : (31415 / 10000 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi ≤ (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hsol_hi : sol0 ≤ (5514 / 10000 : ℝ) := by
    have h := mem_qSol0.2; simp only [Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI] at h
    norm_num [qSol0, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h; linarith
  have hc1_lo : (175 / 1000 : ℝ) ≤ const1 := by
    have h := mem_qConst1.1; simp only [Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI] at h
    norm_num [qConst1, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h; linarith
  have hrho1 : 1 + (25 / 13 : ℝ) * (175 / 1000) * (y1 - 2) ≤ rho y1 := by rw [rho_eq]; nlinarith
    only [hy1.1, hc1_lo]
  have hrho2 : 1 ≤ rho y2 := by rw [rho_eq]; nlinarith only [hy2.1, const1_pos]
  have hrho3 : 1 ≤ rho y3 := by rw [rho_eq]; nlinarith only [hy3.1, const1_pos]
  rw [show lagrangeF56 y1 y2 y3 y4 y5 y6 = ((1 / 2 : ℝ) * rho y1 + 33 / 200) * dihY y1 y2 y3 y4 y5
    y6 +
      ((1 / 2 : ℝ) * rho y2 - 33 / 200) * dihY y2 y3 y1 y5 y6 y4 + ((1 / 2 : ℝ) * rho y3 - 33 / 200)
        * dihY y3 y1 y2 y6 y4 y5 -
      (1 / 2 : ℝ) * (Real.pi + sol0) + (-11 / 100 : ℝ) * (2 * y1 - y2 - y3) by
    unfold lagrangeF56 lagrangeFGen5; rw [taum_eq_rho_dihY]; ring]
  have hm1 : ((1 / 2 : ℝ) * (1 + (25 / 13 : ℝ) * (175 / 1000) * (y1 - 2)) + 33 / 200) * (Real.pi - 1
    / 1000) ≤
      ((1 / 2 : ℝ) * rho y1 + 33 / 200) * dihY y1 y2 y3 y4 y5 y6 := by
    nlinarith only [hrho1, hd1, hpi_lo, hy1.1]
  have hm2 := mul_nonneg (by linarith only [hrho2] : 0 ≤ (1 / 2 : ℝ) * rho y2 - 33 / 200)
    (dihY_nonneg_5 y2 y3 y1 y5 y6 y4)
  have hm3 := mul_nonneg (by linarith only [hrho3] : 0 ≤ (1 / 2 : ℝ) * rho y3 - 33 / 200)
    (dihY_nonneg_5 y3 y1 y2 y6 y4 y5)
  nlinarith only [hm1, hm2, hm3, hy1.1, hy1.2, hy2.1, hy2.2, hy3.1, hy3.2, hpi_lo, hpi_hi, hsol_hi]

/-- **Exact Parabolic `y4`-Unimodality Collapse** (`6D → 5D`, unified `cDih = 33/200, r1 = -11/100`,
`y5, y6 ≤ 301/100`, `c ≤ 0.155`):
If `deltaY(y4_0) > 0`, `num1(y4_0) > 0`, and `c ≤ lagrangeF56(y4_0)` (with `c ≤ 155/1000`),
then `c ≤ lagrangeF56(y4)` for EVERY `y4 ≥ y4_0` with `0 ≤ deltaY(y4)`! -/
theorem lagrangeF56_ge_of_y4_lo {y1 y2 y3 y4 y5 y6 y4_0 c : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4_0 : 3 ≤ y4_0 ∧ y4_0 ≤ 61 / 20) (hy4 : y4_0 ≤ y4) (hy5 : 2 ≤ y5 ∧ y5 ≤ 301 / 100) (hy6 : 2 ≤
      y6 ∧ y6 ≤ 301 / 100)
    (hD0 : 0 < deltaY y1 y2 y3 y4_0 y5 y6) (hD : 0 ≤ deltaY y1 y2 y3 y4 y5 y6)
    (hnum0 : 0 < num1 ((1 / 2 : ℝ) * rho y1 + 33 / 200) ((1 / 2 : ℝ) * rho y2 - 33 / 200)
      ((1 / 2 : ℝ) * rho y3 - 33 / 200) (xrr y2 y3 y4_0) (xrr y1 y3 y5) (xrr y1 y2 y6))
    (hF0 : c ≤ lagrangeF56 y1 y2 y3 y4_0 y5 y6) (hc : c ≤ 155 / 1000) :
    c ≤ lagrangeF56 y1 y2 y3 y4 y5 y6 := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3; set x5 := y5 * y5; set x6 := y6 * y6
  set e1 := (1 / 2 : ℝ) * rho y1 + 33 / 200; set e2 := (1 / 2 : ℝ) * rho y2 - 33 / 200; set e3 := (1
    / 2 : ℝ) * rho y3 - 33 / 200
  have hy1p : 0 < y1 := by linarith
  have hy2p : 0 < y2 := by linarith
  have hy3p : 0 < y3 := by linarith
  have he1p : 0 < e1 := by
    have : 1 ≤ rho y1 := by rw [rho_eq]; nlinarith only [hy1.1, const1_pos]
    dsimp only [e1]; linarith only [this]
  have hu126 : 0 < upsX x1 x2 x6 := upsX_pos_of_pent_face hy1 hy2 ⟨hy6.1, by linarith only [hy6.2]⟩
  have hu_prod : (169 : ℝ) ≤ upsX x1 x2 x6 * upsX x1 x3 x5 := by
    have hlow : ∀ a b d : ℝ, (2 ≤ a ∧ a ≤ 63 / 25) → (2 ≤ b ∧ b ≤ 63 / 25) → (2 ≤ d ∧ d ≤ 301 / 100)
      → (13 : ℝ) ≤ upsX (a * a) (b * b) (d * d) := fun a b d ha hb hd => by
      rw [show upsX (a * a) (b * b) (d * d) = (a + b + d) * (a + b - d) * (a + d - b) * (b + d - a)
        by unfold upsX; ring]
      have p1 : (6 : ℝ) * (99 / 100) ≤ (a + b + d) * (a + b - d) := by nlinarith only [ha.1, hb.1,
        hd.1, hd.2]
      have p2 : (148 / 100 : ℝ) * (148 / 100) ≤ (a + d - b) * (b + d - a) := by nlinarith only
        [ha.1, ha.2, hb.1, hb.2, hd.1]
      nlinarith only [p1, p2]
    nlinarith only [hlow y1 y2 y6 hy1 hy2 hy6, hlow y1 y3 y5 hy1 hy3 ⟨hy5.1, by linarith only
      [hy5.2]⟩]
  let Dq (s : ℝ) : ℝ := deltaX x1 x2 x3 s x5 x6
  let B := x1 * (-x1 + x2 + x3 + x5 + x6) + x2 * x5 + x3 * x6 - x2 * x3 - x5 * x6
  let C := x2 * x5 * (x1 - x2 + x3 - x5 + x6) + x3 * x6 * (x1 + x2 - x3 + x5 - x6) - x1 * x3 * x5 -
    x1 * x2 * x6
  have hDq_eq : ∀ s, Dq s = (-x1) * s ^ 2 + B * s + C := by
    intro s
    dsimp only [Dq, B, C]
    unfold deltaX
    ring
  have hDq_diff : ∀ s s0, Dq s - Dq s0 = (s - s0) * (deltaX4 x1 x2 x3 s x5 x6 + x1 * (s - s0)) :=
    fun s s0 => by dsimp only [Dq]; unfold deltaX deltaX4; ring
  set eps : ℝ := min (1 / 1000000 : ℝ) (Dq (y4_0 * y4_0) / 2)
  have hDq0 : 0 < Dq (y4_0 * y4_0) := hD0; have heps_pos : 0 < eps := lt_min (by norm_num) (by
    linarith only [hDq0])
  have hfloor : ∀ t, y4_0 < t → 0 ≤ Dq (t * t) → Dq (t * t) ≤ eps → c ≤ lagrangeF56 y1 y2 y3 t y5 y6
    := fun t ht _ hDte => by
    have hd4_neg : deltaX4 x1 x2 x3 (t * t) x5 x6 < 0 := by
      by_contra hge; push Not at hge
      have ht2 : 0 < t * t - y4_0 * y4_0 := by nlinarith only [ht, hy4_0.1]
      have hx1p : 0 < x1 := mul_pos hy1p hy1p
      have hpos1 : 0 < (t * t - y4_0 * y4_0) * (deltaX4 x1 x2 x3 (t * t) x5 x6 + x1 * (t * t - y4_0
        * y4_0)) :=
        mul_pos ht2 (by linarith only [hge, mul_pos hx1p ht2])
      have heps_le : eps ≤ Dq (y4_0 * y4_0) / 2 := min_le_right _ _
      linarith only [hDq_diff (t * t) (y4_0 * y4_0), hpos1, hDte, heps_le, hDq0]
    have h4xD : 4 * x1 * Dq (t * t) ≤ 1 / 10000 := by
      have hx1_le : x1 ≤ (63 / 25 : ℝ) ^ 2 := by dsimp only [x1]; nlinarith only [hy1.1, hy1.2]
      have hx1_nn : 0 ≤ x1 := mul_nonneg hy1p.le hy1p.le
      nlinarith only [hx1_le, hx1_nn, hDte, min_le_left (1 / 1000000 : ℝ) (Dq (y4_0 * y4_0) / 2)]
    have hd4_ge10 : (10 : ℝ) ≤ -deltaX4 x1 x2 x3 (t * t) x5 x6 := by
      have hid := four_delta_add_d4_sq_5 x1 x2 x3 (t * t) x5 x6
      have hsq100 : (100 : ℝ) ≤ (deltaX4 x1 x2 x3 (t * t) x5 x6) ^ 2 := by
        change 4 * x1 * Dq (t * t) + _ = _ at hid
        linarith only [hid, h4xD, hu_prod]
      nlinarith only [hsq100, hd4_neg]
    have hsqrt_le : Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 t y5 y6) ≤ (1 / 1000 : ℝ) * (-deltaX4
      (y1 * y1) (y2 * y2) (y3 * y3) (t * t) (y5 * y5) (y6 * y6)) := by
      have : Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 t y5 y6) ≤ 1 / 100 := Real.sqrt_le_iff.mpr
        ⟨by norm_num, by change 4 * x1 * Dq (t * t) ≤ (1 / 100 : ℝ) ^ 2; linarith⟩
      linarith
    exact le_trans hc (lagrangeF56_ge_flat_floor hy1 hy2 hy3 (dihY_ge_pi_sub_of_neg_d4_5 (by
      linarith) (by norm_num) (by norm_num) hsqrt_le))
  let N (u : ℝ) : ℝ := num1 e1 e2 e3 u (xrr y1 y3 y5) (xrr y1 y2 y6)
  have hN_quad : ∀ u, N u = (-4 * e1) * u ^ 2 + (4 * (16 * e1 - (8 - xrr y1 y3 y5) * e2 - (8 - xrr
    y1 y2 y6) * e3)) * u + (-32 * (xrr y1 y3 y5 - xrr y1 y2 y6) * (e2 - e3)) := by
    intro u
    dsimp only [N]
    unfold num1
    ring
  have hF_deriv : ∀ t, 0 < deltaY y1 y2 y3 t y5 y6 →
      HasDerivAt (fun s => lagrangeF56 y1 y2 y3 s y5 y6)
        (2 * t * (y1 * y2 ^ 2 * y3 ^ 2 / 64) * N (xrr y2 y3 t) / (Real.sqrt (deltaY y1 y2 y3 t y5
          y6) * upsX (y2 * y2) (y3 * y3) (t * t))) t := fun t hDt => by
    have h1 := (weightedDih_hasDerivAt_y4_5 e1 e2 e3 y1 y2 y3 t y5 y6 hy1p hy2p hy3p hDt
      (upsX_pos_of_deltaY_pos_5 hy2p hDt hu126)).add_const
      (-(1 / 2 : ℝ) * (Real.pi + sol0) + (-11 / 100 : ℝ) * (2 * y1 - y2 - y3))
    have hfun : (fun s => (e1 * dihY y1 y2 y3 s y5 y6 + e2 * dihY y2 y3 y1 y5 y6 s +
        e3 * dihY y3 y1 y2 y6 s y5) +
        (-(1 / 2 : ℝ) * (Real.pi + sol0) + (-11 / 100 : ℝ) * (2 * y1 - y2 - y3))) =
        fun s => lagrangeF56 y1 y2 y3 s y5 y6 := by
      funext s
      unfold lagrangeF56 lagrangeFGen5
      rw [taum_eq_rho_dihY]
      dsimp only [e1, e2, e3]
      ring
    rwa [hfun] at h1
  rcases eq_or_lt_of_le hy4 with rfl | hy4_gt; · exact hF0
  by_cases hsmall : Dq (y4 * y4) ≤ eps; · exact hfloor y4 hy4_gt hD hsmall
  push Not at hsmall; have hDy4_pos : 0 < Dq (y4 * y4) := lt_trans heps_pos hsmall
  have hu_mono : ∀ a b : ℝ, 0 < a → a ≤ b → xrr y2 y3 a ≤ xrr y2 y3 b := fun a b ha hab => by
    unfold xrr; exact mul_le_mul_of_nonneg_left (sub_le_sub_left (div_le_div_of_nonneg_right (by
      nlinarith only [ha, hab]) (by positivity)) 1) (by norm_num)
  have hD_pos_Icc : ∀ {p q : ℝ}, 0 < p → p ≤ q → 0 < Dq (p * p) → 0 < Dq (q * q) → ∀ t ∈ Set.Icc p
    q, 0 < deltaY y1 y2 y3 t y5 y6 := fun {p q} hp _ hDp hDq t ht => by
    change 0 < Dq (t * t); rw [hDq_eq (t * t)]
    exact quad_concave_gt_of_endpoints5 (by dsimp only [x1]; nlinarith only [hy1p])
      (mul_self_le_mul_self hp.le ht.1) (mul_self_le_mul_self (le_trans hp.le ht.1) ht.2)
      (by rw [← hDq_eq]; exact hDp) (by rw [← hDq_eq]; exact hDq)
  by_cases hNy4 : 0 ≤ N (xrr y2 y3 y4)
  · have hD_on := hD_pos_Icc (by linarith only [hy4_0.1]) hy4_gt.le hD0 hDy4_pos
    have hN_on : ∀ t ∈ Set.Icc y4_0 y4, 0 ≤ N (xrr y2 y3 t) := fun t ht => by
      rcases eq_or_lt_of_le ht.2 with rfl | _
      · exact hNy4
      · by_contra hneg; push Not at hneg
        have h0' : N (xrr y2 y3 t) / 2 < N (xrr y2 y3 y4_0) := by linarith only [hnum0, hneg]
        have h1' : N (xrr y2 y3 t) / 2 < N (xrr y2 y3 y4) := by linarith only [hNy4, hneg]
        simp_rw [hN_quad] at h0' h1'
        have := quad_concave_gt_of_endpoints5 (by linarith only [he1p]) (hu_mono y4_0 t (by linarith
          only [hy4_0.1]) ht.1) (hu_mono t y4 (by linarith only [hy4_0.1, ht.1]) ht.2) h0' h1'
        linarith only [this, hN_quad (xrr y2 y3 t), hneg]
    exact le_trans hF0 (monotoneOn_of_deriv_nonneg (convex_Icc y4_0 y4) (fun t ht => (hF_deriv t
      (hD_on t ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hF_deriv t (hD_on t (interior_subset
        ht))).differentiableAt.differentiableWithinAt) (fun t ht => by
        have htc := interior_subset ht; rw [(hF_deriv t (hD_on t htc)).deriv]
        have := upsX_pos_of_deltaY_pos_5 hy2p (hD_on t htc) hu126; have := hN_on t htc; have : 0 < t
          := by linarith only [hy4_0.1, htc.1]
        have : 0 < Real.sqrt (deltaY y1 y2 y3 t y5 y6) := Real.sqrt_pos.mpr (hD_on t htc);
          positivity)
      ⟨le_rfl, hy4_gt.le⟩ ⟨hy4_gt.le, le_rfl⟩ hy4_gt.le)
  · push Not at hNy4
    have hu_y4 := upsX_pos_of_deltaY_pos_5 hy2p hDy4_pos hu126
    have hy4_lt_sum : y4 < y2 + y3 := by
      rw [show upsX (y2 * y2) (y3 * y3) (y4 * y4) = (y2 + y3 + y4) * (y2 + y3 - y4) * (y2 + y4 - y3)
        * (y3 + y4 - y2) by unfold upsX; ring] at hu_y4
      have hpos3 : 0 < (y2 + y3 + y4) * (y2 + y4 - y3) * (y3 + y4 - y2) :=
        mul_pos (mul_pos (by linarith only [hy2p, hy3p, hy4_0.1, hy4]) (by linarith only [hy2.1,
          hy3.2, hy4_0.1, hy4]))
          (by linarith only [hy2.2, hy3.1, hy4_0.1, hy4])
      by_contra hge; push Not at hge; nlinarith only [hu_y4, hpos3, hge]
    have hD_end : Dq ((y2 + y3) * (y2 + y3)) ≤ 0 := by
      have hid := four_delta_add_d4_sq_5 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) ((y2 +
        y3) * (y2 + y3))
      rw [show deltaX (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) ((y2 + y3) * (y2 + y3)) = Dq
        ((y2 + y3) * (y2 + y3)) from g4d_deltaX_p231564 _ _ _ _ _ _,
        show upsX (y2 * y2) (y3 * y3) ((y2 + y3) * (y2 + y3)) = 0 by unfold upsX; ring,
        zero_mul] at hid
      have hsq_nn : 0 ≤ (deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) ((y2 + y3) * (y2
        + y3))) ^ 2 := sq_nonneg _
      nlinarith only [hid, hsq_nn, mul_pos hy2p hy2p]
    have hcont : ContinuousOn (fun t : ℝ => Dq (t * t)) (Set.Icc y4 (y2 + y3)) := by
      rw [show (fun t : ℝ => Dq (t * t)) = fun t => (-x1) * (t * t) ^ 2 + B * (t * t) + C from
        funext fun t => hDq_eq (t * t)]; fun_prop
    obtain ⟨t_near, ht_mem, ht_eq⟩ := intermediate_value_Icc' hy4_lt_sum.le hcont ⟨by linarith,
      hsmall.le⟩
    dsimp only at ht_eq; have ht_gt_y4 : y4 < t_near := (eq_or_lt_of_le ht_mem.1).elim (fun h => by
      rw [← h] at ht_eq; linarith) id
    have hD_on := hD_pos_Icc (by linarith) ht_gt_y4.le hDy4_pos (by rw [ht_eq]; exact heps_pos)
    have hN_on : ∀ t ∈ Set.Icc y4 t_near, N (xrr y2 y3 t) ≤ 0 := fun t ht => by
      by_contra hpos; push Not at hpos
      have hbad : 0 < N (xrr y2 y3 y4) := by
        rw [hN_quad]; exact quad_concave_gt_of_endpoints5 (by linarith) (hu_mono y4_0 y4 (by
          linarith) hy4_gt.le) (hu_mono y4 t (by linarith) ht.1)
          (by linarith [hnum0, (hN_quad (xrr y2 y3 y4_0)).symm]) (by linarith [hpos, (hN_quad (xrr
            y2 y3 t)).symm])
      linarith
    exact le_trans (hfloor t_near (lt_trans hy4_gt ht_gt_y4) (by rw [ht_eq]; exact heps_pos.le)
      ht_eq.le)
      (antitoneOn_of_deriv_nonpos (convex_Icc y4 t_near) (fun t ht => (hF_deriv t (hD_on t
        ht)).continuousAt.continuousWithinAt)
        (fun t ht => (hF_deriv t (hD_on t (interior_subset
          ht))).differentiableAt.differentiableWithinAt) (fun t ht => by
          have htc := interior_subset ht; rw [(hF_deriv t (hD_on t htc)).deriv]
          have := upsX_pos_of_deltaY_pos_5 hy2p (hD_on t htc) hu126; have : 0 < t := by linarith
            [htc.1]
          have : 0 < Real.sqrt (deltaY y1 y2 y3 t y5 y6) := Real.sqrt_pos.mpr (hD_on t htc)
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
            (hN_on t htc)) (by positivity))
        ⟨le_rfl, ht_gt_y4.le⟩ ⟨ht_gt_y4.le, le_rfl⟩ ht_gt_y4.le)

/-! ## 3. Unified 1D Ear Quasiconcavity (`taum(y1, y2, y3, d, 2, 2) + b * (d - 3.01)`) & Flat Floor
-/

private theorem xrr_eq_4div56 {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    xrr a b c = 4 * (c * c - (a - b) * (a - b)) / (a * b) := by
  unfold xrr; field_simp [ha, hb]; ring

private theorem ear56_hu_lt16 {y2 y3 t : ℝ}
    (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hu : 0 < upsX (y2 * y2) (y3 * y3) (t * t)) : xrr y2 y3 t < 16 := by
  have hy2_ne : y2 ≠ 0 := by linarith
  have hy3_ne : y3 ≠ 0 := by linarith
  have hid : upsX (y2 * y2) (y3 * y3) (t * t) =
      (y2 * y2 * (y3 * y3) / 16) * xrr y2 y3 t * (16 - xrr y2 y3 t) := by
    unfold upsX xrr; field_simp [hy2_ne, hy3_ne]; ring
  have hupos : 0 < xrr y2 y3 t := by
    rw [xrr_eq_4div56 hy2_ne hy3_ne]
    have hfac : upsX (y2 * y2) (y3 * y3) (t * t) =
        ((y2 + y3) * (y2 + y3) - t * t) * (t * t - (y2 - y3) * (y2 - y3)) := by unfold upsX; ring
    have hsq : 0 < t * t - (y2 - y3) * (y2 - y3) := by
      rw [hfac] at hu; by_contra hle; push Not at hle
      have hsub_nn : 0 ≤ (y2 + y3) * (y2 + y3) - t * t := by nlinarith only [hle, h2.1, h3.1]
      nlinarith only [hu, hle, hsub_nn]
    exact div_pos (by linarith only [hsq]) (by nlinarith only [h2.1, h3.1])
  rw [hid] at hu
  have hpos1 : 0 < y2 * y2 * (y3 * y3) / 16 * xrr y2 y3 t := by
    have hmul : 0 < y2 * y2 * (y3 * y3) := mul_pos (by nlinarith only [h2.1]) (by nlinarith only
      [h3.1])
    nlinarith only [hmul, hupos]
  by_contra hge; push Not at hge; nlinarith only [hu, hpos1, hge]

/-- Auxiliary decreasing factor `H(u)` in `d/dt [taum(y1, y2, y3, t, 2, 2)]`. -/
noncomputable def ear56Hfun (y1 y2 y3 u : ℝ) : ℝ :=
  let v := xrr y1 y3 2
  let w := xrr y1 y2 2
  let A := (8 - v) * rho y2 + (8 - w) * rho y3
  let B := 8 * (v - w) * (rho y2 - rho y3)
  rho y1 - (A * u + B) / (u * (16 - u))

theorem ear56_hh_anti {y1 y2 y3 u1 u2 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hu1 : (57 / 10 : ℝ) ≤ u1) (h12 : u1 ≤ u2) (hu2 : u2 < 16) :
    ear56Hfun y1 y2 y3 u2 ≤ ear56Hfun y1 y2 y3 u1 := by
  have hc1_hi : const1 ≤ (176 / 1000 : ℝ) := by
    have h := mem_qConst1.2; simp only [Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI] at h
    norm_num [qConst1, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h; linarith
  let v := xrr y1 y3 2; let w := xrr y1 y2 2
  let A := (8 - v) * rho y2 + (8 - w) * rho y3
  let B := 8 * (v - w) * (rho y2 - rho y3)
  have hxb : ∀ {a b : ℝ}, 2 ≤ a ∧ a ≤ 63 / 25 → 2 ≤ b ∧ b ≤ 63 / 25 → (251 / 100 : ℝ) ≤ xrr a b 2 ∧
    xrr a b 2 ≤ 4 := fun {a b} ha hb => by
    rw [xrr_eq_4div56 (by linarith only [ha.1]) (by linarith only [hb.1])]
    have h : 0 < a * b := mul_pos (by linarith only [ha.1]) (by linarith only [hb.1])
    exact ⟨(le_div_iff₀ h).mpr (by nlinarith only [ha.1, ha.2, hb.1, hb.2]), (div_le_iff₀ h).mpr (by
      nlinarith only [ha.1, hb.1])⟩
  have hrb : ∀ {a : ℝ}, 2 ≤ a ∧ a ≤ 63 / 25 → 1 ≤ rho a ∧ rho a ≤ (1185 / 1000 : ℝ) := fun ha => by
    rw [rho_eq]; exact ⟨by nlinarith only [ha.1, const1_pos], by nlinarith only [ha.1, ha.2, hc1_hi,
      const1_pos]⟩
  have hv_b := hxb h1 h3; have hw_b := hxb h1 h2; have hr2_b := hrb h2; have hr3_b := hrb h3
  have hA_ge : (8 : ℝ) ≤ A := by dsimp only [A]; nlinarith only [hv_b.1, hv_b.2, hw_b.1, hw_b.2,
    hr2_b.1, hr3_b.1]
  have hB_abs : -(23 / 10 : ℝ) ≤ B ∧ B ≤ (23 / 10 : ℝ) := by
    dsimp only [B]
    have hvw : -(15 / 10 : ℝ) ≤ v - w ∧ v - w ≤ 15 / 10 := ⟨by linarith only [hv_b.1, hw_b.2], by
      linarith only [hv_b.2, hw_b.1]⟩
    have hrr : -(185 / 1000 : ℝ) ≤ rho y2 - rho y3 ∧ rho y2 - rho y3 ≤ 185 / 1000 :=
      ⟨by linarith only [hr2_b.1, hr3_b.2], by linarith only [hr2_b.2, hr3_b.1]⟩
    constructor <;> nlinarith only [hvw.1, hvw.2, hrr.1, hrr.2]
  have hdiff : ear56Hfun y1 y2 y3 u1 - ear56Hfun y1 y2 y3 u2 =
      (u2 - u1) * (A * u1 * u2 + B * (u1 + u2 - 16)) / (u1 * (16 - u1) * (u2 * (16 - u2))) := by
    unfold ear56Hfun; dsimp only [v, w, A, B]; field_simp [show u1 ≠ 0 by linarith, show 16 - u1 ≠ 0
      by linarith, show u2 ≠ 0 by linarith, show 16 - u2 ≠ 0 by linarith]; ring
  have hnum_pos : 0 < A * u1 * u2 + B * (u1 + u2 - 16) := by
    have hAu1 : (8 : ℝ) * (57 / 10) ≤ A * u1 := by nlinarith only [hA_ge, hu1]
    have hAu1u2 : (8 : ℝ) * (57 / 10) * (57 / 10) ≤ A * u1 * u2 := by nlinarith only [hAu1, hu1,
      h12]
    have hsum16 : -(16 : ℝ) ≤ u1 + u2 - 16 ∧ u1 + u2 - 16 ≤ 16 := ⟨by linarith only [hu1, h12], by
      linarith only [hu2, h12]⟩
    nlinarith only [hAu1u2, hB_abs.1, hB_abs.2, hsum16.1, hsum16.2]
  have hden_pos : 0 < u1 * (16 - u1) * (u2 * (16 - u2)) :=
    mul_pos (mul_pos (by linarith only [hu1]) (by linarith only [h12, hu2])) (mul_pos (by linarith
      only [hu1, h12]) (by linarith only [hu2]))
  linarith [hdiff, div_nonneg (mul_nonneg (sub_nonneg.mpr h12) hnum_pos.le) hden_pos.le]

private theorem ear56_dx4_ge5 {y1 y2 y3 t : ℝ} (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 /
  25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (ht : 301 / 100 ≤ t) :
    (5 : ℝ) ≤ -(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (t * t) (2 * 2) (2 * 2)) := by
  have hid : -(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (t * t) (2 * 2) (2 * 2)) =
      (y2 * y2 - 4) * (y3 * y3 - 4) + y1 * y1 * (y1 * y1 + 2 * (t * t) - y2 * y2 - y3 * y3 - 8) :=
        by
    unfold deltaX4; ring
  have h0 : 0 ≤ (y2 * y2 - 4) * (y3 * y3 - 4) := mul_nonneg (by nlinarith only [h2.1]) (by nlinarith
    only [h3.1])
  have h1' : (5 / 4 : ℝ) ≤ y1 * y1 + 2 * (t * t) - y2 * y2 - y3 * y3 - 8 := by nlinarith only [h1.1,
    h2.1, h2.2, h3.1, h3.2, ht]
  have h4y1 : (4 : ℝ) ≤ y1 * y1 := by nlinarith only [h1.1]
  nlinarith only [hid, h0, h1', h4y1]

/-- On ANY ear `(y1, y2, y3, t, 2, 2)` with `t ≥ 3.01`, `deltaX4 < 0` (so `deltaY` is strictly
decreasing in `t`). -/
theorem ear56_deltaX4_neg {y1 y2 y3 t : ℝ} (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
  (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (ht : 301 / 100 ≤ t) :
    deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (t * t) (2 * 2) (2 * 2) < 0 := by
  linarith [ear56_dx4_ge5 h1 h2 h3 ht]

theorem ear56_deltaY_strictAnti {y1 y2 y3 a b : ℝ} (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤
  63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (ha : 301 / 100 ≤ a) (hab : a < b) :
    deltaY y1 y2 y3 b 2 2 < deltaY y1 y2 y3 a 2 2 := by
  have hdiff : deltaY y1 y2 y3 b 2 2 - deltaY y1 y2 y3 a 2 2 = (b * b - a * a) * (deltaX4 (y1 * y1)
    (y2 * y2) (y3 * y3) (a * a) (2 * 2) (2 * 2) - y1 * y1 * (b * b - a * a)) := by
      unfold deltaY deltaX deltaX4
      ring
  have hd4 := ear56_deltaX4_neg h1 h2 h3 ha
  have hba : 0 < b * b - a * a := by nlinarith only [ha, hab]
  have hy1_pos : 0 < y1 * y1 := by nlinarith only [h1.1]
  have hmul : (b * b - a * a) * (deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (a * a) (2 * 2) (2 * 2) - y1
    * y1 * (b * b - a * a)) < 0 :=
    mul_neg_of_pos_of_neg hba (by linarith only [hd4, mul_pos hy1_pos hba])
  linarith only [hdiff, hmul]

/-- Exact derivative of `s ↦ taum y1 y2 y3 s 2 2 + b_d * s` on `deltaY > 0`. -/
theorem ear56_lin_hasDerivAt {y1 y2 y3 b_d t : ℝ} (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤
  63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (ht : 301 / 100 ≤ t) (hDt : 0 < deltaY y1 y2 y3 t 2 2) :
    HasDerivAt (fun s => taum y1 y2 y3 s 2 2 + b_d * s) (b_d + 2 * y1 * (t / Real.sqrt (deltaY y1 y2
      y3 t 2 2)) * ear56Hfun y1 y2 y3 (xrr y2 y3 t)) t := by
  have hy2_ne : y2 ≠ 0 := by linarith
  have hy3_ne : y3 ≠ 0 := by linarith
  have hu_t : 0 < upsX (y2 * y2) (y3 * y3) (t * t) := upsX_pos_of_deltaY_pos_5 (by linarith) hDt
    (upsX_pos_of_pent_face h1 h2 ⟨le_rfl, by norm_num⟩)
  have hd_tau := (weightedDih_hasDerivAt_y4_5 (rho y1) (rho y2) (rho y3) y1 y2 y3 t 2 2 (by
    linarith) (by linarith) (by linarith) hDt hu_t).sub_const (Real.pi + sol0)
  rw [← show (fun s => taum y1 y2 y3 s 2 2) = fun s => (rho y1 * dihY y1 y2 y3 s 2 2 + rho y2 * dihY
    y2 y3 y1 2 2 s + rho y3 * dihY y3 y1 y2 2 s 2) - (Real.pi + sol0) from
    funext fun s => taum_eq_rho_dihY y1 y2 y3 s 2 2] at hd_tau
  refine (hd_tau.add (by simpa using (hasDerivAt_id t).const_mul b_d)).congr_deriv ?_
  set u := xrr y2 y3 t
  have hu_ge : (57 / 10 : ℝ) ≤ u := by
    dsimp only [u]; rw [xrr_eq_4div56 hy2_ne hy3_ne, le_div_iff₀ (mul_pos (by linarith only [h2.1])
      (by linarith only [h3.1]))]
    nlinarith only [h2.1, h2.2, h3.1, h3.2, ht]
  have hu_lt := ear56_hu_lt16 h2 h3 hu_t
  have hups_eq : upsX (y2 * y2) (y3 * y3) (t * t) = (y2 ^ 2 * y3 ^ 2 / 16) * (u * (16 - u)) := by
    dsimp only [u]; unfold upsX xrr; field_simp [hy2_ne, hy3_ne]; ring
  have hnum_eq : num1 (rho y1) (rho y2) (rho y3) u (xrr y1 y3 2) (xrr y1 y2 2) =
      4 * (rho y1 * (u * (16 - u)) - (((8 - xrr y1 y3 2) * rho y2 + (8 - xrr y1 y2 2) * rho y3) * u
        + 8 * (xrr y1 y3 2 - xrr y1 y2 2) * (rho y2 - rho y3))) := by unfold num1; ring
  rw [hups_eq, hnum_eq]; unfold ear56Hfun; dsimp only
  field_simp [show u ≠ 0 by linarith, show 16 - u ≠ 0 by linarith, (Real.sqrt_pos.mpr hDt).ne',
    hy2_ne, hy3_ne]; ring

/-- **Unified 1D Ear Quasiconcavity Theorem (strict interior `[d_lo, d_hi]`)**:
For ANY `b_d ≥ 0` and ANY `3.01 ≤ d_lo ≤ d ≤ d_hi` with `0 < deltaY(d_hi)` (so `deltaY > 0` on
`[d_lo, d_hi]`),
`min (f d_lo) (f d_hi) ≤ f d` where `f s := taum y1 y2 y3 s 2 2 + b_d * s`! -/
theorem taum_ear_quasiconcave_Icc {y1 y2 y3 b_d d_lo d_hi d : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hb : 0 ≤ b_d) (hlo : 301 / 100 ≤ d_lo) (hd1 : d_lo ≤ d) (hd2 : d ≤ d_hi)
    (hDhi : 0 < deltaY y1 y2 y3 d_hi 2 2) :
    min (taum y1 y2 y3 d_lo 2 2 + b_d * d_lo) (taum y1 y2 y3 d_hi 2 2 + b_d * d_hi) ≤
      taum y1 y2 y3 d 2 2 + b_d * d := by
  let f : ℝ → ℝ := fun s => taum y1 y2 y3 s 2 2 + b_d * s
  let f' : ℝ → ℝ := fun s => b_d + 2 * y1 * (s / Real.sqrt (deltaY y1 y2 y3 s 2 2)) * ear56Hfun y1
    y2 y3 (xrr y2 y3 s)
  have hD_on : ∀ s ∈ Set.Icc d_lo d_hi, 0 < deltaY y1 y2 y3 s 2 2 := fun s hs =>
    (eq_or_lt_of_le hs.2).elim (fun h => h ▸ hDhi) (fun h => lt_trans hDhi (ear56_deltaY_strictAnti
      h1 h2 h3 (by linarith [hs.1]) h))
  have hderiv_on : ∀ s ∈ Set.Icc d_lo d_hi, HasDerivAt f (f' s) s := fun s hs =>
    ear56_lin_hasDerivAt h1 h2 h3 (by linarith [hs.1]) (hD_on s hs)
  have hf'_step : ∀ {s t : ℝ}, s ∈ Set.Icc d_lo d_hi → t ∈ Set.Icc d_lo d_hi → s < t → f' s ≤ 0 → f'
    t ≤ f' s :=
    fun {s t} hs ht hst hfs => by
      have hDs := hD_on s hs; have hDt := hD_on t ht
      have hs0 : 0 < s / Real.sqrt (deltaY y1 y2 y3 s 2 2) := div_pos (by linarith [hs.1])
        (Real.sqrt_pos.mpr hDs)
      have hrat_lt : s / Real.sqrt (deltaY y1 y2 y3 s 2 2) < t / Real.sqrt (deltaY y1 y2 y3 t 2 2)
        := by
        rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hDs) (Real.sqrt_pos.mpr hDt)]
        have hsq_lt := Real.sqrt_lt_sqrt hDt.le (ear56_deltaY_strictAnti h1 h2 h3 (by linarith only
          [hlo, hs.1]) hst)
        nlinarith only [hs.1, hlo, hst, hsq_lt, Real.sqrt_nonneg (deltaY y1 y2 y3 s 2 2),
          Real.sqrt_nonneg (deltaY y1 y2 y3 t 2 2)]
      have hu_t := upsX_pos_of_deltaY_pos_5 (by linarith only [h2.1]) hDt (upsX_pos_of_pent_face h1
        h2 ⟨le_rfl, by norm_num⟩)
      have hu_le : xrr y2 y3 s ≤ xrr y2 y3 t := by
        unfold xrr; have h23 : 0 < 2 * y2 * y3 := mul_pos (mul_pos (by norm_num) (by linarith only
          [h2.1])) (by linarith only [h3.1])
        linarith only [div_le_div_of_nonneg_right (show y2 * y2 + y3 * y3 - t * t ≤ y2 * y2 + y3 *
          y3 - s * s by nlinarith only [hs.1, hlo, hst]) h23.le]
      have hu_ge57 : (57 / 10 : ℝ) ≤ xrr y2 y3 s := by
        rw [xrr_eq_4div56 (by linarith only [h2.1]) (by linarith only [h3.1]), le_div_iff₀ (mul_pos
          (by linarith only [h2.1]) (by linarith only [h3.1]))]
        nlinarith only [hs.1, hlo, h2.1, h2.2, h3.1, h3.2]
      have hH_le := ear56_hh_anti h1 h2 h3 hu_ge57 hu_le (ear56_hu_lt16 h2 h3 hu_t)
      have hHs_nonpos : ear56Hfun y1 y2 y3 (xrr y2 y3 s) ≤ 0 := by
        have hmul_pos : 0 < 2 * y1 * (s / Real.sqrt (deltaY y1 y2 y3 s 2 2)) := mul_pos (by linarith
          only [h1.1]) hs0
        dsimp only [f'] at hfs; nlinarith only [hfs, hb, hmul_pos]
      dsimp only [f'] at hfs ⊢
      have hmul_t : (t / Real.sqrt (deltaY y1 y2 y3 t 2 2)) * ear56Hfun y1 y2 y3 (xrr y2 y3 t) ≤
          (s / Real.sqrt (deltaY y1 y2 y3 s 2 2)) * ear56Hfun y1 y2 y3 (xrr y2 y3 s) := by
        nlinarith only [hrat_lt, hH_le, hHs_nonpos, hs0]
      nlinarith only [h1.1, hfs, hmul_t]
  by_cases hfd : 0 ≤ f' d
  · have hmono := monotoneOn_of_deriv_nonneg (convex_Icc d_lo d)
      (fun s hs => (hderiv_on s ⟨hs.1, le_trans hs.2 hd2⟩).continuousAt.continuousWithinAt)
      (fun s hs => (hderiv_on s ⟨(interior_subset hs).1, le_trans (interior_subset hs).2
        hd2⟩).differentiableAt.differentiableWithinAt)
      fun s hs => by
        have hsc := interior_subset hs; rw [(hderiv_on s ⟨hsc.1, le_trans hsc.2 hd2⟩).deriv]
        by_contra hneg; push Not at hneg
        linarith [hf'_step ⟨hsc.1, le_trans hsc.2 hd2⟩ ⟨hd1, hd2⟩ (Set.mem_Ioo.mp (by rwa
          [interior_Icc] at hs)).2 hneg.le]
    exact le_trans (min_le_left _ _) (hmono ⟨le_rfl, hd1⟩ ⟨hd1, le_rfl⟩ hd1)
  · push Not at hfd
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc d d_hi)
      (fun s hs => (hderiv_on s ⟨le_trans hd1 hs.1, hs.2⟩).continuousAt.continuousWithinAt)
      (fun s hs => (hderiv_on s ⟨le_trans hd1 (interior_subset hs).1, (interior_subset
        hs).2⟩).differentiableAt.differentiableWithinAt)
      fun s hs => by
        have hsc := interior_subset hs; rw [(hderiv_on s ⟨le_trans hd1 hsc.1, hsc.2⟩).deriv]
        exact (eq_or_lt_of_le hsc.1).elim (fun h => h ▸ hfd.le)
          (fun h => le_trans (hf'_step ⟨hd1, hd2⟩ ⟨le_trans hd1 hsc.1, hsc.2⟩ h hfd.le) hfd.le)
    exact le_trans (min_le_right _ _) (hanti ⟨le_rfl, hd2⟩ ⟨hd2, le_rfl⟩ hd2)

private lemma ear56_deltaY_sum_nonpos {y1 y2 y3 : ℝ} (h2 : 2 ≤ y2) :
    deltaY y1 y2 y3 (y2 + y3) 2 2 ≤ 0 := by
  have hid : 4 * (y2 * y2) * deltaY y1 y2 y3 (y2 + y3) 2 2 =
      -(deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) 4 4 ((y2 + y3) * (y2 + y3))) ^ 2 := by
        unfold deltaY deltaX deltaX4
        ring
  have h4y2 : 0 < 4 * (y2 * y2) := by nlinarith only [h2]
  nlinarith only [hid, h4y2, sq_nonneg (deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) 4 4 ((y2 + y3) * (y2 +
    y3)))]

theorem atn2_eq_arctan {A B : ℝ} (hA : 0 < A) :
    atn2 A B = Real.arctan (B / A) := by
  unfold atn2; split_ifs with hb hb2 hb3
  · rfl
  · have := Real.arctan_inv_of_pos (div_pos hb2 hA); rw [inv_div] at this; linarith
  · have := Real.arctan_inv_of_neg (div_neg_of_neg_of_pos hb3 hA); rw [inv_div] at this; linarith
  · have hB : B = 0 := le_antisymm (not_lt.mp hb2) (not_lt.mp hb3)
    have hle : A ≤ |B| := le_of_not_gt hb; rw [hB, abs_zero] at hle; linarith

private lemma ear56_flat_id {y1 : ℝ} (hy1 : y1 ≤ 63 / 25) :
    (5513 / 5200 : ℝ) * (y1 - 63 / 25) ≤ rho y1 * Real.pi - (Real.pi + sol0) := by
  have hsol : sol0 ≤ (5513 / 10000 : ℝ) := by
    have h2 := mem_qSol0.2; simp only [Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI] at h2
    norm_num [qSol0, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h2; linarith
  have hrew : rho y1 * Real.pi - (Real.pi + sol0) = (25 / 13 : ℝ) * sol0 * (y1 - 63 / 25) := by
    rw [rho_eq]; linear_combination (25 / 13 : ℝ) * (y1 - 2) * pi_mul_const1
  have hsol0 : (0 : ℝ) ≤ sol0 := by
    have h1 := mem_qSol0.1; simp only [Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI] at h1
    norm_num [qSol0, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h1; linarith
  rw [hrew]; nlinarith only [sub_nonpos.mpr hy1, hsol, hsol0]

/-- **Unified 1D Ear Quasiconcavity Up to the Flat Boundary (`deltaY = 0`)**:
For ANY `b_d ≥ 0`, `3.01 ≤ d_lo ≤ d` with `0 < deltaY(d)`, and ANY lower bound `d_lb ≥ 3.01`
with `0 ≤ deltaY(d_lb)` (so `d_lb ≤ d_max`), if `B ≤ taum(d_lo) + b_d * d_lo` and
`B ≤ (5513 / 5200) * (y1 - 63 / 25) + b_d * d_lb`, then `B ≤ taum(d) + b_d * d`! -/
theorem taum_ear_quasiconcave_to_flat {y1 y2 y3 b_d d_lo d d_lb B : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hb : 0 ≤ b_d) (hlo : 301 / 100 ≤ d_lo) (hd1 : d_lo ≤ d)
    (hD : 0 < deltaY y1 y2 y3 d 2 2)
    (_hlb : 301 / 100 ≤ d_lb) (hDlb : 0 ≤ deltaY y1 y2 y3 d_lb 2 2)
    (hB_lo : B ≤ taum y1 y2 y3 d_lo 2 2 + b_d * d_lo)
    (hB_flat : B ≤ (5513 / 5200 : ℝ) * (y1 - 63 / 25) + b_d * d_lb) :
    B ≤ taum y1 y2 y3 d 2 2 + b_d * d := by
  have hd_lt_sum : d < y2 + y3 := by
    have hD_sum := ear56_deltaY_sum_nonpos (y1 := y1) (y3 := y3) h2.1
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hlt; · linarith
    · exact absurd (ear56_deltaY_strictAnti h1 h2 h3 (by linarith) hlt) (by linarith)
  have hcontD : Continuous (fun s : ℝ => deltaY y1 y2 y3 s 2 2) := by unfold deltaY deltaX; fun_prop
  obtain ⟨d_max, hd_max_mem, hD_max⟩ := intermediate_value_Icc' hd_lt_sum.le hcontD.continuousOn
    ⟨ear56_deltaY_sum_nonpos h2.1, hD.le⟩
  have hd_lt_max : d < d_max := lt_of_le_of_ne hd_max_mem.1 (fun h => by
    rw [← h] at hD_max
    linarith)
  have hlb_le_max : d_lb ≤ d_max := by
    by_contra hgt
    push Not at hgt
    linarith [ear56_deltaY_strictAnti h1 h2 h3 (by linarith) hgt]
  have hrho1_le : rho y1 ≤ (6 / 5 : ℝ) := by
    have h := mem_qConst1.2; simp only [Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI] at h
    norm_num [qConst1, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h; rw [rho_eq]; nlinarith only
      [h1.1, h1.2, h, const1_pos]
  have hrho_nn : ∀ y : ℝ, 2 ≤ y → 0 ≤ rho y := fun y hy => by rw [rho_eq]; nlinarith only [hy,
    const1_pos]
  apply le_of_forall_pos_le_add; intro eps heps
  set eps1 : ℝ := eps / 4; have heps1 : 0 < eps1 := by positivity
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp (Real.tendsto_arctan_atTop.mono_right
    nhdsWithin_le_nhds)) (eps1 / 2) (by positivity)
  set M' : ℝ := max M 1; have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  set dD : ℝ := (5 / M') ^ 2 / (4 * (63 / 25 : ℝ) ^ 2 + 1)
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp (hcontD.continuousAt (x := d_max)) dD (by
    positivity)
  set s : ℝ := max ((d + d_max) / 2) (d_max - min (η / 2) (eps1 / (b_d + 1)))
  have hs_gt : d < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hmin : 0 < min (η / 2) (eps1 / (b_d + 1)) :=
    lt_min (by positivity) (by positivity)
  have hs_lt : s < d_max := max_lt (by linarith) (by linarith)
  have hDs : 0 < deltaY y1 y2 y3 s 2 2 := by
    linarith [ear56_deltaY_strictAnti h1 h2 h3 (by linarith) hs_lt]
  have hDs_lt : deltaY y1 y2 y3 s 2 2 < dD := by
    have hsclose : |s - d_max| < η := by
      rw [abs_of_neg (by linarith)]
      linarith [le_max_right ((d + d_max) / 2) (d_max - min (η / 2) (eps1 / (b_d + 1))),
        min_le_left (η / 2) (eps1 / (b_d + 1))]
    have hdist := hη hsclose
    dsimp only at hD_max; rw [hD_max, Real.dist_eq, sub_zero, abs_of_pos hDs] at hdist; exact hdist
  have hrad_pos : 0 < Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 s 2 2) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) (mul_pos (by linarith only [h1.1]) (by
      linarith only [h1.1]))) hDs)
  have hrad_lt : Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 s 2 2) < 5 / M' := by
    rw [Real.sqrt_lt' (by positivity)]
    have hy1_sq : 4 * (y1 * y1) < 4 * (63 / 25 : ℝ) ^ 2 + 1 := by nlinarith only [h1.1, h1.2]
    have h1' : 4 * (y1 * y1) * deltaY y1 y2 y3 s 2 2 < (4 * (63 / 25 : ℝ) ^ 2 + 1) * dD := by
      nlinarith only [hy1_sq, hDs, hDs_lt]
    rwa [show (4 * (63 / 25 : ℝ) ^ 2 + 1) * dD = (5 / M') ^ 2 by dsimp only [dD]; field_simp] at h1'
  have harg_ge : M ≤ -(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (s * s) 4 4) / Real.sqrt (4 * (y1 * y1)
    * deltaY y1 y2 y3 s 2 2) := by
    refine le_trans (le_max_left M 1) ((le_div_iff₀ hrad_pos).mpr ?_)
    have : M' * Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 s 2 2) < 5 := by
      calc M' * Real.sqrt _ < M' * (5 / M') := mul_lt_mul_of_pos_left hrad_lt hM'_pos
        _ = 5 := by field_simp [hM'_pos.ne']
    linarith [ear56_dx4_ge5 h1 h2 h3 (by linarith : 301 / 100 ≤ s), show deltaX4 (y1 * y1) (y2 * y2)
      (y3 * y3) (s * s) 4 4 = deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (s * s) (2 * 2) (2 * 2) by
      norm_num]
  have hdih1_ge : Real.pi - eps1 / 2 ≤ dihY y1 y2 y3 s 2 2 := by
    have hdist := hM _ harg_ge; rw [Real.dist_eq] at hdist; unfold dihY dihXf
    rw [show 4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (s * s) (2 * 2) (2 * 2) = 4 * (y1
      * y1) * deltaY y1 y2 y3 s 2 2 by unfold deltaY; ring,
      show deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (s * s) (2 * 2) (2 * 2) = deltaX4 (y1 * y1) (y2 *
        y2) (y3 * y3) (s * s) 4 4 by norm_num, atn2_eq_arctan hrad_pos]
    linarith [(abs_lt.mp hdist).1]
  have hbd_close : b_d * d_lb - eps1 ≤ b_d * s := by
    have hdiff : d_max - s ≤ eps1 / (b_d + 1) := by linarith [le_max_right ((d + d_max) / 2) (d_max
      - min (η / 2) (eps1 / (b_d + 1))), min_le_right (η / 2) (eps1 / (b_d + 1))]
    have hfrac : b_d * (eps1 / (b_d + 1)) ≤ eps1 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith only [hb])]
      nlinarith only [hb, heps1]
    nlinarith only [mul_le_mul_of_nonneg_left hdiff hb, mul_le_mul_of_nonneg_left hlb_le_max hb,
      hfrac]
  have htaum_s : B - eps ≤ taum y1 y2 y3 s 2 2 + b_d * s := by
    rw [taum_eq_rhoDih]
    have h2' := mul_nonneg (hrho_nn y2 h2.1) (dihY_nonneg_5 y2 y3 y1 2 2 s)
    have h3' := mul_nonneg (hrho_nn y3 h3.1) (dihY_nonneg_5 y3 y1 y2 2 s 2)
    have h1' : rho y1 * Real.pi - (6 / 5 : ℝ) * (eps1 / 2) ≤ rho y1 * dihY y1 y2 y3 s 2 2 := by
      nlinarith only [hrho_nn y1 h1.1, hrho1_le, hdih1_ge, heps1]
    dsimp only [eps1] at h1' hbd_close; linarith [ear56_flat_id h1.2]
  linarith [taum_ear_quasiconcave_Icc h1 h2 h3 hb hlo hd1 hs_gt.le hDs, le_min (by linarith : B -
    eps ≤ taum y1 y2 y3 d_lo 2 2 + b_d * d_lo) htaum_s]

/-- Version of `taum_ear_quasiconcave_to_flat` that also covers the degenerate boundary `deltaY =
0`! -/
theorem taum_ear_quasiconcave_to_flat_nonneg {y1 y2 y3 b_d d_lo d d_lb B : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hb : 0 ≤ b_d) (hlo : 301 / 100 ≤ d_lo) (hd1 : d_lo ≤ d) (hD : 0 ≤ deltaY y1 y2 y3 d 2 2)
    (hlb : 301 / 100 ≤ d_lb) (hDlb : 0 ≤ deltaY y1 y2 y3 d_lb 2 2)
    (hB_lo : B ≤ taum y1 y2 y3 d_lo 2 2 + b_d * d_lo) (hB_flat : B ≤ (5513 / 5200 : ℝ) * (y1 - 63 /
      25) + b_d * d_lb) :
    B ≤ taum y1 y2 y3 d 2 2 + b_d * d := by
  rcases eq_or_lt_of_le hD with hD0 | hDpos
  · have hD0' : deltaY y1 y2 y3 d 2 2 = 0 := hD0.symm
    have hlb_le : d_lb ≤ d := by
      by_contra hgt
      push Not at hgt
      linarith [ear56_deltaY_strictAnti h1 h2 h3 (by linarith) hgt]
    have hdx4_neg : deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (d * d) (2 * 2) (2 * 2) < 0 := by
      linarith [ear56_dx4_ge5 (t := d) h1 h2 h3 (by linarith [hlo, hd1])]
    have hdih1 : dihY y1 y2 y3 d 2 2 = Real.pi := by
      unfold dihY dihXf; rw [show deltaX (y1 * y1) (y2 * y2) (y3 * y3) (d * d) (2 * 2) (2 * 2) = 0
        from hD0', mul_zero, Real.sqrt_zero]
      unfold atn2; split_ifs with h1' _ _
      · exact absurd h1' (not_lt.mpr (abs_nonneg _))
      · rw [zero_div, Real.arctan_zero, sub_zero]; ring
      · linarith
      · linarith
    have hrho2 : 0 ≤ rho y2 := by rw [rho_eq]; nlinarith only [h2.1, const1_pos]
    have hrho3 : 0 ≤ rho y3 := by rw [rho_eq]; nlinarith only [h3.1, const1_pos]
    have htaum : (5513 / 5200 : ℝ) * (y1 - 63 / 25) ≤ taum y1 y2 y3 d 2 2 := by
      rw [taum_eq_rhoDih, hdih1]; linarith only [ear56_flat_id h1.2, mul_nonneg hrho2 (dihY_nonneg_5
        y2 y3 y1 2 2 d), mul_nonneg hrho3 (dihY_nonneg_5 y3 y1 y2 2 d 2)]
    linarith [mul_le_mul_of_nonneg_left hlb_le hb]
  · exact taum_ear_quasiconcave_to_flat h1 h2 h3 hb hlo hd1 hDpos hlb hDlb hB_lo hB_flat

/-! ## 3. Shared Target Definitions for Direct `SJet56` Evaluators -/

/-- Exact `num1` target matching `evPhLagNum1Of cDih`. -/
noncomputable def lagrangeNum1Target5 (cDih : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  num1 ((1 / 2 : ℝ) * rho (x 0) + cDih) ((1 / 2 : ℝ) * rho (x 1) - cDih)
    ((1 / 2 : ℝ) * rho (x 2) - cDih)
    (xrr (x 1) (x 2) (x 3)) (xrr (x 0) (x 2) (x 4)) (xrr (x 0) (x 1) (x 5))

/-- Pure linear target `c0 + c1*x0 + ... + c6*x5`. -/
noncomputable def linearTarget56 (c0 c1 c2 c3 c4 c5 c6 : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  c0 + c1 * x 0 + c2 * x 1 + c3 * x 2 + c4 * x 3 + c5 * x 4 + c6 * x 5

/-- Pure-polynomial dihedral-ratio target `deltaX4^2 - 4 * rSq * x0 * deltaY`. -/
noncomputable def dihRatioPolyTarget56 (rSq : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) ^ 2 -
    4 * rSq * (x 0 * x 0) * deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

/-- Affine expression assigning the fourth edge from the three free coordinates. -/
noncomputable def lin3Dd3 (d3_0 s3_0 s3_1 : ℝ) (x : Fin 6 → ℝ) : ℝ := d3_0 + s3_0 * x 0 + s3_1 * (x
  1 + x 2)
/-- Affine expression assigning the fifth edge from the first and third free coordinates. -/
noncomputable def lin3Dd4 (d4_0 s4 : ℝ) (x : Fin 6 → ℝ) : ℝ := d4_0 + s4 * (x 0 + x 2)
/-- Affine expression assigning the sixth edge from the first and second free coordinates. -/
noncomputable def lin3Dd5 (d5_0 s5 : ℝ) (x : Fin 6 → ℝ) : ℝ := d5_0 + s5 * (x 0 + x 1)

/-- Tetrahedral discriminant after the three dependent edges are replaced by their affine
expressions. -/
noncomputable def lin3DDeltaVal (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  deltaY (x 0) (x 1) (x 2) (lin3Dd3 d3_0 s3_0 s3_1 x) (lin3Dd4 d4_0 s4 x) (lin3Dd5 d5_0 s5 x)

/-- Signed difference of the affine-slice discriminant from its threshold. -/
noncomputable def lin3DDeltaTarget (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 cThr : ℝ) (neg : Bool)
    (x : Fin 6 → ℝ) : ℝ :=
  if neg then cThr - lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x
  else lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x - cThr

/-- Real tau score target on the three-variable affine slice. -/
noncomputable def lin3DDirectTaumTarget
    (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 c0 cy0 cy1 cy2 c3 : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  let d3 := lin3Dd3 d3_0 s3_0 s3_1 x
  let d4 := lin3Dd4 d4_0 s4 x
  let d5 := lin3Dd5 d5_0 s5 x
  (if 0 < deltaY (x 0) (x 1) (x 2) d3 d4 d5 then taum (x 0) (x 1) (x 2) d3 d4 d5
   else (rho (x 0) + rho (x 1) + rho (x 2)) * (Real.pi / 2) - (Real.pi + sol0)) +
    c0 + cy0 * x 0 + cy1 * x 1 + cy2 * x 2 + c3 * d3

/-- Exact `taumCombo + affine` target matching `mkEulerTaumNodes`. -/
noncomputable def eulerTaumTarget (aDih c0 : ℝ) (cy : Fin 6 → ℝ) (x : Fin 6 → ℝ) : ℝ :=
  taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) +
    aDih * dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + c0 +
    ∑ i : Fin 6, x i * cy i

end Kepler.Text.Local.PentHexDirect
