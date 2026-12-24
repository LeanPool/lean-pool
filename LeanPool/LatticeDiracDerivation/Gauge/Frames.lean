/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanGaugeDerivation at commit
a45d64dff55ceb987c238a5996aa9732f9dd1b28.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.Gauge.Hopf

/-! # Sitewise choices and the flatness of exact frame changes -/

@[expose] public section
namespace LeanGauge
open LeanDirac
noncomputable section

variable {S : Type*}

/-- No continuity is asserted on the set of sites. -/
theorem lift_sites (J : S → CubeEnd) (h : ∀ x, CubeComplex (J x)) :
    ∃ q : S → Q, ∀ x, UnitQ (q x) ∧ rep (hopf (q x)) = J x :=
  Classical.axiomOfChoice (fun x => (hopf_image (J x)).mp (h x))

/-- Maps the frame at x to the frame at y. -/
def link (q : S → Q) (x y : S) := q y * (q x)⁻¹

theorem link_unit (q : S → Q) (h : ∀ x, UnitQ (q x)) (x y : S) :
    UnitQ (link q x y) := (h y).mul (h x).inv

theorem compose (q : S → Q) (h : ∀ x, UnitQ (q x)) (x y z : S) :
    link q y z * link q x y = link q x z := by
  simp only [link, mul_assoc, inv_mul_cancel_left₀ (h y).ne]

theorem transport_J (q : S → Q) (h : ∀ x, UnitQ (q x)) (x y : S) :
    rep (link q x y) * rep (hopf (q x)) = rep (hopf (q y)) * rep (link q x y) := by
  rw [← rep_mul, ← rep_mul]
  simp only [link, hopf, mul_assoc, inv_mul_cancel_left₀ (h x).ne, inv_mul_cancel_left₀ (h y).ne]

theorem transport_H (q : S → Q) (x y : S) (m a b c : ℝ) (f : RealCube) :
    rep (link q x y) (realCubeH m a b c f) =
      realCubeH m a b c (rep (link q x y) f) :=
  (coords (link q x y)).commutes.mode m a b c f

theorem transport_weight (q : S → Q) (h : ∀ x, UnitQ (q x)) (x y : S) (f : RealCube) :
    cubeWeight (rep (link q x y) f) = cubeWeight f :=
  (cube_isometry_iff _).mpr ((length_coords _).trans (link_unit q h x y)) f

/-- Successive links act on the left. The starting vertex is supplied separately. -/
def walk (L : S → S → Q) (x : S) : List S → Q
  | [] => 1
  | y :: ys => walk L y ys * L x y

/-- Endpoint of the walk starting at x. -/
def finish (x : S) : List S → S
  | [] => x
  | y :: ys => finish y ys

theorem telescopes (q : S → Q) (h : ∀ x, UnitQ (q x)) (xs : List S) (x : S) :
    walk (link q) x xs = link q x (finish x xs) := by
  induction xs generalizing x with
  | nil => exact (mul_inv_cancel₀ (h x).ne).symm
  | cons y ys ih => rw [walk, ih, compose q h, finish]

/-- Closed frame transport specializes the noncommutative telescoping identity
in Mathlib's `List.prod_range_div'` to the walk convention used here. -/
theorem flat (q : S → Q) (h : ∀ x, UnitQ (q x)) (xs : List S) (x : S)
    (closed : finish x xs = x) : walk (link q) x xs = 1 := by
  rw [telescopes q h, closed, link, mul_inv_cancel₀ (h x).ne]

/-- Every orientation-preserving unit link factors through a residual phase. -/
theorem classify_link {p q u : Q} (hp : UnitQ p) (hq : UnitQ q) (hu : UnitQ u) :
    u * hopf p = hopf q * u ↔ Phase (q⁻¹ * (u*p)) := by
  rw [← hopf_fiber hq (hu.mul hp)]
  have e : hopf (u*p) = u * hopf p * u⁻¹ := by
    simp only [hopf, mul_inv_rev, mul_assoc]
  rw [e]
  constructor
  · intro h
    rw [h, mul_assoc, mul_inv_cancel₀ hu.ne, mul_one]
  · intro h
    rw [h, mul_assoc (u * hopf p), inv_mul_cancel₀ hu.ne, mul_one]

end
end LeanGauge
