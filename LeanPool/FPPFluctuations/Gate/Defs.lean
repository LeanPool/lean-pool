/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Strip.Defs
public import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Curves.Subcurve
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The definitions of §5 (G-units, G-regular, G-box)

Source: `paper/growth.tex` l.505–533 (units, `regular`, the net of directions, the rectangle `ℛ`,
its face centers `z₋, z₊` and its closed two-neighborhood `ℬ`), l.551 (the tail direction), l.581
(the offset segments), l.116 and l.622 (routes from the two sources).

Abstract parameters (BLUEPRINT (f), GATE-D paragraph): the allowance `h`, the length `ℓ`, the
height `H`, and `w = √(ℓ H)` (l.508, computed inside every definition below). The record-scale
values `k = ⌈A_* log h⌉`, `ℓ = k s`, `H = k R(s)` enter only in §6–7 (the consumers).

Architecture: `notes/plan/GATE.md` §3.1 (packet GATE-0; landed by the orchestrator as written
there).
-/

@[expose] public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper Set Metric

namespace FPPFluctuations.Gate

open Strip

/-! ## Directions and rotated coordinates (l.525–528) -/

/-- The unit vector `e = (cos θ, sin θ)`. -/
def dirVec (θ : ℝ) : Pt 1 := pt (Real.cos θ) (Real.sin θ)

/-- The number of net directions at length `ℓ`: `⌈2π ℓ²⌉₊ + 1`. -/
def netCard (ℓ : ℝ) : ℕ := ⌈2 * Real.pi * ℓ ^ 2⌉₊ + 1

/-- The deterministic finite net of directions (l.525): the angles `2πj/N`, `j < N = netCard ℓ`.
Its mesh is `2π/N ≤ ℓ⁻²` and it has at most `2πℓ² + 2` points. -/
def dirNet (ℓ : ℝ) : Finset ℝ :=
  (Finset.range (netCard ℓ)).image fun j : ℕ => 2 * Real.pi * j / netCard ℓ

/-- The candidate rectangles at length `ℓ` (l.668, l.753): a net direction and a sign. -/
def gateCands (ℓ : ℝ) : Finset (ℝ × ℝ) := dirNet ℓ ×ˢ ({-1, 1} : Finset ℝ)

/-- The longitudinal coordinate `ξ(x) = (x − p)·e`, `e = dirVec θ` (l.527). -/
def xi (p : Pt 1) (θ : ℝ) (x : Pt 1) : ℝ :=
  (Pt.lon x - Pt.lon p) * Real.cos θ + (trv x - trv p) * Real.sin θ

/-- The transverse coordinate `η(x) = (x − p)·e^⊥`, with `e^⊥ = (−sin θ, cos θ)` the positive
quarter turn of `e` (l.527). -/
def eta (p : Pt 1) (θ : ℝ) (x : Pt 1) : ℝ :=
  (trv x - trv p) * Real.cos θ - (Pt.lon x - Pt.lon p) * Real.sin θ

/-- The point with coordinates `(ξ, η) = (u, v)`: `p + u e + v e^⊥`. -/
def gatePt (p : Pt 1) (θ u v : ℝ) : Pt 1 :=
  pt (Pt.lon p + u * Real.cos θ - v * Real.sin θ) (trv p + u * Real.sin θ + v * Real.cos θ)

/-! ## The rectangle, its face centers and its two-neighborhood (l.529–533) -/

/-- The rectangle `ℛ = {Pℓ ≤ ξ ≤ (P+1)ℓ, |η − σKw| ≤ w}`, `w = √(ℓH)` (eq. `box`). -/
def gateRect (p : Pt 1) (θ σ K P ℓ H : ℝ) : Set (Pt 1) :=
  {x | P * ℓ ≤ xi p θ x ∧ xi p θ x ≤ (P + 1) * ℓ ∧
    |eta p θ x - σ * K * Real.sqrt (ℓ * H)| ≤ Real.sqrt (ℓ * H)}

/-- `ℬ`, the closed two-neighborhood of `ℛ` (l.533). -/
def gateBox (p : Pt 1) (θ σ K P ℓ H : ℝ) : Set (Pt 1) :=
  cthickening 2 (gateRect p θ σ K P ℓ H)

/-- `z₋`, the center of the entrance face of `ℛ` (l.532). -/
def gateLo (p : Pt 1) (θ σ K P ℓ H : ℝ) : Pt 1 :=
  gatePt p θ (P * ℓ) (σ * K * Real.sqrt (ℓ * H))

/-- `z₊`, the center of the exit face of `ℛ` (l.532). -/
def gateHi (p : Pt 1) (θ σ K P ℓ H : ℝ) : Pt 1 :=
  gatePt p θ ((P + 1) * ℓ) (σ * K * Real.sqrt (ℓ * H))

/-- The offset segment `{ξ = (P−2)ℓ, |η − σKw| ≤ Kw/2}` (eq. `offset`). -/
def offsetSeg (p : Pt 1) (θ σ K P ℓ H : ℝ) : Set (Pt 1) :=
  {y | xi p θ y = (P - 2) * ℓ ∧
    |eta p θ y - σ * K * Real.sqrt (ℓ * H)| ≤ K * Real.sqrt (ℓ * H) / 2}

/-! ## Regularity of the old field (l.519–521) -/

/-- Eq. `regular`: `|d(x,y) − |x−y|| ≤ δH` on the closed ball `B(p, 2Λℓ)` (balls closed, l.93). -/
def Regular {m M : ℝ} (Fr : Frame m M) (p : Pt 1) (Λ ℓ δ H : ℝ) : Prop :=
  ∀ x ∈ closedBall p (2 * Λ * ℓ), ∀ y ∈ closedBall p (2 * Λ * ℓ), |Fr.d x y - dist x y| ≤ δ * H

/-! ## Curves: strip costs, tails, routes -/

/-- The strip cost of a curve in a frame: the scalar integral of the strip density (`M` within
distance one of the faces, `σ` elsewhere; l.93). -/
def curveCost {m M : ℝ} (Fr : Frame m M) (γ : RectifiableCurve (Pt 1)) : ℝ :=
  (γ.cost fun x => ENNReal.ofReal ((e1Slab 0 Fr.n).density M Fr.σ x)).toReal

/-- The strip cost of the initial arc `γ|[0, t]` (`t` clamped to `[0, 1]`). -/
def arcCost {m M : ℝ} (Fr : Frame m M) (γ : RectifiableCurve (Pt 1)) (t : ℝ) : ℝ :=
  curveCost Fr (γ.subcurve 0 (projIcc (0 : ℝ) 1 zero_le_one t) le_rfl
    (projIcc (0 : ℝ) 1 zero_le_one t).property.1 (projIcc (0 : ℝ) 1 zero_le_one t).property.2)

/-- A tail from `x` (l.551, l.95): a strip curve from `x` to the terminal line whose cost is within
one of `V(x)` (a 1-near-minimizer replaces the paper's minimizing tail; G-geo is not used). -/
def IsTail {m M : ℝ} (Fr : Frame m M) (x : Pt 1) (γ : RectifiableCurve (Pt 1)) : Prop :=
  γ.toFun 0 = x ∧ γ.toFun 1 ∈ terminal Fr.n ∧ (∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ strip Fr.n) ∧
    curveCost Fr γ ≤ Fr.V x + 1

/-- `θ` is a tail direction at `p` (l.551): `θ` is in the net and `dirVec θ` is within the mesh
`ℓ⁻²` of `(x₊ − p)/E`, where `E = Λℓ` and `x₊ = γ(tE)` is the first point at distance `E` from `p`
of a tail `γ` from `p`. -/
def IsTailDir {m M : ℝ} (Fr : Frame m M) (p : Pt 1) (Λ ℓ θ : ℝ) : Prop :=
  θ ∈ dirNet ℓ ∧ ∃ (γ : RectifiableCurve (Pt 1)) (tE : ℝ), IsTail Fr p γ ∧ tE ∈ Icc (0 : ℝ) 1 ∧
    dist (γ.toFun tE) p = Λ * ℓ ∧ (∀ t ∈ Ico (0 : ℝ) tE, dist (γ.toFun t) p < Λ * ℓ) ∧
    dist (dirVec θ) ((Λ * ℓ)⁻¹ • (γ.toFun tE - p)) ≤ (ℓ ^ 2)⁻¹

/-- The two sources (l.101): `true` is `(0, a)`, `false` is `(0, b)`. -/
def source {m M : ℝ} (Fr : Frame m M) (i : Bool) : Pt 1 := if i then pt 0 Fr.a else pt 0 Fr.b

/-- The starting times (l.101): `0` for the first source, `c` for the second. -/
def startTime (c : ℝ) (i : Bool) : ℝ := if i then 0 else c

end FPPFluctuations.Gate
