/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Measurability.SlabTime

/-! # The deterministic strip, sources, and contacts -/

@[expose] public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper Set Metric

namespace FPPFluctuations.Strip

/-- The planar point `(t, y)`. -/
def pt (t y : ℝ) : Pt 1 := Pt.mk t (EuclideanSpace.single 0 y)

/-- The transverse coordinate of a planar point. -/
def trv (x : Pt 1) : ℝ := Pt.tr x 0

/-- A lattice label `p ∈ ℤ²` as a planar point. -/
def label (p : ℤ × ℤ) : Pt 1 := pt p.1 p.2

/-- Standing deterministic bounds `0 < m ≤ σ ≤ M` on a Borel density (l.87). -/
structure DensityBounds (m M : ℝ) (σ : Pt 1 → ℝ) : Prop where
  pos : 0 < m
  measurable : Measurable σ
  lower : ∀ x, m ≤ σ x
  upper : ∀ x, σ x ≤ M

/-- The strip `S_n = [0, n] × ℝ` (l.93). It is `(e1Slab 0 n).set`. -/
def strip (n : ℝ) : Set (Pt 1) := {x | 0 ≤ Pt.lon x ∧ Pt.lon x ≤ n}

/-- The intrinsic strip distance `d` (l.93): paths in the strip, density `M` within distance one
of either face. Literally Armstrong–Bou-Rabee's slab passage time. -/
def stripDist (M : ℝ) (σ : Pt 1 → ℝ) (n : ℝ) (x y : Pt 1) : ℝ :=
  (e1Slab 0 n).passTime M σ x y

/-- The terminal line `{n} × ℝ`. -/
def terminal (n : ℝ) : Set (Pt 1) := {x | Pt.lon x = n}

/-- `V(x)`, the `d`-distance to the terminal line (l.93). -/
def toTerminal (M : ℝ) (σ : Pt 1 → ℝ) (n : ℝ) (x : Pt 1) : ℝ :=
  ⨅ y : terminal n, stripDist M σ n x y

/-- `F(a) = V((0, a))` (l.93). -/
def flat (M : ℝ) (σ : Pt 1 → ℝ) (n a : ℝ) : ℝ := toTerminal M σ n (pt 0 a)

/-- The standing data of §2: a density with bounds, a strip width `n ≥ 1`, sources `a < b`. -/
structure Frame (m M : ℝ) where
  /-- Coordinate functional specifying the family of parallel cuts. -/
  σ : Pt 1 → ℝ
  /-- Scale of the longitudinal coordinate in the frame. -/
  n : ℝ
  /-- Level of the first cut. -/
  a : ℝ
  /-- Level of the second cut. -/
  b : ℝ
  bounds : DensityBounds m M σ
  one_le_n : 1 ≤ n
  lt : a < b

namespace Frame

variable {m M : ℝ} (Fr : Frame m M)

/-- The strip distance of the frame. -/
def d (x y : Pt 1) : ℝ := stripDist M Fr.σ Fr.n x y

/-- `V` of the frame. -/
def V (x : Pt 1) : ℝ := toTerminal M Fr.σ Fr.n x

/-- `A(x) = d((0,a), x)` (l.101). -/
def A (x : Pt 1) : ℝ := Fr.d (pt 0 Fr.a) x

/-- `B(x) = d((0,b), x)` (l.101). -/
def B (x : Pt 1) : ℝ := Fr.d (pt 0 Fr.b) x

/-- `F(a)`. -/
def Fa : ℝ := flat M Fr.σ Fr.n Fr.a

/-- `F(b)`. -/
def Fb : ℝ := flat M Fr.σ Fr.n Fr.b

/-- The arrival time `D(x) = min(A(x), B(x) + c)` (eq. `arrival`). -/
def D (c : ℝ) (x : Pt 1) : ℝ := min (Fr.A x) (Fr.B x + c)

/-- The best terminal time `U = min(F(a), F(b) + c)` (eq. `arrival`). -/
def U (c : ℝ) : ℝ := min Fr.Fa (Fr.Fb + c)

/-- Strict type `A` (l.105). -/
def IsTypeA (c : ℝ) (x : Pt 1) : Prop := Fr.A x < Fr.B x + c

/-- Strict type `B` (l.105). -/
def IsTypeB (c : ℝ) (x : Pt 1) : Prop := Fr.B x + c < Fr.A x

/-- The contact event `E_p(h, c)` (eqs. `near`, `both`), for a label `p ∈ S_n ∩ ℤ²`. -/
def IsContact (h c : ℝ) (p : ℤ × ℤ) : Prop :=
  label p ∈ strip Fr.n ∧ Fr.D c (label p) + Fr.V (label p) ≤ Fr.U c + h ∧
    (∃ x ∈ strip Fr.n, dist x (label p) ≤ h ∧ Fr.IsTypeA c x) ∧
    (∃ x ∈ strip Fr.n, dist x (label p) ≤ h ∧ Fr.IsTypeB c x)

/-- The set of contacts at `h, c`. -/
def contacts (h c : ℝ) : Set (ℤ × ℤ) := {p | Fr.IsContact h c p}

end Frame

end FPPFluctuations.Strip
