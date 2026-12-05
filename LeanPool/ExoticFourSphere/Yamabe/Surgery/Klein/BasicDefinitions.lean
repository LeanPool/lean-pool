/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Regular right hexagon and collar coordinates

Klein model background for the pairs of pants in blocks. Work in a
Euclidean coordinate plane with symmetric linear coordinates `q`:
the hyperbolic plane occupies the elliptical disk `D` and its metric
is `g`. The three positive edges (`q i = 1`) of `hex` face out along
the cuffs; we double along the three negative edges. `half` includes
an open collar along the positive edges of fixed width 1/8.

Each edge yields an oriented Fermi coordinate system: `tf` for the
positive edges, `te` for negative. The inverse maps `fc` and `ec` go
from (momentum p, angle t) coordinates to Klein model points, and
are defined globally (they map the plane diffeomorphically onto `D`).
p increases inwards and the corresponding edge is parametrized by
p=0, |t| ≤ 1/4. The metric in these coordinates is
dp²/(p²+C²)+(p²+C²)dt². Here C is twice the edge length.

The explicit formulas are obtained in Lorentz coordinates. For cuff i,
`S` is the signed spacelike coordinate along the inward normal (p=C S),
`H` is the timelike coordinate using the edge midpoint as origin,
and `Y` is the other spacelike coordinate
(-√(1+S²) sinh(C t)).
-/

namespace ExoticFourSphere

@[expose] public section
noncomputable section

namespace Yamabe.Surgery.Klein

open Real

local notation "B" => ℝ × ℝ

/-- The `q` construction given by `if i = 0 then x.1 else if i = 1 then x.2 else -x.1 - x.2`. -/
def q (i : Fin 3) (x : B) : ℝ :=
  if i = 0 then x.1 else if i = 1 then x.2 else -x.1 - x.2

/-- The value of `q (i + 1) x - q (i - 1) x`. -/
def z (i : Fin 3) (x : B) := q (i + 1) x - q (i - 1) x

/-- The dot is `(x.1 * y.1 + x.2 * y.2 + (x.1 + x.2)*(y.1 + y.2))/3`. -/
def dot (x y : B) : ℝ :=
  (x.1 * y.1 + x.2 * y.2 + (x.1 + x.2)*(y.1 + y.2))/3

/-- The subset of `x` satisfying `dot x x < 1`. -/
def D : Set B := {x | dot x x < 1}

/-- The value of `1 / √(1 - dot x x)`. -/
def T (x : B) : ℝ := 1 / √(1 - dot x x)

/-- The value of `T x ^ 2 * dot u v + T x ^ 4 * dot x u * dot x v`. -/
def g (x u v : B) : ℝ :=
  T x ^ 2 * dot u v + T x ^ 4 * dot x u * dot x v

/-- Det defined by `u.1 * v.2 - u.2 * v.1`. -/
def det (u v : B) : ℝ := u.1 * v.2 - u.2 * v.1

/-- Area defined by `T x ^ 3 / √3 * det u v`. -/
def area (x u v : B) : ℝ := T x ^ 3 / √3 * det u v

/-- The value of `T x * (1 - q i x)`. -/
def S (i : Fin 3) (x : B) := T x * (1 - q i x)
/-- The value of `T x * (2 - q i x) / √2`. -/
def H (i : Fin 3) (x : B) := T x * (2 - q i x) / √2
/-- The value of `T x * z i x / √6`. -/
def Y (i : Fin 3) (x : B) := T x * z i x / √6

/-- The value of `4 * arsinh (1 / √2)`. -/
def C : ℝ := 4 * arsinh (1 / √2)

/-- The to cuff is `(C * S i x, arsinh (-Y i x / √(1 + S i x ^ 2)) / C)`. -/
def toCuff (i : Fin 3) (x : B) : B :=
  (C * S i x, arsinh (-Y i x / √(1 + S i x ^ 2)) / C)

/-- To seam defined by `toCuff i (-x)`. -/
def toSeam (i : Fin 3) (x : B) := toCuff i (-x)

/-- The point of the Klein model reconstructed from edge coordinates. -/
def fromEdgeCoords (i : Fin 3) (a b : ℝ) : B :=
  let r j := if j = i then a else if j = i + 1 then (-a + b)/2 else (-a - b)/2
  (r 0, r 1)

/-- The from lorentz given by `let t := √2 * h - s fromEdgeCoords i (1 - s / t) (√6 * y / t)`. -/
def fromLorentz (i : Fin 3) (s h y : ℝ) : B :=
  let t := √2 * h - s
  fromEdgeCoords i (1 - s / t) (√6 * y / t)

/-- Convert cuff coordinates to Klein coordinates using the Lorentz frame. -/
def fromCuff (i : Fin 3) (w : B) : B :=
  let s := w.1 / C
  let a := √(1 + s ^ 2)
  fromLorentz i s (a * cosh (C*w.2)) (-a * sinh (C*w.2))

/-- From seam defined by `-fromCuff i w`. -/
def fromSeam (i : Fin 3) (w : B) := -fromCuff i w

/-- The value of `√(p^2 + C^2) * sinh (C * (1/4 - t))`. -/
def bd (p t : ℝ) := √(p^2 + C^2) * sinh (C * (1/4 - t))

/-- Reflect defined by `fromSeam i (-(toSeam i x).1, (toSeam i x).2)`. -/
def reflect (i : Fin 3) (x : B) :=
  fromSeam i (-(toSeam i x).1, (toSeam i x).2)

/-- The sym is `(q (σ.symm 0) x, q (σ.symm 1) x)`. -/
def sym (σ : Equiv.Perm (Fin 3)) (x : B) : B :=
  (q (σ.symm 0) x, q (σ.symm 1) x)

/-- The `sg` construction given by `if σ 1 = σ 0 + 1 then 1 else -1`. -/
def sg (σ : Equiv.Perm (Fin 3)) : ℝ :=
  if σ 1 = σ 0 + 1 then 1 else -1

/-- Width defined by `1/8`. -/
def width : ℝ := 1/8
/-- The subset of `x` satisfying `∀ i, |q i x| ≤ 1`. -/
def hex : Set B := {x | ∀ i, |q i x| ≤ 1}
/-- The subset of `x` satisfying `x ∈ D ∧ ∀ i, -width < (toCuff i x).1`. -/
def collaredHexagon : Set B := {x | x ∈ D ∧ ∀ i, -width < (toCuff i x).1}
/-- The subset of `x` satisfying `x ∈ collaredHexagon ∧ ∀ i, -1 ≤ q i x`. -/
def half : Set B := {x | x ∈ collaredHexagon ∧ ∀ i, -1 ≤ q i x}

end Yamabe.Surgery.Klein

end

end

end ExoticFourSphere
