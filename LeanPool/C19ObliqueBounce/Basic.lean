/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BounceInterface.C19
public import LeanPool.BounceInterface.Interface

/-!
# C19 oblique bounce: exact symbol of the 19-point stencil

Extension of the merged `BounceInterface` C19 derivation. That
package proved the polarized wedge stiffness `K = 12 * rho / 361`
for an axial mode and stated the bond eigenvalue count as
arithmetic, with the trigonometry not formalized. This package
formalizes the full three-dimensional symbol algebraically.

C19 input (Greg D. Partin's published action; see
`https://emergentphysicslab.com/blog/from-a-lattice-to-a-clock`):
six face neighbors with weight 2, twelve edge neighbors with
weight 1, `chi0 = 19`, area force coefficient `2 / 361`, local
term `S = |Psi|^2 + |chi|^2`. Greg's merged Lorentz work treats
the uniform-vacuum transport symbol
`LeanDirac.c19TransportSymbol`, whose exact Cartesian-cosine
form is eight times the six terms
`(1 - cx) + (1 - cy) + (1 - cz) + (1 - cx * cy)
  + (1 - cx * cz) + (1 - cy * cz)`
at `cx = cos kx`, `cy = cos ky`, `cz = cos kz`. This package's
`symbol` is `Lambda = sum w (1 - cos (k . n))`, exactly half
that uniform transport symbol; `uniformSymbol` below states
the Cartesian form in rationals and
`uniform_symbol_eq_two_symbol` proves the factor. The new
content here is different:
the symbol on a *prepared density step* (Joe Bolle's compensated
background from `BounceInterface`), at oblique transverse mode,
where the reflection sign is no longer forced by the density
step alone.

Cosines are carried as rational variables `cx cy cz` in
`[-1, 1]`, with the cosine addition pair identities as explicit
hypotheses where neighbor sums are derived. Lean core has no
trigonometry; nothing here smuggles it in. Candidate only.
Claims only what is proved. No measured bounce is claimed.
-/

namespace LeanPool.C19ObliqueBounce

public section

open LeanPool.BounceInterface

/-! ## Rational helpers -/

theorem sq_nonneg_ob (k : Rat) : 0 ≤ k ^ 2 := by
  by_cases h : 0 ≤ k
  · have e : k ^ 2 = k * k := by grind
    rw [e]; exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -k := by grind
    have e : k ^ 2 = (-k) * (-k) := by grind
    rw [e]; exact Rat.mul_nonneg h' h'

theorem mul_pos_ob {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    0 < a * b :=
  Rat.mul_pos ha hb

theorem mul_nonneg_ob {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a * b :=
  Rat.mul_nonneg ha hb

theorem div_pos_ob {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    0 < a / b := by
  rw [Rat.lt_div_iff hb]; grind

theorem lt_of_sq_lt_ob {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 < b ^ 2) : a < b := by
  by_cases hgoal : a < b
  · exact hgoal
  have hba : b ≤ a := by grind
  have h1 : b * b ≤ a * b :=
    Rat.mul_le_mul_of_nonneg_right hba hb
  have h2 : a * b ≤ a * a :=
    Rat.mul_le_mul_of_nonneg_left hba ha
  have e1 : a ^ 2 = a * a := by grind
  have e2 : b ^ 2 = b * b := by grind
  grind

theorem sq_lt_of_lt_ob {a b : Rat} (ha : 0 ≤ a) (hab : a < b) :
    a ^ 2 < b ^ 2 := by
  have hpos : 0 < (b - a) * (b + a) :=
    mul_pos_ob (by grind) (by grind)
  have e : (b - a) * (b + a) = b ^ 2 - a ^ 2 := by grind
  grind

theorem sq_lt_iff_ob {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 2 < b ^ 2 ↔ a < b :=
  ⟨lt_of_sq_lt_ob ha hb, fun h => sq_lt_of_lt_ob ha h⟩

theorem abs_le_one_of_sq_le_ob {c : Rat} (h : c ^ 2 ≤ 1) :
    -1 ≤ c ∧ c ≤ 1 := by
  constructor
  · by_cases hgoal : -1 ≤ c
    · exact hgoal
    · have h1 : (1 : Rat) ^ 2 < (-c) ^ 2 :=
        sq_lt_of_lt_ob (by grind) (by grind)
      grind
  · by_cases hgoal : c ≤ 1
    · exact hgoal
    · have h1 : (1 : Rat) ^ 2 < c ^ 2 :=
        sq_lt_of_lt_ob (by grind) (by grind)
      grind

theorem le_div_ob {a b c : Rat} (hc : 0 < c) :
    a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h
      (by grind : (0 : Rat) ≤ c)
    have e : b / c * c = b := by grind
    grind
  · intro h
    by_cases hgoal : a ≤ b / c
    · exact hgoal
    · have hlt : b / c < a := by grind
      rw [Rat.div_lt_iff hc] at hlt
      grind

theorem div_le_ob {a b c : Rat} (hc : 0 < c) :
    a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h
      (by grind : (0 : Rat) ≤ c)
    have e : a / c * c = a := by grind
    grind
  · intro h
    by_cases hgoal : a / c ≤ b
    · exact hgoal
    · have hlt : b < a / c := by grind
      rw [Rat.lt_div_iff hc] at hlt
      grind

/-! ## The stencil symbol, derived from neighbor pair sums -/

/-- Face contribution to `sum w (1 - cos (k . n))`: six face
neighbors, weight 2, cosines `cx cy cz` each appearing for both
signs. -/
@[expose] def faceSymbol (cx cy cz : Rat) : Rat :=
  4 * ((1 - cx) + (1 - cy) + (1 - cz))

/-- Edge contribution: twelve edge neighbors, weight 1. In each
coordinate plane the four diagonal cosines pair up by the cosine
addition identity, leaving `4 * (1 - cx * cy)` and cyclic. -/
@[expose] def edgeSymbol (cx cy cz : Rat) : Rat :=
  4 * ((1 - cx * cy) + (1 - cx * cz) + (1 - cy * cz))

/-- Full C19 stencil symbol `Lambda = sum w (1 - cos (k . n))`.
Greg's uniform transport symbol is `D = 2 * Lambda`; the factor
convention here matches the `BounceInterface` eigenvalue
`sum w (u_i - u_{i+n}) = Lambda * u` for a plane mode. -/
@[expose] def symbol (cx cy cz : Rat) : Rat :=
  faceSymbol cx cy cz + edgeSymbol cx cy cz

/-- Uniform-vacuum Cartesian-cosine symbol, in rational cosine
variables. At `cx = cos kx`, `cy = cos ky`, `cz = cos kz` this
is the exact Cartesian-cosine form of Greg D. Partin's
`LeanDirac.c19TransportSymbol` in the merged
`LatticeDiracDerivation` work: eight times the three face terms
and three edge-product terms. It is twice this package's
`symbol`, proved in `uniform_symbol_eq_two_symbol`. -/
@[expose] def uniformSymbol (cx cy cz : Rat) : Rat :=
  8 * ((1 - cx) + (1 - cy) + (1 - cz)
    + (1 - cx * cy) + (1 - cx * cz) + (1 - cy * cz))

/-- Exact factor link to the uniform Cartesian-cosine symbol:
the uniform transport symbol is twice the package symbol
`Lambda`, with no convention ambiguity. -/
theorem uniform_symbol_eq_two_symbol (cx cy cz : Rat) :
    uniformSymbol cx cy cz = 2 * symbol cx cy cz := by
  unfold uniformSymbol symbol faceSymbol edgeSymbol; grind

theorem uniform_symbol_eq (cx cy cz : Rat) :
    uniformSymbol cx cy cz
      = 8 * (6 - (cx + cy + cz)
          - (cx * cy + cx * cz + cy * cz)) := by
  unfold uniformSymbol; grind

/-- One coordinate plane of edge neighbors, derived from the
cosine addition pair identities carried as hypotheses:
`cos (kx + ky) + cos (kx - ky) = 2 * cx * cy`, and the same for
the opposite pair. The four edge terms sum to `4 * (1 - cx*cy)`,
with no sine surviving. -/
theorem edge_plane_pair (cx cy p1 p2 p3 p4 : Rat)
    (h1 : p1 + p2 = 2 * cx * cy)
    (h2 : p3 + p4 = 2 * cx * cy) :
    (1 - p1) + (1 - p2) + (1 - p3) + (1 - p4)
      = 4 * (1 - cx * cy) := by
  grind

/-- Face neighbors in one axis: both signs share the cosine, so
weight 2 on each of the two neighbors gives `4 * (1 - cx)`. -/
theorem face_axis_pair (cx : Rat) :
    2 * (1 - cx) + 2 * (1 - cx) = 4 * (1 - cx) := by
  grind

theorem symbol_eq (cx cy cz : Rat) :
    symbol cx cy cz
      = 4 * (6 - (cx + cy + cz)
          - (cx * cy + cx * cz + cy * cz)) := by
  unfold symbol faceSymbol edgeSymbol; grind

/-- Axial mode recovers the `BounceInterface` eigenvalue count:
`cy = cz = 1` gives `Lambda = 12 * (1 - cx)`, face 4 plus
edge-with-normal-component 8. -/
theorem symbol_axial (cx : Rat) :
    symbol cx 1 1 = 12 * (1 - cx) := by
  rw [symbol_eq]; grind

theorem symbol_axial_y (cy : Rat) :
    symbol 1 cy 1 = 12 * (1 - cy) := by
  rw [symbol_eq]; grind

theorem symbol_axial_z (cz : Rat) :
    symbol 1 1 cz = 12 * (1 - cz) := by
  rw [symbol_eq]; grind

/-- Diagonal mode: all three cosines equal. -/
theorem symbol_diagonal (c : Rat) :
    symbol c c c = 12 * (1 - c) * (2 + c) := by
  rw [symbol_eq]; grind

theorem symbol_zero_mode : symbol 1 1 1 = 0 := by
  rw [symbol_eq]; grind

theorem symbol_band_corner : symbol (-1) (-1) (-1) = 24 := by
  rw [symbol_eq]; grind

theorem symbol_face_corner : symbol (-1) 1 1 = 24 := by
  rw [symbol_eq]; grind

theorem symbol_edge_mid : symbol (-1) (-1) 1 = 32 := by
  rw [symbol_eq]; grind

/-! ## Exact anisotropy form

With `ux = 1 - cx` and cyclic, the symbol is the isotropic
quadratic term `12 * (ux + uy + uz)` minus the exact correction
`4 * (ux*uy + ux*uz + uy*uz)`. Direction dependence is not a
remainder estimate here; it is this term, exactly. -/

theorem symbol_aniso (cx cy cz : Rat) :
    symbol cx cy cz
      = 12 * ((1 - cx) + (1 - cy) + (1 - cz))
        - 4 * ((1 - cx) * (1 - cy) + (1 - cx) * (1 - cz)
            + (1 - cy) * (1 - cz)) := by
  rw [symbol_eq]; grind

theorem symbol_le_iso (cx cy cz : Rat)
    (hx : cx ≤ 1) (hy : cy ≤ 1) (hz : cz ≤ 1) :
    symbol cx cy cz
      ≤ 12 * ((1 - cx) + (1 - cy) + (1 - cz)) := by
  rw [symbol_aniso]
  have h1 : 0 ≤ (1 - cx) * (1 - cy) :=
    mul_nonneg_ob (by grind) (by grind)
  have h2 : 0 ≤ (1 - cx) * (1 - cz) :=
    mul_nonneg_ob (by grind) (by grind)
  have h3 : 0 ≤ (1 - cy) * (1 - cz) :=
    mul_nonneg_ob (by grind) (by grind)
  grind

/-- The anisotropy correction vanishes exactly for axial modes:
if two of the three `1 - c` factors vanish, symbol equals the
isotropic term. The converse direction is in Falsification. -/
theorem symbol_iso_of_axial (cx : Rat) :
    symbol cx 1 1 = 12 * ((1 - cx) + (1 - 1) + (1 - 1)) := by
  rw [symbol_axial]; grind

theorem pair_le_sq_ob (ux uy uz : Rat) :
    ux * uy + ux * uz + uy * uz
      ≤ ((ux + uy + uz) ^ 2) / 3 := by
  have h1 : 0 ≤ (ux - uy) ^ 2 := sq_nonneg_ob _
  have h2 : 0 ≤ (ux - uz) ^ 2 := sq_nonneg_ob _
  have h3 : 0 ≤ (uy - uz) ^ 2 := sq_nonneg_ob _
  have e : (ux + uy + uz) ^ 2
      = ux ^ 2 + uy ^ 2 + uz ^ 2
        + 2 * (ux * uy + ux * uz + uy * uz) := by grind
  grind

/-- Two-sided symbol bound in terms of the isotropic invariant
`U = ux + uy + uz`: `12 * U - (4/3) * U^2 ≤ Lambda ≤ 12 * U`
on the cosine cube. -/
theorem symbol_bounds (cx cy cz : Rat)
    (hx : cx ≤ 1) (hy : cy ≤ 1) (hz : cz ≤ 1) :
    12 * ((1 - cx) + (1 - cy) + (1 - cz))
        - (4 / 3) * ((1 - cx) + (1 - cy) + (1 - cz)) ^ 2
      ≤ symbol cx cy cz
    ∧ symbol cx cy cz
      ≤ 12 * ((1 - cx) + (1 - cy) + (1 - cz)) := by
  constructor
  · rw [symbol_aniso]
    have h := pair_le_sq_ob (1 - cx) (1 - cy) (1 - cz)
    grind
  · exact symbol_le_iso cx cy cz hx hy hz

theorem prod_le_one_ob {a b : Rat}
    (ha1 : -1 ≤ a) (ha2 : a ≤ 1) (hb1 : -1 ≤ b) (hb2 : b ≤ 1) :
    a * b ≤ 1 := by
  have h1 : 0 ≤ (1 - a) * (1 + b) :=
    mul_nonneg_ob (by grind) (by grind)
  have h2 : 0 ≤ (1 + a) * (1 - b) :=
    mul_nonneg_ob (by grind) (by grind)
  grind

/-- Symbol is nonnegative on the cosine cube, as a sum of
nonnegative face and edge terms. -/
theorem symbol_nonneg (cx cy cz : Rat)
    (hx1 : -1 ≤ cx) (hx2 : cx ≤ 1)
    (hy1 : -1 ≤ cy) (hy2 : cy ≤ 1)
    (hz1 : -1 ≤ cz) (hz2 : cz ≤ 1) :
    0 ≤ symbol cx cy cz := by
  unfold symbol faceSymbol edgeSymbol
  have hxy : cx * cy ≤ 1 :=
    prod_le_one_ob hx1 hx2 hy1 hy2
  have hxz : cx * cz ≤ 1 :=
    prod_le_one_ob hx1 hx2 hz1 hz2
  have hyz : cy * cz ≤ 1 :=
    prod_le_one_ob hy1 hy2 hz1 hz2
  grind

/-- Symbol vanishes on the cube only at the zero mode. -/
theorem symbol_eq_zero_iff (cx cy cz : Rat)
    (hx1 : -1 ≤ cx) (hx2 : cx ≤ 1)
    (hy1 : -1 ≤ cy) (hy2 : cy ≤ 1)
    (hz1 : -1 ≤ cz) (hz2 : cz ≤ 1) :
    symbol cx cy cz = 0 ↔ cx = 1 ∧ cy = 1 ∧ cz = 1 := by
  constructor
  · intro h
    unfold symbol faceSymbol edgeSymbol at h
    have hxy : cx * cy ≤ 1 :=
      prod_le_one_ob hx1 hx2 hy1 hy2
    have hxz : cx * cz ≤ 1 :=
      prod_le_one_ob hx1 hx2 hz1 hz2
    have hyz : cy * cz ≤ 1 :=
      prod_le_one_ob hy1 hy2 hz1 hz2
    grind
  · rintro ⟨rfl, rfl, rfl⟩
    exact symbol_zero_mode

/-! ## Transverse reduction: symbol is affine in the normal cosine

Fix the transverse cosines `cy cz` (the mode's variation along
the interface) and let `cx` be the normal cosine. Then
`Lambda = 4 * (A - B * cx)` with
`A = 6 - cy - cz - cy*cz` and `B = 1 + cy + cz`. This affine
form is what makes the oblique bounce exactly solvable. -/

/-- Constant term of the normalized symbol as a function of the normal cosine. -/
@[expose] def transverseA (cy cz : Rat) : Rat :=
  6 - cy - cz - cy * cz

/-- Negative of the normal-cosine coefficient in the normalized symbol. -/
@[expose] def transverseB (cy cz : Rat) : Rat :=
  1 + cy + cz

theorem symbol_affine (cx cy cz : Rat) :
    symbol cx cy cz
      = 4 * (transverseA cy cz - transverseB cy cz * cx) := by
  rw [symbol_eq]
  unfold transverseA transverseB; grind

theorem transverse_axial : transverseA 1 1 = 3
    ∧ transverseB 1 1 = 3 := by
  unfold transverseA transverseB; grind

theorem transverse_zero : transverseA 0 0 = 6
    ∧ transverseB 0 0 = 1 := by
  unfold transverseA transverseB; grind

theorem transverseA_sub_B (cy cz : Rat) :
    transverseA cy cz - transverseB cy cz
      = 5 - 2 * cy - 2 * cz - cy * cz := by
  unfold transverseA transverseB; grind

theorem transverseA_add_B (cy cz : Rat) :
    transverseA cy cz + transverseB cy cz = 7 - cy * cz := by
  unfold transverseA transverseB; grind

/-- On the transverse cosine square, `A + B = 7 - cy*cz ≥ 6`:
the band top never degenerates. -/
theorem transverseA_add_B_ge (cy cz : Rat)
    (hy1 : -1 ≤ cy) (hy2 : cy ≤ 1)
    (hz1 : -1 ≤ cz) (hz2 : cz ≤ 1) :
    6 ≤ transverseA cy cz + transverseB cy cz := by
  rw [transverseA_add_B]
  have h := prod_le_one_ob hy1 hy2 hz1 hz2
  grind

/-- `B = 0` happens inside the square, for example at
`cy = cz = -1/2`: the symbol then does not depend on the normal
cosine at all. That degenerate regime is treated separately. -/
theorem transverseB_zero_witness :
    transverseB (-1 / 2) (-1 / 2) = 0
    ∧ transverseA (-1 / 2) (-1 / 2) = 27 / 4 := by
  unfold transverseA transverseB; grind

theorem symbol_of_B_zero (cx cy cz : Rat)
    (hB : transverseB cy cz = 0) :
    symbol cx cy cz = 4 * transverseA cy cz := by
  rw [symbol_affine, hB]; grind

/-- Main 1: exact symbol profile. Neighbor pair sums, closed
form, axial recovery of the merged eigenvalue count, anisotropy
identity, affine transverse reduction, and the exact factor-two
link to the uniform Cartesian-cosine transport symbol. -/
theorem symbol_profile_exact (cx cy cz : Rat) :
    symbol cx cy cz
        = 4 * (6 - (cx + cy + cz)
            - (cx * cy + cx * cz + cy * cz))
    ∧ symbol cx 1 1 = 12 * (1 - cx)
    ∧ symbol cx cy cz
        = 12 * ((1 - cx) + (1 - cy) + (1 - cz))
          - 4 * ((1 - cx) * (1 - cy) + (1 - cx) * (1 - cz)
              + (1 - cy) * (1 - cz))
    ∧ symbol cx cy cz
        = 4 * (transverseA cy cz - transverseB cy cz * cx)
    ∧ uniformSymbol cx cy cz = 2 * symbol cx cy cz :=
  ⟨symbol_eq cx cy cz, symbol_axial cx, symbol_aniso cx cy cz,
    symbol_affine cx cy cz, uniform_symbol_eq_two_symbol cx cy cz⟩

end

end LeanPool.C19ObliqueBounce
