/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# Planet Y orbit region: coordinate obstruction

Candidate only. No discovery claim. The warp is not
robust. Claims only what Lean proves. No added
numbers: every declared numerical input below is
taken from the existing Planet Y record, and every
other number is derived from those by the proofs.

The question of this package is narrow. Given the
known Planet Y warp record, is a coordinate
prediction for the hypothetical planet defensible,
or only an orbit region?

The known record, from the 2026-12-26 reproduction
and stress test of Siraj, Chyba and Tremaine
(2025), arXiv:2508.14156, MNRAS 543, L27-L33,
doi:10.1093/mnrasl/slaf091: on the paper Table 1
sample the warp reproduces at inclination `13.28`
degrees, node `117.94` degrees, `2.714` sigma,
bootstrap inclination interval `[10.41, 16.75]`
degrees; the preferred perturber window is mass
`0.06` to `1` Earth masses at `100` to `200` AU
with inclination at least `10` degrees; independent
SBDynT-like classifier tiers read `0.329`, `0.63`,
`1.608`, and `1.978` sigma, with the any-clone tier
at the published `1.19` sigma figure, every one
below the `2` sigma candidate floor. The classifier
is not official SBDynT and mismatch runs both ways;
nothing here refutes the paper. Official SBDynT on
the current catalog plus Rubin growth is the
decisive replication.

A warp constrains a plane. It does not constrain
where along its orbit a planet sits now: the
orbital phase, equivalently the mean anomaly at
epoch, is absent from every number above. This
package makes that obstruction exact. The state
carries a tilt vector (the plane, in a rational
chart), a unit phase vector (where along the orbit,
in the orbital-plane basis), a radius, and a mass.
The readout is deliberately generous: it hands the
predictor the exact tilt, the exact radius, and
the exact mass. Even then the antipodal state,
half an orbit away, has the identical readout at
every time under the specified evolution, so no
function of the readout is the coordinate, and any
point prediction misses one of the two antipodal
alternatives by at least the radius in squared
distance. What is defensible is the region: the
whole ring in the plane at every radius in the
declared window is attained, and the attained
coordinates are characterized exactly.

Fences. The dynamics is a specified discrete model:
phase rotation, tilt deviation precession and
contraction toward a declared forced plane, radius
and mass constant. Retention, rotations, and the
forced plane are declared inputs, not derived
constants and not observations. The orbit is
circular in the model; eccentricity, argument of
perihelion, and mean anomaly are not in the known
record and would only widen the region, so the
circular best case is the strong form of the
obstruction. Coordinates are in the orbital-plane
basis; a linear projection to sky coordinates maps
antipodes to antipodes. No trigonometry, logarithm,
or square root is evaluated. No planet, warp, or
coordinate is derived. No naming right, priority,
or discovery is asserted.

Background: Joe Bolle, Planet Y stress-test record,
Zenodo DOI 10.5281/zenodo.25661461 (CC BY background
record, distinct from this Apache-2.0 Lean source), and
main paper, Zenodo DOI 10.5281/zenodo.24525538
(CC BY 4.0 background record, distinct from this
Apache-2.0 Lean source by Joe Bolle and Kai). The
wider programme's C19 lattice foundation is Greg D.
Partin's construction (c19-core, MIT-licensed),
credited distinctly; Partin is not a coauthor here,
no C19 code is imported or copied, no C19 result is
used, and no derivation from C19 is claimed.

Overlap fence. PlanetYWarp proves the static
record and PlanetYWarpEvolution proves significance
accumulation and classifier filtering. This package
re-proves none of their mains. Its object is
identifiability of position: phase blindness of the
readout trajectory, antipodal separation preserved
under evolution, non-existence of a coordinate
predictor, a minimax lower bound, ring and region
attainment, and necessity of a phase-resolving
datum. Different object (coordinate, not reading),
different mechanism (phase rotation at fixed plane),
different kill criterion (any warp-only point
prediction misses an antipodal alternative by at
least the declared minimum radius).
-/

namespace LeanPool.PlanetYOrbitRegion

public section

/-! ## Rational powers and squares -/

/-- Exact rational power by recursion on the exponent. -/
@[expose] def powR (a : Rat) : Nat → Rat
  | 0 => 1
  | t + 1 => powR a t * a

theorem powR_zero (a : Rat) : powR a 0 = 1 := rfl

theorem powR_succ (a : Rat) (t : Nat) :
    powR a (t + 1) = powR a t * a := rfl

theorem powR_one (a : Rat) : powR a 1 = a := by
  rw [powR_succ, powR_zero]; grind

theorem powR_ne_zero {a : Rat} (ha : a ≠ 0) (t : Nat) :
    powR a t ≠ 0 := by
  induction t with
  | zero => rw [powR_zero]; grind
  | succ t ih =>
    rw [powR_succ]
    intro h
    rcases Rat.mul_eq_zero.mp h with h1 | h1
    · exact ih h1
    · exact ha h1

theorem sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have h' : (0 : Rat) ≤ -a := by grind
    have := Rat.mul_nonneg h' h'
    grind

theorem sq_pos_of_ne {a : Rat} (h : a ≠ 0) : 0 < a * a := by
  by_cases hpos : 0 < a
  · exact Rat.mul_pos hpos hpos
  · have hneg : (0 : Rat) < -a := by grind
    have := Rat.mul_pos hneg hneg
    grind

theorem eq_zero_of_sq_eq_zero {a : Rat} (h : a * a = 0) :
    a = 0 := by
  rcases Rat.mul_eq_zero.mp h with h1 | h1 <;> exact h1

/-! ## Rational two-vectors

One chart serves for tilt (degrees along two
declared axes), phase (unit vector in the
orbital-plane basis), and coordinate (AU in the
orbital-plane basis). Squared distance is the
distance notion throughout; no square root is
evaluated. -/

/-- A rational two-vector. -/
structure Vec where
  x : Rat
  y : Rat
deriving DecidableEq

/-- The zero vector. -/
@[expose] def vecZero : Vec := ⟨0, 0⟩

/-- Componentwise addition. -/
@[expose] def vecAdd (u v : Vec) : Vec :=
  ⟨u.x + v.x, u.y + v.y⟩

/-- Componentwise subtraction. -/
@[expose] def vecSub (u v : Vec) : Vec :=
  ⟨u.x - v.x, u.y - v.y⟩

/-- Scalar multiple. -/
@[expose] def vecScale (c : Rat) (u : Vec) : Vec :=
  ⟨c * u.x, c * u.y⟩

/-- Negation: the antipode of a phase or coordinate. -/
@[expose] def vecNeg (u : Vec) : Vec := ⟨-u.x, -u.y⟩

/-- Squared length. -/
@[expose] def normSq (u : Vec) : Rat :=
  u.x * u.x + u.y * u.y

/-- Dot product. -/
@[expose] def dot (u v : Vec) : Rat :=
  u.x * v.x + u.y * v.y

/-- Squared distance. -/
@[expose] def distSq (u v : Vec) : Rat :=
  normSq (vecSub u v)

theorem vec_ext {u v : Vec} (hx : u.x = v.x)
    (hy : u.y = v.y) : u = v := by
  cases u; cases v; simp_all

theorem vecAdd_zero (u : Vec) : vecAdd u vecZero = u := by
  apply vec_ext <;> simp [vecAdd, vecZero] <;> grind

theorem vecSub_self (u : Vec) : vecSub u u = vecZero := by
  apply vec_ext <;> simp [vecSub, vecZero] <;> grind

theorem vecAdd_sub_cancel (u v : Vec) :
    vecAdd v (vecSub u v) = u := by
  apply vec_ext <;> simp [vecAdd, vecSub] <;> grind

theorem vecSub_add_cancel (u v : Vec) :
    vecSub (vecAdd v u) v = u := by
  apply vec_ext <;> simp [vecAdd, vecSub] <;> grind

theorem vecScale_one (u : Vec) : vecScale 1 u = u := by
  apply vec_ext <;> simp [vecScale] <;> grind

theorem vecScale_zero (u : Vec) :
    vecScale 0 u = vecZero := by
  apply vec_ext <;> simp [vecScale, vecZero] <;> grind

theorem vecScale_scale (c d : Rat) (u : Vec) :
    vecScale c (vecScale d u) = vecScale (c * d) u := by
  apply vec_ext <;> simp [vecScale] <;> grind

theorem vecScale_add (c : Rat) (u v : Vec) :
    vecScale c (vecAdd u v) =
      vecAdd (vecScale c u) (vecScale c v) := by
  apply vec_ext <;> simp [vecScale, vecAdd] <;> grind

theorem vecScale_sub (c : Rat) (u v : Vec) :
    vecScale c (vecSub u v) =
      vecSub (vecScale c u) (vecScale c v) := by
  apply vec_ext <;> simp [vecScale, vecSub] <;> grind

theorem vecNeg_neg (u : Vec) : vecNeg (vecNeg u) = u := by
  apply vec_ext <;> simp [vecNeg] <;> grind

theorem vecScale_neg (c : Rat) (u : Vec) :
    vecScale c (vecNeg u) = vecNeg (vecScale c u) := by
  apply vec_ext <;> simp [vecScale, vecNeg] <;> grind

theorem vecNeg_scale (c : Rat) (u : Vec) :
    vecNeg (vecScale c u) = vecScale (-c) u := by
  apply vec_ext <;> simp [vecScale, vecNeg] <;> grind

theorem normSq_nonneg (u : Vec) : 0 ≤ normSq u := by
  unfold normSq
  have h1 := sq_nonneg u.x
  have h2 := sq_nonneg u.y
  grind

theorem normSq_zero : normSq vecZero = 0 := by
  simp [normSq, vecZero]; grind

theorem normSq_eq_zero_iff {u : Vec} :
    normSq u = 0 ↔ u = vecZero := by
  constructor
  · intro h
    unfold normSq at h
    have h1 := sq_nonneg u.x
    have h2 := sq_nonneg u.y
    have hx : u.x * u.x = 0 := by grind
    have hy : u.y * u.y = 0 := by grind
    apply vec_ext
    · simp [vecZero, eq_zero_of_sq_eq_zero hx]
    · simp [vecZero, eq_zero_of_sq_eq_zero hy]
  · intro h; rw [h]; exact normSq_zero

theorem normSq_scale (c : Rat) (u : Vec) :
    normSq (vecScale c u) = (c * c) * normSq u := by
  simp [normSq, vecScale]; grind

theorem normSq_neg (u : Vec) :
    normSq (vecNeg u) = normSq u := by
  simp [normSq, vecNeg]; grind

theorem dot_self (u : Vec) : dot u u = normSq u := rfl

theorem distSq_self (u : Vec) : distSq u u = 0 := by
  unfold distSq; rw [vecSub_self]; exact normSq_zero

theorem distSq_nonneg (u v : Vec) : 0 ≤ distSq u v :=
  normSq_nonneg _

theorem distSq_eq_zero_iff {u v : Vec} :
    distSq u v = 0 ↔ u = v := by
  unfold distSq
  constructor
  · intro h
    have hsub : vecSub u v = vecZero :=
      normSq_eq_zero_iff.mp h
    have hx : u.x - v.x = 0 := by
      have := congrArg Vec.x hsub
      simpa [vecSub, vecZero] using this
    have hy : u.y - v.y = 0 := by
      have := congrArg Vec.y hsub
      simpa [vecSub, vecZero] using this
    apply vec_ext <;> grind
  · intro h; rw [h]; exact distSq_self v

theorem distSq_comm (u v : Vec) :
    distSq u v = distSq v u := by
  simp [distSq, normSq, vecSub]; grind

/-- Parallelogram identity in the chart: squared
distances from a prediction to antipodal points sum
to twice the squared prediction length plus twice
the squared point length. This is the engine of
the minimax lower bound. -/
theorem distSq_antipode_sum (p u : Vec) :
    distSq p u + distSq p (vecNeg u) =
      2 * normSq p + 2 * normSq u := by
  simp [distSq, normSq, vecSub, vecNeg]; grind

theorem distSq_neg_self (u : Vec) :
    distSq u (vecNeg u) = 4 * normSq u := by
  simp [distSq, normSq, vecSub, vecNeg]; grind

/-! ## Declared rotation

Phase advance and tilt precession are declared
rational rotations `[[a, -b], [b, a]]`. A rotation
is a chart isometry exactly when `a * a + b * b = 1`,
stated as a hypothesis wherever used. -/

/-- Rotate by the declared matrix `[[a, -b], [b, a]]`. -/
@[expose] def rot (a b : Rat) (u : Vec) : Vec :=
  ⟨a * u.x - b * u.y, b * u.x + a * u.y⟩

/-- The transpose rotation, inverse when unit. -/
@[expose] def rotInv (a b : Rat) (u : Vec) : Vec :=
  ⟨a * u.x + b * u.y, -b * u.x + a * u.y⟩

theorem rot_zero (a b : Rat) : rot a b vecZero = vecZero := by
  apply vec_ext <;> simp [rot, vecZero] <;> grind

theorem rot_add (a b : Rat) (u v : Vec) :
    rot a b (vecAdd u v) =
      vecAdd (rot a b u) (rot a b v) := by
  apply vec_ext <;> simp [rot, vecAdd] <;> grind

theorem rot_sub (a b : Rat) (u v : Vec) :
    rot a b (vecSub u v) =
      vecSub (rot a b u) (rot a b v) := by
  apply vec_ext <;> simp [rot, vecSub] <;> grind

theorem rot_scale (a b c : Rat) (u : Vec) :
    rot a b (vecScale c u) = vecScale c (rot a b u) := by
  apply vec_ext <;> simp [rot, vecScale] <;> grind

theorem rot_neg (a b : Rat) (u : Vec) :
    rot a b (vecNeg u) = vecNeg (rot a b u) := by
  apply vec_ext <;> simp [rot, vecNeg] <;> grind

theorem normSq_rot (a b : Rat) (u : Vec) :
    normSq (rot a b u) = (a * a + b * b) * normSq u := by
  simp [normSq, rot]; grind

theorem rot_comm (a b c d : Rat) (u : Vec) :
    rot a b (rot c d u) = rot c d (rot a b u) := by
  apply vec_ext <;> simp [rot] <;> grind

theorem rotInv_eq_rot_neg (a b : Rat) (u : Vec) :
    rotInv a b u = rot a (-b) u := by
  apply vec_ext <;> simp [rotInv, rot] <;> grind

theorem rotInv_rot {a b : Rat}
    (hunit : a * a + b * b = 1) (u : Vec) :
    rotInv a b (rot a b u) = u := by
  apply vec_ext <;> simp [rotInv, rot] <;> grind

theorem rot_rotInv {a b : Rat}
    (hunit : a * a + b * b = 1) (u : Vec) :
    rot a b (rotInv a b u) = u := by
  apply vec_ext <;> simp [rotInv, rot] <;> grind

/-- Iterated declared rotation, by recursion. -/
@[expose] def rotPow (a b : Rat) : Nat → Vec → Vec
  | 0, u => u
  | t + 1, u => rot a b (rotPow a b t u)

theorem rotPow_zero (a b : Rat) (u : Vec) :
    rotPow a b 0 u = u := rfl

theorem rotPow_succ (a b : Rat) (t : Nat) (u : Vec) :
    rotPow a b (t + 1) u = rot a b (rotPow a b t u) := rfl

theorem rotPow_zero_vec (a b : Rat) (t : Nat) :
    rotPow a b t vecZero = vecZero := by
  induction t with
  | zero => rfl
  | succ t ih => rw [rotPow_succ, ih, rot_zero]

theorem rotPow_neg (a b : Rat) (t : Nat) (u : Vec) :
    rotPow a b t (vecNeg u) = vecNeg (rotPow a b t u) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [rotPow_succ, rotPow_succ, ih, rot_neg]

theorem rotPow_scale (a b c : Rat) (t : Nat) (u : Vec) :
    rotPow a b t (vecScale c u) =
      vecScale c (rotPow a b t u) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [rotPow_succ, rotPow_succ, ih, rot_scale]

theorem rotPow_add_vec (a b : Rat) (t : Nat) (u v : Vec) :
    rotPow a b t (vecAdd u v) =
      vecAdd (rotPow a b t u) (rotPow a b t v) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [rotPow_succ, rotPow_succ, rotPow_succ, ih, rot_add]

theorem rotPow_sub_vec (a b : Rat) (t : Nat) (u v : Vec) :
    rotPow a b t (vecSub u v) =
      vecSub (rotPow a b t u) (rotPow a b t v) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [rotPow_succ, rotPow_succ, rotPow_succ, ih, rot_sub]

theorem normSq_rotPow {a b : Rat}
    (hunit : a * a + b * b = 1) (t : Nat) (u : Vec) :
    normSq (rotPow a b t u) = normSq u := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [rotPow_succ, normSq_rot, hunit, ih]; grind

theorem rotPow_rot_comm (a b c d : Rat) (t : Nat)
    (u : Vec) :
    rotPow a b t (rot c d u) =
      rot c d (rotPow a b t u) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [rotPow_succ, rotPow_succ, ih, rot_comm]

/-- The inverse rotation iterated undoes the rotation
iterated, for unit declared rotation. -/
theorem rotPow_inv_cancel {a b : Rat}
    (hunit : a * a + b * b = 1) (t : Nat) (u : Vec) :
    rotPow a (-b) t (rotPow a b t u) = u := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [rotPow_succ, rotPow_succ, rotPow_rot_comm,
      ← rotInv_eq_rot_neg, rotInv_rot hunit, ih]

theorem rotPow_cancel_inv {a b : Rat}
    (hunit : a * a + b * b = 1) (t : Nat) (u : Vec) :
    rotPow a b t (rotPow a (-b) t u) = u := by
  have hunit' : a * a + (-b) * (-b) = 1 := by grind
  have h := rotPow_inv_cancel hunit' t u
  rwa [show (- -b) = b by grind] at h

/-! ## Declared record inputs

Every constant here is from the existing Planet Y
record named in the module doc. No added numbers. -/

/-- Reproduced warp inclination, degrees: `13.28`. -/
@[expose] def warpInclination : Rat := 332 / 25

/-- Reproduced warp node, degrees: `117.94`. -/
@[expose] def warpNode : Rat := 5897 / 50

/-- Bootstrap inclination lower end, degrees: `10.41`. -/
@[expose] def bootstrapLow : Rat := 1041 / 100

/-- Bootstrap inclination upper end, degrees: `16.75`. -/
@[expose] def bootstrapHigh : Rat := 67 / 4

/-- Preferred perturber radius window, AU: `100`. -/
@[expose] def radiusMin : Rat := 100

/-- Preferred perturber radius window, AU: `200`. -/
@[expose] def radiusMax : Rat := 200

/-- Preferred perturber mass window, Earth masses: `0.06`. -/
@[expose] def massMin : Rat := 3 / 50

/-- Preferred perturber mass window, Earth masses: `1`. -/
@[expose] def massMax : Rat := 1

/-- Preferred perturber inclination floor, degrees: `10`. -/
@[expose] def planetInclinationMin : Rat := 10

/-- Reproduction significance, sigma: `2.714`. -/
@[expose] def sigmaReproduction : Rat := 1357 / 500

/-- Candidate floor, sigma: `2`. -/
@[expose] def sigmaFloor : Rat := 2

/-- Evidence bar, sigma: `3`. -/
@[expose] def sigmaEvidence : Rat := 3

/-- Independent strict tier, sigma: `0.329`. -/
@[expose] def sigmaStrict : Rat := 329 / 1000

/-- Independent moderate tier, sigma: `0.63`. -/
@[expose] def sigmaModerate : Rat := 63 / 100

/-- Any-clone tier at the published figure,
sigma: `1.19`. -/
@[expose] def sigmaAnyClone : Rat := 119 / 100

/-- Independent non-librating cc tier, sigma: `1.608`. -/
@[expose] def sigmaNonlibCc : Rat := 201 / 125

/-- Independent strict cc tier, sigma: `1.978`. -/
@[expose] def sigmaStrictCc : Rat := 989 / 500

end

end LeanPool.PlanetYOrbitRegion
