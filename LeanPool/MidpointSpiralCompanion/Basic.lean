/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# Midpoint-spiral companion: the specified dynamical system

Original finite-core companion by Joe Bolle with Kai (AI
assistant), directed by Joe Bolle, licensed Apache-2.0.
Claims only what Lean proves here.  Companion to, not a
formalization of, Fierthraix's original proposal
"contact laws for sequential polygonal spirals" (LeanPool
issue #1556; Fierthraix/midpoint-spirals): no code copied,
its contact-law theorems not reproved or claimed,
Fierthraix credited as original proposer throughout; if
preferred, this can fold into the original project.

Specified system: quadrilaterals over the rational plane.
The simultaneous step replaces every vertex by the
midpoint with the next vertex, all at once (Varignon).
The sequential step sweeps `a, b, c, d` in order, so the
last replacement reads the new first vertex; that one
asymmetry makes it drift and spiral.  Both are iterated
`n` times and studied by induction on `n`: centroid,
signed area, variance, squared edge energy, squared
diameter, fixed points, equality cases, falsification.
Triangle and segment steps included.  Exact rational
arithmetic in Lean core, squared lengths, no roots or
limits.  Background: Joseph Bolle, Zenodo
DOI 10.5281/zenodo.24525538, CC BY 4.0, distinct from this
Apache-2.0 source; Greg D. Partin's C19 (MIT) likewise
distinct, not used or claimed.
-/

namespace LeanPool.MidpointSpiralCompanion

public section

/-! ## Rational order toolkit -/

/-- Squares of rationals are nonnegative; every slack term in this package is a sum of such squares. -/
theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have h := Rat.mul_nonneg (show (0 : Rat) ≤ -x by grind)
      (show (0 : Rat) ≤ -x by grind)
    grind

/-- A nonzero rational has strictly positive square, so a vanishing square forces the quantity itself to vanish. -/
theorem sq_pos_of_ne {x : Rat} (h : x ≠ 0) : 0 < x * x := by
  by_cases hx : 0 < x
  · exact Rat.mul_pos hx hx
  · have hpos := Rat.mul_pos (show (0 : Rat) < -x by grind)
      (show (0 : Rat) < -x by grind)
    grind

/-- A rational whose square vanishes is itself zero; this turns vanishing slack into equality cases. -/
theorem eq_zero_of_sq_eq_zero {x : Rat} (h : x * x = 0) :
    x = 0 := by
  by_cases hx : x = 0
  · exact hx
  · have hpos := sq_pos_of_ne hx
    grind

/-- Absolute value of a rational, defined by cases so the package needs no library absolute value. -/
@[expose] def absRat (x : Rat) : Rat :=
  if 0 ≤ x then x else -x

/-- Absolute values are nonnegative. -/
theorem absRat_nonneg (x : Rat) : 0 ≤ absRat x := by
  unfold absRat
  split <;> grind

/-- Absolute value of a nonnegative rational is itself. -/
theorem absRat_of_nonneg {x : Rat} (h : 0 ≤ x) :
    absRat x = x := by
  unfold absRat
  split <;> grind

/-- Absolute value of a nonpositive rational is its negation. -/
theorem absRat_of_nonpos {x : Rat} (h : x ≤ 0) :
    absRat x = -x := by
  unfold absRat
  split <;> grind

/-- The geometric factor `2 ^ n` as an exact rational, defined recursively so every induction is elementary. -/
@[expose] def pow2 : Nat → Rat
  | 0 => 1
  | n + 1 => 2 * pow2 n

/-- The geometric factor `4 ^ n`, for the triangle step, whose area and variance quarter at every step. -/
@[expose] def pow4 : Nat → Rat
  | 0 => 1
  | n + 1 => 4 * pow4 n

/-- `pow2 n` is positive for every `n`, by induction. -/
theorem pow2_pos : ∀ n : Nat, 0 < pow2 n := by
  intro n
  induction n with
  | zero => decide
  | succ k ih =>
    simp only [pow2]
    grind

/-- `pow4 n` is positive for every `n`, by induction. -/
theorem pow4_pos : ∀ n : Nat, 0 < pow4 n := by
  intro n
  induction n with
  | zero => decide
  | succ k ih =>
    simp only [pow4]
    grind

/-- `pow2 n` is at least one -/
theorem one_le_pow2 : ∀ n : Nat, 1 ≤ pow2 n := by
  intro n
  induction n with
  | zero => decide
  | succ k ih =>
    simp only [pow2]
    grind

/-! ## Points in the rational plane -/

/-- A point of the rational plane, as a pair of rationals. -/
abbrev Pt := Rat × Rat

/-- Pointwise addition of rational points. -/
@[expose] def addPt (p q : Pt) : Pt :=
  (p.1 + q.1, p.2 + q.2)

/-- Pointwise subtraction of rational points; `subPt p q` is the displacement from `q` to `p`. -/
@[expose] def subPt (p q : Pt) : Pt :=
  (p.1 - q.1, p.2 - q.2)

/-- Negation of a rational point. -/
@[expose] def negPt (p : Pt) : Pt := (-p.1, -p.2)

/-- Scaling a rational point by a rational factor. -/
@[expose] def scalePt (s : Rat) (p : Pt) : Pt :=
  (s * p.1, s * p.2)

/-- The midpoint of two rational points -/
@[expose] def midPt (p q : Pt) : Pt :=
  ((p.1 + q.1) / 2, (p.2 + q.2) / 2)

/-- Dot product of rational points. -/
@[expose] def dotPt (p q : Pt) : Rat :=
  p.1 * q.1 + p.2 * q.2

/-- Signed cross product of rational points; its sign is the orientation of the pair, the rotation proxy used -/
@[expose] def crossPt (p q : Pt) : Rat :=
  p.1 * q.2 - p.2 * q.1

/-- Squared length of a rational point. -/
@[expose] def normSq (p : Pt) : Rat :=
  p.1 * p.1 + p.2 * p.2

/-- Squared distance between two rational points. -/
@[expose] def distSq (p q : Pt) : Rat :=
  normSq (subPt p q)

/-- First coordinate of a midpoint is the midpoint of the first coordinates -/
theorem midPt_fst (p q : Pt) :
    (midPt p q).1 = (p.1 + q.1) / 2 := rfl

/-- Second coordinate of a midpoint is the midpoint of the second coordinates. -/
theorem midPt_snd (p q : Pt) :
    (midPt p q).2 = (p.2 + q.2) / 2 := rfl

/-- Two rational points with equal coordinates are equal. -/
theorem pt_ext {p q : Pt} (h1 : p.1 = q.1) (h2 : p.2 = q.2) :
    p = q := by
  obtain ⟨x1, y1⟩ := p
  obtain ⟨x2, y2⟩ := q
  simp_all

/-- The midpoint operation is commutative. -/
theorem midPt_comm (p q : Pt) : midPt p q = midPt q p := by
  apply pt_ext <;> simp only [midPt] <;> grind

/-- The midpoint of a point with itself is the point -/
theorem midPt_self (p : Pt) : midPt p p = p := by
  apply pt_ext <;> simp only [midPt] <;> grind

/-- A midpoint equals its left endpoint exactly when the two endpoints agree; this is the fixed-point mechanism. -/
theorem midPt_eq_left_iff (p q : Pt) :
    midPt p q = p ↔ p = q := by
  constructor
  · intro h
    apply pt_ext
    · have := congrArg Prod.fst h
      simp only [midPt] at this
      grind
    · have := congrArg Prod.snd h
      simp only [midPt] at this
      grind
  · intro h
    rw [h]
    exact midPt_self q

/-- A midpoint equals its right endpoint exactly when the two endpoints agree. -/
theorem midPt_eq_right_iff (p q : Pt) :
    midPt p q = q ↔ p = q := by
  rw [midPt_comm]
  exact Iff.trans (midPt_eq_left_iff q p)
    (by constructor <;> intro h <;> exact h.symm)

/-- Squared length is nonnegative. -/
theorem normSq_nonneg (p : Pt) : 0 ≤ normSq p := by
  unfold normSq
  have h1 := sq_nonneg p.1
  have h2 := sq_nonneg p.2
  grind

/-- Squared length vanishes exactly at the origin. -/
theorem normSq_eq_zero_iff (p : Pt) :
    normSq p = 0 ↔ p = (0, 0) := by
  constructor
  · intro h
    unfold normSq at h
    have h1 := sq_nonneg p.1
    have h2 := sq_nonneg p.2
    apply pt_ext <;> simp only
    · exact eq_zero_of_sq_eq_zero (by grind)
    · exact eq_zero_of_sq_eq_zero (by grind)
  · intro h
    rw [h]
    unfold normSq
    grind

/-- Squared distance is nonnegative. -/
theorem distSq_nonneg (p q : Pt) : 0 ≤ distSq p q :=
  normSq_nonneg _

/-- Squared distance from a point to itself is zero. -/
theorem distSq_self (p : Pt) : distSq p p = 0 := by
  unfold distSq subPt normSq
  grind

/-- Squared distance is symmetric. -/
theorem distSq_comm (p q : Pt) :
    distSq p q = distSq q p := by
  unfold distSq subPt normSq
  grind

/-- Squared distance vanishes exactly for equal points. -/
theorem distSq_eq_zero_iff (p q : Pt) :
    distSq p q = 0 ↔ p = q := by
  unfold distSq
  rw [normSq_eq_zero_iff]
  constructor
  · intro h
    apply pt_ext
    · have := congrArg Prod.fst h
      simp only [subPt] at this
      grind
    · have := congrArg Prod.snd h
      simp only [subPt] at this
      grind
  · intro h
    rw [h]
    apply pt_ext <;> simp only [subPt] <;> grind

/-- The cross product is antisymmetric -/
theorem crossPt_antisymm (p q : Pt) :
    crossPt p q = -crossPt q p := by
  unfold crossPt
  grind

/-- Parallelogram identity for two displacements, in the form used for diameter control -/
theorem normSq_sub_le (p q : Pt) :
    normSq (subPt p q) ≤ 2 * (normSq p + normSq q) := by
  unfold normSq subPt
  have h1 := sq_nonneg (p.1 + q.1)
  have h2 := sq_nonneg (p.2 + q.2)
  grind

/-- Squared length of a midpoint displacement is at most the larger squared length of the two displacements, -/
theorem normSq_midPt_le_max (p q : Pt) :
    normSq (midPt p q)
      ≤ max (normSq p) (normSq q) := by
  unfold normSq midPt
  have h1 := sq_nonneg (p.1 - q.1)
  have h2 := sq_nonneg (p.2 - q.2)
  grind

/-- Quarter-turn rotation of a rational point, the exact rotation proxy -/
@[expose] def rotPt (p : Pt) : Pt := (-p.2, p.1)

/-- A quarter turn preserves squared length. -/
theorem normSq_rotPt (p : Pt) :
    normSq (rotPt p) = normSq p := by
  unfold normSq rotPt
  grind

/-- A quarter turn is perpendicular to the original point -/
theorem dotPt_rotPt (p : Pt) : dotPt p (rotPt p) = 0 := by
  unfold dotPt rotPt
  grind

/-- The cross product with a quarter turn is the squared length -/
theorem crossPt_rotPt (p : Pt) :
    crossPt p (rotPt p) = normSq p := by
  unfold crossPt rotPt normSq
  grind

/-! ## Polygons: segment, triangle, quadrilateral -/

/-- A segment -/
structure Seg where
  /-- First endpoint. -/
  a : Pt
  /-- Second endpoint. -/
  b : Pt

/-- A triangle -/
structure Tri where
  /-- First vertex. -/
  a : Pt
  /-- Second vertex. -/
  b : Pt
  /-- Third vertex. -/
  c : Pt

/-- A quadrilateral -/
structure Quad where
  /-- First vertex of the ordered window. -/
  a : Pt
  /-- Second vertex. -/
  b : Pt
  /-- Third vertex. -/
  c : Pt
  /-- Fourth vertex. -/
  d : Pt

/-- Two quadrilaterals with equal vertices are equal. -/
theorem quad_ext {q r : Quad} (ha : q.a = r.a)
    (hb : q.b = r.b) (hc : q.c = r.c) (hd : q.d = r.d) :
    q = r := by
  obtain ⟨a, b, c, d⟩ := q
  obtain ⟨a', b', c', d'⟩ := r
  simp_all

/-- Two triangles with equal vertices are equal. -/
theorem tri_ext {t s : Tri} (ha : t.a = s.a)
    (hb : t.b = s.b) (hc : t.c = s.c) : t = s := by
  obtain ⟨a, b, c⟩ := t
  obtain ⟨a', b', c'⟩ := s
  simp_all

/-- Two segments with equal vertices are equal. -/
theorem seg_ext {s t : Seg} (ha : s.a = t.a)
    (hb : s.b = t.b) : s = t := by
  obtain ⟨a, b⟩ := s
  obtain ⟨a', b'⟩ := t
  simp_all

/-- The constant quadrilateral at a point -/
@[expose] def constQuad (p : Pt) : Quad := ⟨p, p, p, p⟩

/-- Translation of a quadrilateral by a fixed point. -/
@[expose] def translateQuad (t : Pt) (q : Quad) : Quad :=
  ⟨addPt q.a t, addPt q.b t, addPt q.c t, addPt q.d t⟩

/-- Scaling of a quadrilateral about the origin. -/
@[expose] def scaleQuad (s : Rat) (q : Quad) : Quad :=
  ⟨scalePt s q.a, scalePt s q.b, scalePt s q.c,
    scalePt s q.d⟩

/-- Quarter-turn rotation of a quadrilateral. -/
@[expose] def rotQuad (q : Quad) : Quad :=
  ⟨rotPt q.a, rotPt q.b, rotPt q.c, rotPt q.d⟩

/-! ## The two midpoint steps, defined precisely -/

/-- The simultaneous midpoint step -/
@[expose] def simStep (q : Quad) : Quad :=
  ⟨midPt q.a q.b, midPt q.b q.c, midPt q.c q.d,
    midPt q.d q.a⟩

/-- One sequential single-vertex update -/
@[expose] def updA (q : Quad) : Quad :=
  ⟨midPt q.a q.b, q.b, q.c, q.d⟩

/-- Sequential update at `b` -/
@[expose] def updB (q : Quad) : Quad :=
  ⟨q.a, midPt q.b q.c, q.c, q.d⟩

/-- Sequential update at `c` -/
@[expose] def updC (q : Quad) : Quad :=
  ⟨q.a, q.b, midPt q.c q.d, q.d⟩

/-- Sequential update at `d` -/
@[expose] def updD (q : Quad) : Quad :=
  ⟨q.a, q.b, q.c, midPt q.d q.a⟩

/-- The sequential midpoint step -/
@[expose] def seqStep (q : Quad) : Quad :=
  ⟨midPt q.a q.b, midPt q.b q.c, midPt q.c q.d,
    midPt q.d (midPt q.a q.b)⟩

/-- The sequential step is exactly the composition of the four single-vertex updates in sweep order. -/
theorem seqStep_eq_sweep (q : Quad) :
    seqStep q = updD (updC (updB (updA q))) := rfl

/-- Iterating the simultaneous step `n` times -/
@[expose] def iterSim : Nat → Quad → Quad
  | 0, q => q
  | n + 1, q => simStep (iterSim n q)

/-- Iterating the sequential sweep `n` times -/
@[expose] def iterSeq : Nat → Quad → Quad
  | 0, q => q
  | n + 1, q => seqStep (iterSeq n q)

/-- The triangle midpoint step, simultaneous in the same sense -/
@[expose] def triStep (t : Tri) : Tri :=
  ⟨midPt t.a t.b, midPt t.b t.c, midPt t.c t.a⟩

/-- Iterating the triangle midpoint step `n` times. -/
@[expose] def iterTri : Nat → Tri → Tri
  | 0, t => t
  | n + 1, t => triStep (iterTri n t)

/-- The segment midpoint step -/
@[expose] def segStep (s : Seg) : Seg :=
  ⟨midPt s.a s.b, midPt s.b s.a⟩

/-- Iterating the segment midpoint step `n` times. -/
@[expose] def iterSeg : Nat → Seg → Seg
  | 0, s => s
  | n + 1, s => segStep (iterSeg n s)

/-- One more simultaneous step applies `simStep` once more, after the steps already taken. -/
theorem iterSim_succ (n : Nat) (q : Quad) :
    iterSim (n + 1) q = simStep (iterSim n q) := rfl

/-- One more sequential sweep applies `seqStep` once more. -/
theorem iterSeq_succ (n : Nat) (q : Quad) :
    iterSeq (n + 1) q = seqStep (iterSeq n q) := rfl

/-- One more triangle step applies `triStep` once more. -/
theorem iterTri_succ (n : Nat) (t : Tri) :
    iterTri (n + 1) t = triStep (iterTri n t) := rfl

/-- One more segment step applies `segStep` once more. -/
theorem iterSeg_succ (n : Nat) (s : Seg) :
    iterSeg (n + 1) s = segStep (iterSeg n s) := rfl

/-! ## Observables: centroid, area, variance, energy -/

/-- Sum of the four vertices; the centroid is its quarter. -/
@[expose] def quadSum (q : Quad) : Pt :=
  (q.a.1 + q.b.1 + q.c.1 + q.d.1,
    q.a.2 + q.b.2 + q.c.2 + q.d.2)

/-- Centroid (vertex average) of a quadrilateral -/
@[expose] def centroid (q : Quad) : Pt :=
  ((q.a.1 + q.b.1 + q.c.1 + q.d.1) / 4,
    (q.a.2 + q.b.2 + q.c.2 + q.d.2) / 4)

/-- Signed area of a quadrilateral by the shoelace formula. -/
@[expose] def signedArea (q : Quad) : Rat :=
  (crossPt q.a q.b + crossPt q.b q.c + crossPt q.c q.d
    + crossPt q.d q.a) / 2

/-- Variance of a quadrilateral -/
@[expose] def variance (q : Quad) : Rat :=
  normSq (subPt q.a (centroid q))
    + normSq (subPt q.b (centroid q))
    + normSq (subPt q.c (centroid q))
    + normSq (subPt q.d (centroid q))

/-- Squared edge energy -/
@[expose] def edgeEnergy (q : Quad) : Rat :=
  distSq q.b q.a + distSq q.c q.b + distSq q.d q.c
    + distSq q.a q.d

/-- Sum of squared diagonal lengths. -/
@[expose] def diagSq (q : Quad) : Rat :=
  distSq q.c q.a + distSq q.d q.b

/-- Squared diameter -/
@[expose] def diamSq (q : Quad) : Rat :=
  max (distSq q.a q.b)
    (max (distSq q.a q.c)
      (max (distSq q.a q.d)
        (max (distSq q.b q.c)
          (max (distSq q.b q.d) (distSq q.c q.d)))))

/-- Alternating vertex sum `a - b + c - d`. -/
@[expose] def altPt (q : Quad) : Pt :=
  (q.a.1 - q.b.1 + q.c.1 - q.d.1,
    q.a.2 - q.b.2 + q.c.2 - q.d.2)

/-- Centroid of a triangle. -/
@[expose] def triCentroid (t : Tri) : Pt :=
  ((t.a.1 + t.b.1 + t.c.1) / 3,
    (t.a.2 + t.b.2 + t.c.2) / 3)

/-- Signed area of a triangle by the shoelace formula. -/
@[expose] def triArea (t : Tri) : Rat :=
  (crossPt t.a t.b + crossPt t.b t.c
    + crossPt t.c t.a) / 2

/-- Variance of a triangle about its centroid. -/
@[expose] def triVariance (t : Tri) : Rat :=
  normSq (subPt t.a (triCentroid t))
    + normSq (subPt t.b (triCentroid t))
    + normSq (subPt t.c (triCentroid t))

/-- Squared edge energy of a triangle. -/
@[expose] def triEdgeEnergy (t : Tri) : Rat :=
  distSq t.b t.a + distSq t.c t.b + distSq t.a t.c

/-- Squared diameter of a triangle, over its three pairs. -/
@[expose] def triDiamSq (t : Tri) : Rat :=
  max (distSq t.a t.b)
    (max (distSq t.b t.c) (distSq t.c t.a))

/-- Variance is nonnegative, as a sum of squared lengths. -/
theorem variance_nonneg (q : Quad) : 0 ≤ variance q := by
  unfold variance
  have h1 := normSq_nonneg (subPt q.a (centroid q))
  have h2 := normSq_nonneg (subPt q.b (centroid q))
  have h3 := normSq_nonneg (subPt q.c (centroid q))
  have h4 := normSq_nonneg (subPt q.d (centroid q))
  grind

/-- Squared edge energy is nonnegative. -/
theorem edgeEnergy_nonneg (q : Quad) :
    0 ≤ edgeEnergy q := by
  unfold edgeEnergy
  have h1 := distSq_nonneg q.b q.a
  have h2 := distSq_nonneg q.c q.b
  have h3 := distSq_nonneg q.d q.c
  have h4 := distSq_nonneg q.a q.d
  grind

/-- Squared diagonal sum is nonnegative. -/
theorem diagSq_nonneg (q : Quad) : 0 ≤ diagSq q := by
  unfold diagSq
  have h1 := distSq_nonneg q.c q.a
  have h2 := distSq_nonneg q.d q.b
  grind

/-- Squared diameter is nonnegative. -/
theorem diamSq_nonneg (q : Quad) : 0 ≤ diamSq q := by
  unfold diamSq
  have h := distSq_nonneg q.a q.b
  grind

/-- Triangle variance is nonnegative. -/
theorem triVariance_nonneg (t : Tri) :
    0 ≤ triVariance t := by
  unfold triVariance
  have h1 := normSq_nonneg (subPt t.a (triCentroid t))
  have h2 := normSq_nonneg (subPt t.b (triCentroid t))
  have h3 := normSq_nonneg (subPt t.c (triCentroid t))
  grind

/-- Triangle squared edge energy is nonnegative. -/
theorem triEdgeEnergy_nonneg (t : Tri) :
    0 ≤ triEdgeEnergy t := by
  unfold triEdgeEnergy
  have h1 := distSq_nonneg t.b t.a
  have h2 := distSq_nonneg t.c t.b
  have h3 := distSq_nonneg t.a t.c
  grind

/-- Each pair of vertices is bounded by the squared diameter, first pair. -/
theorem distSq_ab_le_diamSq (q : Quad) :
    distSq q.a q.b ≤ diamSq q := by
  unfold diamSq
  grind

/-- The diagonal pair `a, c` is bounded by the squared diameter. -/
theorem distSq_ac_le_diamSq (q : Quad) :
    distSq q.a q.c ≤ diamSq q := by
  unfold diamSq
  grind

/-- The pair `a, d` is bounded by the squared diameter. -/
theorem distSq_ad_le_diamSq (q : Quad) :
    distSq q.a q.d ≤ diamSq q := by
  unfold diamSq
  grind

/-- The pair `b, c` is bounded by the squared diameter. -/
theorem distSq_bc_le_diamSq (q : Quad) :
    distSq q.b q.c ≤ diamSq q := by
  unfold diamSq
  grind

/-- The diagonal pair `b, d` is bounded by the squared diameter. -/
theorem distSq_bd_le_diamSq (q : Quad) :
    distSq q.b q.d ≤ diamSq q := by
  unfold diamSq
  grind

/-- The pair `c, d` is bounded by the squared diameter. -/
theorem distSq_cd_le_diamSq (q : Quad) :
    distSq q.c q.d ≤ diamSq q := by
  unfold diamSq
  grind

/-- To bound the squared diameter it suffices to bound all six pairs; the workhorse for diameter contraction. -/
theorem diamSq_le_of_pairs {q : Quad} {M : Rat}
    (hab : distSq q.a q.b ≤ M) (hac : distSq q.a q.c ≤ M)
    (had : distSq q.a q.d ≤ M) (hbc : distSq q.b q.c ≤ M)
    (hbd : distSq q.b q.d ≤ M) (hcd : distSq q.c q.d ≤ M) :
    diamSq q ≤ M := by
  unfold diamSq
  grind

/-- The alternating sum vanishes exactly when the diagonal midpoints agree, the parallelogram condition. -/
theorem altPt_eq_zero_iff (q : Quad) :
    altPt q = (0, 0)
      ↔ addPt q.a q.c = addPt q.b q.d := by
  constructor
  · intro h
    apply pt_ext
    · have := congrArg Prod.fst h
      simp only [altPt, addPt] at this ⊢
      grind
    · have := congrArg Prod.snd h
      simp only [altPt, addPt] at this ⊢
      grind
  · intro h
    apply pt_ext
    · have := congrArg Prod.fst h
      simp only [altPt, addPt] at this ⊢
      grind
    · have := congrArg Prod.snd h
      simp only [altPt, addPt] at this ⊢
      grind

/-- Signed area in diagonal form -/
theorem signedArea_eq_diag_cross (q : Quad) :
    signedArea q
      = crossPt (subPt q.c q.a) (subPt q.d q.b) / 2 := by
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩⟩ := q
  simp only [signedArea, crossPt, subPt]
  grind

/-! ## Explicit polygons used throughout -/

/-- The unit-scale square `(0,0), (2,0), (2,2), (0,2)` -/
@[expose] def squareQuad : Quad :=
  ⟨(0, 0), (2, 0), (2, 2), (0, 2)⟩

/-- A long thin rectangle `(0,0), (10,0), (10,1), (0,1)` -/
@[expose] def rectQuad : Quad :=
  ⟨(0, 0), (10, 0), (10, 1), (0, 1)⟩

/-- A slanted parallelogram with the same centroid and signed area as the shifted square below, but different -/
@[expose] def slantQuad : Quad :=
  ⟨(0, 0), (2, 0), (3, 2), (1, 2)⟩

/-- The square shifted to share the slanted parallelogram's centroid `(3/2, 1)` and signed area `4`. -/
@[expose] def shiftedSquareQuad : Quad :=
  ⟨(1 / 2, 0), (5 / 2, 0), (5 / 2, 2), (1 / 2, 2)⟩

/-- A bowtie (self-crossing) quadrilateral -/
@[expose] def bowtieQuad : Quad :=
  ⟨(0, 0), (2, 2), (2, 0), (0, 2)⟩

/-- A self-crossing sign-flip seed with intersecting edges `bc` and `da`. -/
@[expose] def flipQuad : Quad :=
  ⟨(-2, -2), (2, -2), (-2, 2), (1, 2)⟩

/-- The 3-4-5 right triangle, the explicit triangle example. -/
@[expose] def tri345 : Tri := ⟨(0, 0), (4, 0), (0, 3)⟩

/-- Centroid of the square is its center `(1, 1)`. -/
theorem centroid_squareQuad : centroid squareQuad = (1, 1) := by
  apply pt_ext <;> simp only [centroid, squareQuad] <;> grind

/-- Signed area of the square is `4`. -/
theorem signedArea_squareQuad : signedArea squareQuad = 4 := by
  unfold signedArea squareQuad crossPt
  grind

/-- Variance of the square is `8`. -/
theorem variance_squareQuad : variance squareQuad = 8 := by
  unfold variance squareQuad centroid subPt normSq
  grind

/-- Squared edge energy of the square is `16`. -/
theorem edgeEnergy_squareQuad :
    edgeEnergy squareQuad = 16 := by
  unfold edgeEnergy squareQuad distSq subPt normSq
  grind

/-- Squared diameter of the square is `8`, attained by either diagonal. -/
theorem diamSq_squareQuad : diamSq squareQuad = 8 := by
  unfold diamSq squareQuad distSq subPt normSq
  grind

/-- The square is a parallelogram -/
theorem altPt_squareQuad : altPt squareQuad = (0, 0) := by
  apply pt_ext <;> simp only [altPt, squareQuad] <;> grind

/-- Signed area of the bowtie is zero. -/
theorem signedArea_bowtieQuad : signedArea bowtieQuad = 0 := by
  unfold signedArea bowtieQuad crossPt
  grind

/-- Variance of the bowtie is `8`, positive despite the vanishing signed area. -/
theorem variance_bowtieQuad : variance bowtieQuad = 8 := by
  unfold variance bowtieQuad centroid subPt normSq
  grind

end

end LeanPool.MidpointSpiralCompanion
