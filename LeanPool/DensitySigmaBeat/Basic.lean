/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-! # Density-sector sigma beat: the specified model

Candidate model only. Claims only what Lean proves.

Two density sectors, `A` and `B`, each carry a quadrature
density-contrast phasor over `Rat`: the real component is the
in-phase density contrast and the imaginary component is its
quadrature partner. Each sector has a declared width, `sigmaA`
for sector `A` and `sigmaB` for sector `B`, and one evolution
step has declared duration `dt`. In one step a sector phasor is
rotated by the exact rational unit turn whose half-angle
tangent is `dt / (2 * sigma)`: a narrower sector turns faster.
No trigonometric function is used; the turn is the rational
point `((1 - s*s) / (1 + s*s), 2*s / (1 + s*s))` on the unit
circle, so every statement below is exact rational arithmetic.

The subject is the beat between the sectors: the relative
phasor `b * conj a`, whose argument is the phase of sector `B`
minus the phase of sector `A` and whose squared length is the
product of the sector powers. The evolution module proves the
relative phasor itself rotates, by the beat turn
`(turnB - turnA) / (1 + turnA * turnB)`, at every step. The
timing module reads that beat turn in closed form in the
widths, characterizes its sign and thresholds, solves for the
width that attains a prescribed beat, and computes the exact
quarter-turn beat timing. The attainment module exhibits
initial states and impulses that attain prescribed relative
phasors at prescribed steps. The falsification module states
the sharp kill criteria: wrong-sign beat, power drift, and
interference power outside its exact envelope are impossible
under the stated hypotheses.

Overlap fence: DensityGradient proves gradient, critical
density, and stability facts for a density profile; it has no
two-sector quadrature state, no width-driven turn, and no beat
timing. SigmaGeometry proves conditional geometry for a
candidate sigma; sigma is not derived there and is not derived
here either: both widths are declared inputs. SectorReadout
proves readout and inversion for sector fields, not an
iterated two-sector evolution or attainment at a prescribed
step. PulseEvolution and CoupledWaveReflection evolve a chain
and two half-chains; neither has density-sector widths or a
beat turn. This project re-proves none of their mains.
Different object (relative phasor of two width-driven density
sectors), different mechanism (rational unit turns and the
tangent-subtraction beat turn), different kill criteria
(wrong-sign beat for a narrower sector, relative-power drift,
beat threshold missed on the wrong side of the width bound).

Background: Joe Bolle, main paper, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from this
Apache-2.0 Lean source by Joe Bolle and Kai. The C19 lattice
foundation is Greg D. Partin's construction (c19-core,
MIT-licensed), credited distinctly as background only; Partin
is not a coauthor, no C19 code is imported or copied, and no
C19 result is used. Exact `Rat`; no Mathlib. -/

namespace LeanPool.DensitySigmaBeat

public section

/-! ## Rational helpers

Core `Rat` plus `grind` handles linear and field arithmetic
once nonzero denominators are supplied. Sign facts about
products, squares, and quotients are supplied explicitly,
once, here. -/

/-- A square of a rational is nonnegative. -/
theorem sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have h' : (0 : Rat) ≤ -a := by grind
    have := Rat.mul_nonneg h' h'
    grind

/-- A square of a nonzero rational is positive. -/
theorem sq_pos_of_ne {a : Rat} (h : a ≠ 0) : 0 < a * a := by
  by_cases hpos : 0 < a
  · exact Rat.mul_pos hpos hpos
  · have hneg : a < 0 := by grind
    have := Rat.mul_pos (show (0 : Rat) < -a by grind)
      (show (0 : Rat) < -a by grind)
    grind

/-- A rational whose square is zero is zero. -/
theorem sq_eq_zero {a : Rat} (h : a * a = 0) : a = 0 := by
  by_cases hne : a = 0
  · exact hne
  · have := sq_pos_of_ne hne
    grind

/-- A product of nonzero rationals is nonzero. -/
theorem mul_ne_zero_of_ne {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b ≠ 0 := by
  grind

/-- A quotient of positives is positive. -/
theorem div_pos_of_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    0 < a / b := by
  rw [Rat.lt_div_iff hb]; grind

/-- A quotient of a nonnegative by a positive is nonnegative. -/
theorem div_nonneg_of_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a / b := by
  by_cases h : a / b < 0
  · rw [Rat.div_lt_iff hb] at h; grind
  · grind

/-- A quotient of a negative by a positive is negative. -/
theorem div_neg_of_neg {a b : Rat} (ha : a < 0) (hb : 0 < b) :
    a / b < 0 := by
  rw [Rat.div_lt_iff hb]; grind

/-- Positivity of a quotient by a positive denominator reads
back to positivity of the numerator. -/
theorem pos_of_div_pos {a b : Rat} (hb : 0 < b) (h : 0 < a / b) :
    0 < a := by
  rw [Rat.lt_div_iff hb] at h; grind

/-- Negativity of a quotient by a positive denominator reads
back to negativity of the numerator. -/
theorem neg_of_div_neg {a b : Rat} (hb : 0 < b) (h : a / b < 0) :
    a < 0 := by
  rw [Rat.div_lt_iff hb] at h; grind

/-- `a ≤ b / c` from `a * c ≤ b` for positive `c`. -/
theorem le_div_of_mul_le {a b c : Rat} (hc : 0 < c)
    (h : a * c ≤ b) : a ≤ b / c := by
  by_cases hlt : b / c < a
  · rw [Rat.div_lt_iff hc] at hlt; grind
  · grind

/-- `a / c ≤ b` from `a ≤ b * c` for positive `c`. -/
theorem div_le_of_le_mul {a b c : Rat} (hc : 0 < c)
    (h : a ≤ b * c) : a / c ≤ b := by
  by_cases hlt : b < a / c
  · rw [Rat.lt_div_iff hc] at hlt; grind
  · grind

/-- Cancelling a common denominator: `(X / D) / (Y / D) = X / Y`
for nonzero `D` and `Y`. This is the step that turns the
tangent-subtraction algebra into the beat turn. -/
theorem div_div_cancel (X Y D : Rat) (hD : D ≠ 0) (hY : Y ≠ 0) :
    (X / D) / (Y / D) = X / Y := by
  grind

/-- Absolute value on `Rat`, defined directly so no library
absolute value is needed. -/
@[expose] def absRat (a : Rat) : Rat :=
  if 0 ≤ a then a else -a

/-- Absolute value is nonnegative. -/
theorem absRat_nonneg (a : Rat) : 0 ≤ absRat a := by
  unfold absRat; split <;> grind

/-- Absolute value of a nonnegative is itself. -/
theorem absRat_of_nonneg {a : Rat} (h : 0 ≤ a) : absRat a = a := by
  unfold absRat; rw [ite_eq_left h]

/-- Absolute value of a negative is its negation. -/
theorem absRat_of_neg {a : Rat} (h : a < 0) : absRat a = -a := by
  unfold absRat; rw [ite_eq_right (by grind)]

/-- Every rational is at most its absolute value. -/
theorem le_absRat (a : Rat) : a ≤ absRat a := by
  by_cases h : 0 ≤ a
  · rw [absRat_of_nonneg h]; exact Rat.le_refl
  · rw [absRat_of_neg (show a < 0 by grind)]; grind

/-- The negation of a rational is at most its absolute value. -/
theorem neg_le_absRat (a : Rat) : -a ≤ absRat a := by
  by_cases h : 0 ≤ a
  · rw [absRat_of_nonneg h]; grind
  · rw [absRat_of_neg (show a < 0 by grind)]; exact Rat.le_refl

/-- The square of the absolute value is the square. -/
theorem absRat_sq (a : Rat) : absRat a * absRat a = a * a := by
  by_cases h : 0 ≤ a
  · rw [absRat_of_nonneg h]
  · rw [absRat_of_neg (show a < 0 by grind)]; grind

/-! ## Phasors

A phasor is a pair of exact rationals. The operations are the
usual complex ones, written out so no library complex numbers
are needed. -/

/-- A quadrature phasor: in-phase density contrast `re` and
quadrature component `im`, exact rationals. -/
structure Phasor where
  re : Rat
  im : Rat

/-- Two phasors with equal components are equal. -/
theorem phasor_ext {z w : Phasor} (h1 : z.re = w.re)
    (h2 : z.im = w.im) : z = w := by
  cases z; cases w; simp_all

/-- The zero phasor: no density contrast in either quadrature. -/
@[expose] def zeroPhasor : Phasor := ⟨0, 0⟩

/-- The unit in-phase phasor. -/
@[expose] def onePhasor : Phasor := ⟨1, 0⟩

/-- Phasor addition: superposition of density contrasts. -/
@[expose] def addPhasor (z w : Phasor) : Phasor :=
  ⟨z.re + w.re, z.im + w.im⟩

/-- Phasor subtraction. -/
@[expose] def subPhasor (z w : Phasor) : Phasor :=
  ⟨z.re - w.re, z.im - w.im⟩

/-- Phasor negation. -/
@[expose] def negPhasor (z : Phasor) : Phasor := ⟨-z.re, -z.im⟩

/-- Scaling a phasor by a rational. -/
@[expose] def scalePhasor (c : Rat) (z : Phasor) : Phasor :=
  ⟨c * z.re, c * z.im⟩

/-- Phasor multiplication, the complex product. -/
@[expose] def mulPhasor (z w : Phasor) : Phasor :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

/-- Phasor conjugation: quadrature sign flip. -/
@[expose] def conjPhasor (z : Phasor) : Phasor := ⟨z.re, -z.im⟩

/-- Squared length of a phasor: its power. Squares are written
as products so everything stays exact. -/
@[expose] def normSq (z : Phasor) : Rat := z.re * z.re + z.im * z.im

/-- Dot product of two phasors: the in-phase overlap. It is
the real part of `w * conj z`. -/
@[expose] def dot (z w : Phasor) : Rat := z.re * w.re + z.im * w.im

/-- Cross product of two phasors: the quadrature overlap. It
is the imaginary part of `w * conj z`, positive when `w` is
ahead of `z`. -/
@[expose] def cross (z w : Phasor) : Rat := z.re * w.im - z.im * w.re

/-- Addition of phasors commutes. -/
theorem addPhasor_comm (z w : Phasor) :
    addPhasor z w = addPhasor w z := by
  apply phasor_ext <;> simp [addPhasor] <;> grind

/-- Addition of phasors associates. -/
theorem addPhasor_assoc (z w u : Phasor) :
    addPhasor (addPhasor z w) u = addPhasor z (addPhasor w u) := by
  apply phasor_ext <;> simp [addPhasor] <;> grind

/-- Adding the zero phasor changes nothing. -/
theorem addPhasor_zero (z : Phasor) :
    addPhasor z zeroPhasor = z := by
  apply phasor_ext <;> simp [addPhasor, zeroPhasor] <;> grind

/-- Subtracting then adding back recovers the phasor. -/
theorem add_sub_cancel (z w : Phasor) :
    addPhasor z (subPhasor w z) = w := by
  apply phasor_ext <;> simp [addPhasor, subPhasor] <;> grind

/-- A phasor minus itself is zero. -/
theorem subPhasor_self (z : Phasor) :
    subPhasor z z = zeroPhasor := by
  apply phasor_ext <;> simp [subPhasor, zeroPhasor] <;> grind

/-- Negation is subtraction from zero. -/
theorem negPhasor_eq_sub (z : Phasor) :
    negPhasor z = subPhasor zeroPhasor z := by
  apply phasor_ext <;> simp [negPhasor, subPhasor, zeroPhasor] <;> grind

/-- Scaling by one changes nothing. -/
theorem scalePhasor_one (z : Phasor) : scalePhasor 1 z = z := by
  apply phasor_ext <;> simp [scalePhasor]

/-- Scaling by zero gives the zero phasor. -/
theorem scalePhasor_zero (z : Phasor) :
    scalePhasor 0 z = zeroPhasor := by
  apply phasor_ext <;> simp [scalePhasor, zeroPhasor]

/-- Scaling distributes over addition. -/
theorem scalePhasor_add (c : Rat) (z w : Phasor) :
    scalePhasor c (addPhasor z w)
      = addPhasor (scalePhasor c z) (scalePhasor c w) := by
  apply phasor_ext <;> simp [scalePhasor, addPhasor] <;> grind

/-- Multiplication of phasors commutes. -/
theorem mulPhasor_comm (z w : Phasor) :
    mulPhasor z w = mulPhasor w z := by
  apply phasor_ext <;> simp [mulPhasor] <;> grind

/-- Multiplication of phasors associates. -/
theorem mulPhasor_assoc (z w u : Phasor) :
    mulPhasor (mulPhasor z w) u = mulPhasor z (mulPhasor w u) := by
  apply phasor_ext <;> simp [mulPhasor] <;> grind

/-- The four-factor rearrangement used to isolate the beat
turn from the two sector turns. -/
theorem mulPhasor_rearrange (w x y z : Phasor) :
    mulPhasor (mulPhasor w x) (mulPhasor y z)
      = mulPhasor (mulPhasor w y) (mulPhasor x z) := by
  apply phasor_ext <;> simp [mulPhasor] <;> grind

/-- Multiplying by the unit phasor changes nothing. -/
theorem mulPhasor_one (z : Phasor) : mulPhasor onePhasor z = z := by
  apply phasor_ext <;> simp [mulPhasor, onePhasor] <;> grind

/-- Multiplying by the zero phasor gives zero. -/
theorem mulPhasor_zero (z : Phasor) :
    mulPhasor zeroPhasor z = zeroPhasor := by
  apply phasor_ext <;> simp [mulPhasor, zeroPhasor] <;> grind

/-- Multiplication distributes over addition. -/
theorem mulPhasor_add (z w u : Phasor) :
    mulPhasor z (addPhasor w u)
      = addPhasor (mulPhasor z w) (mulPhasor z u) := by
  apply phasor_ext <;> simp [mulPhasor, addPhasor] <;> grind

/-- Conjugation is an involution. -/
theorem conjPhasor_conj (z : Phasor) :
    conjPhasor (conjPhasor z) = z := by
  apply phasor_ext <;> simp [conjPhasor]

/-- Conjugation distributes over addition. -/
theorem conjPhasor_add (z w : Phasor) :
    conjPhasor (addPhasor z w)
      = addPhasor (conjPhasor z) (conjPhasor w) := by
  apply phasor_ext <;> simp [conjPhasor, addPhasor] <;> grind

/-- Conjugation distributes over multiplication. -/
theorem conjPhasor_mul (z w : Phasor) :
    conjPhasor (mulPhasor z w)
      = mulPhasor (conjPhasor z) (conjPhasor w) := by
  apply phasor_ext <;> simp [conjPhasor, mulPhasor] <;> grind

/-- A phasor times its conjugate is its power on the real
axis. -/
theorem mulPhasor_conj_self (z : Phasor) :
    mulPhasor z (conjPhasor z) = ⟨normSq z, 0⟩ := by
  apply phasor_ext <;> simp [mulPhasor, conjPhasor, normSq] <;> grind

/-- Power is nonnegative. -/
theorem normSq_nonneg (z : Phasor) : 0 ≤ normSq z := by
  unfold normSq
  have h1 := sq_nonneg z.re
  have h2 := sq_nonneg z.im
  grind

/-- Power is zero exactly for the zero phasor. -/
theorem normSq_eq_zero_iff {z : Phasor} :
    normSq z = 0 ↔ z = zeroPhasor := by
  constructor
  · intro h
    have h1 := sq_nonneg z.re
    have h2 := sq_nonneg z.im
    have hre : z.re * z.re = 0 := by unfold normSq at h; grind
    have him : z.im * z.im = 0 := by unfold normSq at h; grind
    apply phasor_ext <;> simp [zeroPhasor, sq_eq_zero hre,
      sq_eq_zero him]
  · intro h; subst h; unfold normSq zeroPhasor; grind

/-- A nonzero phasor has positive power. -/
theorem normSq_pos_of_ne {z : Phasor} (h : z ≠ zeroPhasor) :
    0 < normSq z := by
  have hnn := normSq_nonneg z
  by_cases h0 : normSq z = 0
  · exact absurd (normSq_eq_zero_iff.mp h0) h
  · grind

/-- Power of a product is the product of the powers. -/
theorem normSq_mul (z w : Phasor) :
    normSq (mulPhasor z w) = normSq z * normSq w := by
  simp [normSq, mulPhasor]; grind

/-- Conjugation preserves power. -/
theorem normSq_conj (z : Phasor) :
    normSq (conjPhasor z) = normSq z := by
  simp [normSq, conjPhasor]; grind

/-- Power of a scaled phasor scales by the square. -/
theorem normSq_scale (c : Rat) (z : Phasor) :
    normSq (scalePhasor c z) = (c * c) * normSq z := by
  simp [normSq, scalePhasor]; grind

/-- Power of a sum: the two powers plus twice the dot product.
This is the interference formula. -/
theorem normSq_add (z w : Phasor) :
    normSq (addPhasor z w)
      = normSq z + normSq w + 2 * dot z w := by
  simp [normSq, addPhasor, dot]; grind

/-- Power of a difference: the two powers minus twice the dot
product. -/
theorem normSq_sub (z w : Phasor) :
    normSq (subPhasor z w)
      = normSq z + normSq w - 2 * dot z w := by
  simp [normSq, subPhasor, dot]; grind

/-- The dot product is symmetric. -/
theorem dot_symm (z w : Phasor) : dot z w = dot w z := by
  simp [dot]; grind

/-- The cross product is antisymmetric. -/
theorem cross_antisymm (z w : Phasor) :
    cross z w = -cross w z := by
  simp [cross]; grind

/-- A phasor has zero cross product with itself. -/
theorem cross_self (z : Phasor) : cross z z = 0 := by
  simp [cross]; grind

/-- The dot product of a phasor with itself is its power. -/
theorem dot_self (z : Phasor) : dot z z = normSq z := by
  simp [dot, normSq]

/-- Lagrange identity: dot squared plus cross squared is the
product of the powers. The interference envelope is this
identity plus nonnegativity of the cross square. -/
theorem dot_sq_add_cross_sq (z w : Phasor) :
    dot z w * dot z w + cross z w * cross z w
      = normSq z * normSq w := by
  simp [dot, cross, normSq]; grind

/-- The real part of `w * conj z` is the dot product. -/
theorem mul_conj_re (z w : Phasor) :
    (mulPhasor w (conjPhasor z)).re = dot z w := by
  simp [mulPhasor, conjPhasor, dot]; grind

/-- The imaginary part of `w * conj z` is the cross product:
positive exactly when `w` is ahead of `z`. -/
theorem mul_conj_im (z w : Phasor) :
    (mulPhasor w (conjPhasor z)).im = cross z w := by
  simp [mulPhasor, conjPhasor, cross]; grind

/-! ## Rational unit turns

For a turn parameter `s`, read as the tangent of half the turn
angle, `unitTurn s` is the exact rational point on the unit
circle at that angle. Rotating by `s` is multiplying by it.
The tangent-subtraction formula for two turns is the beat. -/

/-- Cosine of the turn with half-angle tangent `s`. -/
@[expose] def cosTurn (s : Rat) : Rat := (1 - s * s) / (1 + s * s)

/-- Sine of the turn with half-angle tangent `s`. -/
@[expose] def sinTurn (s : Rat) : Rat := 2 * s / (1 + s * s)

/-- The unit phasor of the turn with half-angle tangent `s`. -/
@[expose] def unitTurn (s : Rat) : Phasor :=
  ⟨cosTurn s, sinTurn s⟩

/-- Rotate a phasor by the turn with half-angle tangent `s`. -/
@[expose] def rotateBy (s : Rat) (z : Phasor) : Phasor :=
  mulPhasor (unitTurn s) z

/-- The turn denominator `1 + s*s` is positive. -/
theorem turn_denom_pos (s : Rat) : 0 < 1 + s * s := by
  have := sq_nonneg s; grind

/-- The turn denominator is nonzero. -/
theorem turn_denom_ne (s : Rat) : 1 + s * s ≠ 0 := by
  have := turn_denom_pos s; grind

/-- Cosine squared plus sine squared is one, exactly. -/
theorem cos_sq_add_sin_sq (s : Rat) :
    cosTurn s * cosTurn s + sinTurn s * sinTurn s = 1 := by
  have h := turn_denom_ne s
  simp [cosTurn, sinTurn]; grind

/-- The unit turn has power one. -/
theorem unitTurn_normSq (s : Rat) : normSq (unitTurn s) = 1 := by
  simp [normSq, unitTurn, cos_sq_add_sin_sq]

/-- Rotation preserves power, for every turn parameter. -/
theorem rotateBy_normSq (s : Rat) (z : Phasor) :
    normSq (rotateBy s z) = normSq z := by
  unfold rotateBy
  rw [normSq_mul, unitTurn_normSq]; grind

/-- The zero turn is the unit phasor. -/
theorem unitTurn_zero : unitTurn 0 = onePhasor := by
  apply phasor_ext <;> simp [unitTurn, cosTurn, sinTurn, onePhasor] <;> grind

/-- Rotating by the zero turn changes nothing. -/
theorem rotateBy_zero (z : Phasor) : rotateBy 0 z = z := by
  unfold rotateBy; rw [unitTurn_zero, mulPhasor_one]

/-- Cosine of a turn is even in the turn parameter. -/
theorem cosTurn_neg (s : Rat) : cosTurn (-s) = cosTurn s := by
  simp [cosTurn]; grind

/-- Sine of a turn is odd in the turn parameter. -/
theorem sinTurn_neg (s : Rat) : sinTurn (-s) = -sinTurn s := by
  have h := turn_denom_ne s
  simp [sinTurn]; grind

/-- The unit turn of the negated parameter is the conjugate:
the inverse rotation. -/
theorem unitTurn_neg (s : Rat) :
    unitTurn (-s) = conjPhasor (unitTurn s) := by
  apply phasor_ext <;> simp [unitTurn, conjPhasor, cosTurn_neg,
    sinTurn_neg]

/-- Rotating by `-s` undoes rotating by `s`. -/
theorem rotateBy_neg_cancel (s : Rat) (z : Phasor) :
    rotateBy (-s) (rotateBy s z) = z := by
  unfold rotateBy
  rw [unitTurn_neg, ← mulPhasor_assoc, mulPhasor_comm
    (conjPhasor (unitTurn s)) (unitTurn s), mulPhasor_conj_self,
    unitTurn_normSq]
  apply phasor_ext <;> simp [mulPhasor] <;> grind

/-- Rotating by `s` undoes rotating by `-s`. -/
theorem rotateBy_cancel_neg (s : Rat) (z : Phasor) :
    rotateBy s (rotateBy (-s) z) = z := by
  have h := rotateBy_neg_cancel (-s) z
  rwa [show - -s = s by grind] at h

/-- Rotations commute: the order of two turns does not
matter. -/
theorem rotateBy_comm (s u : Rat) (z : Phasor) :
    rotateBy s (rotateBy u z) = rotateBy u (rotateBy s z) := by
  unfold rotateBy
  rw [← mulPhasor_assoc, ← mulPhasor_assoc,
    mulPhasor_comm (unitTurn s) (unitTurn u)]

/-- Rotation distributes over superposition. -/
theorem rotateBy_add (s : Rat) (z w : Phasor) :
    rotateBy s (addPhasor z w)
      = addPhasor (rotateBy s z) (rotateBy s w) := by
  unfold rotateBy; exact mulPhasor_add _ _ _

/-- Rotation commutes with scaling. -/
theorem rotateBy_scale (s c : Rat) (z : Phasor) :
    rotateBy s (scalePhasor c z) = scalePhasor c (rotateBy s z) := by
  apply phasor_ext <;>
    simp [rotateBy, mulPhasor, unitTurn, scalePhasor] <;> grind

/-- Rotating the zero phasor gives zero. -/
theorem rotateBy_zeroPhasor (s : Rat) :
    rotateBy s zeroPhasor = zeroPhasor := by
  unfold rotateBy
  rw [mulPhasor_comm]; exact mulPhasor_zero _

/-- The sine of a turn has the sign of the turn parameter. -/
theorem sinTurn_pos_iff {s : Rat} : 0 < sinTurn s ↔ 0 < s := by
  constructor
  · intro h
    have hpos := pos_of_div_pos (turn_denom_pos s) h
    unfold sinTurn at h
    grind
  · intro h
    unfold sinTurn
    exact div_pos_of_pos (by grind) (turn_denom_pos s)

/-- The sine of a negative turn is negative. -/
theorem sinTurn_neg_of_neg {s : Rat} (h : s < 0) :
    sinTurn s < 0 := by
  unfold sinTurn
  exact div_neg_of_neg (by grind) (turn_denom_pos s)

/-- The sine of a turn is zero exactly at the zero turn. -/
theorem sinTurn_eq_zero_iff {s : Rat} : sinTurn s = 0 ↔ s = 0 := by
  constructor
  · intro h
    by_cases hs : s = 0
    · exact hs
    · by_cases hpos : 0 < s
      · have h1 := sinTurn_pos_iff.mpr hpos; grind
      · have h1 := sinTurn_neg_of_neg (show s < 0 by grind); grind
  · intro h; subst h; unfold sinTurn; grind

/-- The cross product of a phasor with its rotation is the
sine of the turn times the power: rotation moves a nonzero
phasor sideways exactly when the turn is nonzero. -/
theorem cross_rotate_self (s : Rat) (z : Phasor) :
    cross z (rotateBy s z) = sinTurn s * normSq z := by
  simp [cross, rotateBy, mulPhasor, unitTurn, normSq]; grind

/-- The dot product of a phasor with its rotation is the
cosine of the turn times the power. -/
theorem dot_rotate_self (s : Rat) (z : Phasor) :
    dot z (rotateBy s z) = cosTurn s * normSq z := by
  simp [dot, rotateBy, mulPhasor, unitTurn, normSq]; grind

/-- A rotation fixes a phasor exactly when the turn is zero or
the phasor is zero. There is no nonzero fixed density contrast
under a genuine turn. -/
theorem rotateBy_eq_self_iff {s : Rat} {z : Phasor} :
    rotateBy s z = z ↔ s = 0 ∨ z = zeroPhasor := by
  constructor
  · intro h
    by_cases hs : s = 0
    · exact Or.inl hs
    · right
      have hcross : cross z (rotateBy s z) = 0 := by
        rw [h]; exact cross_self z
      rw [cross_rotate_self] at hcross
      have hsin : sinTurn s ≠ 0 := by
        intro h0; exact hs (sinTurn_eq_zero_iff.mp h0)
      have hnorm : normSq z = 0 := by
        by_cases hne : normSq z = 0
        · exact hne
        · exact absurd hcross (mul_ne_zero_of_ne hsin hne)
      exact normSq_eq_zero_iff.mp hnorm
  · rintro (rfl | rfl)
    · exact rotateBy_zero z
    · exact rotateBy_zeroPhasor s

/-- Cosine of the beat turn between turn parameters `u` and
`v`, in closed form. The denominator identity
`1 + ((v-u)/(1+u*v))^2 = (1+u*u)(1+v*v)/(1+u*v)^2` is the
tangent-subtraction mechanism. -/
theorem cosTurn_beat (u v : Rat) (h : 1 + u * v ≠ 0) :
    cosTurn ((v - u) / (1 + u * v))
      = ((1 - v * v) * (1 - u * u) + 4 * u * v)
        / ((1 + v * v) * (1 + u * u)) := by
  have hu := turn_denom_ne u
  have hv := turn_denom_ne v
  have h1 : 1 + ((v - u) / (1 + u * v)) * ((v - u) / (1 + u * v))
      = (1 + u * u) * (1 + v * v) / ((1 + u * v) * (1 + u * v)) := by
    grind
  have h2 : 1 - ((v - u) / (1 + u * v)) * ((v - u) / (1 + u * v))
      = ((1 - v * v) * (1 - u * u) + 4 * u * v)
        / ((1 + u * v) * (1 + u * v)) := by
    grind
  have hp1 : (1 + u * v) * (1 + u * v) ≠ 0 :=
    mul_ne_zero_of_ne h h
  have hp3 : (1 + u * u) * (1 + v * v) ≠ 0 :=
    mul_ne_zero_of_ne hu hv
  simp only [cosTurn]
  rw [h1, h2, div_div_cancel _ _ _ hp1 hp3,
    show (1 + v * v) * (1 + u * u) = (1 + u * u) * (1 + v * v) by
      grind]

/-- Sine of the beat turn between turn parameters `u` and `v`,
in closed form: the numerator carries the factor `v - u`, so
the beat direction is the direction of the turn difference. -/
theorem sinTurn_beat (u v : Rat) (h : 1 + u * v ≠ 0) :
    sinTurn ((v - u) / (1 + u * v))
      = (2 * (v - u) * (1 + u * v))
        / ((1 + v * v) * (1 + u * u)) := by
  have hu := turn_denom_ne u
  have hv := turn_denom_ne v
  have h1 : 1 + ((v - u) / (1 + u * v)) * ((v - u) / (1 + u * v))
      = (1 + u * u) * (1 + v * v) / ((1 + u * v) * (1 + u * v)) := by
    grind
  have hnum : 2 * ((v - u) / (1 + u * v))
      = (2 * (v - u) * (1 + u * v)) / ((1 + u * v) * (1 + u * v)) := by
    grind
  have hp1 : (1 + u * v) * (1 + u * v) ≠ 0 :=
    mul_ne_zero_of_ne h h
  have hp3 : (1 + u * u) * (1 + v * v) ≠ 0 :=
    mul_ne_zero_of_ne hu hv
  simp only [sinTurn]
  rw [h1, hnum, div_div_cancel _ _ _ hp1 hp3,
    show (1 + v * v) * (1 + u * u) = (1 + u * u) * (1 + v * v) by
      grind]

/-- The unit turn of the beat parameter is the second sector's
unit turn times the conjugate of the first: relative rotation
is itself a turn, with the tangent-subtraction parameter. -/
theorem unitTurn_beat (u v : Rat) (h : 1 + u * v ≠ 0) :
    mulPhasor (unitTurn v) (conjPhasor (unitTurn u))
      = unitTurn ((v - u) / (1 + u * v)) := by
  have hu := turn_denom_ne u
  have hv := turn_denom_ne v
  have hp : (1 + v * v) * (1 + u * u) ≠ 0 :=
    mul_ne_zero_of_ne hv hu
  apply phasor_ext
  · show cosTurn v * cosTurn u - sinTurn v * (-sinTurn u)
        = cosTurn ((v - u) / (1 + u * v))
    rw [cosTurn_beat u v h]
    unfold cosTurn sinTurn
    grind
  · show cosTurn v * (-sinTurn u) + sinTurn v * cosTurn u
        = sinTurn ((v - u) / (1 + u * v))
    rw [sinTurn_beat u v h]
    unfold cosTurn sinTurn
    grind

/-! ## The two-sector model

Parameters and state are structures so that every theorem
names exactly the model it is about. -/

/-- Declared parameters: sector widths `sigmaA` and `sigmaB`
and the duration `dt` of one evolution step. The widths are
declared inputs, not derived constants. -/
structure BeatParams where
  sigmaA : Rat
  sigmaB : Rat
  dt : Rat

/-- A state: the density-contrast phasor of sector `A` and of
sector `B`. -/
structure BeatState where
  a : Phasor
  b : Phasor

/-- Two states with equal sector phasors are equal. -/
theorem state_ext {s u : BeatState} (ha : s.a = u.a)
    (hb : s.b = u.b) : s = u := by
  cases s; cases u; simp_all

/-- Turn parameter of sector `A` in one step:
`dt / (2 * sigmaA)`, the half-angle tangent of its rotation.
A narrower sector turns faster. -/
@[expose] def turnA (p : BeatParams) : Rat := p.dt / (2 * p.sigmaA)

/-- Turn parameter of sector `B` in one step. -/
@[expose] def turnB (p : BeatParams) : Rat := p.dt / (2 * p.sigmaB)

/-- The beat turn parameter: tangent subtraction of the sector
turns. The relative phasor rotates by this turn each step. -/
@[expose] def beatTurn (p : BeatParams) : Rat :=
  (turnB p - turnA p) / (1 + turnA p * turnB p)

/-- One evolution step: each sector phasor rotates by its own
width-driven turn. This step is the dynamics. -/
@[expose] def stepState (p : BeatParams) (s : BeatState) :
    BeatState :=
  ⟨rotateBy (turnA p) s.a, rotateBy (turnB p) s.b⟩

/-- The inverse step: each sector rotates back by its turn. -/
@[expose] def invStepState (p : BeatParams) (s : BeatState) :
    BeatState :=
  ⟨rotateBy (-turnA p) s.a, rotateBy (-turnB p) s.b⟩

/-- Evolution through `t` steps, by recursion on `t`. -/
@[expose] def evolve (p : BeatParams) (s : BeatState) :
    Nat → BeatState
  | 0 => s
  | t + 1 => stepState p (evolve p s t)

/-- Iterated rotation of one phasor through `t` turns of
parameter `s`. -/
@[expose] def rotatePow (s : Rat) : Nat → Phasor → Phasor
  | 0, z => z
  | t + 1, z => rotateBy s (rotatePow s t z)

/-- The relative phasor `b * conj a`: its argument is the
phase of sector `B` minus the phase of sector `A`, its real
part is the dot product, its imaginary part is the cross
product, and its power is the product of the sector powers. -/
@[expose] def relative (s : BeatState) : Phasor :=
  mulPhasor s.b (conjPhasor s.a)

/-- Superposed density contrast of the two sectors. -/
@[expose] def sumPhasor (s : BeatState) : Phasor :=
  addPhasor s.a s.b

/-- Difference density contrast, sector `B` minus sector `A`. -/
@[expose] def diffPhasor (s : BeatState) : Phasor :=
  subPhasor s.b s.a

/-- Interference power of the superposed contrast. -/
@[expose] def sumPower (s : BeatState) : Rat :=
  normSq (sumPhasor s)

/-- Power of the difference contrast. -/
@[expose] def diffPower (s : BeatState) : Rat :=
  normSq (diffPhasor s)

/-- Total sector power. -/
@[expose] def totalPower (s : BeatState) : Rat :=
  normSq s.a + normSq s.b

/-- In phase: relative phasor on the positive real axis. The
sectors reinforce. -/
@[expose] def inPhase (z : Phasor) : Prop := z.im = 0 ∧ 0 < z.re

/-- Anti-phase: relative phasor on the negative real axis. The
sectors cancel as far as their powers allow. -/
@[expose] def antiPhase (z : Phasor) : Prop := z.im = 0 ∧ z.re < 0

/-- The zero state: no contrast in either sector. -/
@[expose] def zeroState : BeatState := ⟨zeroPhasor, zeroPhasor⟩

/-- Superposition of two states, sector by sector. -/
@[expose] def addState (s u : BeatState) : BeatState :=
  ⟨addPhasor s.a u.a, addPhasor s.b u.b⟩

/-- Scaling a state, sector by sector. -/
@[expose] def scaleState (c : Rat) (s : BeatState) : BeatState :=
  ⟨scalePhasor c s.a, scalePhasor c s.b⟩

/-- The relative phasor's real part is the dot product of the
sectors. -/
theorem relative_re (s : BeatState) :
    (relative s).re = dot s.a s.b := by
  unfold relative; exact mul_conj_re s.a s.b

/-- The relative phasor's imaginary part is the cross product:
positive when sector `B` is ahead of sector `A`. -/
theorem relative_im (s : BeatState) :
    (relative s).im = cross s.a s.b := by
  unfold relative; exact mul_conj_im s.a s.b

/-- The relative power is the product of the sector powers. -/
theorem relative_normSq (s : BeatState) :
    normSq (relative s) = normSq s.a * normSq s.b := by
  unfold relative
  rw [normSq_mul, normSq_conj]; grind

/-- Interference power in terms of total power and the real
part of the relative phasor. -/
theorem sumPower_eq (s : BeatState) :
    sumPower s = totalPower s + 2 * (relative s).re := by
  unfold sumPower sumPhasor totalPower
  rw [normSq_add, relative_re]

/-- Difference power in terms of total power and the real part
of the relative phasor. -/
theorem diffPower_eq (s : BeatState) :
    diffPower s = totalPower s - 2 * (relative s).re := by
  unfold diffPower diffPhasor totalPower
  have h : normSq (subPhasor s.b s.a)
      = normSq s.b + normSq s.a - 2 * dot s.b s.a :=
    normSq_sub s.b s.a
  rw [h, dot_symm, relative_re]; grind

/-- Sum and difference powers add to twice the total power:
interference only moves power between the sum and difference
channels. -/
theorem sumPower_add_diffPower (s : BeatState) :
    sumPower s + diffPower s = 2 * totalPower s := by
  rw [sumPower_eq, diffPower_eq]; grind

/-- Total power is nonnegative. -/
theorem totalPower_nonneg (s : BeatState) :
    0 ≤ totalPower s := by
  unfold totalPower
  have h1 := normSq_nonneg s.a
  have h2 := normSq_nonneg s.b
  grind

/-- Interference power is nonnegative, being a power. -/
theorem sumPower_nonneg (s : BeatState) : 0 ≤ sumPower s :=
  normSq_nonneg _

/-- Difference power is nonnegative, being a power. -/
theorem diffPower_nonneg (s : BeatState) : 0 ≤ diffPower s :=
  normSq_nonneg _

/-- In-phase and anti-phase exclude each other. -/
theorem not_inPhase_and_antiPhase {z : Phasor}
    (h1 : inPhase z) (h2 : antiPhase z) : False := by
  unfold inPhase at h1; unfold antiPhase at h2; grind

/-- The turn denominator of the beat, `1 + turnA * turnB`, is
positive for positive widths: it equals
`(4 * sigmaA * sigmaB + dt * dt) / (4 * sigmaA * sigmaB)`. -/
theorem beat_denom_pos {p : BeatParams} (hA : 0 < p.sigmaA)
    (hB : 0 < p.sigmaB) : 0 < 1 + turnA p * turnB p := by
  have hprod : (0 : Rat) < p.sigmaA * p.sigmaB :=
    Rat.mul_pos hA hB
  have hform : 1 + turnA p * turnB p
      = (4 * p.sigmaA * p.sigmaB + p.dt * p.dt)
        / (4 * p.sigmaA * p.sigmaB) := by
    unfold turnA turnB
    grind
  rw [hform]
  apply div_pos_of_pos
  · have hsq := sq_nonneg p.dt; grind
  · grind

/-- The beat denominator is nonzero for positive widths. -/
theorem beat_denom_ne {p : BeatParams} (hA : 0 < p.sigmaA)
    (hB : 0 < p.sigmaB) : 1 + turnA p * turnB p ≠ 0 := by
  have := beat_denom_pos hA hB; grind

