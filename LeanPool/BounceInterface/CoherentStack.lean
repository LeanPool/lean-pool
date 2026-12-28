/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.BounceInterface.Slab

/-!
# Coherent finite-thickness layer and finite stack scattering

`Slab.lean` has the zero-thickness obstruction and the
incoherent series law. This file is the coherent
positive-thickness theory between them. Declared model,
candidate only: a layer of impedance `z2` and phase thickness
`δ` between outer impedances `z1`, `z3`. Lean core has no
trigonometry, so phase is carried as rational hypotheses, as
square roots are elsewhere in this project: `c = cos (2δ)` for
the single-layer energy closed form (face coefficients
`a = reflect z1 z2`, `b = reflect z2 z3`, reflected amplitude
`(a + b e^{2iδ}) / (1 + a b e^{2iδ})`), and `c = cos δ`,
`s = sin δ`, `c^2 + s^2 = 1`, for the characteristic matrix
`[[c, i z2 s], [i s / z2, c]]` on pressure and flow. A finite
stack is the product of its layer matrices in encounter order.

Proved: exact flux conservation for one layer and any finite
stack, reflected energy in `[0, 1)`, direct-interface recovery
at zero and half-wave phase, quarter-wave antireflection at
`z2^2 = z1 * z3`, monotonicity in phase with sign of `a * b`,
the incoherent law recovered at the phase-average point
`c = -a * b`, associativity and determinant `1` for stack
composition, amplitudes satisfying the matching equations,
and reciprocity under reversal. Not proved: any physical
value of `δ`, or that nature uses this model. Deriving phase
from C19 lattice dynamics is the named remaining gap.
-/

namespace LeanPool.BounceInterface

public section

/-- Squares of rationals are nonnegative. -/
theorem sq_nonneg_coh (x : Rat) : 0 ≤ x ^ 2 := by
  by_cases h : 0 ≤ x
  · rw [show x ^ 2 = x * x by grind]; exact Rat.mul_nonneg h h
  · rw [show x ^ 2 = (-x) * (-x) by grind]
    exact Rat.mul_nonneg (by grind) (by grind)

/-- Squares of nonzero rationals are positive. -/
theorem sq_pos_of_ne (x : Rat) (h : x ≠ 0) : 0 < x ^ 2 := by
  by_cases hs : 0 < x
  · rw [show x ^ 2 = x * x by grind]; exact Rat.mul_pos hs hs
  · rw [show x ^ 2 = (-x) * (-x) by grind]
    exact Rat.mul_pos (by grind) (by grind)

/-- Cross-multiplication for rational equalities. -/
theorem div_eq_div_of_cross_eq (a b e f : Rat) (hb : b ≠ 0)
    (hf : f ≠ 0) (h : a * f = e * b) : a / b = e / f := by grind

/-- Clearing a denominator on the right of an equality. -/
theorem eq_div_of_mul_eq (a e f : Rat) (hf : f ≠ 0)
    (h : a * f = e) : a = e / f := by grind

/-- Cancelling a common nonzero factor on the right. -/
theorem eq_of_mul_eq_right (x y k : Rat) (hk : k ≠ 0)
    (h : x * k = y * k) : x = y := by grind

/-- Nonpositive times nonnegative is nonpositive. -/
theorem mul_nonpos_of_nonpos_of_nonneg (x y : Rat) (hx : x ≤ 0)
    (hy : 0 ≤ y) : x * y ≤ 0 := by
  by_cases hz : x = 0
  · rw [hz]; grind
  · by_cases hy0 : y = 0
    · rw [hy0]; grind
    · have hmul := Rat.mul_lt_mul_of_pos_right
        (show x < 0 by grind) (show 0 < y by grind)
      grind

/-! ## Single layer: phase-dependent reflected energy -/

/-- Reflected energy of a coherent layer from face coefficients
    `a`, `b` and phase `c = cos (2δ)`:
    `|a + b e^{2iδ}|^2 / |1 + a b e^{2iδ}|^2`. -/
@[expose] def phaseReflectedEnergy (a b c : Rat) : Rat :=
  (a ^ 2 + b ^ 2 + 2 * a * b * c)
    / (1 + a ^ 2 * b ^ 2 + 2 * a * b * c)

/-- Transmitted energy fraction of the same layer. -/
@[expose] def phaseTransmittedEnergy (a b c : Rat) : Rat :=
  ((1 - a ^ 2) * (1 - b ^ 2))
    / (1 + a ^ 2 * b ^ 2 + 2 * a * b * c)

/-- Reflected energy of a layer `z2` between `z1` and `z3`. -/
@[expose] def layerReflectedEnergy (z1 z2 z3 c : Rat) : Rat :=
  phaseReflectedEnergy (reflect z1 z2) (reflect z2 z3) c

/-- Transmitted energy fraction of the same layer. -/
@[expose] def layerTransmittedEnergy (z1 z2 z3 c : Rat) : Rat :=
  phaseTransmittedEnergy (reflect z1 z2) (reflect z2 z3) c

/-- The phase denominator is positive for passive faces
    (`a^2 < 1`, `b^2 < 1`) at physical phase (`c^2 ≤ 1`). It is
    `(1 - c^2) + (c + a * b)^2`, vanishing only if `c^2 = 1`
    and `a^2 * b^2 = 1`, which passivity excludes. -/
theorem phaseDenom_pos (a b c : Rat) (ha : a ^ 2 < 1)
    (hb : b ^ 2 < 1) (hc : c ^ 2 ≤ 1) :
    0 < 1 + a ^ 2 * b ^ 2 + 2 * a * b * c := by
  have hdecomp : 1 + a ^ 2 * b ^ 2 + 2 * a * b * c
      = (1 - c ^ 2) + (c + a * b) ^ 2 := by grind
  have hnn : 0 ≤ 1 + a ^ 2 * b ^ 2 + 2 * a * b * c := by
    rw [hdecomp]
    have h2 := sq_nonneg_coh (c + a * b); grind
  by_cases hzero : 1 + a ^ 2 * b ^ 2 + 2 * a * b * c = 0
  · exfalso
    rw [hdecomp] at hzero
    have h2 := sq_nonneg_coh (c + a * b)
    have hc1 : c ^ 2 = 1 := by grind
    have h4 : c + a * b = 0 := by
      by_cases hcc : c + a * b = 0
      · exact hcc
      · have hpos := sq_pos_of_ne _ hcc; grind
    have hab : a ^ 2 * b ^ 2 = 1 := by
      have e1 : (a * b) ^ 2 = c ^ 2 := by
        rw [show a * b = -c by grind]; grind
      have e2 : (a * b) ^ 2 = a ^ 2 * b ^ 2 := by grind
      grind
    have hbnn := sq_nonneg_coh b
    have hlt : a ^ 2 * b ^ 2 < 1 := by
      by_cases hb0 : b ^ 2 = 0
      · rw [hb0]; grind
      · have hmul := Rat.mul_lt_mul_of_pos_right ha
          (show 0 < b ^ 2 by grind)
        grind
    grind
  · grind

/-- Passive faces never make `1 ± a * b` vanish. -/
theorem one_add_mul_ne_of_sq_lt (a b : Rat) (ha : a ^ 2 < 1)
    (hb : b ^ 2 < 1) : 1 + a * b ≠ 0 ∧ 1 - a * b ≠ 0 := by
  have hd1 := phaseDenom_pos a b 1 ha hb (by grind)
  have hd2 := phaseDenom_pos a b (-1) ha hb (by grind)
  constructor
  · by_cases hzero : 1 + a * b = 0
    · have e : 1 + a ^ 2 * b ^ 2 + 2 * a * b * 1
          = (1 + a * b) ^ 2 := by grind
      grind
    · exact hzero
  · by_cases hzero : 1 - a * b = 0
    · have e : 1 + a ^ 2 * b ^ 2 + 2 * a * b * (-1)
          = (1 - a * b) ^ 2 := by grind
      grind
    · exact hzero

/-- Flux conservation for one coherent layer, exact at every
    phase: reflected plus transmitted energy is `1`. -/
theorem phase_energy_conservation (a b c : Rat)
    (h : 1 + a ^ 2 * b ^ 2 + 2 * a * b * c ≠ 0) :
    phaseReflectedEnergy a b c
      + phaseTransmittedEnergy a b c = 1 := by
  unfold phaseReflectedEnergy phaseTransmittedEnergy; grind

/-- Reflected energy is nonnegative at physical phase: the
    numerator is `(a + b * c)^2 + b^2 * (1 - c^2)`. -/
theorem phaseReflectedEnergy_nonneg (a b c : Rat) (ha : a ^ 2 < 1)
    (hb : b ^ 2 < 1) (hc : c ^ 2 ≤ 1) :
    0 ≤ phaseReflectedEnergy a b c := by
  have hnum : (0 : Rat) ≤ a ^ 2 + b ^ 2 + 2 * a * b * c := by
    rw [show a ^ 2 + b ^ 2 + 2 * a * b * c
        = (a + b * c) ^ 2 + b ^ 2 * (1 - c ^ 2) by grind]
    have h1 := sq_nonneg_coh (a + b * c)
    have h2 : (0 : Rat) ≤ b ^ 2 * (1 - c ^ 2) :=
      Rat.mul_nonneg (sq_nonneg_coh b) (by grind)
    grind
  unfold phaseReflectedEnergy
  exact div_nonneg_of_nonneg _ _ hnum (phaseDenom_pos a b c ha hb hc)

/-- Transmitted energy is strictly positive for passive faces. -/
theorem phaseTransmittedEnergy_pos (a b c : Rat) (ha : a ^ 2 < 1)
    (hb : b ^ 2 < 1) (hc : c ^ 2 ≤ 1) :
    0 < phaseTransmittedEnergy a b c := by
  unfold phaseTransmittedEnergy
  rw [Rat.lt_div_iff (phaseDenom_pos a b c ha hb hc)]
  have hprod : (0 : Rat) < (1 - a ^ 2) * (1 - b ^ 2) :=
    Rat.mul_pos (by grind) (by grind)
  grind

/-- A passive coherent layer never totally reflects. -/
theorem phaseReflectedEnergy_lt_one (a b c : Rat) (ha : a ^ 2 < 1)
    (hb : b ^ 2 < 1) (hc : c ^ 2 ≤ 1) :
    phaseReflectedEnergy a b c < 1 := by
  have hden := phaseDenom_pos a b c ha hb hc
  have hsum := phase_energy_conservation a b c (by grind)
  have hpos := phaseTransmittedEnergy_pos a b c ha hb hc
  grind

/-- Layer bounds for positive impedances directly: face
    coefficients of positive interfaces are passive. -/
theorem layer_energy_bounds (z1 z2 z3 c : Rat)
    (h1 : 0 < z1) (h2 : 0 < z2) (h3 : 0 < z3) (hc : c ^ 2 ≤ 1) :
    0 ≤ layerReflectedEnergy z1 z2 z3 c
      ∧ layerReflectedEnergy z1 z2 z3 c < 1
      ∧ layerReflectedEnergy z1 z2 z3 c
          + layerTransmittedEnergy z1 z2 z3 c = 1 := by
  have ha : reflect z1 z2 ^ 2 < 1 :=
    reflectedEnergy_lt_one z1 z2 h1 h2
  have hb : reflect z2 z3 ^ 2 < 1 :=
    reflectedEnergy_lt_one z2 z3 h2 h3
  have hden := phaseDenom_pos _ _ c ha hb hc
  exact ⟨phaseReflectedEnergy_nonneg _ _ c ha hb hc,
    phaseReflectedEnergy_lt_one _ _ c ha hb hc,
    phase_energy_conservation _ _ c (by grind)⟩

/-- Zero phase (`c = 1`): energy is the square of the composed
    face coefficient. -/
theorem phaseReflectedEnergy_one (a b : Rat) (h : 1 + a * b ≠ 0) :
    phaseReflectedEnergy a b 1 = ((a + b) / (1 + a * b)) ^ 2 := by
  unfold phaseReflectedEnergy; grind

/-- Face coefficients compose to the direct outer coefficient,
    the amplitude form of the zero-thickness obstruction. -/
theorem reflect_compose (z1 z2 z3 : Rat) (h1 : 0 < z1)
    (h2 : 0 < z2) (h3 : 0 < z3) :
    (reflect z1 z2 + reflect z2 z3)
        / (1 + reflect z1 z2 * reflect z2 z3)
      = reflect z1 z3 := by
  have ha : reflect z1 z2 ^ 2 < 1 :=
    reflectedEnergy_lt_one z1 z2 h1 h2
  have hb : reflect z2 z3 ^ 2 < 1 :=
    reflectedEnergy_lt_one z2 z3 h2 h3
  have hne := (one_add_mul_ne_of_sq_lt _ _ ha hb).1
  have h12 : z2 + z1 ≠ 0 := by grind
  have h23 : z3 + z2 ≠ 0 := by grind
  have h13 : z3 + z1 ≠ 0 := by grind
  clear ha hb h1 h2 h3
  apply div_eq_div_of_cross_eq _ _ _ _ hne h13
  apply eq_of_mul_eq_right _ _ ((z2 + z1) * (z3 + z2)) (by grind)
  unfold reflect bounce; grind

/-- Zero phase recovers the direct interface exactly, whatever
    the layer impedance: coherent `slab_zero_thickness`, and
    the half-wave absentee layer. -/
theorem layer_zero_phase (z1 z2 z3 : Rat) (h1 : 0 < z1)
    (h2 : 0 < z2) (h3 : 0 < z3) :
    layerReflectedEnergy z1 z2 z3 1 = reflectedEnergy z1 z3 := by
  have ha : reflect z1 z2 ^ 2 < 1 :=
    reflectedEnergy_lt_one z1 z2 h1 h2
  have hb : reflect z2 z3 ^ 2 < 1 :=
    reflectedEnergy_lt_one z2 z3 h2 h3
  have hne := (one_add_mul_ne_of_sq_lt _ _ ha hb).1
  unfold layerReflectedEnergy reflectedEnergy
  rw [phaseReflectedEnergy_one _ _ hne,
    reflect_compose z1 z2 z3 h1 h2 h3]

/-- Quarter-wave phase (`c = -1`): energy is the square of
    `(a - b) / (1 - a * b)`. -/
theorem phaseReflectedEnergy_neg_one (a b : Rat)
    (h : 1 - a * b ≠ 0) :
    phaseReflectedEnergy a b (-1)
      = ((a - b) / (1 - a * b)) ^ 2 := by
  unfold phaseReflectedEnergy; grind

/-- Quarter-wave antireflection: at `z2^2 = z1 * z3` the face
    coefficients are equal and quarter-wave reflection
    vanishes exactly. -/
theorem layer_quarter_wave_matched (z1 z2 z3 : Rat) (h1 : 0 < z1)
    (h2 : 0 < z2) (h3 : 0 < z3) (hm : z2 ^ 2 = z1 * z3) :
    layerReflectedEnergy z1 z2 z3 (-1) = 0 := by
  have hab : reflect z1 z2 = reflect z2 z3 := by
    unfold reflect bounce; grind
  have ha : reflect z1 z2 ^ 2 < 1 :=
    reflectedEnergy_lt_one z1 z2 h1 h2
  have hb : reflect z2 z3 ^ 2 < 1 :=
    reflectedEnergy_lt_one z2 z3 h2 h3
  have hne := (one_add_mul_ne_of_sq_lt _ _ ha hb).2
  unfold layerReflectedEnergy
  rw [phaseReflectedEnergy_neg_one _ _ hne, hab]; grind

/-- Matched outer media: with `z3 = z1` reflected energy
    depends only on the face coefficient `a` and phase. -/
theorem layer_matched_outer (z z2 c : Rat) (h : z2 + z ≠ 0) :
    layerReflectedEnergy z z2 z c
      = 2 * reflect z z2 ^ 2 * (1 - c)
        / (1 + reflect z z2 ^ 4 - 2 * reflect z z2 ^ 2 * c) := by
  have hb : reflect z2 z = -reflect z z2 := reflect_swap z z2 h
  unfold layerReflectedEnergy phaseReflectedEnergy
  rw [hb]; grind

/-! ## Monotonicity in phase, and the incoherent point -/

/-- Exact phase difference of reflected energy. Its sign is
    the sign of `a * b`: same-sign faces reflect more toward
    zero phase, opposite-sign faces less, a matched face
    (`a * b = 0`) makes energy phase-independent. -/
theorem phaseReflectedEnergy_sub (a b c1 c2 : Rat)
    (h1 : 1 + a ^ 2 * b ^ 2 + 2 * a * b * c1 ≠ 0)
    (h2 : 1 + a ^ 2 * b ^ 2 + 2 * a * b * c2 ≠ 0) :
    phaseReflectedEnergy a b c2 - phaseReflectedEnergy a b c1
      = 2 * (a * b * (c2 - c1)) * ((1 - a ^ 2) * (1 - b ^ 2))
        / ((1 + a ^ 2 * b ^ 2 + 2 * a * b * c1)
          * (1 + a ^ 2 * b ^ 2 + 2 * a * b * c2)) := by
  have hform : ∀ c : Rat,
      1 + a ^ 2 * b ^ 2 + 2 * a * b * c ≠ 0 →
      phaseReflectedEnergy a b c
        = 1 - ((1 - a ^ 2) * (1 - b ^ 2))
          / (1 + a ^ 2 * b ^ 2 + 2 * a * b * c) := by
    intro c hc; unfold phaseReflectedEnergy; grind
  rw [hform c2 h2, hform c1 h1]
  have hD : (1 + a ^ 2 * b ^ 2 + 2 * a * b * c2)
      = (1 + a ^ 2 * b ^ 2 + 2 * a * b * c1)
        + 2 * (a * b * (c2 - c1)) := by grind
  rw [hD] at h2 ⊢
  generalize (1 + a ^ 2 * b ^ 2 + 2 * a * b * c1) = D at h1 h2 ⊢
  generalize (1 - a ^ 2) * (1 - b ^ 2) = K at ⊢
  generalize a * b * (c2 - c1) = X at h2 ⊢
  grind

/-- Monotonicity in phase, direction by sign of `a * b`. -/
theorem phaseReflectedEnergy_mono (a b c1 c2 : Rat)
    (ha : a ^ 2 < 1) (hb : b ^ 2 < 1)
    (hc1 : c1 ^ 2 ≤ 1) (hc2 : c2 ^ 2 ≤ 1) (hc : c1 ≤ c2) :
    (0 ≤ a * b → phaseReflectedEnergy a b c1
        ≤ phaseReflectedEnergy a b c2)
      ∧ (a * b ≤ 0 → phaseReflectedEnergy a b c2
        ≤ phaseReflectedEnergy a b c1) := by
  have hd1 := phaseDenom_pos a b c1 ha hb hc1
  have hd2 := phaseDenom_pos a b c2 ha hb hc2
  have hdiff := phaseReflectedEnergy_sub a b c1 c2 (by grind) (by grind)
  have hK : (0 : Rat) ≤ (1 - a ^ 2) * (1 - b ^ 2) :=
    Rat.mul_nonneg (by grind) (by grind)
  constructor
  · intro hab
    have hnum : (0 : Rat)
        ≤ 2 * (a * b * (c2 - c1)) * ((1 - a ^ 2) * (1 - b ^ 2)) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by grind)
        (Rat.mul_nonneg hab (by grind))) hK
    have hfrac := div_nonneg_of_nonneg _ _ hnum (Rat.mul_pos hd1 hd2)
    grind
  · intro hab
    have hnum : 2 * (a * b * (c2 - c1))
        * ((1 - a ^ 2) * (1 - b ^ 2)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg _ _ (by
        have h1 : a * b * (c2 - c1) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg _ _ hab (by grind)
        grind) hK
    have hfrac := div_le_zero_of_nonpos _ _ hnum (Rat.mul_pos hd1 hd2)
    grind

/-- Physical phase lies in `[-1, 1]`. -/
theorem abs_le_one_of_sq_le_one (c : Rat) (hc : c ^ 2 ≤ 1) :
    -1 ≤ c ∧ c ≤ 1 := by
  constructor
  · by_cases h : (-1 : Rat) ≤ c
    · exact h
    · exfalso
      have hmul : (1 : Rat) < c * c := by
        have h1 := Rat.mul_lt_mul_of_pos_right
          (show c < -1 by grind) (show (0 : Rat) < -c by grind)
        grind
      rw [show c ^ 2 = c * c by grind] at hc; grind
  · by_cases h : c ≤ 1
    · exact h
    · exfalso
      have hmul : c * 1 < c * c :=
        Rat.mul_lt_mul_of_pos_left (show (1 : Rat) < c by grind)
          (by grind)
      rw [show c ^ 2 = c * c by grind] at hc; grind

/-- Endpoint bracket: at any physical phase, reflected energy
    lies between its quarter-wave (`c = -1`) and zero-phase
    (`c = 1`) values, in one order or the other by the sign of
    `a * b`. Phase moves the bounce only within that interval. -/
theorem phaseReflectedEnergy_mem_endpoints (a b c : Rat)
    (ha : a ^ 2 < 1) (hb : b ^ 2 < 1) (hc : c ^ 2 ≤ 1) :
    (phaseReflectedEnergy a b (-1) ≤ phaseReflectedEnergy a b c
        ∧ phaseReflectedEnergy a b c ≤ phaseReflectedEnergy a b 1)
      ∨ (phaseReflectedEnergy a b 1 ≤ phaseReflectedEnergy a b c
        ∧ phaseReflectedEnergy a b c
          ≤ phaseReflectedEnergy a b (-1)) := by
  obtain ⟨hc1, hc2⟩ := abs_le_one_of_sq_le_one c hc
  by_cases hab : 0 ≤ a * b
  · exact Or.inl ⟨(phaseReflectedEnergy_mono a b (-1) c ha hb
        (by grind) hc hc1).1 hab,
      (phaseReflectedEnergy_mono a b c 1 ha hb
        hc (by grind) hc2).1 hab⟩
  · have hab' : a * b ≤ 0 := by grind
    exact Or.inr ⟨(phaseReflectedEnergy_mono a b c 1 ha hb
        hc (by grind) hc2).2 hab',
      (phaseReflectedEnergy_mono a b (-1) c ha hb
        (by grind) hc hc1).2 hab'⟩

/-- The incoherent series law of `Slab.lean` is the coherent
    law at the phase-average point `c = -a * b`. -/
theorem phaseReflectedEnergy_incoherent_point (a b : Rat)
    (h : 1 - a ^ 2 * b ^ 2 ≠ 0) :
    phaseReflectedEnergy a b (-(a * b))
      = seriesReflectedEnergy (a ^ 2) (b ^ 2) := by
  unfold phaseReflectedEnergy seriesReflectedEnergy; grind

/-! ## Characteristic matrices and finite stacks -/

/-- Characteristic matrix in real form `[[A, iB], [iC, D]]` on
    pressure and flow. Layer matrices have this pattern and
    multiplication preserves it, so a stack is four rationals. -/
structure StackMatrix where
  /-- Real diagonal entry, pressure from pressure. -/
  A : Rat
  /-- Imaginary coefficient, pressure from flow. -/
  B : Rat
  /-- Imaginary coefficient, flow from pressure. -/
  C : Rat
  /-- Real diagonal entry, flow from flow. -/
  D : Rat

/-- Product of characteristic matrices, first factor first
    encountered by the incident wave. -/
@[expose] def stackMul (M N : StackMatrix) : StackMatrix :=
  ⟨M.A * N.A - M.B * N.C, M.A * N.B + M.B * N.D,
    M.C * N.A + M.D * N.C, M.D * N.D - M.C * N.B⟩

/-- Identity characteristic matrix: no layer. -/
@[expose] def stackId : StackMatrix := ⟨1, 0, 0, 1⟩

/-- Determinant of `[[A, iB], [iC, D]]` is `A * D + B * C`. -/
@[expose] def stackDet (M : StackMatrix) : Rat :=
  M.A * M.D + M.B * M.C

/-- Same stack traversed in reverse. -/
@[expose] def stackReverse (M : StackMatrix) : StackMatrix :=
  ⟨M.D, M.B, M.C, M.A⟩

/-- Negated characteristic matrix; energies are unchanged. -/
@[expose] def stackNeg (M : StackMatrix) : StackMatrix :=
  ⟨-M.A, -M.B, -M.C, -M.D⟩

/-- Stack composition is associative. -/
theorem stackMul_assoc (M N P : StackMatrix) :
    stackMul (stackMul M N) P = stackMul M (stackMul N P) := by
  obtain ⟨a1, b1, c1, d1⟩ := M
  obtain ⟨a2, b2, c2, d2⟩ := N
  obtain ⟨a3, b3, c3, d3⟩ := P
  simp only [stackMul, StackMatrix.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Identity is a left identity for composition. -/
theorem stackMul_id_left (M : StackMatrix) :
    stackMul stackId M = M := by
  obtain ⟨a, b, c, d⟩ := M
  simp only [stackMul, stackId, StackMatrix.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Determinants multiply under composition. -/
theorem stackDet_mul (M N : StackMatrix) :
    stackDet (stackMul M N) = stackDet M * stackDet N := by
  obtain ⟨a1, b1, c1, d1⟩ := M
  obtain ⟨a2, b2, c2, d2⟩ := N
  unfold stackDet stackMul; grind

/-- The identity matrix has determinant `1`. -/
theorem stackDet_id : stackDet stackId = 1 := by
  unfold stackDet stackId; grind

/-- One layer: impedance `z`, phase `c = cos δ`, `s = sin δ`. -/
structure Layer where
  /-- Layer impedance. -/
  z : Rat
  /-- Cosine of phase thickness. -/
  c : Rat
  /-- Sine of phase thickness. -/
  s : Rat

/-- Characteristic matrix of one layer. -/
@[expose] def layerMatrix (l : Layer) : StackMatrix :=
  ⟨l.c, l.z * l.s, l.s / l.z, l.c⟩

/-- A layer matrix has determinant `c^2 + s^2`, hence `1` at
    any physical phase. -/
theorem layerMatrix_det (l : Layer) (hz : l.z ≠ 0) :
    stackDet (layerMatrix l) = l.c ^ 2 + l.s ^ 2 := by
  obtain ⟨z, c, s⟩ := l
  unfold stackDet layerMatrix; grind

/-- Characteristic matrix of a finite stack, encounter order. -/
@[expose] def stackOf : List Layer → StackMatrix
  | [] => stackId
  | l :: ls => stackMul (layerMatrix l) (stackOf ls)

/-- Concatenating stacks composes their matrices. -/
theorem stackOf_append (ls₁ ls₂ : List Layer) :
    stackOf (ls₁ ++ ls₂) = stackMul (stackOf ls₁) (stackOf ls₂) := by
  induction ls₁ with
  | nil => simp only [List.nil_append, stackOf, stackMul_id_left]
  | cons l ls ih =>
    simp only [List.cons_append, stackOf, ih, stackMul_assoc]

/-- A finite stack of physical layers has determinant `1`:
    the algebraic reason flux is conserved through any stack. -/
theorem stackOf_det (ls : List Layer)
    (hv : ∀ l ∈ ls, l.z ≠ 0 ∧ l.c ^ 2 + l.s ^ 2 = 1) :
    stackDet (stackOf ls) = 1 := by
  induction ls with
  | nil => exact stackDet_id
  | cons l ls ih =>
    have hl := hv l (by simp)
    have hrest : ∀ l' ∈ ls, l'.z ≠ 0 ∧ l'.c ^ 2 + l'.s ^ 2 = 1 :=
      fun l' hl' => hv l' (by simp [hl'])
    show stackDet (stackMul (layerMatrix l) (stackOf ls)) = 1
    rw [stackDet_mul, layerMatrix_det l hl.1, hl.2, ih hrest]; grind

/-! ## Scattering amplitudes and flux for a stack -/

/-- Gaussian rational: exact complex amplitude. -/
structure GRat where
  /-- Real part. -/
  re : Rat
  /-- Imaginary part. -/
  im : Rat

/-- Squared modulus of a Gaussian rational. -/
@[expose] def gratNormSq (w : GRat) : Rat := w.re ^ 2 + w.im ^ 2

/-- Denominator real part `P`: matching gives `(P + iQ) t =
    2 z3` for transmitted amplitude `t`. -/
@[expose] def stackP (M : StackMatrix) (z1 z3 : Rat) : Rat :=
  M.A * z3 + z1 * M.D

/-- Denominator imaginary part `Q`. -/
@[expose] def stackQ (M : StackMatrix) (z1 z3 : Rat) : Rat :=
  M.B + z1 * M.C * z3

/-- Reflected amplitude of a stack between `z1` (incident) and
    `z3`, from solving the matching equations. -/
@[expose] def stackReflect (M : StackMatrix) (z1 z3 : Rat) : GRat :=
  ⟨((M.A * z3 - z1 * M.D) * stackP M z1 z3
      + (M.B - z1 * M.C * z3) * stackQ M z1 z3)
    / (stackP M z1 z3 ^ 2 + stackQ M z1 z3 ^ 2),
   ((M.B - z1 * M.C * z3) * stackP M z1 z3
      - (M.A * z3 - z1 * M.D) * stackQ M z1 z3)
    / (stackP M z1 z3 ^ 2 + stackQ M z1 z3 ^ 2)⟩

/-- Transmitted pressure amplitude of the same stack. -/
@[expose] def stackTransmit (M : StackMatrix) (z1 z3 : Rat) : GRat :=
  ⟨2 * z3 * stackP M z1 z3
      / (stackP M z1 z3 ^ 2 + stackQ M z1 z3 ^ 2),
   -(2 * z3 * stackQ M z1 z3)
      / (stackP M z1 z3 ^ 2 + stackQ M z1 z3 ^ 2)⟩

/-- Reflected energy fraction of a stack, closed form. -/
@[expose] def stackReflectedEnergy (M : StackMatrix)
    (z1 z3 : Rat) : Rat :=
  ((M.A * z3 - z1 * M.D) ^ 2 + (M.B - z1 * M.C * z3) ^ 2)
    / (stackP M z1 z3 ^ 2 + stackQ M z1 z3 ^ 2)

/-- Transmitted flux fraction, relative to incident flux. -/
@[expose] def stackTransmittedFlux (M : StackMatrix)
    (z1 z3 : Rat) : Rat :=
  4 * z1 * z3 / (stackP M z1 z3 ^ 2 + stackQ M z1 z3 ^ 2)

/-- Denominator identity: `P^2 + Q^2` is the reflected
    numerator plus `4 * z1 * z3 * det`. Flux conservation and
    denominator positivity both read off this. -/
theorem stackDenomSq_eq (M : StackMatrix) (z1 z3 : Rat) :
    stackP M z1 z3 ^ 2 + stackQ M z1 z3 ^ 2
      = ((M.A * z3 - z1 * M.D) ^ 2 + (M.B - z1 * M.C * z3) ^ 2)
        + 4 * z1 * z3 * stackDet M := by
  obtain ⟨a, b, c, d⟩ := M
  unfold stackP stackQ stackDet; grind

/-- The scattering denominator is positive for a
    determinant-`1` stack between positive impedances. -/
theorem stackDenomSq_pos (M : StackMatrix) (z1 z3 : Rat)
    (hdet : stackDet M = 1) (h1 : 0 < z1) (h3 : 0 < z3) :
    0 < stackP M z1 z3 ^ 2 + stackQ M z1 z3 ^ 2 := by
  rw [stackDenomSq_eq, hdet]
  have hnn : (0 : Rat)
      ≤ (M.A * z3 - z1 * M.D) ^ 2 + (M.B - z1 * M.C * z3) ^ 2 := by
    have h1' := sq_nonneg_coh (M.A * z3 - z1 * M.D)
    have h2' := sq_nonneg_coh (M.B - z1 * M.C * z3)
    grind
  have hpos : (0 : Rat) < 4 * z1 * z3 * 1 :=
    Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by grind) h1) h3) (by grind)
  grind

/-- Headline flux theorem for one stack matrix: reflected plus
    transmitted is `1`, reflected below `1`, transmitted
    positive. Determinant `1` is the whole hypothesis. -/
theorem stack_flux_conservation (M : StackMatrix) (z1 z3 : Rat)
    (hdet : stackDet M = 1) (h1 : 0 < z1) (h3 : 0 < z3) :
    stackReflectedEnergy M z1 z3
        + stackTransmittedFlux M z1 z3 = 1
      ∧ stackReflectedEnergy M z1 z3 < 1
      ∧ 0 < stackTransmittedFlux M z1 z3 := by
  have hden := stackDenomSq_pos M z1 z3 hdet h1 h3
  have htrans : 0 < stackTransmittedFlux M z1 z3 := by
    unfold stackTransmittedFlux
    rw [Rat.lt_div_iff hden]
    have hprod : (0 : Rat) < 4 * z1 * z3 :=
      Rat.mul_pos (Rat.mul_pos (by grind) h1) h3
    grind
  have hsum : stackReflectedEnergy M z1 z3
      + stackTransmittedFlux M z1 z3 = 1 := by
    unfold stackReflectedEnergy stackTransmittedFlux
    have hid := stackDenomSq_eq M z1 z3
    rw [hdet] at hid; grind
  exact ⟨hsum, by grind, htrans⟩

/-- Reflected energy of a determinant-`1` stack is nonnegative. -/
theorem stackReflectedEnergy_nonneg (M : StackMatrix) (z1 z3 : Rat)
    (hdet : stackDet M = 1) (h1 : 0 < z1) (h3 : 0 < z3) :
    0 ≤ stackReflectedEnergy M z1 z3 := by
  have hden := stackDenomSq_pos M z1 z3 hdet h1 h3
  have hnn : (0 : Rat)
      ≤ (M.A * z3 - z1 * M.D) ^ 2 + (M.B - z1 * M.C * z3) ^ 2 := by
    have h1' := sq_nonneg_coh (M.A * z3 - z1 * M.D)
    have h2' := sq_nonneg_coh (M.B - z1 * M.C * z3)
    grind
  unfold stackReflectedEnergy
  exact div_nonneg_of_nonneg _ _ hnn hden

/-- Squared modulus of the reflected amplitude is the
    reflected energy fraction. -/
theorem stackReflect_normSq (M : StackMatrix) (z1 z3 : Rat)
    (hden : stackP M z1 z3 ^ 2 + stackQ M z1 z3 ^ 2 ≠ 0) :
    gratNormSq (stackReflect M z1 z3)
      = stackReflectedEnergy M z1 z3 := by
  unfold gratNormSq stackReflect stackReflectedEnergy; grind

/-- Transmitted amplitude flux `(z1 / z3) * |t|^2` is the
    transmitted flux fraction. -/
theorem stackTransmit_flux (M : StackMatrix) (z1 z3 : Rat)
    (h3 : z3 ≠ 0)
    (hden : stackP M z1 z3 ^ 2 + stackQ M z1 z3 ^ 2 ≠ 0) :
    (z1 / z3) * gratNormSq (stackTransmit M z1 z3)
      = stackTransmittedFlux M z1 z3 := by
  unfold gratNormSq stackTransmit stackTransmittedFlux; grind

/-- Amplitudes satisfy matching: `1 + r = (A + i B / z3) t`
    (pressure) and `(1 - r) / z1 = (D / z3 + i C) t` (flow),
    componentwise. Solutions, not ansätze. -/
theorem stack_matching (M : StackMatrix) (z1 z3 : Rat)
    (h1 : z1 ≠ 0) (h3 : z3 ≠ 0)
    (hden : stackP M z1 z3 ^ 2 + stackQ M z1 z3 ^ 2 ≠ 0) :
    (1 + (stackReflect M z1 z3).re
        = M.A * (stackTransmit M z1 z3).re
          - (M.B / z3) * (stackTransmit M z1 z3).im)
      ∧ ((stackReflect M z1 z3).im
        = M.A * (stackTransmit M z1 z3).im
          + (M.B / z3) * (stackTransmit M z1 z3).re)
      ∧ ((1 - (stackReflect M z1 z3).re) / z1
        = (M.D / z3) * (stackTransmit M z1 z3).re
          - M.C * (stackTransmit M z1 z3).im)
      ∧ (-(stackReflect M z1 z3).im / z1
        = (M.D / z3) * (stackTransmit M z1 z3).im
          + M.C * (stackTransmit M z1 z3).re) := by
  obtain ⟨a, b, c, d⟩ := M
  unfold stackReflect stackTransmit stackP stackQ at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- No layers: identity stack is the direct interface. -/
theorem stackId_energy (z1 z3 : Rat) (_h1 : 0 < z1) (_h3 : 0 < z3) :
    stackReflectedEnergy stackId z1 z3 = reflectedEnergy z1 z3
      ∧ stackTransmittedFlux stackId z1 z3
        = transmittedEnergy z1 z3 := by
  constructor
  · unfold stackReflectedEnergy stackId stackP stackQ
      reflectedEnergy reflect bounce; grind
  · unfold stackTransmittedFlux stackId stackP stackQ
    rw [transmittedEnergy_eq]; grind

/-- Negating the matrix changes no energy: half-wave layer
    (`c = -1`, `s = 0`) is the absentee layer. -/
theorem stackNeg_energy (M : StackMatrix) (z1 z3 : Rat) :
    stackReflectedEnergy (stackNeg M) z1 z3
        = stackReflectedEnergy M z1 z3
      ∧ stackTransmittedFlux (stackNeg M) z1 z3
        = stackTransmittedFlux M z1 z3 := by
  obtain ⟨a, b, c, d⟩ := M
  constructor
  · unfold stackReflectedEnergy stackNeg stackP stackQ; grind
  · unfold stackTransmittedFlux stackNeg stackP stackQ; grind

/-- Half-wave layer matrix is the negated identity. -/
theorem layerMatrix_half_wave (z : Rat) :
    layerMatrix ⟨z, -1, 0⟩ = stackNeg stackId := by
  simp only [layerMatrix, stackNeg, stackId, StackMatrix.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Reciprocity: reverse traversal between swapped outer
    impedances gives same reflected and transmitted energy. -/
theorem stack_reverse_energy (M : StackMatrix) (z1 z3 : Rat) :
    stackReflectedEnergy (stackReverse M) z3 z1
        = stackReflectedEnergy M z1 z3
      ∧ stackTransmittedFlux (stackReverse M) z3 z1
        = stackTransmittedFlux M z1 z3 := by
  obtain ⟨a, b, c, d⟩ := M
  constructor
  · unfold stackReflectedEnergy stackReverse stackP stackQ; grind
  · unfold stackTransmittedFlux stackReverse stackP stackQ; grind

/-- Scattering denominator of a single layer, factored. -/
theorem stackDenomSq_layer (z1 z2 z3 c s : Rat) (h2 : z2 ≠ 0) :
    stackP (layerMatrix ⟨z2, c, s⟩) z1 z3 ^ 2
        + stackQ (layerMatrix ⟨z2, c, s⟩) z1 z3 ^ 2
      = (s ^ 2 * (z2 ^ 2 + z1 * z3) ^ 2
          + c ^ 2 * (z2 ^ 2 * (z1 + z3) ^ 2)) / z2 ^ 2 := by
  unfold stackP stackQ layerMatrix; grind

/-- Phase denominator of a single layer, factored over the
    same quantities, via
    `1 - a * b = 2 (z2^2 + z1 z3) / ((z2 + z1) (z3 + z2))`. -/
theorem phaseDenom_layer (z1 z2 z3 c s : Rat)
    (h12 : z2 + z1 ≠ 0) (h23 : z3 + z2 ≠ 0)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    1 + reflect z1 z2 ^ 2 * reflect z2 z3 ^ 2
        + 2 * reflect z1 z2 * reflect z2 z3 * (2 * c ^ 2 - 1)
      = 4 * (s ^ 2 * (z2 ^ 2 + z1 * z3) ^ 2
            + c ^ 2 * (z2 ^ 2 * (z1 + z3) ^ 2))
          / ((z2 + z1) * (z3 + z2)) ^ 2 := by
  have h1ab : 1 - reflect z1 z2 * reflect z2 z3
      = 2 * (z2 ^ 2 + z1 * z3) / ((z2 + z1) * (z3 + z2)) := by
    apply eq_div_of_mul_eq _ _ _ (by grind)
    unfold reflect bounce; grind
  have hab : reflect z1 z2 * reflect z2 z3
      = (z2 - z1) * (z3 - z2) / ((z2 + z1) * (z3 + z2)) := by
    apply eq_div_of_mul_eq _ _ _ (by grind)
    unfold reflect bounce; grind
  have hkey : (z2 - z1) * (z3 - z2) * ((z2 + z1) * (z3 + z2))
      = z2 ^ 2 * (z1 + z3) ^ 2 - (z2 ^ 2 + z1 * z3) ^ 2 := by
    grind
  have hform : 1 + reflect z1 z2 ^ 2 * reflect z2 z3 ^ 2
      + 2 * reflect z1 z2 * reflect z2 z3 * (2 * c ^ 2 - 1)
      = (1 - reflect z1 z2 * reflect z2 z3) ^ 2
        + 4 * (reflect z1 z2 * reflect z2 z3) * c ^ 2 := by grind
  have hs2 : s ^ 2 = 1 - c ^ 2 := by grind
  have hE0 : (z2 + z1) * (z3 + z2) ≠ 0 := by grind
  rw [hform, h1ab, hab]
  generalize (z2 ^ 2 + z1 * z3) = U at hkey ⊢
  generalize c ^ 2 = W at hs2 ⊢
  generalize s ^ 2 = V at hs2 ⊢
  generalize z2 ^ 2 * (z1 + z3) ^ 2 = T at hkey ⊢
  generalize (z2 - z1) * (z3 - z2) = N at hkey ⊢
  generalize (z2 + z1) * (z3 + z2) = E at hkey hE0 ⊢
  have hE2 : E ^ 2 ≠ 0 := by grind
  clear h1ab hab hform h12 h23 hcs hE0
  apply eq_div_of_mul_eq _ _ _ hE2
  grind

/-- Product of the two face transmission fractions. -/
theorem layer_transmission_product (z1 z2 z3 : Rat)
    (h12 : z2 + z1 ≠ 0) (h23 : z3 + z2 ≠ 0) :
    (1 - reflect z1 z2 ^ 2) * (1 - reflect z2 z3 ^ 2)
      = 16 * z1 * z2 ^ 2 * z3
        / ((z2 + z1) * (z3 + z2)) ^ 2 := by
  have e1 : 1 - reflect z1 z2 ^ 2
      = 4 * z1 * z2 / (z2 + z1) ^ 2 := by
    apply eq_div_of_mul_eq _ _ _ (by grind)
    unfold reflect bounce; grind
  have e2 : 1 - reflect z2 z3 ^ 2
      = 4 * z2 * z3 / (z3 + z2) ^ 2 := by
    apply eq_div_of_mul_eq _ _ _ (by grind)
    unfold reflect bounce; grind
  rw [e1, e2]
  have hP : (z2 + z1) ^ 2 ≠ 0 := by grind
  have hQ : (z3 + z2) ^ 2 ≠ 0 := by grind
  have hErel : ((z2 + z1) * (z3 + z2)) ^ 2
      = (z2 + z1) ^ 2 * (z3 + z2) ^ 2 := by grind
  generalize ((z2 + z1) * (z3 + z2)) ^ 2 = E at hErel ⊢
  generalize (z2 + z1) ^ 2 = P at hP hErel ⊢
  generalize (z3 + z2) ^ 2 = Q at hQ hErel ⊢
  clear e1 e2 h12 h23
  grind

/-- One layer, two descriptions agree: matrix energy at phase
    `(c, s)` is closed-form layer energy at `2 * c^2 - 1 =
    cos (2δ)`, proved through transmitted flux. -/
theorem layerMatrix_energy (z1 z2 z3 c s : Rat)
    (h1 : 0 < z1) (h2 : 0 < z2) (h3 : 0 < z3)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    stackReflectedEnergy (layerMatrix ⟨z2, c, s⟩) z1 z3
      = layerReflectedEnergy z1 z2 z3 (2 * c ^ 2 - 1) := by
  have hdet : stackDet (layerMatrix ⟨z2, c, s⟩) = 1 := by
    rw [layerMatrix_det _ (by grind)]; exact hcs
  have hflux := (stack_flux_conservation _ z1 z3 hdet h1 h3).1
  have hlayer : layerReflectedEnergy z1 z2 z3 (2 * c ^ 2 - 1)
      + layerTransmittedEnergy z1 z2 z3 (2 * c ^ 2 - 1) = 1 :=
    (layer_energy_bounds z1 z2 z3 (2 * c ^ 2 - 1) h1 h2 h3 (by
      have hs2 : s ^ 2 = 1 - c ^ 2 := by grind
      have hnn := sq_nonneg_coh s
      have hc2 : c ^ 2 ≤ 1 := by grind
      have hnn2 := sq_nonneg_coh c
      rw [show (2 * c ^ 2 - 1) ^ 2
          = 1 - 4 * c ^ 2 * (1 - c ^ 2) by grind]
      have hprod : (0 : Rat) ≤ 4 * c ^ 2 * (1 - c ^ 2) :=
        Rat.mul_nonneg (Rat.mul_nonneg (by grind) hnn2) (by grind)
      grind)).2.2
  have htrans : stackTransmittedFlux (layerMatrix ⟨z2, c, s⟩) z1 z3
      = layerTransmittedEnergy z1 z2 z3 (2 * c ^ 2 - 1) := by
    have hdenSq := stackDenomSq_layer z1 z2 z3 c s (by grind)
    have hphaseDen := phaseDenom_layer z1 z2 z3 c s (by grind)
      (by grind) hcs
    have hnum := layer_transmission_product z1 z2 z3 (by grind)
      (by grind)
    have hS0 : (s ^ 2 * (z2 ^ 2 + z1 * z3) ^ 2
        + c ^ 2 * (z2 ^ 2 * (z1 + z3) ^ 2)) ≠ 0 := by
      have hpos := stackDenomSq_pos _ z1 z3 hdet h1 h3
      rw [hdenSq] at hpos
      by_cases hzero : (s ^ 2 * (z2 ^ 2 + z1 * z3) ^ 2
          + c ^ 2 * (z2 ^ 2 * (z1 + z3) ^ 2)) = 0
      · rw [hzero] at hpos; grind
      · exact hzero
    have hE0 : ((z2 + z1) * (z3 + z2)) ^ 2 ≠ 0 := by
      have hp : (0 : Rat) < (z2 + z1) * (z3 + z2) :=
        Rat.mul_pos (by grind) (by grind)
      rw [show ((z2 + z1) * (z3 + z2)) ^ 2
          = ((z2 + z1) * (z3 + z2))
            * ((z2 + z1) * (z3 + z2)) by grind]
      have hprod := Rat.mul_pos hp hp; grind
    unfold stackTransmittedFlux layerTransmittedEnergy
      phaseTransmittedEnergy
    rw [hdenSq, hphaseDen, hnum]
    generalize (s ^ 2 * (z2 ^ 2 + z1 * z3) ^ 2
      + c ^ 2 * (z2 ^ 2 * (z1 + z3) ^ 2)) = S at hS0 ⊢
    generalize ((z2 + z1) * (z3 + z2)) ^ 2 = E at hE0 ⊢
    have hz2 : z2 ≠ 0 := by grind
    clear hdet hflux hlayer hdenSq hphaseDen hnum hcs h1 h2 h3
    grind
  clear hdet hcs
  grind

/-- Quarter-wave antireflection in matrix form. -/
theorem quarter_wave_antireflection (z1 z2 z3 : Rat)
    (h1 : 0 < z1) (h2 : 0 < z2) (h3 : 0 < z3)
    (hm : z2 ^ 2 = z1 * z3) :
    stackReflectedEnergy (layerMatrix ⟨z2, 0, 1⟩) z1 z3 = 0 := by
  have h := layerMatrix_energy z1 z2 z3 0 1 h1 h2 h3 (by grind)
  rw [show (2 : Rat) * 0 ^ 2 - 1 = -1 by grind] at h
  rw [h]
  exact layer_quarter_wave_matched z1 z2 z3 h1 h2 h3 hm

/-- Headline: any finite stack of physical layers conserves
    flux exactly, never totally reflects, and always transmits
    some energy, whatever the impedances and phases. -/
theorem stackOf_flux_conservation (ls : List Layer) (z1 z3 : Rat)
    (h1 : 0 < z1) (h3 : 0 < z3)
    (hv : ∀ l ∈ ls, 0 < l.z ∧ l.c ^ 2 + l.s ^ 2 = 1) :
    stackReflectedEnergy (stackOf ls) z1 z3
        + stackTransmittedFlux (stackOf ls) z1 z3 = 1
      ∧ stackReflectedEnergy (stackOf ls) z1 z3 < 1
      ∧ 0 < stackTransmittedFlux (stackOf ls) z1 z3 := by
  have hdet : stackDet (stackOf ls) = 1 :=
    stackOf_det ls (fun l hl =>
      ⟨by have := (hv l hl).1; grind, (hv l hl).2⟩)
  exact stack_flux_conservation _ z1 z3 hdet h1 h3

end

end LeanPool.BounceInterface
