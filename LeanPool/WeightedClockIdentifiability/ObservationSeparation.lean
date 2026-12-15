/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# CXS61-06n LEAN1: exact two-amplitude observation separation

This file formalizes the scalar bridge in DRE8 §3, equations (8.3) and
(8.4), inherited by DRE9 §3. The increments `d = 1, 2` correspond to
physical multipliers `2, 3`. All coefficients and competitors are arbitrary
real numbers. Response denominator hypotheses make the rational observations
well-defined; unequal observed values make the extraction denominator nonzero.

This is not a proof of the determinant response representation, of the K4
finite-branch lemma, or of the global physical inverse.
-/

@[expose] public section

namespace CXS6106n.ObservationSeparation

noncomputable section

/-- Singleton normalized observation at increment `d`. -/
def singletonObservation (a b d : ℝ) : ℝ := (1 + b * d) / (1 + a * d)

/-- The denominator coefficient extracted by (8.3). -/
def singletonA (r s : ℝ) : ℝ := ((s - 1) / 2 - (r - 1)) / (r - s)

/-- The numerator coefficient extracted by (8.3). -/
def singletonB (r s : ℝ) : ℝ := r * (1 + singletonA r s) - 1

/-- Algebraic form of (8.3); the hypotheses are the two observation equations. -/
theorem singleton_equations_extract (a b r s : ℝ)
    (hr : r * (1 + a) = 1 + b)
    (hs : s * (1 + 2 * a) = 1 + 2 * b)
    (hne : r ≠ s) :
    a = singletonA r s ∧ b = singletonB r s := by
  have ha : a = singletonA r s := by
    unfold singletonA
    apply (eq_div_iff (sub_ne_zero.mpr hne)).2
    nlinarith [hr, hs]
  refine ⟨ha, ?_⟩
  unfold singletonB
  rw [← ha]
  linarith [hr]

/-- Exact singleton inversion, with denominators tied to the two observations. -/
theorem singleton_extract (a b r s : ℝ)
    (hden1 : 1 + a ≠ 0) (hden2 : 1 + 2 * a ≠ 0)
    (hr : singletonObservation a b 1 = r)
    (hs : singletonObservation a b 2 = s) (hne : r ≠ s) :
    a = singletonA r s ∧ b = singletonB r s := by
  have hr' : r * (1 + a) = 1 + b := by
    simp only [singletonObservation, mul_one] at hr
    exact ((div_eq_iff hden1).mp hr).symm
  have hs' : s * (1 + 2 * a) = 1 + 2 * b := by
    simp only [singletonObservation, mul_comm b 2, mul_comm a 2] at hs
    exact ((div_eq_iff hden2).mp hs).symm
  exact singleton_equations_extract a b r s hr' hs' hne

/-- Arbitrary real singleton competitors matching both observations agree. -/
theorem singleton_unique (a b a' b' r s : ℝ)
    (hden1 : 1 + a ≠ 0) (hden2 : 1 + 2 * a ≠ 0)
    (hden1' : 1 + a' ≠ 0) (hden2' : 1 + 2 * a' ≠ 0)
    (hr : singletonObservation a b 1 = r)
    (hs : singletonObservation a b 2 = s)
    (hr' : singletonObservation a' b' 1 = r)
    (hs' : singletonObservation a' b' 2 = s) (hne : r ≠ s) :
    a' = a ∧ b' = b := by
  obtain ⟨ha, hb⟩ := singleton_extract a b r s hden1 hden2 hr hs hne
  obtain ⟨ha', hb'⟩ := singleton_extract a' b' r s hden1' hden2' hr' hs' hne
  exact ⟨ha'.trans ha.symm, hb'.trans hb.symm⟩

/-- Pair denominator, where `A` is the sum of the two singleton diagonals. -/
def pairDenominator (A a₂ d : ℝ) : ℝ := 1 + A * d + a₂ * d ^ 2

/-- Pair normalized observation; `B` is the numerator diagonal sum. -/
def pairObservation (A B a₂ b₂ d : ℝ) : ℝ :=
  (1 + B * d + b₂ * d ^ 2) / pairDenominator A a₂ d

/-- The source's `h_d`, computed entirely from observations and diagonal sums. -/
def pairH (A B r d : ℝ) : ℝ := (r * (1 + A * d) - 1 - B * d) / d ^ 2

/-- The denominator principal minor extracted by (8.4). -/
def pairA (A B r s : ℝ) : ℝ := (pairH A B s 2 - pairH A B r 1) / (r - s)

/-- The numerator principal minor extracted by (8.4). -/
def pairB (A B r s : ℝ) : ℝ := pairH A B r 1 + r * pairA A B r s

/-- Algebraic pair inversion, from the actual two observation equations. -/
theorem pair_equations_extract (A B a₂ b₂ r s : ℝ)
    (hr : r * (1 + A + a₂) = 1 + B + b₂)
    (hs : s * (1 + 2 * A + 4 * a₂) = 1 + 2 * B + 4 * b₂)
    (hne : r ≠ s) :
    a₂ = pairA A B r s ∧ b₂ = pairB A B r s := by
  have hh1 : pairH A B r 1 = b₂ - r * a₂ := by
    unfold pairH
    norm_num
    nlinarith [hr]
  have hh2 : pairH A B s 2 = b₂ - s * a₂ := by
    unfold pairH
    norm_num
    nlinarith [hs]
  have ha : a₂ = pairA A B r s := by
    unfold pairA
    rw [hh1, hh2]
    apply (eq_div_iff (sub_ne_zero.mpr hne)).2
    ring
  refine ⟨ha, ?_⟩
  unfold pairB
  rw [hh1, ← ha]
  ring

/-- Exact (8.4), with explicit pair response denominators at increments 1, 2. -/
theorem pair_extract (A B a₂ b₂ r s : ℝ)
    (hden1 : pairDenominator A a₂ 1 ≠ 0)
    (hden2 : pairDenominator A a₂ 2 ≠ 0)
    (hr : pairObservation A B a₂ b₂ 1 = r)
    (hs : pairObservation A B a₂ b₂ 2 = s) (hne : r ≠ s) :
    a₂ = pairA A B r s ∧ b₂ = pairB A B r s := by
  have hr' : r * (1 + A + a₂) = 1 + B + b₂ := by
    have h := ((div_eq_iff hden1).mp hr).symm
    simpa [pairDenominator, pairObservation] using h
  have hs' : s * (1 + 2 * A + 4 * a₂) = 1 + 2 * B + 4 * b₂ := by
    have h := ((div_eq_iff hden2).mp hs).symm
    norm_num [pairDenominator, pairObservation] at h
    nlinarith [h]
  exact pair_equations_extract A B a₂ b₂ r s hr' hs' hne

/-- Arbitrary real pair competitors with the recovered diagonal sums agree. -/
theorem pair_unique (A B a₂ b₂ a₂' b₂' r s : ℝ)
    (hden1 : pairDenominator A a₂ 1 ≠ 0)
    (hden2 : pairDenominator A a₂ 2 ≠ 0)
    (hden1' : pairDenominator A a₂' 1 ≠ 0)
    (hden2' : pairDenominator A a₂' 2 ≠ 0)
    (hr : pairObservation A B a₂ b₂ 1 = r)
    (hs : pairObservation A B a₂ b₂ 2 = s)
    (hr' : pairObservation A B a₂' b₂' 1 = r)
    (hs' : pairObservation A B a₂' b₂' 2 = s) (hne : r ≠ s) :
    a₂' = a₂ ∧ b₂' = b₂ := by
  obtain ⟨ha, hb⟩ := pair_extract A B a₂ b₂ r s hden1 hden2 hr hs hne
  obtain ⟨ha', hb'⟩ := pair_extract A B a₂' b₂' r s hden1' hden2' hr' hs' hne
  exact ⟨ha'.trans ha.symm, hb'.trans hb.symm⟩

/-- The exact two-by-two principal determinant on the ordered indices `e,f`. -/
def principalMinor₂ {ι : Type*} (X : Matrix ι ι ℝ) (e f : ι) : ℝ :=
  X e e * X f f - X e f * X f e

/-- The actual two-by-two principal matrix, so no determinant is assumed. -/
def principalBlock {ι : Type*} (X : Matrix ι ι ℝ) (e f : ι) :
    Matrix (Fin 2) (Fin 2) ℝ := fun i j => X (![e, f] i) (![e, f] j)

theorem principalMinor₂_is_det {ι : Type*} (X : Matrix ι ι ℝ) (e f : ι) :
    principalMinor₂ X e f = Matrix.det (principalBlock X e f) := by
  simp [Matrix.det_fin_two, principalBlock, principalMinor₂]

/-- Data are normalized ratios at physical multipliers `2` and `3`. -/
structure ObservationTable (ι : Type*) where
  /-- The first singleton reading used in the separation equations. -/
  singleton1 : ι → ℝ
  /-- The second singleton reading used in the separation equations. -/
  singleton2 : ι → ℝ
  /-- The first pair reading used in the separation equations. -/
  pair1 : ι → ι → ℝ
  /-- The second pair reading used in the separation equations. -/
  pair2 : ι → ι → ℝ

/-- Exact observation equations plus finite response denominators.

Only allowed edge pairs are constrained. In the physical experiment `allowed`
is the set of distinct edge pairs sharing a selected cell. No cell isolation,
projection, positivity, or genericity of `X,Y` is assumed here.
-/
structure ValidTable {ι : Type*} (allowed : ι → ι → Prop)
    (data : ObservationTable ι) (X Y : Matrix ι ι ℝ) : Prop where
  singleton_den1 : ∀ e, 1 + X e e ≠ 0
  singleton_den2 : ∀ e, 1 + 2 * X e e ≠ 0
  singleton_obs1 : ∀ e, singletonObservation (X e e) (Y e e) 1 = data.singleton1 e
  singleton_obs2 : ∀ e, singletonObservation (X e e) (Y e e) 2 = data.singleton2 e
  pair_den1 : ∀ e f, allowed e f →
    pairDenominator (X e e + X f f) (principalMinor₂ X e f) 1 ≠ 0
  pair_den2 : ∀ e f, allowed e f →
    pairDenominator (X e e + X f f) (principalMinor₂ X e f) 2 ≠ 0
  pair_obs1 : ∀ e f, allowed e f →
    pairObservation (X e e + X f f) (Y e e + Y f f)
      (principalMinor₂ X e f) (principalMinor₂ Y e f) 1 = data.pair1 e f
  pair_obs2 : ∀ e f, allowed e f →
    pairObservation (X e e + X f f) (Y e e + Y f f)
      (principalMinor₂ X e f) (principalMinor₂ Y e f) 2 = data.pair2 e f

/-- Nonflat hypotheses are conditions on the observed table itself. -/
structure NonflatTable {ι : Type*} (allowed : ι → ι → Prop)
    (data : ObservationTable ι) : Prop where
  singleton : ∀ e, data.singleton1 e ≠ data.singleton2 e
  pair : ∀ e f, allowed e f → data.pair1 e f ≠ data.pair2 e f

/-- The diagonal coefficient of `A` extracted from the readings. -/
def extractedDiagonalA {ι : Type*} (data : ObservationTable ι) (e : ι) : ℝ :=
  singletonA (data.singleton1 e) (data.singleton2 e)

/-- The diagonal coefficient of `B` extracted from the readings. -/
def extractedDiagonalB {ι : Type*} (data : ObservationTable ι) (e : ι) : ℝ :=
  singletonB (data.singleton1 e) (data.singleton2 e)

/-- The principal minor of `A` extracted from the readings. -/
def extractedMinorA {ι : Type*} (data : ObservationTable ι) (e f : ι) : ℝ :=
  pairA (extractedDiagonalA data e + extractedDiagonalA data f)
    (extractedDiagonalB data e + extractedDiagonalB data f) (data.pair1 e f) (data.pair2 e f)

/-- The principal minor of `B` extracted from the readings. -/
def extractedMinorB {ι : Type*} (data : ObservationTable ι) (e f : ι) : ℝ :=
  pairB (extractedDiagonalA data e + extractedDiagonalA data f)
    (extractedDiagonalB data e + extractedDiagonalB data f) (data.pair1 e f) (data.pair2 e f)

/-- The pair product in `A` extracted from the readings. -/
def extractedProductA {ι : Type*} (data : ObservationTable ι) (e f : ι) : ℝ :=
  extractedDiagonalA data e * extractedDiagonalA data f - extractedMinorA data e f

/-- The pair product in `B` extracted from the readings. -/
def extractedProductB {ι : Type*} (data : ObservationTable ι) (e f : ι) : ℝ :=
  extractedDiagonalB data e * extractedDiagonalB data f - extractedMinorB data e f

/-- Exact observation-to-invariant extraction, including the off-diagonal
products. The matrix entries are arbitrary real numbers, and the index set
need not be finite. All right-hand sides are computed from the observed table.
-/
theorem table_extract {ι : Type*} (allowed : ι → ι → Prop)
    (data : ObservationTable ι) (X Y : Matrix ι ι ℝ)
    (hvalid : ValidTable allowed data X Y) (hflat : NonflatTable allowed data) :
    (∀ e, X e e = extractedDiagonalA data e ∧ Y e e = extractedDiagonalB data e) ∧
    (∀ e f, allowed e f →
      principalMinor₂ X e f = extractedMinorA data e f ∧
      principalMinor₂ Y e f = extractedMinorB data e f ∧
      X e f * X f e = extractedProductA data e f ∧
      Y e f * Y f e = extractedProductB data e f) := by
  have hdiag : ∀ e, X e e = extractedDiagonalA data e ∧
      Y e e = extractedDiagonalB data e := by
    intro e
    exact singleton_extract (X e e) (Y e e) (data.singleton1 e) (data.singleton2 e)
      (hvalid.singleton_den1 e) (hvalid.singleton_den2 e)
      (hvalid.singleton_obs1 e) (hvalid.singleton_obs2 e) (hflat.singleton e)
  refine ⟨hdiag, ?_⟩
  intro e f hef
  obtain ⟨heA, heB⟩ := hdiag e
  obtain ⟨hfA, hfB⟩ := hdiag f
  have hminor : principalMinor₂ X e f = extractedMinorA data e f ∧
      principalMinor₂ Y e f = extractedMinorB data e f := by
    have hp := pair_extract (X e e + X f f) (Y e e + Y f f)
      (principalMinor₂ X e f) (principalMinor₂ Y e f) (data.pair1 e f) (data.pair2 e f)
      (hvalid.pair_den1 e f hef) (hvalid.pair_den2 e f hef)
      (hvalid.pair_obs1 e f hef) (hvalid.pair_obs2 e f hef) (hflat.pair e f hef)
    rw [heA, hfA, heB, hfB] at hp
    exact hp
  refine ⟨hminor.1, hminor.2, ?_, ?_⟩
  · calc
      X e f * X f e = X e e * X f f - principalMinor₂ X e f := by
        unfold principalMinor₂
        ring
      _ = extractedProductA data e f := by
        rw [heA, hfA, hminor.1]
        rfl
  · calc
      Y e f * Y f e = Y e e * Y f f - principalMinor₂ Y e f := by
        unfold principalMinor₂
        ring
      _ = extractedProductB data e f := by
        rw [heB, hfB, hminor.2]
        rfl

/-- Same two-amplitude table determines all diagonals, all allowed order-two
principal minors, and all allowed off-diagonal products against arbitrary real
competitors. A competitor needs only the observation equations and finite
response denominators. No coefficient equality or competitor genericity is
an input hypothesis.
-/
theorem table_unique {ι : Type*} (allowed : ι → ι → Prop)
    (data : ObservationTable ι) (X Y X' Y' : Matrix ι ι ℝ)
    (hvalid : ValidTable allowed data X Y)
    (hvalid' : ValidTable allowed data X' Y') (hflat : NonflatTable allowed data) :
    (∀ e, X' e e = X e e ∧ Y' e e = Y e e) ∧
    (∀ e f, allowed e f →
      principalMinor₂ X' e f = principalMinor₂ X e f ∧
      principalMinor₂ Y' e f = principalMinor₂ Y e f ∧
      X' e f * X' f e = X e f * X f e ∧
      Y' e f * Y' f e = Y e f * Y f e) := by
  obtain ⟨hdiag, hpair⟩ := table_extract allowed data X Y hvalid hflat
  obtain ⟨hdiag', hpair'⟩ := table_extract allowed data X' Y' hvalid' hflat
  constructor
  · intro e
    exact ⟨(hdiag' e).1.trans (hdiag e).1.symm, (hdiag' e).2.trans (hdiag e).2.symm⟩
  · intro e f hef
    obtain ⟨ha, hb, hpA, hpB⟩ := hpair e f hef
    obtain ⟨ha', hb', hpA', hpB'⟩ := hpair' e f hef
    exact ⟨ha'.trans ha.symm, hb'.trans hb.symm, hpA'.trans hpA.symm, hpB'.trans hpB.symm⟩


end

end CXS6106n.ObservationSeparation
