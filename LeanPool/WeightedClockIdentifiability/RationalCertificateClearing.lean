/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.PositiveGenericSet

/-! Explicit denominator clearing for finite rational certificates over real
rate variables. Every inversion contributes a safety factor; safety is exactly
recursive validity of the expression. Separate possibly boundary witnesses
certify a simultaneous nonempty open positive locus. -/

@[expose] public section

namespace CXS6106n.RationalCertificateClearing
noncomputable section

/-- The polynomial representation used to clear rational denominators. -/
abbrev Polynomial (σ : Type*) := MvPolynomial σ ℝ

/-- Rational expressions over polynomial leaves, with explicit inversion nodes. -/
inductive RationalExpression (σ : Type*) where
  | polynomial : Polynomial σ → RationalExpression σ
  | neg : RationalExpression σ → RationalExpression σ
  | add : RationalExpression σ → RationalExpression σ → RationalExpression σ
  | mul : RationalExpression σ → RationalExpression σ → RationalExpression σ
  | inv : RationalExpression σ → RationalExpression σ

/-- A polynomial fraction with a guard for the intermediate inversions. -/
structure ClearedExpression (σ : Type*) where
  /-- The numerator in the rational certificate. -/
  numerator : Polynomial σ
  /-- The denominator in the rational certificate. -/
  denominator : Polynomial σ
  /-- The polynomial guard whose nonvanishing validates every inversion. -/
  safety : Polynomial σ

namespace RationalExpression
variable {σ : Type*}

/-- Evaluation of the rational certificate at an assignment of variables. -/
def evaluate (x : σ → ℝ) : RationalExpression σ → ℝ
  | polynomial P => MvPolynomial.eval x P
  | neg a => -a.evaluate x
  | add a b => a.evaluate x + b.evaluate x
  | mul a b => a.evaluate x * b.evaluate x
  | inv a => (a.evaluate x)⁻¹

/-- Every used division has a nonzero operand. Polynomial leaves need no guard. -/
def ValidAt (x : σ → ℝ) : RationalExpression σ → Prop
  | polynomial _ => True
  | neg a => a.ValidAt x
  | add a b => a.ValidAt x ∧ b.ValidAt x
  | mul a b => a.ValidAt x ∧ b.ValidAt x
  | inv a => a.ValidAt x ∧ a.evaluate x ≠ 0

/-- Compute the polynomial numerator, denominator, and safety guard. -/
def clear : RationalExpression σ → ClearedExpression σ
  | polynomial P => ⟨P,1,1⟩
  | neg a => ⟨-a.clear.numerator,a.clear.denominator,a.clear.safety⟩
  | add a b => ⟨a.clear.numerator * b.clear.denominator +
      b.clear.numerator * a.clear.denominator,
      a.clear.denominator * b.clear.denominator,a.clear.safety * b.clear.safety⟩
  | mul a b => ⟨a.clear.numerator * b.clear.numerator,
      a.clear.denominator * b.clear.denominator,a.clear.safety * b.clear.safety⟩
  | inv a => ⟨a.clear.denominator,a.clear.numerator,
      a.clear.safety * a.clear.numerator⟩

/-- Subtraction of rational certificates by combining their numerators and denominators. -/
def sub (a b : RationalExpression σ) : RationalExpression σ := add a (neg b)
/-- Division of rational certificates with the resulting denominator condition. -/
def div (a b : RationalExpression σ) : RationalExpression σ := mul a (inv b)

/-- Explicit safety implies validity of every division, nonzero final
polynomial denominator, and the actual represented value formula. -/
theorem clear_spec (e : RationalExpression σ) (x : σ → ℝ)
    (hs : MvPolynomial.eval x e.clear.safety ≠ 0) :
    e.ValidAt x ∧ MvPolynomial.eval x e.clear.denominator ≠ 0 ∧
      e.evaluate x = MvPolynomial.eval x e.clear.numerator /
        MvPolynomial.eval x e.clear.denominator := by
  induction e with
  | polynomial P => simp [clear, ValidAt, evaluate]
  | neg a ih =>
    obtain ⟨hv,hd,he⟩ := ih hs
    refine ⟨hv,hd,?_⟩
    change -a.evaluate x = MvPolynomial.eval x (-a.clear.numerator) /
      MvPolynomial.eval x a.clear.denominator
    rw [map_neg,he,neg_div]
  | add a b ia ib =>
    have hm : MvPolynomial.eval x a.clear.safety *
        MvPolynomial.eval x b.clear.safety ≠ 0 := by simpa [clear] using hs
    obtain ⟨hsa,hsb⟩ := mul_ne_zero_iff.mp hm
    obtain ⟨hva,hda,hea⟩ := ia hsa
    obtain ⟨hvb,hdb,heb⟩ := ib hsb
    refine ⟨⟨hva,hvb⟩,by simpa [clear] using mul_ne_zero hda hdb,?_⟩
    simp only [evaluate, clear, map_add, map_mul, hea, heb]
    field_simp
  | mul a b ia ib =>
    have hm : MvPolynomial.eval x a.clear.safety *
        MvPolynomial.eval x b.clear.safety ≠ 0 := by simpa [clear] using hs
    obtain ⟨hsa,hsb⟩ := mul_ne_zero_iff.mp hm
    obtain ⟨hva,hda,hea⟩ := ia hsa
    obtain ⟨hvb,hdb,heb⟩ := ib hsb
    refine ⟨⟨hva,hvb⟩,by simpa [clear] using mul_ne_zero hda hdb,?_⟩
    simp only [evaluate, clear, map_mul, hea, heb]
    exact (mul_div_mul_comm _ _ _ _).symm
  | inv a ih =>
    have hm : MvPolynomial.eval x a.clear.safety *
        MvPolynomial.eval x a.clear.numerator ≠ 0 := by simpa [clear] using hs
    obtain ⟨hsa,hna⟩ := mul_ne_zero_iff.mp hm
    obtain ⟨hva,hda,hea⟩ := ih hsa
    refine ⟨⟨hva,?_⟩,hna,?_⟩
    · rw [hea]
      exact div_ne_zero hna hda
    · simp [evaluate, clear, hea]

/-- Actual recursive validity establishes the polynomial safety guard without
expanding its potentially large factors. -/
theorem validAt_safety (e : RationalExpression σ) (x : σ → ℝ)
    (hv : e.ValidAt x) : MvPolynomial.eval x e.clear.safety ≠ 0 := by
  induction e with
  | polynomial P => simp [clear]
  | neg a ih => exact ih hv
  | add a b ia ib =>
    simpa [clear] using mul_ne_zero (ia hv.1) (ib hv.2)
  | mul a b ia ib =>
    simpa [clear] using mul_ne_zero (ia hv.1) (ib hv.2)
  | inv a ih =>
    have hsa := ih hv.1
    have hea := (clear_spec a x hsa).2.2
    have hna : MvPolynomial.eval x a.clear.numerator ≠ 0 := by
      intro hz
      apply hv.2
      rw [hea,hz,zero_div]
    simpa [clear] using mul_ne_zero hsa hna

theorem safety_iff_validAt (e : RationalExpression σ) (x : σ → ℝ) :
    MvPolynomial.eval x e.clear.safety ≠ 0 ↔ e.ValidAt x :=
  ⟨fun h => (clear_spec e x h).1, validAt_safety e x⟩

/-- The factor used for simultaneous polynomial nonvanishing contains all
safety guards together with the expression's cleared numerator. -/
def clearedFactor (e : RationalExpression σ) : Polynomial σ :=
  e.clear.safety * e.clear.numerator

theorem clearedFactor_eval_ne_zero_iff (e : RationalExpression σ) (x : σ → ℝ) :
    MvPolynomial.eval x e.clearedFactor ≠ 0 ↔
      MvPolynomial.eval x e.clear.safety ≠ 0 ∧ e.evaluate x ≠ 0 := by
  rw [clearedFactor, map_mul, mul_ne_zero_iff]
  constructor
  · rintro ⟨hs,hn⟩
    refine ⟨hs,?_⟩
    obtain ⟨_,hd,he⟩ := clear_spec e x hs
    rw [he]
    exact div_ne_zero hn hd
  · rintro ⟨hs,he⟩
    refine ⟨hs,?_⟩
    intro hn
    apply he
    rw [(clear_spec e x hs).2.2,hn,zero_div]

theorem clearedFactor_nonzero_of_witness (e : RationalExpression σ)
    (hw : ∃ x : σ → ℝ, MvPolynomial.eval x e.clear.safety ≠ 0 ∧ e.evaluate x ≠ 0) :
    e.clearedFactor ≠ 0 := by
  obtain ⟨x,hx⟩ := hw
  have h := (clearedFactor_eval_ne_zero_iff e x).mpr hx
  intro hz
  apply h
  simp [hz]

theorem clearedFactor_nonzero_of_valid_witness (e : RationalExpression σ)
    (hw : ∃ x : σ → ℝ, e.ValidAt x ∧ e.evaluate x ≠ 0) : e.clearedFactor ≠ 0 := by
  apply clearedFactor_nonzero_of_witness
  obtain ⟨x,hv,he⟩ := hw
  exact ⟨x,validAt_safety e x hv,he⟩

end RationalExpression

variable {σ ι : Type*}

/-- Actual positive assignments where every expression is safe and nonzero. -/
def positiveLocus (expressions : ι → RationalExpression σ) : Set (σ → ℝ) :=
  {x | (∀ j, 0 < x j) ∧ ∀ i,
    MvPolynomial.eval x (expressions i).clear.safety ≠ 0 ∧
      (expressions i).evaluate x ≠ 0}

/-- The positive locus is exactly the actual semantic validity/nonzero locus. -/
theorem positiveLocus_mem_iff (expressions : ι → RationalExpression σ) (x : σ → ℝ) :
    x ∈ positiveLocus expressions ↔ (∀ j, 0 < x j) ∧
      ∀ i, (expressions i).ValidAt x ∧ (expressions i).evaluate x ≠ 0 := by
  simp only [positiveLocus, Set.mem_ofPred_eq, RationalExpression.safety_iff_validAt]

/-- Every point in the positive locus has nonzero final denominators and the
actual cofactor formula for every expression, in addition to semantic validity. -/
theorem positiveLocus_clear_spec (expressions : ι → RationalExpression σ)
    (x : σ → ℝ) (hx : x ∈ positiveLocus expressions) (i : ι) :
    (expressions i).ValidAt x ∧
    MvPolynomial.eval x (expressions i).clear.denominator ≠ 0 ∧
    (expressions i).evaluate x =
      MvPolynomial.eval x (expressions i).clear.numerator /
        MvPolynomial.eval x (expressions i).clear.denominator :=
  RationalExpression.clear_spec _ _ (hx.2 i).1

theorem positiveLocus_eq_polynomial_locus
    (expressions : ι → RationalExpression σ) :
    positiveLocus expressions = PositiveGenericSet.positiveGoodSet
      (fun i => (expressions i).clearedFactor) := by
  ext x
  simp only [positiveLocus, PositiveGenericSet.positiveGoodSet, Set.mem_ofPred_eq,
    RationalExpression.clearedFactor_eval_ne_zero_iff]

/-- Separate arbitrary real (possibly boundary) witnesses give a nonempty
Euclidean open locus of strictly positive assignments with all expressions
nonzero and every used division valid. No simultaneous witness is assumed. -/
theorem nonempty_open_positive_locus [Finite σ] [Finite ι]
    (expressions : ι → RationalExpression σ)
    (hw : ∀ i, ∃ x : σ → ℝ,
      MvPolynomial.eval x (expressions i).clear.safety ≠ 0 ∧
        (expressions i).evaluate x ≠ 0) :
    IsOpen (positiveLocus expressions) ∧ (positiveLocus expressions).Nonempty := by
  rw [positiveLocus_eq_polynomial_locus]
  apply PositiveGenericSet.nonempty_open_positive_locus
  intro i
  obtain ⟨x,hx⟩ := hw i
  exact ⟨x,(RationalExpression.clearedFactor_eval_ne_zero_iff _ _).mpr hx⟩

/-- The same conclusion can be supplied with semantic validity guards instead
of explicitly evaluating cleared safety polynomials at the witnesses. -/
theorem nonempty_open_positive_locus_of_valid [Finite σ] [Finite ι]
    (expressions : ι → RationalExpression σ)
    (hw : ∀ i, ∃ x : σ → ℝ,
      (expressions i).ValidAt x ∧ (expressions i).evaluate x ≠ 0) :
    IsOpen (positiveLocus expressions) ∧ (positiveLocus expressions).Nonempty := by
  apply nonempty_open_positive_locus
  intro i
  obtain ⟨x,hv,he⟩ := hw i
  exact ⟨x,RationalExpression.validAt_safety _ _ hv,he⟩

end
end CXS6106n.RationalCertificateClearing
