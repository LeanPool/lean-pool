/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.FlenstedJensen.RepresentationDefs

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Theta correspondence of discrete series for real unitary dual pairs; joint harmonics
(known result; see Lib.DiscreteSeries.Theta.LocalThetaCorrespondence).

This file: Oscillator actions on Fock polynomials, matched parameters, joint harmonics. -/

@[expose] public section

namespace GRH

noncomputable section


open Matrix Fintype MvPolynomial Sgn Finset GlModule
variable {R C ι : Type} [Fintype R] [Fintype C] [Fintype ι] (σ : ℤˣ) (ε : R → ℤˣ) (ε' : C → ℤˣ)

omit [Fintype R] in
lemma canonical_commutation η (a b : R) P : raiseOp η a (raiseOp η b P) =
  raiseOp η b (raiseOp η a P) ∧ lowerOp η a (lowerOp η b P) = lowerOp η b (lowerOp η a P) ∧
  lowerOp η a (raiseOp η b P) = raiseOp η b (lowerOp η a P) + ite (a = b) P 0 := by
  aesop (add simp [raiseOp, lowerOp, _root_.GRH.pderiv_comm, mul_left_comm])

/-- For a sign σ, sign vectors ε, ε' and an index pair (r,c), the sign σ ε_r ε'_c. -/
def pairSign i := σ * ε (Prod.fst i) * ε' i.2

/-- The data of a dual pair with signs ε, ε' in Fock space: a sign σ, integers γ, γ', and a
bijection naming the variable X_rc of row r and column c. -/
structure FockDualPair (ε : R → ℤˣ) (ε' : C → ℤˣ) ι where
  /-- The common sign multiplying the row and column signs in the Fock model. -/
  σ : ℤˣ
  /-- The determinant twist of the row action. -/
  γ : ℤ
  /-- The determinant twist of the column action. -/
  γ' : ℤ
  /-- The labels of the polynomial variables, indexed by row and column. -/
  varEquiv : R × C ≃ ι

/-- The dual pair data with sign σ = 1, integers γ and γ' + |R|, and variables indexed by R × C
itself. -/
abbrev FockDualPair.std γ γ' := (⟨1, γ, γ' + card R, .refl _⟩ : FockDualPair ε ε' _)

variable {ε ε'} (T : FockDualPair ε ε' ι) (l : HCParam ε) (l' : HCParam ε') (Φ : MvPolynomial ι ℂ)

namespace FockDualPair

/-- The dual pair data with rows and columns exchanged: sign −σ, integers γ', γ in this order,
and the same variables. -/
abbrev swap : FockDualPair ε' ε ι := ⟨-T.σ, T.γ', T.γ, .trans (.prodComm ..) T.varEquiv⟩

omit [Fintype R] [Fintype C] [Fintype ι] in
lemma swap_swap : T.swap.swap = T := by simp [swap]; rfl

/-- The sign σ ε_r ε'_c of the variable X_rc. -/
abbrev varSign := pairSign T.σ ε ε'

/-- The signs of the variables as a function on ι: the variable named by (r, c) has sign σ ε_r
ε'_c. -/
@[simp] abbrev η := T.varSign ∘ T.varEquiv.symm

/-- The weight of the vacuum on a row of sign s: γ minus the number of columns c with σ s ε'_c =
−1. -/
def vacuumWeight s := T.γ - #{c | T.σ * s * ε' c ≠ 1}

/-- The entry Λ_r of the lowest K-type for l = 2λ minus the weight of the vacuum on a row of
sign ε_r. -/
abbrev relWeight r := l.lowestKType r - T.vacuumWeight (ε r)

/-- The integer l_r − 2γ + |C|; for l = 2λ it is twice the centred parameter λ_r − γ + |C|/2. -/
@[simp] abbrev centredParam r := l r - 2 * T.γ + card C

attribute [local simp] add_mul mul_add ite_and mul_assoc glOp single_apply

omit [Fintype ι] in
private theorem glOp_commutator (η : ι → ℤˣ) (i j k m : ι) :
    glOp η i j * glOp η k m - glOp η k m * glOp η i j =
      (if j = k then glOp η i m else 0) - if i = m then glOp η k j else 0 := by
  refine LinearMap.ext fun P ↦ ?_
  have ordered (a b c d : ι) : glOp η a b (glOp η c d P) =
      raiseOp η a (raiseOp η c (lowerOp η b (lowerOp η d P))) +
        if b = c then glOp η a d P else 0 := by
    simp only [glOp, mul_apply_eq_comp, (canonical_commutation η b c (lowerOp η d P)).2.2,
      map_add, apply_ite (raiseOp η a), map_zero]
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, ordered, ordered,
    (canonical_commutation η i k _).1, (canonical_commutation η j m _).2.1,
    add_sub_add_left_eq_sub]
  simp [DFunLike.ite_apply, eq_comm]

/-- The operator by which the matrix unit `E a b` of `gl R` acts on the rows of the variables
`varEquiv (r, c)`: it is `s • ∑ c, glOp η (varEquiv (a, c)) (varEquiv (b, c)) + γ δ_ab`, where
`s = 1` if `ε a = ε b` and `s = σ` otherwise. -/
abbrev oscRowsUnit (a b : R) : Module.End ℂ (MvPolynomial ι ℂ) :=
  (if ε a = ε b then 1 else T.σ : ℂ) •
      ∑ c : C, glOp T.η (T.varEquiv (a, c)) (T.varEquiv (b, c)) +
    if a = b then ↑T.γ else 0

omit [Fintype R] [Fintype ι] in
/-- The sums over the columns `x` of the operators `glOp` between the variables `(a, x)` and
`(b, x)` satisfy the commutation rule of the matrix units `E a b` of `gl R`. Here `T.varEquiv` names
the variables, `T.η` gives their signs, and `glOp η i j` raises in `i` after lowering in
`j`. -/
private theorem sum_glOp_commutator (a b c d : R) :
    (∑ x : C, glOp T.η (T.varEquiv (a, x)) (T.varEquiv (b, x))) *
          ∑ x : C, glOp T.η (T.varEquiv (c, x)) (T.varEquiv (d, x)) -
        (∑ x : C, glOp T.η (T.varEquiv (c, x)) (T.varEquiv (d, x))) *
          ∑ x : C, glOp T.η (T.varEquiv (a, x)) (T.varEquiv (b, x)) =
      (if b = c then ∑ x : C, glOp T.η (T.varEquiv (a, x)) (T.varEquiv (d, x)) else 0) -
        if a = d then ∑ x : C, glOp T.η (T.varEquiv (c, x)) (T.varEquiv (b, x)) else 0 := by
  classical
  rw [Fintype.sum_mul_sum, Fintype.sum_mul_sum, sum_comm]
  simp only [← sum_sub_distrib, glOp_commutator]
  -- Only the pairs of equal columns contribute.
  simp [ite_and]

/-- For a sign `σ`, the factor that is `1` if `s = t` and `σ` if not is multiplicative along three
signs `s`, `t`, `u`. -/
private theorem ite_units_eq_mul_ite_units_eq (σ s t u : ℤˣ) :
    (if s = t then 1 else σ : ℂ) * (if t = u then 1 else σ : ℂ) =
      (if s = u then 1 else σ : ℂ) := by
  -- There are only two signs, so this is a check of cases.
  rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or s with rfl | rfl <;>
    rcases Int.units_eq_one_or t with rfl | rfl <;> rcases Int.units_eq_one_or u with rfl | rfl <;>
    simp

omit [Fintype R] [Fintype ι] in
/-- The operators `oscRowsUnit a b`, by which the matrix units of `gl R` act on the rows, satisfy
the commutation rule `[E a b, E c d] = δ_bc E a d - δ_ad E c b`. -/
private theorem oscRowsUnit_commutator (a b c d : R) :
    T.oscRowsUnit a b * T.oscRowsUnit c d - T.oscRowsUnit c d * T.oscRowsUnit a b =
      (if b = c then T.oscRowsUnit a d else 0) - if a = d then T.oscRowsUnit c b else 0 := by
  -- The sums over the columns satisfy the rule, the signs multiply as the rule needs, and the
  -- scalar terms are central.
  let sign (p q : R) : ℂ := if ε p = ε q then 1 else T.σ
  let rowSum (p q : R) : Module.End ℂ (MvPolynomial ι ℂ) :=
    ∑ x : C, glOp T.η (T.varEquiv (p, x)) (T.varEquiv (q, x))
  have h_unit (p q : R) :
      T.oscRowsUnit p q = sign p q • rowSum p q + (if p = q then (T.γ : ℂ) else 0) • 1 := by
    simp [oscRowsUnit, sign, rowSum, Int.cast_smul_eq_zsmul]
  have h_sign_self (p : R) : sign p p = 1 := ite_eq_left rfl
  have h_sign (p q r : R) : sign p q * sign q r = sign p r :=
    ite_units_eq_mul_ite_units_eq T.σ (ε p) (ε q) (ε r)
  have h_central : T.oscRowsUnit a b * T.oscRowsUnit c d - T.oscRowsUnit c d * T.oscRowsUnit a b =
      (sign a b * sign c d) • (rowSum a b * rowSum c d - rowSum c d * rowSum a b) := by
    simp only [h_unit, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  rw [h_central, T.sum_glOp_commutator, h_unit, h_unit]
  by_cases hbc : b = c <;> by_cases had : a = d <;>
    simp [rowSum, hbc, had, h_sign, h_sign_self, smul_sub, eq_comm, mul_comm (sign d b)]

/-- The commutation rule `[x E a b, y E c d] = x y (δ_bc E a d - δ_ad E c b)` for multiples of two
matrix units in `Matrix R R ℂ`. -/
private theorem single_mul_single_sub_single_mul_single (a b c d : R) (x y : ℂ) :
    Matrix.single a b x * Matrix.single c d y - Matrix.single c d y * Matrix.single a b x =
      (if b = c then Matrix.single a d (x * y) else 0) -
        if a = d then Matrix.single c b (x * y) else 0 := by
  by_cases hbc : b = c <;> by_cases had : a = d <;>
    simp [hbc, had, Ne.symm, mul_comm y x]

/-- The oscillator action of `gl R` on the rows of the variables `varEquiv (r, c)`: the linear
map that sends the matrix unit `E a b` to `oscRowsUnit a b`. For `σ = -1` its noncompact part
changes sign. -/
def oscRows : GlModule R (MvPolynomial ι ℂ) where
  ρ := liftLinear ℂ fun a b : R ↦ LinearMap.id.smulRight (T.oscRowsUnit a b)
  map_bracket X Y := by
    -- Both sides are additive in `X` and in `Y`, so it suffices to treat multiples of matrix units.
    induction X using Matrix.induction_on' with
    | h_zero => simp
    | h_add X X' hX hX' => simp only [add_mul, mul_add, map_add, add_sub_add_comm, hX, hX']
    | h_std_basis a b x =>
      induction Y using Matrix.induction_on' with
      | h_zero => simp
      | h_add Y Y' hY hY' => simp only [add_mul, mul_add, map_add, add_sub_add_comm, hY, hY']
      | h_std_basis c d y =>
        have commutator :
            (x • T.oscRowsUnit a b) * (y • T.oscRowsUnit c d) -
                (y • T.oscRowsUnit c d) * (x • T.oscRowsUnit a b) =
              (if b = c then (x * y) • T.oscRowsUnit a d else 0) -
                if a = d then (x * y) • T.oscRowsUnit c b else 0 := by
          rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm y x, ← smul_sub,
            oscRowsUnit_commutator, smul_sub, smul_ite_zero, smul_ite_zero]
        rw [single_mul_single_sub_single_mul_single, map_sub, apply_ite (liftLinear ℂ _),
          apply_ite (liftLinear ℂ _)]
        simpa using commutator.symm


/-- The operator Σ A_(a,c)B_(b,c) over the columns c where X_ac has sign −1; for ε_a ≠ ε_b it is
the Laplacian −Σ ∂_ac∂_bc. -/
def fockLaplacian a b := ∑ c with T.varSign (a, c) = -1,
  glOp T.η (T.varEquiv (a, c)) (T.varEquiv (b, c))

/-- The polarisation Σ X_ac ∂Φ/∂X_bc of the polynomial Φ, summed over the columns c where X_bc
has sign s. -/
def polarisation a b s := ∑ c with T.varSign (b, c) = s,
  X (T.varEquiv (a, c)) * Φ.pderiv (T.varEquiv (b, c))

/-- Row r and column c are matched: ξ = l_r − 2γ + |C| equals −(l'_c − 2γ' + |R|), and σ ε_r
ε'_c ξ exceeds the absolute value of |R| − |C|. -/
abbrev IsMatchedPair r c := T.centredParam l r = -T.swap.centredParam l' c ∧
  |(card R - card C : ℤ)| < T.varSign (r, c) * T.centredParam l r

/-- Φ is harmonic for the row group: ∂_ac∂_bc Φ = 0 whenever ε_a ≠ ε_b, so no monomial has
variables of opposite signs in one column. -/
def IsHarmonic := ∀ a b c, ε a ≠ ε b → (Φ.pderiv (T.varEquiv (b, c))).pderiv (T.varEquiv (a, c)) = 0

/-- Φ is killed by the Laplacians of the row group: for ε_a ≠ ε_b, Σ ∂_ac∂_bc Φ = 0, summed over
the columns c where X_ac has sign −1. -/
def IsRowHarmonic := ∀ a b, ε a ≠ ε b → T.fockLaplacian a b Φ = 0

/-- The polynomial Φ is nonzero, killed by the row and column Laplacians
(`FockDualPair.IsRowHarmonic`), K-highest of weight Λ for l, and killed by the compact raising
column operators for l'. -/
def IsPreJointHarmonic := Φ ≠ 0 ∧ T.swap.oscRows.IsCompactPrimitive l' Φ ∧ T.IsRowHarmonic Φ ∧
  l.IsKHighest T.oscRows l.lowestKType Φ ∧ T.swap.IsRowHarmonic Φ

/-- Φ is a nonzero polynomial, harmonic for both groups (`FockDualPair.IsHarmonic`), K-highest of
weight ν for the row action and K'-highest of weight ν' for the column action. -/
def IsJointHighest ν ν' := Φ ≠ 0 ∧ l'.IsKHighest T.swap.oscRows ν' Φ ∧ T.IsHarmonic Φ ∧
  l.IsKHighest T.oscRows ν Φ ∧ T.swap.IsHarmonic Φ

omit [Fintype ι] in
/-- In the column action (row action of the swap of T), E_ab acts by −s·Σ_r B_(r,a) A_(r,b) +
γ'δ_ab, with A, B the operators `raiseOp`, `lowerOp` for the signs of the
variables, s = 1 if ε'_a = ε'_b, else σ. -/
lemma swap_oscRows_E a b : T.swap.oscRows.E a b = (ite (ε' a = ε' b) 1 T.σ : ℂ) • -∑ r,
  lowerOp T.η (T.varEquiv (r, a)) * raiseOp T.η (T.varEquiv (r, b)) + ite (a = b) ↑T.γ' 0 := by
  simp [oscRows, E, smul_sum, ← sum_neg_distrib, raiseOp, lowerOp, pairSign,
    mul_right_comm T.σ]; congr; aesop

end FockDualPair

export FockDualPair
  (vacuumWeight oscRows fockLaplacian polarisation IsMatchedPair IsHarmonic swap_oscRows_E)

/-- The parameters l = 2λ, l' = 2λ' have gap 500(n+n')³; with ξ_r = λ_r−γ+n'/2, ξ'_c = λ'_c−γ'+n/2,
each ξ_r is some −ξ'_c or |ξ_r| < (n−n')/2, symmetrically for ξ'_c, and matched pairs have
σε_rε'_cξ_r > |n−n'|/2. -/
structure IsMatch where
  gap : l.HasGap (500 * (card R + card C) ^ 3)
  gap' : l'.HasGap (500 * (card C + card R) ^ 3)
  left r : (∃ c, T.IsMatchedPair l l' r c) ∨ |T.centredParam l r| < card R - card C
  right c : (∃ r, T.IsMatchedPair l l' r c) ∨ |T.swap.centredParam l' c| < card C - card R

/-- Joint harmonic: l, l' match and Φ ≠ 0 is highest of weights Λ, Λ' for the row and column
actions and satisfies `IsHarmonic` along columns and along rows. -/
structure IsJointHarmonic extends IsMatch T l l' where
  isJointHighest : T.IsJointHighest l l' Φ l.lowestKType l'.lowestKType

end

end GRH
