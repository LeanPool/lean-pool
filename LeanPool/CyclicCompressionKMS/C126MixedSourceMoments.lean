/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Ring

/-!
# C126 / 017a: full-charge moments from an arbitrary mixed source

Finite-dimensional operator prerequisite for Original Eq. (4) / DRE1 Eq. (5).
The full catalyst index is `C`; no recurrent-support compression occurs here.
Matrices act on columns. The supplied arbitrary purification has density p pᴴ,
and the reference R is acted on only by identities.

The actual `purifiedStinespring` amplitudes are connected to the mixed-source
partial expectation and to the accepted induction's exact tensor bracketing,
output-charge powers, scalar coefficients, and normalized isometry interface.
No invariant purification, sector separation, or desired moment is assumed.

Finite covariant dilation existence, differentiation of its group intertwiner,
and PSD purification existence remain upstream mathematical dependencies.
This prerequisite is not a full operational residual-stabilizer theorem.
See PACKET_REPORT.md and retained compiler/audit receipts for verification scope.
-/

@[expose] public section

open scoped BigOperators Kronecker Matrix

namespace C126MixedSourceMoments

variable {C A B R I O : Type*}
variable [Fintype C] [Fintype A] [Fintype B] [Fintype R]
variable [Fintype I] [Fintype O]
variable [DecidableEq C] [DecidableEq A] [DecidableEq B] [DecidableEq R]
variable [DecidableEq I] [DecidableEq O]

/-- Full additive charge on C tensor A. No support projector is inserted. -/
def totalCharge (QC : Matrix C C ℂ) (QA : Matrix A A ℂ) :
    Matrix (C × A) (C × A) ℂ :=
  QC ⊗ₖ (1 : Matrix A A ℂ) + (1 : Matrix C C ℂ) ⊗ₖ QA

/-- Any rectangular intertwiner intertwines every nonnegative integer power. -/
theorem intertwine_pow (L : Matrix O O ℂ) (V : Matrix O I ℂ)
    (K : Matrix I I ℂ) (h : L * V = V * K) (n : ℕ) :
    L ^ n * V = V * K ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        L ^ (n + 1) * V = (L ^ n * L) * V := by rw [pow_succ]
        _ = L ^ n * (L * V) := Matrix.mul_assoc _ _ _
        _ = L ^ n * (V * K) := by rw [h]
        _ = (L ^ n * V) * K := (Matrix.mul_assoc _ _ _).symm
        _ = (V * K ^ n) * K := by rw [ih]
        _ = V * (K ^ n * K) := Matrix.mul_assoc _ _ _
        _ = V * K ^ (n + 1) := by rw [pow_succ]

/-- Isometry is used only when cancelling Vᴴ V after power intertwining. -/
theorem pullback_pow (L : Matrix O O ℂ) (V : Matrix O I ℂ)
    (K : Matrix I I ℂ) (h : L * V = V * K)
    (hiso : Vᴴ * V = 1) (n : ℕ) :
    Vᴴ * L ^ n * V = K ^ n := by
  calc
    Vᴴ * L ^ n * V = Vᴴ * (L ^ n * V) := Matrix.mul_assoc _ _ _
    _ = Vᴴ * (V * K ^ n) := by rw [intertwine_pow L V K h n]
    _ = (Vᴴ * V) * K ^ n := (Matrix.mul_assoc _ _ _).symm
    _ = K ^ n := by rw [hiso, Matrix.one_mul]

/-- The two tensor-factor charge lifts commute even when QC and QA are unrelated. -/
theorem charge_lifts_commute (QC : Matrix C C ℂ) (QA : Matrix A A ℂ) :
    Commute (QC ⊗ₖ (1 : Matrix A A ℂ)) ((1 : Matrix C C ℂ) ⊗ₖ QA) := by
  change (QC ⊗ₖ (1 : Matrix A A ℂ)) * ((1 : Matrix C C ℂ) ⊗ₖ QA) =
    ((1 : Matrix C C ℂ) ⊗ₖ QA) * (QC ⊗ₖ (1 : Matrix A A ℂ))
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- Elementary Kronecker power lemma, including n=0. -/
theorem kronecker_pow (X : Matrix C C ℂ) (Y : Matrix A A ℂ) (n : ℕ) :
    (X ⊗ₖ Y) ^ n = (X ^ n) ⊗ₖ (Y ^ n) := by
  induction n with
  | zero => simp only [pow_zero, Matrix.one_kronecker_one]
  | succ n ih =>
      rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, ← pow_succ, ← pow_succ]

/-- Binomial expansion for the full additive charge; coefficients act by nsmul. -/
theorem totalCharge_pow (QC : Matrix C C ℂ) (QA : Matrix A A ℂ) (n : ℕ) :
    totalCharge QC QA ^ n =
      ∑ k ∈ Finset.range (n + 1),
        n.choose k • ((QC ^ k) ⊗ₖ (QA ^ (n - k))) := by
  have h := (charge_lifts_commute QC QA).add_pow' n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k j => n.choose k •
      ((QC ⊗ₖ (1 : Matrix A A ℂ)) ^ k *
        ((1 : Matrix C C ℂ) ⊗ₖ QA) ^ j)) n] at h
  simpa only [totalCharge, kronecker_pow, one_pow,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul] using h

/-- Concrete partial expectation in eta, with the trace order fixed explicitly.

E_eta(M)_{cd} = sum_b sum_a eta_{ba} M_{(c,a),(d,b)}.
The source is arbitrary here: positivity and trace one are physical conditions,
not needed for the purely algebraic binomial identity.
-/
def sourceExpectation (eta : Matrix A A ℂ) :
    Matrix (C × A) (C × A) ℂ →ₗ[ℂ] Matrix C C ℂ where
  toFun M c d := ∑ b, ∑ a, eta b a * M (c, a) (d, b)
  map_add' M N := by
    ext c d
    change (∑ b, ∑ a, eta b a * (M (c, a) (d, b) + N (c, a) (d, b))) =
      (∑ b, ∑ a, eta b a * M (c, a) (d, b)) +
        (∑ b, ∑ a, eta b a * N (c, a) (d, b))
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' z M := by
    ext c d
    change (∑ b, ∑ a, eta b a * (z * M (c, a) (d, b))) =
      z * (∑ b, ∑ a, eta b a * M (c, a) (d, b))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    ring

omit [Fintype C] [DecidableEq C] [DecidableEq A] in
/-- This fixes the moment as Tr(eta Y), with no commutation of eta and Y. -/
theorem sourceExpectation_kronecker (eta : Matrix A A ℂ)
    (X : Matrix C C ℂ) (Y : Matrix A A ℂ) :
    sourceExpectation eta (X ⊗ₖ Y) = Matrix.trace (eta * Y) • X := by
  ext c d
  change (∑ b, ∑ a, eta b a * (X c d * Y a b)) =
    (∑ b, ∑ a, eta b a * Y a b) * X c d
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  ring

/-- Heisenberg pullback by a rectangular physical dilation. -/
def pullback (V : Matrix O I ℂ) : Matrix O O ℂ →ₗ[ℂ] Matrix I I ℂ where
  toFun T := Vᴴ * T * V
  map_add' M N := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' z M := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- Resource-assisted Heisenberg map on output observables. -/
def assistedHeisenberg (eta : Matrix A A ℂ) (V : Matrix (C × B) (C × A) ℂ) :
    Matrix (C × B) (C × B) ℂ →ₗ[ℂ] Matrix C C ℂ :=
  (sourceExpectation eta).comp (pullback V)

/-- Full-C DRE1 Eq. (5), in the concrete mixed-state contraction representation.
No hypothesis about any recurrent P, charge-invariant support, or invariant
purification is present. Positive eta of trace one gives physical moments.
-/
theorem all_moments (QC : Matrix C C ℂ) (QA : Matrix A A ℂ)
    (QB : Matrix B B ℂ) (eta : Matrix A A ℂ)
    (V : Matrix (C × B) (C × A) ℂ)
    (hcharge : totalCharge QC QB * V = V * totalCharge QC QA)
    (hiso : Vᴴ * V = 1) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), n.choose k •
      assistedHeisenberg eta V ((QC ^ k) ⊗ₖ (QB ^ (n - k)))) =
    ∑ k ∈ Finset.range (n + 1), n.choose k •
      (Matrix.trace (eta * QA ^ (n - k)) • QC ^ k) := by
  calc
    _ = assistedHeisenberg eta V (totalCharge QC QB ^ n) := by
      rw [totalCharge_pow]
      simp only [map_sum, map_nsmul]
    _ = sourceExpectation eta (totalCharge QC QA ^ n) := by
      change sourceExpectation eta (Vᴴ * totalCharge QC QB ^ n * V) = _
      rw [pullback_pow _ V _ hcharge hiso n]
    _ = _ := by
      rw [totalCharge_pow]
      simp only [map_sum, map_nsmul, sourceExpectation_kronecker]

/-- Normalization gives precisely mu_0 = 1. -/
theorem moment_zero (eta : Matrix A A ℂ) (hnorm : Matrix.trace eta = 1) :
    Matrix.trace (eta * (1 : Matrix A A ℂ) ^ 0) = 1 := by
  simpa only [pow_zero, Matrix.mul_one] using hnorm

/-- Purification amplitudes p_{ar} have reduced source state p pᴴ. -/
def purifiedDensity (p : Matrix A R ℂ) : Matrix A A ℂ := p * pᴴ

/-- Coefficient form of taking purification matrix elements on the inert R.
The order b,a,r is a finite-sum ordering only; R is not acted on.
-/
def purificationExpectation (p : Matrix A R ℂ)
    (M : Matrix (C × A) (C × A) ℂ) : Matrix C C ℂ :=
  fun c d => ∑ b, ∑ a, ∑ r, star (p a r) * M (c, a) (d, b) * p b r

omit [Fintype C] [DecidableEq C] [DecidableEq A] [DecidableEq R] in
/-- The purification contracts to the actual mixed source, with no symmetry premise. -/
theorem purificationExpectation_eq_sourceExpectation (p : Matrix A R ℂ)
    (M : Matrix (C × A) (C × A) ℂ) :
    purificationExpectation p M = sourceExpectation (purifiedDensity p) M := by
  ext c d
  change (∑ b, ∑ a, ∑ r, star (p a r) * M (c, a) (d, b) * p b r) =
    ∑ b, ∑ a, (∑ r, p b r * star (p a r)) * M (c, a) (d, b)
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r hr
  ring

omit [DecidableEq R] in
/-- Eq. (5) in explicit purification-coefficient form, still on full C. -/
theorem purification_all_moments (QC : Matrix C C ℂ) (QA : Matrix A A ℂ)
    (QB : Matrix B B ℂ) (p : Matrix A R ℂ)
    (V : Matrix (C × B) (C × A) ℂ)
    (hcharge : totalCharge QC QB * V = V * totalCharge QC QA)
    (hiso : Vᴴ * V = 1) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), n.choose k •
      purificationExpectation p (Vᴴ * ((QC ^ k) ⊗ₖ (QB ^ (n - k))) * V)) =
    ∑ k ∈ Finset.range (n + 1), n.choose k •
      (Matrix.trace (purifiedDensity p * QA ^ (n - k)) • QC ^ k) := by
  have h := all_moments QC QA QB (purifiedDensity p) V hcharge hiso n
  change (∑ k ∈ Finset.range (n + 1), n.choose k •
    sourceExpectation (purifiedDensity p)
      (Vᴴ * ((QC ^ k) ⊗ₖ (QB ^ (n - k))) * V)) = _ at h
  simpa only [purificationExpectation_eq_sourceExpectation] using h

/-- Actual purified W, with output order ((C tensor B) tensor R).
Its pullback and isometry are derived below from these explicit amplitudes. -/
def purifiedStinespring (p : Matrix A R ℂ)
    (V : Matrix (C × B) (C × A) ℂ) : Matrix ((C × B) × R) C ℂ :=
  fun out c => ∑ a, V out.1 (c, a) * p a out.2

/-- Insert the arbitrary purification p, leaving the full catalyst untouched. -/
def purificationEmbedding (p : Matrix A R ℂ) : Matrix ((C × A) × R) C ℂ :=
  fun x c => (1 : Matrix C C ℂ) x.1.1 c * p x.1.2 x.2

omit [Fintype B] [DecidableEq A] [DecidableEq B] in
/-- The explicit W amplitudes really are (V tensor I_R) J_p. -/
theorem purifiedStinespring_factor (p : Matrix A R ℂ)
    (V : Matrix (C × B) (C × A) ℂ) :
    purifiedStinespring p V =
      (V ⊗ₖ (1 : Matrix R R ℂ)) * purificationEmbedding p := by
  ext x c
  rcases x with ⟨⟨x, b⟩, r⟩
  simp [purifiedStinespring, purificationEmbedding, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.one_apply, mul_ite, ite_mul]

omit [DecidableEq A] in
/-- Taking J_p matrix elements contracts exactly against eta = p pᴴ. -/
theorem purificationEmbedding_pullback (p : Matrix A R ℂ)
    (M : Matrix (C × A) (C × A) ℂ) :
    (purificationEmbedding p)ᴴ * (M ⊗ₖ (1 : Matrix R R ℂ)) *
      purificationEmbedding p = sourceExpectation (purifiedDensity p) M := by
  rw [← purificationExpectation_eq_sourceExpectation]
  ext c d
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, purificationEmbedding,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, apply_ite, Complex.star_def, star_zero,
    Matrix.kroneckerMap_apply, mul_one, mul_zero, Fintype.sum_prod_type, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul,
    mul_assoc, purificationExpectation]
  apply Finset.sum_congr rfl
  intro b hb
  exact Finset.sum_comm

omit [DecidableEq C] [DecidableEq A] [DecidableEq B] in
/-- Actual matrix W pullback, with the same inert R on both sides.
No invariant purification or source symmetry is assumed. -/
theorem purifiedStinespring_pullback (p : Matrix A R ℂ)
    (V : Matrix (C × B) (C × A) ℂ)
    (T : Matrix (C × B) (C × B) ℂ) :
    (purifiedStinespring p V)ᴴ * (T ⊗ₖ (1 : Matrix R R ℂ)) *
      purifiedStinespring p V = sourceExpectation (purifiedDensity p) (Vᴴ * T * V) := by
  classical
  rw [purifiedStinespring_factor, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  calc
    _ = (purificationEmbedding p)ᴴ *
        (((Vᴴ ⊗ₖ (1 : Matrix R R ℂ)) * (T ⊗ₖ (1 : Matrix R R ℂ))) *
          (V ⊗ₖ (1 : Matrix R R ℂ))) * purificationEmbedding p := by
      simp only [Matrix.mul_assoc]
    _ = (purificationEmbedding p)ᴴ *
        ((Vᴴ * T * V) ⊗ₖ (1 : Matrix R R ℂ)) * purificationEmbedding p := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      simp only [Matrix.one_mul]
    _ = _ := purificationEmbedding_pullback p _

omit [DecidableEq B] [DecidableEq R] in
/-- Trace normalization, with V-isometry, makes the actual W an isometry. -/
theorem purifiedStinespring_isometry (p : Matrix A R ℂ)
    (V : Matrix (C × B) (C × A) ℂ) (hiso : Vᴴ * V = 1)
    (hnorm : Matrix.trace (purifiedDensity p) = 1) :
    (purifiedStinespring p V)ᴴ * purifiedStinespring p V = 1 := by
  classical
  have h := purifiedStinespring_pullback p V (1 : Matrix (C × B) (C × B) ℂ)
  rw [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.mul_one, hiso] at h
  have he : sourceExpectation (purifiedDensity p) (1 : Matrix (C × A) (C × A) ℂ) =
      (1 : Matrix C C ℂ) := by
    rw [← Matrix.one_kronecker_one, sourceExpectation_kronecker,
      Matrix.mul_one, hnorm, one_smul]
  exact h.trans he

/-- Full-charge moments for the actual W, with the original output bracketing. -/
theorem actualW_all_moments (QC : Matrix C C ℂ) (QA : Matrix A A ℂ)
    (QB : Matrix B B ℂ) (p : Matrix A R ℂ)
    (V : Matrix (C × B) (C × A) ℂ)
    (hcharge : totalCharge QC QB * V = V * totalCharge QC QA)
    (hiso : Vᴴ * V = 1) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), n.choose k •
      ((purifiedStinespring p V)ᴴ *
        (((QC ^ k) ⊗ₖ (QB ^ (n - k))) ⊗ₖ (1 : Matrix R R ℂ)) *
          purifiedStinespring p V)) =
    ∑ k ∈ Finset.range (n + 1), n.choose k •
      (Matrix.trace (purifiedDensity p * QA ^ (n - k)) • QC ^ k) := by
  have h := all_moments QC QA QB (purifiedDensity p) V hcharge hiso n
  change (∑ k ∈ Finset.range (n + 1), n.choose k •
    sourceExpectation (purifiedDensity p)
      (Vᴴ * ((QC ^ k) ⊗ₖ (QB ^ (n - k))) * V)) = _ at h
  simpa only [purifiedStinespring_pullback] using h

/-- Explicit associator ((C × B) × R) ≃ C × (B × R), by row reindexing.
The environment for the induction interface is exactly B × R. -/
def associatedStinespring (p : Matrix A R ℂ)
    (V : Matrix (C × B) (C × A) ℂ) : Matrix (C × (B × R)) C ℂ :=
  (purifiedStinespring p V).submatrix (Equiv.prodAssoc C B R).symm id

omit [DecidableEq C] [DecidableEq A] [DecidableEq B] in
/-- Associating the output tensor changes no pullback. -/
theorem associatedStinespring_pullback (p : Matrix A R ℂ)
    (V : Matrix (C × B) (C × A) ℂ)
    (X : Matrix C C ℂ) (D : Matrix B B ℂ) :
    (associatedStinespring p V)ᴴ * (X ⊗ₖ (D ⊗ₖ (1 : Matrix R R ℂ))) *
      associatedStinespring p V =
    (purifiedStinespring p V)ᴴ * ((X ⊗ₖ D) ⊗ₖ (1 : Matrix R R ℂ)) *
      purifiedStinespring p V := by
  unfold associatedStinespring
  rw [Matrix.conjTranspose_submatrix, ← Matrix.kronecker_assoc',
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id]

omit [DecidableEq B] [DecidableEq R] in
/-- The same explicit associator preserves the actual W isometry. -/
theorem associatedStinespring_isometry (p : Matrix A R ℂ)
    (V : Matrix (C × B) (C × A) ℂ) (hiso : Vᴴ * V = 1)
    (hnorm : Matrix.trace (purifiedDensity p) = 1) :
    (associatedStinespring p V)ᴴ * associatedStinespring p V = 1 := by
  unfold associatedStinespring
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id]
  exact purifiedStinespring_isometry p V hiso hnorm

/-- Exact conserved-moment field of the accepted induction interface:
E = B × R, environmental charge = QB tensor I_R, mu_j = Tr(eta QA^j).
Complex binomial scalar action agrees with the earlier natural action. -/
theorem conserved_moments_for_induction
    (QC : Matrix C C ℂ) (QA : Matrix A A ℂ) (QB : Matrix B B ℂ)
    (p : Matrix A R ℂ) (V : Matrix (C × B) (C × A) ℂ)
    (hcharge : totalCharge QC QB * V = V * totalCharge QC QA)
    (hiso : Vᴴ * V = 1) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) •
      ((associatedStinespring p V)ᴴ *
        ((QC ^ k) ⊗ₖ ((QB ⊗ₖ (1 : Matrix R R ℂ)) ^ (n - k))) *
          associatedStinespring p V)) =
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) •
      (Matrix.trace (purifiedDensity p * QA ^ (n - k)) • QC ^ k) := by
  simpa only [kronecker_pow, one_pow, associatedStinespring_pullback,
    Nat.cast_smul_eq_nsmul] using actualW_all_moments QC QA QB p V hcharge hiso n

omit [Fintype B] [Fintype R] [DecidableEq B] in
/-- The induction environmental charge includes the inert purifying reference.
Hermiticity follows directly from the physical output charge. -/
theorem environmental_charge_hermitian (QB : Matrix B B ℂ) (hQB : QBᴴ = QB) :
    (QB ⊗ₖ (1 : Matrix R R ℂ))ᴴ = QB ⊗ₖ (1 : Matrix R R ℂ) := by
  rw [Matrix.conjTranspose_kronecker, hQB, Matrix.conjTranspose_one]

end C126MixedSourceMoments
