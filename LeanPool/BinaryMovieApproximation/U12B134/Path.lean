/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B134.LogSum

/-! The forward and reversed stationary Markov three-point laws, with the
middle point integrated out by a literal finite log-sum. Iterating this
step controls the complete finite-power endpoint law. -/

@[expose] public section
namespace U12B134
open Finset Matrix A62U12 A62U12.Flow A62U12.Path A62U12.Ideal U12B105
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Nonnegative row-stochastic matrix preserving the indicated stationary row. -/
structure Stoch (π : X → ℝ) (P : Mat X) : Prop where
  nonneg : ∀ i j,0≤P i j
  row : ∀ i,∑j,P i j=1
  station : ∀ j,∑i,π i*P i j=π j

omit [DecidableEq X] in
theorem stoch_mul {π : X → ℝ} {P Q : Mat X} (p : Stoch π P) (q : Stoch π Q) :
    Stoch π (P*Q) := by
  constructor
  · intro i j; rw [Matrix.mul_apply]
    exact sum_nonneg (fun z _=>mul_nonneg (p.nonneg i z) (q.nonneg z j))
  · intro i; simp_rw [Matrix.mul_apply]
    rw [sum_comm]
    simp_rw [←mul_sum,q.row,mul_one]
    exact p.row i
  · intro j
    simp_rw [Matrix.mul_apply,mul_sum,←mul_assoc]
    rw [sum_comm]
    simp_rw [←sum_mul,p.station]
    exact q.station j

theorem stoch_one (π : X → ℝ) : Stoch π (1:Mat X) := by
  constructor
  · intro i j; rw [Matrix.one_apply]; split <;> norm_num
  · intro i
    simp [Matrix.one_apply]
  · intro j
    simp [Matrix.one_apply,mul_ite]

theorem stoch_pow {π : X → ℝ} {P : Mat X} (p : Stoch π P) (n : ℕ) :
    Stoch π (P^n) := by
  induction n with
  | zero => rw [pow_zero]; exact stoch_one π
  | succ n ih => rw [pow_succ]; exact stoch_mul ih p

/-- Stationary joint weight for a specified pair of successive endpoint states. -/
def endpointFlow (π : X → ℝ) (P : Mat X) (i j : X) := π i*P i j

/-- Relative entropy of the stationary endpoint flow compared with its transpose. -/
def endpointKL (π : X → ℝ) (P : Mat X) :=
  ∑ i,∑ j,relTerm (endpointFlow π P i j) (endpointFlow π P j i)

theorem product_log_split {α β γ p p' q q' : ℝ} (A : 0 < α) (B : 0 < β) (C : 0 < γ)
    (p0 : 0 ≤ p) (q0 : 0 ≤ q) (hp : 0 < p → 0 < p') (hq : 0 < q → 0 < q') :
    relTerm (α * p * q) (γ * q' * p') =
      q * relTerm (α * p) (β * p') + (α * p / β) * relTerm (β * q) (γ * q') := by
  by_cases pp : 0 < p
  · by_cases qq : 0 < q
    · have pp' := hp pp
      have qq' := hq qq
      have r : (α * p * q) / (γ * q' * p') = ((α * p) / (β * p')) * ((β * q) / (γ * q')) := by
        field_simp
      unfold relTerm
      rw [r,
        Real.log_mul (div_pos (mul_pos A pp) (mul_pos B pp')).ne'
          (div_pos (mul_pos B qq) (mul_pos C qq')).ne']
      have e : α * p / β * (β * q) = α * p * q := by rw [← mul_assoc, div_mul_cancel₀ _ B.ne']
      rw [← mul_assoc (α * p / β), e]
      ring
    · have eq : q = 0 := le_antisymm (le_of_not_gt qq) q0
      simp [eq, relTerm]
  · have eq : p = 0 := le_antisymm (le_of_not_gt pp) p0
    simp [eq, relTerm]

omit [DecidableEq X] in
theorem endpoint_product {π : X → ℝ} {P Q : Mat X} (πp : ∀ i, 0 < π i) (p : Stoch π P)
    (q : Stoch π Q) (pR : ∀ i j, 0 < P i j → 0 < P j i) (qR : ∀ i j, 0 < Q i j → 0 < Q j i)
    (comm : P * Q = Q * P) : endpointKL π (P * Q) ≤ endpointKL π P + endpointKL π Q := by
  let a (i j k : X) := π i * P i j * Q j k
  let b (i j k : X) := π k * Q k j * P j i
  let L (i j : X) := relTerm (endpointFlow π P i j) (endpointFlow π P j i)
  let R (j k : X) := relTerm (endpointFlow π Q j k) (endpointFlow π Q k j)
  have f (i k : X) : (∑ j, a i j k) = endpointFlow π (P * Q) i k := by
    simp [a, endpointFlow, Matrix.mul_apply, mul_sum, mul_assoc]
  have g (i k : X) : (∑ j, b i j k) = endpointFlow π (P * Q) k i := by
    rw [comm]
    simp [b, endpointFlow, Matrix.mul_apply, mul_sum, mul_assoc]
  have logsum (i k : X) :
    relTerm (endpointFlow π (P * Q) i k) (endpointFlow π (P * Q) k i) ≤
      ∑ j, relTerm (a i j k) (b i j k) := by
    rw [← f, ← g]
    apply finite_log_sum
    · intro j; exact mul_nonneg (mul_nonneg (πp i).le (p.nonneg i j)) (q.nonneg j k)
    · intro j; exact mul_nonneg (mul_nonneg (πp k).le (q.nonneg k j)) (p.nonneg j i)
    · intro j h
      have px : 0 < P i j := by
        by_contra! no
        have e := le_antisymm no (p.nonneg i j)
        simp [a, e] at h
      have qx : 0 < Q j k := by
        by_contra! no
        have e := le_antisymm no (q.nonneg j k)
        simp [a, e] at h
      exact mul_pos (mul_pos (πp k) (qR j k qx)) (pR i j px)
  calc
    _ ≤ ∑ i, ∑ k, ∑ j, relTerm (a i j k) (b i j k) :=
      sum_le_sum (fun i _ => sum_le_sum (fun k _ => logsum i k))
    _ = _ := by
      have sp (i j k : X) :
        relTerm (a i j k) (b i j k) = Q j k * L i j + (π i * P i j / π j) * R j k :=
        product_log_split (πp i) (πp j) (πp k) (p.nonneg i j) (q.nonneg j k) (pR i j) (qR j k)
      simp only [sp, sum_add_distrib]
      congr 1
      · change (∑ i, ∑ k, ∑ j, Q j k * L i j) = (∑ i, ∑ j, L i j)
        apply sum_congr rfl
        intro i _
        rw [sum_comm]
        simp_rw [← sum_mul, q.row, one_mul]
      · change (∑ i, ∑ k, ∑ j, (π i * P i j / π j) * R j k) = (∑ j, ∑ k, R j k)
        rw [show
            (∑ i, ∑ k, ∑ j, (π i * P i j / π j) * R j k) =
              (∑ k, ∑ j, ∑ i, (π i * P i j / π j) * R j k)
            from by rw [sum_comm]; apply sum_congr rfl; intro k _; rw [sum_comm]]
        rw [sum_comm]
        apply sum_congr rfl; intro j _
        apply sum_congr rfl; intro k _
        rw [← sum_mul, ← sum_div, p.station, div_self (πp j).ne', one_mul]

theorem endpoint_one (π : X → ℝ) : endpointKL π (1:Mat X)=0 := by
  unfold endpointKL
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  by_cases h : i=j
  · subst j
    by_cases z : π i=0 <;> simp [relTerm,endpointFlow,z]
  · simp [relTerm,endpointFlow,Matrix.one_apply_ne h]

theorem endpoint_nsteps {π : X → ℝ} {P : Mat X} (πp : ∀ i, 0 < π i) (p : Stoch π P)
    (rev : ∀ i j, 0 < P i j → 0 < P j i) (n : ℕ) :
    endpointKL π (P ^ n) ≤ (n : ℝ) * endpointKL π P := by
  induction n with
  | zero => simp [endpoint_one]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    have c : P ^ n * P = P * P ^ n := by rw [← pow_succ, ← pow_succ']
    apply
      (endpoint_product πp (stoch_pow p n) p (ppow_reciprocal P p.nonneg rev n) rev c).trans
    exact add_le_add_left ih _

end
end U12B134
