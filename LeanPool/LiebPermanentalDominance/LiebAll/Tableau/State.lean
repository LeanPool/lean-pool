/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Growth
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.StarEigen

/-!
# A normalized functional on the group algebra

Pair the coefficients on the chosen subgroup against a central idempotent and
normalize to give the identity value one. Squares of self-adjoint elements have
nonnegative values, which permits completing squares before taking the trace.
-/

public section

namespace Lieb.Tableau

open Equiv Finset MonoidAlgebra GZ

variable {n : ℕ} {H : Type*} [Group H] [Fintype H]

theorem pairing_idem_pos (S : H →* Perm (Fin n)) (p : Nat.Partition n) :
    0 < pairing S (centralIdempotent p) (centralIdempotent p) := by
  rw [pairing_self]
  apply sum_pos' (fun _ _ => sq_nonneg _)
  exact ⟨1, mem_univ _, by rw [map_one]; exact coeff_idem_one_pos p⟩

/-- The normalized coefficient pairing on a subgroup of a symmetric group. -/
@[expose] noncomputable def state (S : H →* Perm (Fin n)) (p : Nat.Partition n) :
    MonoidAlgebra ℂ (Perm (Fin n)) →ₗ[ℝ] ℝ where
  toFun a := pairing S (a * centralIdempotent p) (centralIdempotent p) /
    pairing S (centralIdempotent p) (centralIdempotent p)
  map_add' a b := by rw [add_mul, pairing_add, add_div]
  map_smul' r a := by
    change pairing S (r • a * centralIdempotent p) (centralIdempotent p) / _ = r * (_ / _)
    rw [← Complex.coe_smul, smul_mul_assoc, pairing_smul, mul_div_assoc]

theorem state_apply (S : H →* Perm (Fin n)) (p : Nat.Partition n)
    (a : MonoidAlgebra ℂ (Perm (Fin n))) :
    state S p a = pairing S (a * centralIdempotent p) (centralIdempotent p) /
      pairing S (centralIdempotent p) (centralIdempotent p) := rfl

theorem state_scalar (S : H →* Perm (Fin n)) (p : Nat.Partition n)
    {a : MonoidAlgebra ℂ (Perm (Fin n))} {x : ℝ}
    (h : a * centralIdempotent p = (x : ℂ) • centralIdempotent p) :
    state S p a = x := by
  rw [state_apply, h, pairing_smul, mul_div_cancel_right₀ _ (pairing_idem_pos S p).ne']

@[simp] theorem state_one (S : H →* Perm (Fin n)) (p : Nat.Partition n) :
    state S p 1 = 1 := by
  apply state_scalar
  rw [one_mul, Complex.ofReal_one, one_smul]

theorem state_smul (S : H →* Perm (Fin n)) (p : Nat.Partition n)
    (x : ℝ) (a : MonoidAlgebra ℂ (Perm (Fin n))) :
    state S p ((x : ℂ) • a) = x * state S p a := by
  rw [Complex.coe_smul, map_smul, smul_eq_mul]

theorem state_nat_mul (S : H →* Perm (Fin n)) (p : Nat.Partition n)
    (m : ℕ) (a : MonoidAlgebra ℂ (Perm (Fin n))) :
    state S p (m * a) = m * state S p a := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

theorem state_sq_nonneg (S : H →* Perm (Fin n)) (p : Nat.Partition n)
    {a : MonoidAlgebra ℂ (Perm (Fin n))} (ha : IsSA a) : 0 ≤ state S p (a ^ 2) := by
  have he := isSA_centralIdempotent p
  have hc := centralIdempotent_mul_comm p a
  have h := pairing_sq_nonneg S (ha.mul he hc) he
  rw [← mul_assoc, mul_assoc a (centralIdempotent p), ← hc, ← mul_assoc, mul_assoc,
    centralIdempotent_mul_self, ← sq] at h
  rw [state_apply]
  exact div_nonneg h (pairing_idem_pos S p).le

theorem state_shift_sq (S : H →* Perm (Fin n)) (p : Nat.Partition n)
    {a : MonoidAlgebra ℂ (Perm (Fin n))} (ha : IsSA a) (t : ℝ) :
    2 * t * state S p a - t ^ 2 ≤ state S p (a ^ 2) := by
  have hsa : IsSA (a - (t : ℂ) • (1 : MonoidAlgebra ℂ (Perm (Fin n)))) := by
    intro σ
    simp only [coeff_sub, Finsupp.sub_apply, coeff_smul_apply, smul_eq_mul, star_sub, ha σ,
      MonoidAlgebra.one_def, coeff_single, Finsupp.single_apply, one_eq_inv]
    by_cases hs : σ = 1
    · simp [hs]
    · simp [hs, Ne.symm hs]
  have h := state_sq_nonneg S p hsa
  rw [sq, sub_mul, mul_sub, mul_sub, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, one_mul,
    mul_one, one_mul, map_sub, map_sub, map_sub, state_smul, state_smul, state_smul, state_one] at h
  rw [sq a]
  linarith

theorem state_starSq (S : H →* Perm (Fin n)) (p : Nat.Partition n) :
    state S p (starSq univ) = starSqValue p := state_scalar S p (starSq_mul_idem p)

theorem state_starTotal (S : H →* Perm (Fin n)) (p : Nat.Partition n) :
    state S p (starTotal univ) = 2 * contentSum p := by
  apply state_scalar
  push_cast
  exact starTotal_mul_idem p

theorem state_starSq_lower (S : H →* Perm (Fin n)) (p : Nat.Partition n)
    (A : Finset (Fin n)) (t : ℝ) :
    2 * t * state S p (starTotal A) - A.card * t ^ 2 ≤ state S p (starSq A) := by
  rw [starTotal, starSq, map_sum, map_sum, mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  exact sum_le_sum fun i _ => state_shift_sq S p (isSA_starSum _ _) t

theorem state_crossSq_lower (S : H →* Perm (Fin n)) (p : Nat.Partition n)
    (A B : Finset (Fin n)) (t : ℝ) :
    2 * t * state S p (∑ i ∈ A, starSum B i) - A.card * t ^ 2 ≤ state S p (crossSq A B) := by
  rw [crossSq, map_sum, map_sum, mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  exact sum_le_sum fun i _ => state_shift_sq S p (isSA_starSum _ _) t

/-- The variance bound for the contents. -/
theorem contentSq_lower (p : Nat.Partition n) :
    (n : ℝ) * (n - 1 : ℝ) / 6 + 4 * (contentSum p : ℝ) ^ 2 / (3 * n) ≤ contentSq p := by
  by_cases hn : n = 0
  · subst n
    simp only [Nat.cast_zero, zero_mul, zero_div, mul_zero, div_zero, add_zero]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have h := state_starSq_lower (MonoidHom.id (Perm (Fin n))) p univ (2 * contentSum p / n)
  rw [state_starSq, starSqValue, state_starTotal, card_univ, Fintype.card_fin] at h
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  field_simp at h ⊢
  linarith

end Lieb.Tableau
