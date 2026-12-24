/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Pairing
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Support

/-!
# The cosets in one step of restriction

Each nonidentity coset inserts the new label next to a specified old label. Averaging
that insertion over the unrevealed labels gives a sum of transpositions.
-/

public section

namespace Lieb.Tableau

open Equiv Finset MonoidAlgebra

variable {k n : ℕ}

theorem sum_succ_perm {M : Type*} [AddCommMonoid M] (f : Perm (Fin (k + 1)) → M) :
    ∑ τ, f τ = (∑ σ : Perm (Fin k), f (embedPerm (Nat.le_succ k) σ)) +
      ∑ i : Fin k, ∑ σ : Perm (Fin k),
        f (swap (Fin.last k) i.castSucc * embedPerm (Nat.le_succ k) σ) := by
  let F := fun x : Fin (k + 1) × Perm (Fin k) =>
    swap (Fin.last k) x.1 * embedPerm (Nat.le_succ k) x.2
  have hv : ∀ x, F x (Fin.last k) = x.1 := by
    intro x
    unfold F
    rw [Perm.mul_apply, embedPerm_apply_of_le _ _ (show k ≤ (Fin.last k).val from le_rfl),
      swap_apply_left]
  have hi : Function.Injective F := by
    rintro ⟨i, σ⟩ ⟨j, τ⟩ h
    have hij : i = j := (hv _).symm.trans ((congrArg (fun t : Perm (Fin (k+1)) =>
      t (Fin.last k)) h).trans (hv _))
    subst j
    exact Prod.ext rfl (embedPerm_injective (Nat.le_succ k) (mul_left_cancel h))
  have hb : Function.Bijective F := (Fintype.bijective_iff_injective_and_card F).2
    ⟨hi, by rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_fin, Nat.factorial_succ]⟩
  rw [← Equiv.sum_comp (Equiv.ofBijective F hb) f, Fintype.sum_prod_type, Fin.sum_univ_castSucc,
    add_comm]
  simp only [Equiv.ofBijective_apply, F, swap_self, ← Perm.one_def, one_mul]

theorem embedPerm_swap (hk : k ≤ n) (i j : Fin k) :
    embedPerm hk (swap i j) = swap (Fin.castLE hk i) (Fin.castLE hk j) := by
  rw [← blockPerm_one_right, blockPerm_swap_one, blockEquiv_inl_eq_castLE, blockEquiv_inl_eq_castLE]

theorem coeff_conj (p : Nat.Partition n) (σ τ : Perm (Fin n)) :
    (centralIdempotent p).coeff (τ * σ * τ⁻¹) = (centralIdempotent p).coeff σ := by
  rw [coeff_centralIdempotent, coeff_centralIdempotent, spechtChar_conj]

theorem coeff_swap_embed (p : Nat.Partition n) (hk : k ≤ n) (σ : Perm (Fin k))
    (i : Fin k) {a b : Fin n} (ha : k ≤ a.val) (hb : k ≤ b.val) :
    (centralIdempotent p).coeff (swap a (Fin.castLE hk i) * embedPerm hk σ) =
      (centralIdempotent p).coeff (swap b (Fin.castLE hk i) * embedPerm hk σ) := by
  have hc : swap a b * embedPerm hk σ = embedPerm hk σ * swap a b := by
    have h := swap_apply_apply (embedPerm hk σ) a b
    rw [embedPerm_apply_of_le _ _ ha, embedPerm_apply_of_le _ _ hb] at h
    exact (eq_mul_inv_iff_mul_eq.mp h)
  have hi : swap a b (Fin.castLE hk i) = Fin.castLE hk i :=
    swap_apply_of_ne_of_ne (by simp only [ne_eq, Fin.ext_iff, Fin.val_castLE]; omega)
      (by simp only [ne_eq, Fin.ext_iff, Fin.val_castLE]; omega)
  rw [← coeff_conj p (swap a _ * _) (swap a b), ← mul_assoc, mul_assoc _ (embedPerm hk σ),
    swap_inv, ← hc, ← mul_assoc]
  rw [← show swap (swap a b a) (swap a b (Fin.castLE hk i)) =
    swap a b * swap a (Fin.castLE hk i) * swap a b from by
      rw [swap_apply_apply, swap_inv], swap_apply_left, hi]

/-- The labels outside the initial segment. -/
@[expose] def tailLabels (n k : ℕ) : Finset (Fin n) := univ.filter fun j => k ≤ j.val

theorem card_tailLabels (n k : ℕ) : (tailLabels n k).card = n - k := by
  rw [tailLabels, ← Finset.card_range (n - k)]
  exact Finset.card_bij (fun i _ => i.val - k)
    (fun i hi => by have := (mem_filter.1 hi).2; rw [mem_range]; omega)
    (fun i hi j hj h => by
      have := (mem_filter.1 hi).2
      have := (mem_filter.1 hj).2
      exact Fin.ext (by omega))
    (fun j hj => by
      rw [mem_range] at hj
      exact ⟨⟨j + k, by omega⟩, mem_filter.2 ⟨mem_univ _, by simp⟩, by simp⟩)

/-- Sum of transpositions from `i` into `B`. -/
@[expose] noncomputable def starSum (B : Finset (Fin n)) (i : Fin n) :
    MonoidAlgebra ℂ (Perm (Fin n)) := ∑ j ∈ B, single (swap j i) 1

theorem coeff_starSum (p : Nat.Partition n) (hk : k < n) (i : Fin k) (σ : Perm (Fin k)) :
    (starSum (tailLabels n k) (Fin.castLE hk.le i) * centralIdempotent p).coeff
      (embedPerm hk.le σ) = ((n - k : ℕ) : ℂ) *
        (centralIdempotent p).coeff (swap ⟨k, hk⟩ (Fin.castLE hk.le i) * embedPerm hk.le σ) := by
  simp only [starSum, sum_mul, coeff_sum, Finsupp.finsetSum_apply, coeff_single_mul_apply,
    one_mul, swap_inv]
  rw [sum_congr (show tailLabels n k = _ from rfl) (fun j hj =>
    coeff_swap_embed p hk.le σ i (a := j) (mem_filter.1 hj).2
      (show k ≤ (⟨k, hk⟩ : Fin n).val from le_rfl)), sum_const, card_tailLabels, nsmul_eq_mul]

/-- The two normalizations of the restricted character differ by the squared coefficient
at the identity. -/
theorem pairing_eq_moment (p : Nat.Partition n) (hk : k ≤ n) :
    pairing (embedHom hk) (centralIdempotent p) (centralIdempotent p) =
      ‖(centralIdempotent p).coeff 1‖ ^ 2 * moment p hk := by
  rw [pairing_self, moment, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [embedHom_apply, ← mul_pow, ← norm_mul, coeff_centralIdempotent, coeff_centralIdempotent,
    mul_assoc, mul_div_cancel₀ _ (spechtChar_one_ne_zero' p)]

/-- Exact one-step identity before any estimate on the star sums. -/
theorem pairing_succ (p : Nat.Partition n) (hk : k < n) :
    pairing (embedHom hk) (centralIdempotent p) (centralIdempotent p) =
      pairing (embedHom hk.le) (centralIdempotent p) (centralIdempotent p) +
      (∑ i : Fin k, pairing (embedHom hk.le)
        (starSum (tailLabels n k) (Fin.castLE hk.le i) * centralIdempotent p)
        (starSum (tailLabels n k) (Fin.castLE hk.le i) * centralIdempotent p)) /
          ((n - k : ℕ) : ℝ) ^ 2 := by
  have hpos : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [pairing_self, embedHom_apply]
  rw [sum_succ_perm]
  simp only [embedPerm_mul, embedPerm_swap, embedPerm_embedPerm, coeff_starSum p hk, norm_mul,
    Complex.norm_natCast, mul_pow, ← mul_sum]
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hpos)]
  rfl

end Lieb.Tableau
