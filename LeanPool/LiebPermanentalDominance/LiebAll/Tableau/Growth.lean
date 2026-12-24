/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Cosets
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Contents

/-!
# Character growth from the next box

The growth bound follows by applying the restricted coefficient inequality to
each coset of the smaller symmetric group. Each insertion sum is conjugate to a
Jucys–Murphy element, even though it need not use a prefix of the labels.
-/

public section

namespace Lieb.Tableau

open Equiv Finset MonoidAlgebra GZ

variable {n k l : ℕ}

theorem isSA_starSum (B : Finset (Fin n)) (i : Fin n) : IsSA (starSum B i) := by
  intro σ
  simp only [starSum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, star_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [← inv_eq_iff_eq_inv, swap_inv]
  split <;> simp

/-- Permute the underlying labels in the complex group algebra. -/
@[expose] noncomputable def relabel (τ : Perm (Fin n)) :
    MonoidAlgebra ℂ (Perm (Fin n)) ≃ₐ[ℂ] MonoidAlgebra ℂ (Perm (Fin n)) :=
  domCongr ℂ ℂ (MulAut.conj τ)

theorem relabel_idem (τ : Perm (Fin n)) (p : Nat.Partition n) :
    relabel τ (centralIdempotent p) = centralIdempotent p := by
  ext σ
  rw [relabel, coeff_domCongr]
  exact coeff_conj p σ τ⁻¹

theorem relabel_starSum (τ : Perm (Fin n)) (B : Finset (Fin n)) (i : Fin n) :
    relabel τ (starSum B i) = starSum (B.map τ.toEmbedding) (τ i) := by
  simp only [starSum, relabel, map_sum, domCongr_single, MulAut.conj_apply, ← swap_apply_apply,
    sum_map, coe_toEmbedding]

theorem exists_relabel_jucysMurphy (B : Finset (Fin n)) (i : Fin n) (hi : i ∉ B) :
    ∃ (j : Fin n) (τ : Perm (Fin n)), relabel τ (jucysMurphy n j) = starSum B i := by
  have hcard : B.card < n := by
    have := Finset.card_le_univ (insert i B)
    rw [card_insert_of_notMem hi, Fintype.card_fin] at this
    exact this
  let j : Fin n := ⟨B.card, hcard⟩
  obtain ⟨σ, hσ⟩ := Perm.exists_map_finset_eq (Iio j) B (Fin.card_Iio j)
  let τ := swap (σ j) i * σ
  have hτ : (Iio j).map τ.toEmbedding = B := by
    rw [← hσ, Finset.map_eq_image, Finset.map_eq_image]
    refine Finset.image_congr fun x hx => ?_
    have hxi : σ x ≠ i := by
      intro h
      exact hi (h ▸ (hσ ▸ Finset.mem_map_of_mem σ.toEmbedding hx : σ x ∈ B))
    exact swap_apply_of_ne_of_ne (σ.injective.ne (mem_Iio.1 hx).ne) hxi
  have hji : τ j = i := swap_apply_left _ _
  refine ⟨j, τ, ?_⟩
  have hJ : jucysMurphy n j = starSum (Iio j) j := by
    rw [jucysMurphy, starSum, show univ.filter (· < j) = Iio j by ext; simp]
  rw [hJ, relabel_starSum, hji, hτ]

variable {H : Type*} [Group H] [Fintype H]

theorem pairing_relabel (S : H →* Perm (Fin n)) (τ : Perm (Fin n))
    (a b : MonoidAlgebra ℂ (Perm (Fin n))) :
    pairing S (relabel τ a) (relabel τ b) =
      pairing ((MulAut.conj τ).symm.toMonoidHom.comp S) a b := by
  simp only [pairing, relabel, coeff_domCongr, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]

theorem pairing_starSum_sq_le (S : H →* Perm (Fin n)) (p : Nat.Partition n)
    {C : ℝ} (hC : ∀ x ∈ (YoungDiagram.ofPartition p).cells, ((x.2 : ℝ) - x.1) ^ 2 ≤ C)
    (B : Finset (Fin n)) (i : Fin n) (hi : i ∉ B) :
    pairing S (starSum B i ^ 2 * centralIdempotent p) (centralIdempotent p) ≤
      C * pairing S (centralIdempotent p) (centralIdempotent p) := by
  obtain ⟨j, τ, hτ⟩ := exists_relabel_jucysMurphy B i hi
  rw [← hτ, ← relabel_idem τ p, ← map_pow, ← map_mul, pairing_relabel, pairing_relabel]
  exact pairing_jucysMurphy_sq_le _ p hC j

theorem pairing_starSum_le_sq (S : H →* Perm (Fin n)) (p : Nat.Partition n)
    (B : Finset (Fin n)) (i : Fin n) :
    pairing S (starSum B i * centralIdempotent p) (starSum B i * centralIdempotent p) ≤
      pairing S (starSum B i ^ 2 * centralIdempotent p) (centralIdempotent p) := by
  have he := isSA_centralIdempotent p
  have hee := centralIdempotent_mul_self p
  have hc := centralIdempotent_mul_comm p (starSum B i)
  refine (pairing_self_le S ((isSA_starSum B i).mul he hc) he hee
    (by rw [mul_assoc, hee]) (by rw [← mul_assoc, ← hc, mul_assoc, hee])).trans ?_
  rw [← mul_assoc, mul_assoc (starSum B i) (centralIdempotent p), ← hc, ← mul_assoc,
    mul_assoc _ (centralIdempotent p), hee, ← sq]

theorem coeff_idem_one_pos (p : Nat.Partition n) : 0 < ‖(centralIdempotent p).coeff 1‖ ^ 2 := by
  rw [coeff_centralIdempotent]
  have h := spechtChar_one_ne_zero' p
  exact pow_pos (norm_pos_iff.mpr (mul_ne_zero (div_ne_zero h
    (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))) h)) _

/-- The squared content bound `C` controls one step of growth, including `k = 0`. -/
theorem moment_succ_le (p : Nat.Partition n) (hk : k < n)
    {C : ℝ} (hC : ∀ x ∈ (YoungDiagram.ofPartition p).cells, ((x.2 : ℝ) - x.1) ^ 2 ≤ C) :
    moment p hk ≤ (1 + k * C / ((n - k : ℕ) : ℝ) ^ 2) * moment p hk.le := by
  apply le_of_mul_le_mul_left _ (coeff_idem_one_pos p)
  rw [mul_left_comm _ (1 + _), ← pairing_eq_moment, ← pairing_eq_moment, pairing_succ]
  rw [add_mul, one_mul, div_mul_eq_mul_div, mul_assoc]
  apply add_le_add le_rfl
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  refine (sum_le_sum (fun i _ => (pairing_starSum_le_sq _ _ _ _).trans
    (pairing_starSum_sq_le _ p hC _ (Fin.castLE hk.le i)
      (by simp [tailLabels])))).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The product bound for the restricted second moment. -/
theorem moment_le_prod (p : Nat.Partition n) (hk : k ≤ n)
    {C : ℝ} (h0 : 0 ≤ C)
    (hC : ∀ x ∈ (YoungDiagram.ofPartition p).cells, ((x.2 : ℝ) - x.1) ^ 2 ≤ C) :
    moment p hk ≤ ∏ j ∈ range k, (1 + j * C / ((n - j : ℕ) : ℝ) ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, mul_comm]
    exact (moment_succ_le p hk hC).trans
      (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) (by positivity))

theorem supportMass_le_prod (p : Nat.Partition n) (hk : k ≤ n) (hl : l ≤ k) (hpos : 0 < l)
    {C : ℝ} (h0 : 0 ≤ C)
    (hC : ∀ x ∈ (YoungDiagram.ofPartition p).cells, ((x.2 : ℝ) - x.1) ^ 2 ≤ C) :
    supportMass p (hl.trans hk) ≤
      ((∏ j ∈ range k, (1 + j * C / ((n - j : ℕ) : ℝ) ^ 2)) - 1) /
        (k.descFactorial l : ℝ) :=
  (supportMass_le p hk hl hpos).trans (div_le_div_of_nonneg_right
    (sub_le_sub (moment_le_prod p hk h0 hC) le_rfl) (by positivity))

end Lieb.Tableau
