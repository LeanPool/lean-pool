/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.BoundedBox.WeakPeeling

/-!
# Restricted coefficient pairing

For a self-adjoint element of a complex group algebra supported on an orthogonal projection,
the squared coefficient norm on any subgroup is bounded by pairing the square with the
projection.
-/

public section

namespace Lieb.Tableau

open Finset GZ

variable {G H : Type*} [Group G] [Group H] [Fintype H]

/-- Real scalar product of coefficients restricted along a homomorphism. -/
@[expose] noncomputable def pairing (S : H →* G) (a b : MonoidAlgebra ℂ G) : ℝ :=
  (∑ σ, a.coeff (S σ) * star (b.coeff (S σ))).re

theorem pairing_self (S : H →* G) (a : MonoidAlgebra ℂ G) :
    pairing S a a = ∑ σ, ‖a.coeff (S σ)‖ ^ 2 := by
  simp only [pairing, Complex.star_def, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem pairing_comm (S : H →* G) (a b : MonoidAlgebra ℂ G) :
    pairing S a b = pairing S b a := by
  simp only [pairing, Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, mul_neg, mul_comm]

theorem pairing_sum {ι : Type*} (s : Finset ι) (S : H →* G)
    (a : ι → MonoidAlgebra ℂ G) (b : MonoidAlgebra ℂ G) :
    pairing S (∑ i ∈ s, a i) b = ∑ i ∈ s, pairing S (a i) b := by
  simp only [pairing, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, sum_mul, Complex.re_sum]
  rw [sum_comm]

theorem pairing_smul (r : ℝ) (S : H →* G) (a b : MonoidAlgebra ℂ G) :
    pairing S ((r : ℂ) • a) b = r * pairing S a b := by
  simp only [pairing, MonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_assoc, ← mul_sum,
    Complex.re_ofReal_mul]

theorem pairing_add (S : H →* G) (a b c : MonoidAlgebra ℂ G) :
    pairing S (a + b) c = pairing S a c + pairing S b c := by
  simp only [pairing, MonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul, sum_add_distrib,
    Complex.add_re]

theorem pairing_sub (S : H →* G) (a b c : MonoidAlgebra ℂ G) :
    pairing S (a - b) c = pairing S a c - pairing S b c := by
  rw [eq_sub_iff_add_eq, ← pairing_add, sub_add_cancel]

@[simp] theorem pairing_zero (S : H →* G) (a : MonoidAlgebra ℂ G) :
    pairing S 0 a = 0 := by simp [pairing]

variable [Fintype G]

private noncomputable def coord (S : H →* G) (a b : MonoidAlgebra ℂ G) (g : G × G) : ℂ :=
  ∑ σ, a.coeff (g.1 * S σ) * star (b.coeff (g.2 * S σ))

omit [Fintype H] in
private theorem sum_translate (S : H →* G) (a c : MonoidAlgebra ℂ G)
    (hc : IsSA c) (σ τ : H) :
    ∑ g, a.coeff (g * S σ) * star (c.coeff (g * S τ)) =
      (c * a).coeff (S (τ⁻¹ * σ)) := by
  rw [coeff_mul_fintype]
  refine Fintype.sum_equiv ((Equiv.mulRight (S τ)).trans (Equiv.inv G)) _ _ fun g => ?_
  change _ = c.coeff (g * S τ)⁻¹ * a.coeff ((g * S τ)⁻¹⁻¹ * S (τ⁻¹ * σ))
  rw [hc, inv_inv, map_mul S, map_inv S, ← mul_assoc, mul_inv_cancel_right, mul_comm]

private theorem coord_inner (S : H →* G) (a b c d : MonoidAlgebra ℂ G)
    (hc : IsSA c) (hd : IsSA d) :
    (∑ g, coord S a b g * star (coord S c d g)).re =
      Fintype.card H * pairing S (c * a) (d * b) := by
  let f := fun σ => (c * a).coeff (S σ) * star ((d * b).coeff (S σ))
  have hστ : ∀ σ τ : H, ∑ g : G × G,
      (a.coeff (g.1 * S σ) * star (b.coeff (g.2 * S σ))) *
        star (c.coeff (g.1 * S τ) * star (d.coeff (g.2 * S τ))) = f (τ⁻¹ * σ) := by
    intro σ τ
    unfold f
    rw [← sum_translate S a c hc, ← sum_translate S b d hd, star_sum, sum_mul_sum,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun g _ => sum_congr rfl fun h _ => ?_
    simp only [star_mul', star_star]
    ring
  have h : ∑ g, coord S a b g * star (coord S c d g) =
      (Fintype.card H : ℂ) * ∑ σ, f σ := by
    simp only [coord, star_sum, sum_mul_sum]
    rw [sum_comm]
    simp_rw [show ∀ σ : H, (∑ g : G × G, ∑ τ : H,
        (a.coeff (g.1 * S σ) * star (b.coeff (g.2 * S σ))) *
        star (c.coeff (g.1 * S τ) * star (d.coeff (g.2 * S τ)))) =
        ∑ τ : H, f (τ⁻¹ * σ) from fun σ => by rw [sum_comm]; simp_rw [hστ]]
    rw [sum_comm]
    have hs : ∀ τ : H, ∑ σ, f (τ⁻¹ * σ) = ∑ σ, f σ :=
      fun τ => Fintype.sum_equiv (Equiv.mulLeft τ⁻¹) _ _ (fun _ => rfl)
    simp only [hs, sum_const, card_univ, nsmul_eq_mul]
  rw [h, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  rfl

omit [Fintype G] in
theorem pairing_sq_nonneg [Finite G] (S : H →* G) {a b : MonoidAlgebra ℂ G}
    (ha : IsSA a) (hb : IsSA b) : 0 ≤ pairing S (a * a) (b * b) := by
  let _ := Fintype.ofFinite G
  apply nonneg_of_mul_nonneg_right _ (Nat.cast_pos (α := ℝ) |>.mpr (Fintype.card_pos (α := H)))
  rw [← coord_inner S a b a b ha hb]
  simp only [Complex.star_def, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re]
  exact sum_nonneg fun _ _ => Complex.normSq_nonneg _

omit [Fintype G] in
/-- Cauchy–Schwarz on pairs of translated coefficient vectors. -/
theorem pairing_self_le [Finite G] (S : H →* G) {a e : MonoidAlgebra ℂ G}
    (ha : IsSA a) (he : IsSA e) (hee : e * e = e) (hae : a * e = a) (hea : e * a = a) :
    pairing S a a ≤ pairing S (a * a) e := by
  let _ := Fintype.ofFinite G
  have h : (∑ g, coord S a e g * star (coord S e a g)).re +
      (∑ g, coord S e a g * star (coord S a e g)).re ≤
      (∑ g, coord S a e g * star (coord S a e g)).re +
      (∑ g, coord S e a g * star (coord S e a g)).re := by
    simp only [Complex.re_sum, ← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    generalize coord S a e g = x
    generalize coord S e a g = y
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (x.re - y.re), sq_nonneg (x.im - y.im)]
  rw [coord_inner S a e e a he ha, coord_inner S e a a e ha he, coord_inner S a e a e ha he,
    coord_inner S e a e a he ha, hae, hea, hee, pairing_comm S e (a * a)] at h
  exact le_of_mul_le_mul_left (by linarith only [h] :
    (Fintype.card H : ℝ) * pairing S a a ≤ Fintype.card H * pairing S (a * a) e)
      (Nat.cast_pos.mpr Fintype.card_pos)

end Lieb.Tableau
