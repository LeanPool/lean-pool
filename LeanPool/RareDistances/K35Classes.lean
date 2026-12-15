/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.K35ClassesAux

/-!
Lemma 2.1 for `K_{3,5}` configurations (`classes35`), part 2: every configuration is
the image under a direct isometry of a normalised one with the same lengths
(`exists_normalised`), and the set of representatives is the union, over the `#Λ ^ 15`
length assignments with values in `Λ`, of the at most `42` normalised configurations
(`K35ClassesAux.ncard_normSet`).

The only input is the algebraic statement `K35Gram.gram_finite`.
-/

@[expose] public section

open Finset

namespace RareDistances.K35Classes

open scoped Classical in
/-- `cross` is multiplied by `‖a‖²` under multiplication by `a`. -/
theorem cross_mul_mul (a u v : ℂ) : cross (a * u) (a * v) = ‖a‖ ^ 2 * cross u v := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [cross, Complex.mul_re, Complex.mul_im]
  ring

open scoped Classical in
/-- **Normalisation.** Every configuration `(p, q)` is the image under a direct isometry of
a normalised configuration with the same lengths. -/
theorem exists_normalised {p : Fin 3 → ℂ} {q : Fin 5 → ℂ} (hp : Function.Injective p)
    (hq : ∀ i j k : Fin 5, i < j → j < k → cross (q j - q i) (q k - q i) ≠ 0) :
    ∃ G ∈ NormSet (fun ik => dist (p ik.1) (q ik.2)), ∃ a b : ℂ, ‖a‖ = 1 ∧
      (∀ i, p i = a * G.1 i + b) ∧ (∀ k, q k = a * G.2 k + b) := by
  set w : ℂ := p 1 - p 0 with hw
  have hw0 : w ≠ 0 := by
    intro h0
    have h1 : p 1 = p 0 := sub_eq_zero.1 h0
    exact absurd (hp h1) (by decide)
  have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
  set a : ℂ := ((‖w‖ : ℝ) : ℂ) / w with ha
  have han : ‖a‖ = 1 := by
    rw [ha, norm_div, Complex.norm_real, norm_norm, div_self hnw]
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at han
    exact zero_ne_one han
  have hain : ‖a⁻¹‖ = 1 := by rw [norm_inv, han, inv_one]
  have h11 : a * (p 1 - p 0) = ((‖w‖ : ℝ) : ℂ) := by
    rw [← hw, ha, div_mul_cancel₀ _ hw0]
  refine ⟨(fun i => a * (p i - p 0), fun k => a * (q k - p 0)), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    a⁻¹, p 0, hain, ?_, ?_⟩
  · change a * (p 0 - p 0) = 0
    rw [sub_self, mul_zero]
  · change (a * (p 1 - p 0)).im = 0
    rw [h11, Complex.ofReal_im]
  · change 0 < (a * (p 1 - p 0)).re
    rw [h11, Complex.ofReal_re]
    exact norm_pos_iff.2 hw0
  · intro i j hij
    exact hp (sub_left_injective (mul_left_cancel₀ ha0 hij))
  · intro i j k hij hjk
    change cross (a * (q j - p 0) - a * (q i - p 0)) (a * (q k - p 0) - a * (q i - p 0)) ≠ 0
    have e1 : a * (q j - p 0) - a * (q i - p 0) = a * (q j - q i) := by ring
    have e2 : a * (q k - p 0) - a * (q i - p 0) = a * (q k - q i) := by ring
    rw [e1, e2, cross_mul_mul, han, one_pow, one_mul]
    exact hq i j k hij hjk
  · intro i k
    change dist (a * (p i - p 0)) (a * (q k - p 0)) = dist (p i) (q k)
    rw [Complex.dist_eq, Complex.dist_eq, ← mul_sub, norm_mul, han, one_mul]
    congr 1
    ring
  · intro i
    change p i = a⁻¹ * (a * (p i - p 0)) + p 0
    rw [inv_mul_cancel_left₀ ha0]
    ring
  · intro k
    change q k = a⁻¹ * (a * (q k - p 0)) + p 0
    rw [inv_mul_cancel_left₀ ha0]
    ring

open scoped Classical in
/-- **Lemma 2.1.** The configurations of three distinct
points `p` and five points `q`, no three of the `q`'s collinear, whose fifteen distances
`|p i - q k|` lie in a finite set `Λ`, form at most `C · #Λ^15` classes under direct
isometries `z ↦ a z + b`, for an absolute constant `C` (here `C = 42`). -/
theorem classes35 : ∃ C : ℕ, ∀ Λ : Finset ℝ,
    ∃ R : Finset ((Fin 3 → ℂ) × (Fin 5 → ℂ)), #R ≤ C * #Λ ^ 15 ∧
      ∀ (p : Fin 3 → ℂ) (q : Fin 5 → ℂ), Function.Injective p →
        (∀ i j k : Fin 5, i < j → j < k → cross (q j - q i) (q k - q i) ≠ 0) →
        (∀ i k, dist (p i) (q k) ∈ Λ) →
        ∃ G ∈ R, ∃ a b : ℂ, ‖a‖ = 1 ∧ (∀ i, p i = a * G.1 i + b) ∧
          (∀ k, q k = a * G.2 k + b) := by
  refine ⟨42, fun Λ => ?_⟩
  have hfin : ∀ ℓ, (NormSet ℓ).Finite := fun ℓ => (ncard_normSet ℓ).1
  refine ⟨(Fintype.piFinset fun _ : Fin 3 × Fin 5 => Λ).biUnion fun ℓ => (hfin ℓ).toFinset,
    ?_, ?_⟩
  · refine (card_biUnion_le_card_mul _ _ 42 fun ℓ _ => ?_).trans_eq ?_
    · rw [← Set.ncard_eq_toFinset_card (NormSet ℓ) (hfin ℓ)]
      exact (ncard_normSet ℓ).2
    · rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin]
      ring
  · intro p q hp hq hΛ
    obtain ⟨G, hG, a, b, ha, hpG, hqG⟩ := exists_normalised hp hq
    exact ⟨G, mem_biUnion.2 ⟨fun ik => dist (p ik.1) (q ik.2),
      Fintype.mem_piFinset.2 fun ik => hΛ ik.1 ik.2,
      (Set.Finite.mem_toFinset _).2 hG⟩, a, b, ha, hpG, hqG⟩

end RareDistances.K35Classes
