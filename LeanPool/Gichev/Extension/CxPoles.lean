/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Final.ArticleFinal

/-!
# Complex common zeros of the sectoral pair
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Angular.Cartesian

/-- The complex affine quadric, with the original real coefficients included in ℂ. -/
def complexPair (p q : Form) : Set (Fin 3 → ℂ) :=
  {w | (∑ i, w i ^ 2) = 1 ∧ eval₂Hom Complex.ofRealHom w p = 0 ∧
    eval₂Hom Complex.ofRealHom w q = 0}

/-- Angular coefficients selecting the sine mode. -/
def sinCoeff : Angular.Coeff := ⟨0, 1⟩

lemma sectoral_power (w : Fin 3 → ℂ) {c : ℂ} (hc : c ^ 2 = -1) (n : ℕ) :
    eval₂Hom Complex.ofRealHom w (solid n (Angular.turn sinCoeff)) +
    c * eval₂Hom Complex.ofRealHom w (solid n sinCoeff) = (w 0 + c * w 1) ^ n := by
  induction n with
  | zero => simp [solid_zero, Angular.turn, sinCoeff]
  | succ n ih =>
    rw [solid_succ, solid_succ, twice, pow_succ, ←ih]
    simp only [x, y, map_add, map_mul, map_neg, eval₂Hom_X']
    linear_combination -(w 1 * eval₂Hom Complex.ofRealHom w (solid n sinCoeff)) * hc

theorem sectoral_plane_complex {n : ℕ} (hn : 0 < n) (w : Fin 3 → ℂ) :
    w ∈ complexPair (solid n (Angular.turn sinCoeff)) (solid n sinCoeff) ↔
      w = ![0, 0, 1] ∨ w = ![0, 0, -1] := by
  constructor
  · rintro ⟨hw, hp, hq⟩
    have H (c : ℂ) (hc : c ^ 2 = -1) : w 0 + c * w 1 = 0 := by
      apply eq_zero_of_pow_eq_zero (n := n)
      rw [←sectoral_power w hc, hp, hq, mul_zero, add_zero]
    have a := H _ Complex.I_sq
    have b := H (-Complex.I) (by rw [neg_sq, Complex.I_sq])
    have h0 : w 0 = 0 := by linear_combination (a + b) / 2
    have h1 : w 1 = 0 := by
      rw [h0, zero_add] at a
      exact (mul_eq_zero.mp a).resolve_left Complex.I_ne_zero
    have h2 : w 2 ^ 2 = 1 := by simpa [Fin.sum_univ_three, h0, h1] using hw
    rcases sq_eq_one_iff.mp h2 with h|h
    · left;funext i;fin_cases i <;> simp [h0, h1, h]
    · right;funext i;fin_cases i <;> simp [h0, h1, h]
  have h (u : ℂ) (a : Angular.Coeff) :
      eval₂Hom Complex.ofRealHom ![0, 0, u] (solid n a) = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [solid_succ, x, y]
  rintro (rfl|rfl) <;> exact ⟨by norm_num [Fin.sum_univ_three], h _ _, h _ _⟩

theorem complex_two_distinct (n : ℕ) (hn : 0 < n) :
    (∀ p q, Harmonic n p → Harmonic n q → (complexPair p q).Finite →
      (2 : ℕ∞) ≤ ENat.card (SphereZero p q)) ∧
    ∃ p q, Harmonic n p ∧ Harmonic n q ∧ (complexPair p q).Finite ∧
      ENat.card (SphereZero p q) = 2 ∧
      complexPair p q = {![0, 0, 1],![0, 0, -1]} := by
  refine ⟨fun p q hp hq _ => (sphere_two_distinct n hn).1 _ _ hp hq, ?_⟩
  let a := Angular.turn sinCoeff
  let b := sinCoeff
  have he : complexPair (solid n a) (solid n b) = {![0, 0, 1],![0, 0, -1]} :=
    Set.ext (sectoral_plane_complex hn)
  have hc := sectoral_count hn a b (by simp [a, b, Angular.det, Angular.turn, sinCoeff])
  let _ := Nat.finite_of_card_ne_zero
    (show Nat.card (SphereZero (solid n a) (solid n b)) ≠ 0 by omega)
  refine ⟨_, _, ⟨solid_degree _ _, solid_harmonic _ _⟩, ⟨solid_degree _ _, solid_harmonic _ _⟩,
    ?_, ?_, he⟩
  · rw [he];exact Set.toFinite _
  rw [ENat.card_eq_coe_natCard, hc];norm_num

end ForgetDB.Harmonics.Signed.Gichev
end
